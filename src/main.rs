//! herdr-goto — a Rust re-implementation of herdr's built-in "Go to" navigator
//! (the `goto` keybinding). Shows machine > workspace > pane as a foldable
//! tree, with fuzzy search, agent-status filters, MRU "last workspace" jump and
//! an optional live preview of the selected pane; Enter focuses the selection.
//!
//! Data
//!   * Local server: `session.snapshot` over the unix socket, then a watcher
//!     thread keeps an `events.subscribe` connection open and re-fetches the
//!     snapshot on every event (plus a slow fallback poll), so the tree is live.
//!   * Saved SSH machines: last snapshot cached under ~/.cache/herdr/goto/ is
//!     shown immediately (marked "cached"); a thread per machine refreshes via
//!     `herdr --machine <name> api snapshot` and keeps polling while open.
//!   * Git branches for local workspaces are resolved in the background.
//!   * Worktrees: `worktree.list` per local repo (background, throttled). Open
//!     worktrees mark their workspace with ⎇; closed ones are listed under the
//!     repo's first workspace and Enter opens them (`worktree.open --focus`).
//!   * Preview: `pane.read` (socket) / `herdr --machine X pane read` (remote)
//!     from a worker thread, debounced on selection changes.
//!   * MRU: ~/.cache/herdr/goto/recency ("machine\tworkspace_id", newest
//!     first), stamped on launch and on every focus. Local ids are mirrored to
//!     ~/.cache/herdr/workspace-recency for the fzf switcher script.
//!
//! Focus: local via socket `workspace.focus` / `tab.focus` / `pane.focus`;
//! remote via `herdr --machine <name> workspace|tab focus`.
//!
//! Cross-machine jump: a selection on another machine than the herdr TUI shows
//! is handed to the TUI itself through
//! $XDG_STATE_HOME/herdr/client/jump-request.json (see `request_jump`); a
//! client that watches that file switches machine and focuses the target.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use crossterm::event::{
    self, Event, KeyCode, KeyEvent, KeyEventKind, KeyModifiers, MouseButton, MouseEvent,
    MouseEventKind,
};
use fuzzy_matcher::skim::SkimMatcherV2;
use fuzzy_matcher::FuzzyMatcher;
use ratatui::prelude::*;
use ratatui::widgets::{Block, Borders, Cell, Clear, Paragraph, Row as TRow, Table, TableState};
use serde_json::{json, Value};

const REMOTE_POLL: Duration = Duration::from_secs(10);
const REMOTE_LIVE_POLL: Duration = Duration::from_secs(1);
const LOCAL_FALLBACK_POLL: Duration = Duration::from_secs(3);
const PREVIEW_DEBOUNCE: Duration = Duration::from_millis(120);
const PREVIEW_REFRESH: Duration = Duration::from_secs(2);
const RECENCY_MAX: usize = 200;
const RELEASE_SETTLE: Duration = Duration::from_millis(40);

// ---------------------------------------------------------------- model

#[derive(Clone, Debug)]
struct Pane {
    pane_id: String,
    tab_id: String,
    tab_number: u64,
    title: String,
    agent: Option<String>,
    status: String,
    pinned_at: Option<u64>,
    cwd: String,
    focused: bool,
}

#[derive(Clone, Debug)]
struct Workspace {
    workspace_id: String,
    number: u64,
    label: String,
    cwd: String, // cwd of the first pane; key for the branch cache
    panes: Vec<Pane>,
}

#[derive(Clone, Debug)]
struct Worktree {
    path: String,
    branch: String,
    linked: bool,
    open_ws: Option<String>, // workspace id if herdr has it open
    prunable: bool,
}

#[derive(Clone, Debug)]
struct Repo {
    name: String,
    worktrees: Vec<Worktree>,
}

#[derive(Clone, Debug)]
enum Load {
    Loading,
    Ready,
    Failed(String),
}

#[derive(Clone, Debug)]
struct Machine {
    name: String,
    remote: bool,
    load: Load,
    stale: bool, // cached snapshot or last live refresh failed
    workspaces: Vec<Workspace>,
    focused_workspace: String,
    focused_pane: String,
}

impl Machine {
    fn placeholder(name: &str) -> Machine {
        Machine {
            name: name.to_string(),
            remote: true,
            load: Load::Loading,
            stale: false,
            workspaces: vec![],
            focused_workspace: String::new(),
            focused_pane: String::new(),
        }
    }
    fn pane_count(&self) -> usize {
        self.workspaces.iter().map(|w| w.panes.len()).sum()
    }
    fn pane_ids(&self) -> Vec<String> {
        self.workspaces
            .iter()
            .flat_map(|w| w.panes.iter().map(|p| p.pane_id.clone()))
            .collect()
    }
}

fn parse_snapshot(snap: &Value, name: &str, remote: bool, native: bool) -> Machine {
    let s = |v: &Value, k: &str| v.get(k).and_then(Value::as_str).unwrap_or("").to_string();
    let n = |v: &Value, k: &str| v.get(k).and_then(Value::as_u64).unwrap_or(0);

    let mut tab_numbers: HashMap<String, u64> = HashMap::new();
    for t in snap
        .get("tabs")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        tab_numbers.insert(s(t, "tab_id"), n(t, "number"));
    }

    let native_agents: HashMap<&str, &Value> = snap
        .get("agents")
        .filter(|_| native)
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(|agent| Some((agent.get("pane_id")?.as_str()?, agent)))
        .collect();

    let mut panes_by_ws: HashMap<String, Vec<Pane>> = HashMap::new();
    for p in snap
        .get("panes")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        if is_ignored_pane(p) {
            continue;
        }
        let pane_id = s(p, "pane_id");
        let agent = p.get("agent").and_then(Value::as_str).map(str::to_string);
        let native_agent = native_agents.get(pane_id.as_str());
        // Native's sidebar acknowledges the first snapshot as its baseline.
        // Restored HC agents can report raw Done with both sequences still zero.
        let baseline_done = native_agent.is_some_and(|a| {
            a.get("completion_seq").and_then(Value::as_u64) == Some(0)
                && a.get("state_change_seq").and_then(Value::as_u64) == Some(0)
        });
        let status = match (
            agent.is_some(),
            p.get("agent_status").and_then(Value::as_str),
        ) {
            (false, _) => "shell",
            (true, None | Some("")) => "unknown",
            (true, Some("done")) if baseline_done => "idle",
            (true, Some(status)) => status,
        };
        let pinned_at = if native {
            native_agent
                .and_then(|a| a.pointer("/tokens/herdr-pin"))
                .or_else(|| agent.as_ref().and_then(|_| p.pointer("/tokens/herdr-pin")))
                .map(|token| {
                    token
                        .as_str()
                        .and_then(|value| value.parse().ok())
                        .unwrap_or(u64::MAX)
                })
        } else {
            None
        };
        let title = ["terminal_title_stripped", "label", "terminal_title"]
            .iter()
            .map(|k| s(p, k))
            .find(|t| !t.trim().is_empty())
            .unwrap_or_else(|| "terminal".into());
        let tab_id = s(p, "tab_id");
        let pane = Pane {
            pane_id,
            tab_number: *tab_numbers.get(&tab_id).unwrap_or(&0),
            tab_id,
            title,
            agent,
            status: status.into(),
            pinned_at,
            cwd: s(p, "cwd"),
            focused: p.get("focused").and_then(Value::as_bool).unwrap_or(false),
        };
        panes_by_ws
            .entry(s(p, "workspace_id"))
            .or_default()
            .push(pane);
    }

    let mut workspaces: Vec<Workspace> = snap
        .get("workspaces")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .map(|w| {
            let id = s(w, "workspace_id");
            let mut panes = panes_by_ws.remove(&id).unwrap_or_default();
            panes.sort_by_key(|p| (p.tab_number, pane_ordinal(&p.pane_id)));
            Workspace {
                workspace_id: id,
                number: n(w, "number"),
                label: s(w, "label"),
                cwd: panes.first().map(|p| p.cwd.clone()).unwrap_or_default(),
                panes,
            }
        })
        .collect();
    workspaces.sort_by_key(|w| w.number);

    Machine {
        name: name.to_string(),
        remote,
        load: Load::Ready,
        stale: false,
        workspaces,
        focused_workspace: s(snap, "focused_workspace_id"),
        focused_pane: s(snap, "focused_pane_id"),
    }
}

/// "w5:p12" -> 12, for stable ordering inside a tab.
fn pane_ordinal(id: &str) -> u64 {
    id.rsplit(['p', ':'])
        .next()
        .and_then(|x| x.parse().ok())
        .unwrap_or(0)
}

fn git_branch(cwd: &str) -> Option<String> {
    Command::new("git")
        .args(["-C", cwd, "symbolic-ref", "--short", "-q", "HEAD"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .filter(|s| !s.is_empty())
}

// ---------------------------------------------------------------- herdr I/O

fn home() -> String {
    std::env::var("HOME").unwrap_or_default()
}

/// Which Herdr app goto talks to ("herdr", "herdr-native", ...): its dir name
/// under the XDG config/state dirs and its default binary. Inside a Herdr pane
/// or popup it is the basename of `$HERDR_BIN_PATH`; outside (no env, e.g. a
/// quick terminal) `HERDR_GOTO_APP`; else "herdr".
fn app_name() -> String {
    resolve_app_name(
        std::env::var("HERDR_BIN_PATH").ok().as_deref(),
        std::env::var("HERDR_GOTO_APP").ok().as_deref(),
    )
}

fn resolve_app_name(bin_path: Option<&str>, goto_app: Option<&str>) -> String {
    let from_bin = bin_path
        .and_then(|p| Path::new(p).file_name()?.to_str().map(str::to_string))
        .filter(|n| n.starts_with("herdr"));
    from_bin
        .or_else(|| goto_app.filter(|a| !a.is_empty()).map(str::to_string))
        .unwrap_or_else(|| "herdr".into())
}

fn socket_path() -> String {
    std::env::var("HERDR_SOCKET_PATH").unwrap_or_else(|_| {
        let base =
            std::env::var("XDG_CONFIG_HOME").unwrap_or_else(|_| format!("{}/.config", home()));
        format!("{base}/{}/herdr.sock", app_name())
    })
}

fn cache_root() -> PathBuf {
    let base = std::env::var("XDG_CACHE_HOME").unwrap_or_else(|_| format!("{}/.cache", home()));
    PathBuf::from(base).join(app_name())
}

fn cache_dir() -> PathBuf {
    cache_root().join("goto")
}

fn parse_response(line: &str) -> Result<Value, String> {
    let v: Value = serde_json::from_str(line).map_err(|e| format!("json: {e}"))?;
    if let Some(err) = v.get("error") {
        return Err(err
            .get("message")
            .and_then(Value::as_str)
            .unwrap_or("error")
            .to_string());
    }
    Ok(v.get("result").cloned().unwrap_or(Value::Null))
}

fn socket_call(method: &str, params: Value) -> Result<Value, String> {
    let mut stream = UnixStream::connect(socket_path()).map_err(|e| format!("connect: {e}"))?;
    stream.set_read_timeout(Some(Duration::from_secs(5))).ok();
    let req = json!({"id": "goto", "method": method, "params": params});
    stream
        .write_all(format!("{req}\n").as_bytes())
        .map_err(|e| format!("write: {e}"))?;
    let mut line = String::new();
    BufReader::new(stream)
        .read_line(&mut line)
        .map_err(|e| format!("read: {e}"))?;
    parse_response(&line)
}

fn herdr_bin() -> String {
    std::env::var("HERDR_BIN_PATH").unwrap_or_else(|_| app_name())
}

fn herdr_cmd(machine: Option<&str>, args: &[&str]) -> Result<String, String> {
    let mut c = Command::new(herdr_bin());
    if let Some(m) = machine {
        c.arg("--machine").arg(m);
    }
    let out = c.args(args).output().map_err(|e| e.to_string())?;
    if !out.status.success() {
        let err = String::from_utf8_lossy(&out.stderr);
        return Err(err.lines().next().unwrap_or("failed").to_string());
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn load_local() -> Result<Machine, String> {
    let r = socket_call("session.snapshot", json!({}))?;
    let snap = r.get("snapshot").ok_or("no snapshot in response")?;
    Ok(parse_snapshot(
        snap,
        "Local",
        false,
        app_name() == "herdr-native",
    ))
}

/// `herdr machine list` -> (profile id, name) of enabled saved machines (TSV:
/// id is col 1, name col 2).
fn list_machines() -> Vec<(String, String)> {
    let Ok(out) = herdr_cmd(None, &["machine", "list"]) else {
        return vec![];
    };
    parse_machine_list(&out)
}

fn parse_machine_list(out: &str) -> Vec<(String, String)> {
    out.lines()
        .filter_map(|l| {
            let f: Vec<&str> = l.split('\t').collect();
            let enabled = f.get(4).is_none_or(|e| *e != "disabled");
            (f.len() >= 2 && enabled).then(|| (f[0].to_string(), f[1].to_string()))
        })
        .collect()
}

/// The app's state dir: `$HERDR_STATE_DIR` (set by herdr-native in its local
/// panes and popups), else $XDG_STATE_HOME/<app>.
fn app_state_dir() -> PathBuf {
    if let Some(d) = std::env::var_os("HERDR_STATE_DIR").filter(|d| !d.is_empty()) {
        return PathBuf::from(d);
    }
    let state =
        std::env::var("XDG_STATE_HOME").unwrap_or_else(|_| format!("{}/.local/state", home()));
    PathBuf::from(state).join(app_name())
}

/// Where the client watches jump-request.json and keeps endpoint-selection.json.
fn client_state_dir() -> PathBuf {
    app_state_dir().join("client")
}

/// What the herdr TUI should focus after switching machine.
#[derive(Clone, Debug, PartialEq, Eq)]
enum JumpTarget {
    Pane(String),
    Workspace(String),
}

/// `endpoint` is a saved machine's profile id, or "local".
fn jump_request_body(endpoint: &str, target: &JumpTarget, ts_ms: u128) -> Value {
    let mut body = json!({"version": 1, "endpoint": endpoint, "ts": ts_ms as u64});
    match target {
        JumpTarget::Pane(id) => body["pane_id"] = json!(id),
        JumpTarget::Workspace(id) => body["workspace_id"] = json!(id),
    }
    body
}

/// Ask the herdr TUI on this host to show `endpoint` and focus `target`. The
/// TUI polls the request file, so it is replaced atomically (temp + rename);
/// a client that does not know the file simply never reads it.
fn request_jump(endpoint: &str, target: &JumpTarget) -> Result<(), String> {
    let dir = client_state_dir();
    fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let ts = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_millis())
        .unwrap_or(0);
    let body = jump_request_body(endpoint, target, ts);
    let tmp = dir.join(format!("jump-request.json.{}.tmp", std::process::id()));
    fs::write(&tmp, format!("{body}\n")).map_err(|e| format!("{}: {e}", tmp.display()))?;
    fs::rename(&tmp, dir.join("jump-request.json")).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        format!("jump request: {e}")
    })?;
    qlog(&format!("request_jump {body}"));
    Ok(())
}

/// The machine the herdr TUI on this host is showing. Outside herdr (e.g. a
/// Ghostty quick terminal) and in herdr-native popups (which run on this host
/// and get `$HERDR_STATE_DIR`) it comes from the client. Inside a plain herdr
/// popup the command runs on the shown machine's own server, which is "Local"
/// by definition.
/// Source: the client persists its machine selection to
/// <state dir>/client/endpoint-selection.json (profile id or null);
/// ids map to names via `herdr machine list` (see `list_machines`).
/// `HERDR_GOTO_HERE=<name>` overrides.
fn viewed_machine(saved: &[(String, String)]) -> String {
    let remote_names: Vec<String> = saved.iter().map(|(_, n)| n.clone()).collect();
    if let Ok(h) = std::env::var("HERDR_GOTO_HERE") {
        if remote_names.contains(&h) {
            return h;
        }
        return "Local".into();
    }
    // Plain herdr runs a popup on the shown machine's own server. herdr-native
    // runs it on this host whatever machine is shown (with or without
    // HERDR_STATE_DIR, which older builds don't export).
    if std::env::var_os("HERDR_ENV").is_some()
        && std::env::var_os("HERDR_STATE_DIR").is_none()
        && app_name() == "herdr"
    {
        return "Local".into();
    }
    let path = client_state_dir().join("endpoint-selection.json");
    let id = fs::read(&path)
        .ok()
        .and_then(|b| serde_json::from_slice::<Value>(&b).ok())
        .and_then(|v| selected_endpoint_id(&v));
    let Some(id) = id else {
        return "Local".into();
    };
    saved
        .iter()
        .find(|(pid, _)| *pid == id)
        .map(|(_, n)| n.clone())
        .unwrap_or_else(|| "Local".into())
}

/// The `machine list` id of the machine an endpoint-selection.json names, or
/// None for Local. herdr-native keeps an hc machine as `selected_shared`
/// ({registry_core_id, core_id}, listed as `hc:<registry>/<core>`) and a
/// saved SSH machine as `selected_profile`.
fn selected_endpoint_id(sel: &Value) -> Option<String> {
    if let Some(sh) = sel.get("selected_shared").filter(|v| !v.is_null()) {
        let reg = sh.get("registry_core_id")?.as_str()?;
        let core = sh.get("core_id")?.as_str()?;
        return Some(format!("hc:{reg}/{core}"));
    }
    sel.get("selected_profile")?.as_str().map(str::to_string)
}

/// Panes that are part of the UI rather than places to go: the herdr-sidebar
/// plugin (reports `herdr-sidebar-*` tokens; runs from its plugin dir).
fn is_ignored_pane(p: &Value) -> bool {
    let sidebar_tokens = p
        .get("tokens")
        .and_then(Value::as_object)
        .is_some_and(|t| t.keys().any(|k| k.starts_with("herdr-sidebar")));
    let cwd = p.get("cwd").and_then(Value::as_str).unwrap_or("");
    sidebar_tokens || (cwd.contains("/plugins/") && cwd.ends_with("/herdr-sidebar"))
}

fn remote_cache_path(name: &str) -> PathBuf {
    cache_dir().join(format!("{name}.json"))
}

fn read_cached_remote(name: &str) -> Option<Machine> {
    let bytes = fs::read(remote_cache_path(name)).ok()?;
    let snap = serde_json::from_slice::<Value>(&bytes).ok()?;
    let mut m = parse_snapshot(&snap, name, true, app_name() == "herdr-native");
    m.stale = true;
    Some(m)
}

/// Fetch a remote snapshot; returns the raw snapshot JSON so it can be cached.
fn fetch_remote_snapshot(name: &str) -> Result<Value, String> {
    let out = herdr_cmd(Some(name), &["api", "snapshot"])?;
    let v: Value = serde_json::from_str(&out).map_err(|e| e.to_string())?;
    v.pointer("/result/snapshot")
        .cloned()
        .ok_or_else(|| "no snapshot".to_string())
}

/// --quick debug trail: $XDG_CACHE_HOME/herdr/goto/quick.log (append).
fn qlog(msg: &str) {
    if std::env::var_os("HERDR_GOTO_LOG").is_none() {
        return;
    }
    let _ = fs::create_dir_all(cache_dir());
    if let Ok(mut f) = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(cache_dir().join("quick.log"))
    {
        let t = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_millis())
            .unwrap_or(0);
        let _ = writeln!(f, "{t} {msg}");
    }
}

/// Run `herdr --machine <m> <cmd>...` one after another in a detached process
/// group, so the caller can exit at once (each call is an ssh round trip,
/// ~0.5s) and closing the popup / quick terminal does not SIGHUP them.
fn spawn_remote(machine: &str, cmds: &[&[&str]]) -> Result<(), String> {
    use std::os::unix::process::CommandExt;
    use std::process::Stdio;
    let mut script = String::new();
    let mut c = Command::new("/bin/sh");
    c.arg("-c");
    let mut args: Vec<String> = vec![herdr_bin(), machine.to_string()];
    for cmd in cmds {
        if !script.is_empty() {
            script.push_str(" && ");
        }
        script.push_str("\"$0\" --machine \"$1\"");
        for a in *cmd {
            args.push(a.to_string());
            script.push_str(&format!(" \"${{{}}}\"", args.len() - 1));
        }
    }
    c.arg(script).args(&args);
    c.stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    c.process_group(0);
    qlog(&format!("spawn_remote {machine} {cmds:?}"));
    c.spawn().map(|_| ()).map_err(|e| e.to_string())
}

fn focus_pane(m: &Machine, ws: &Workspace, pane: &Pane) -> Result<(), String> {
    if m.remote {
        spawn_remote(
            &m.name,
            &[
                &["workspace", "focus", &ws.workspace_id],
                &["tab", "focus", &pane.tab_id],
            ],
        )?;
    } else {
        socket_call("workspace.focus", json!({"workspace_id": ws.workspace_id}))?;
        socket_call("tab.focus", json!({"tab_id": pane.tab_id}))?;
        socket_call("pane.focus", json!({"pane_id": pane.pane_id}))?;
    }
    Ok(())
}

fn focus_workspace(m: &Machine, ws: &Workspace) -> Result<(), String> {
    if m.remote {
        spawn_remote(&m.name, &[&["workspace", "focus", &ws.workspace_id]])?;
    } else {
        socket_call("workspace.focus", json!({"workspace_id": ws.workspace_id}))?;
    }
    Ok(())
}

/// `worktree.list` for one local workspace -> (repo_key, Repo). Errors (not a
/// git repo, untrusted, ...) are simply skipped.
fn fetch_worktrees(workspace_id: &str) -> Option<(String, Repo)> {
    let r = socket_call("worktree.list", json!({"workspace_id": workspace_id})).ok()?;
    let s = |v: &Value, k: &str| v.get(k).and_then(Value::as_str).unwrap_or("").to_string();
    let src = r.get("source")?;
    let key = s(src, "repo_key");
    if key.is_empty() {
        return None;
    }
    let worktrees = r
        .get("worktrees")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .map(|w| Worktree {
            path: s(w, "path"),
            branch: {
                let b = s(w, "branch");
                if b.is_empty() {
                    "(detached)".into()
                } else {
                    b
                }
            },
            linked: w
                .get("is_linked_worktree")
                .and_then(Value::as_bool)
                .unwrap_or(false),
            open_ws: w
                .get("open_workspace_id")
                .and_then(Value::as_str)
                .map(str::to_string),
            prunable: w
                .get("is_prunable")
                .and_then(Value::as_bool)
                .unwrap_or(false),
        })
        .collect();
    Some((
        key,
        Repo {
            name: s(src, "repo_name"),
            worktrees,
        },
    ))
}

/// Open an existing worktree as a (focused) workspace; returns the new
/// workspace id when the server reports it.
fn open_worktree(path: &str) -> Result<Option<String>, String> {
    let r = socket_call("worktree.open", json!({"path": path, "focus": true}))?;
    Ok(["/workspace/workspace_id", "/workspace_id"]
        .iter()
        .find_map(|p| r.pointer(p).and_then(Value::as_str).map(str::to_string)))
}

fn fetch_preview(
    machine: &str,
    remote: bool,
    pane_id: &str,
    lines: usize,
) -> Result<String, String> {
    let lines = lines.max(1);
    if remote {
        herdr_cmd(
            Some(machine),
            &[
                "pane",
                "read",
                pane_id,
                "--source",
                "recent",
                "--lines",
                &lines.to_string(),
            ],
        )
    } else {
        let r = socket_call(
            "pane.read",
            json!({"pane_id": pane_id, "source": "recent", "lines": lines}),
        )?;
        Ok(r.pointer("/read/text")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string())
    }
}

// ---------------------------------------------------------------- held modifier

/// Whether Option or Command is physically down right now. Herdr does not
/// forward modifier-only key events to a popup, so the "release to switch"
/// gesture asks the OS instead. `None` where that is not possible (not macOS):
/// the gesture is then off and Enter confirms as usual.
#[cfg(target_os = "macos")]
fn modifier_held() -> Option<bool> {
    #[link(name = "CoreGraphics", kind = "framework")]
    extern "C" {
        fn CGEventSourceFlagsState(state_id: i32) -> u64;
    }
    const HID_SYSTEM_STATE: i32 = 1;
    const ALTERNATE: u64 = 0x0008_0000;
    const COMMAND: u64 = 0x0010_0000;
    // SAFETY: a plain query of the session's event state; no pointers involved.
    let flags = unsafe { CGEventSourceFlagsState(HID_SYSTEM_STATE) };
    Some(flags & (ALTERNATE | COMMAND) != 0)
}

#[cfg(not(target_os = "macos"))]
fn modifier_held() -> Option<bool> {
    None
}

// ---------------------------------------------------------------- recency (MRU)

#[derive(Clone, PartialEq, Eq, Debug)]
struct WsRef {
    machine: String,
    ws: String,
}

fn recency_path() -> PathBuf {
    cache_dir().join("recency")
}

fn load_recency() -> Vec<WsRef> {
    fs::read_to_string(recency_path())
        .unwrap_or_default()
        .lines()
        .filter_map(|l| {
            let (m, w) = l.split_once('\t')?;
            Some(WsRef {
                machine: m.to_string(),
                ws: w.to_string(),
            })
        })
        .collect()
}

/// Move `r` to the top of the recency log (dedup, capped) and persist it.
fn stamp_recency(list: &mut Vec<WsRef>, r: WsRef) {
    list.retain(|x| *x != r);
    list.insert(0, r.clone());
    list.truncate(RECENCY_MAX);
    if fs::create_dir_all(cache_dir()).is_ok() {
        let body: String = list
            .iter()
            .map(|x| format!("{}\t{}\n", x.machine, x.ws))
            .collect();
        let _ = fs::write(recency_path(), body);
    }
    // keep the fzf switcher script's log in step for local workspaces
    if r.machine == "Local" {
        let p = cache_root().join("workspace-recency");
        let mut ids: Vec<String> = fs::read_to_string(&p)
            .unwrap_or_default()
            .lines()
            .filter(|l| !l.is_empty() && *l != r.ws)
            .map(str::to_string)
            .collect();
        ids.insert(0, r.ws.clone());
        ids.truncate(RECENCY_MAX);
        let _ = fs::write(&p, ids.join("\n") + "\n");
    }
}

fn prefs_path() -> PathBuf {
    cache_dir().join("preview")
}
fn filter_path() -> PathBuf {
    cache_dir().join("filter")
}
fn load_filter_pref() -> Filter {
    fs::read_to_string(filter_path())
        .ok()
        .and_then(|s| Filter::from_label(s.trim()))
        .unwrap_or(Filter::All)
}
fn save_filter_pref(f: Filter) {
    if fs::create_dir_all(cache_dir()).is_ok() {
        let _ = fs::write(filter_path(), format!("{}\n", f.label()));
    }
}
fn load_preview_pref() -> bool {
    fs::read_to_string(prefs_path())
        .map(|s| s.trim() == "1")
        .unwrap_or(false)
}
fn save_preview_pref(on: bool) {
    if fs::create_dir_all(cache_dir()).is_ok() {
        let _ = fs::write(prefs_path(), if on { "1\n" } else { "0\n" });
    }
}

// ---------------------------------------------------------------- background workers

enum Msg {
    Local(Machine),
    Remote {
        name: String,
        result: Result<Machine, String>,
        stale: bool,
    },
    Branches(HashMap<String, Option<String>>),
    Live(bool),
    Preview {
        key: String,
        text: Result<String, String>,
    },
    Worktrees {
        repos: HashMap<String, Repo>,
        ws_repo: HashMap<String, String>,
    },
}

/// (workspace_id, cwd) of every local workspace, sent after each local snapshot.
type WtReq = Vec<(String, String)>;

struct PreviewReq {
    key: String,
    machine: String,
    remote: bool,
    pane_id: String,
    lines: usize,
}

/// Keeps the local tree live: subscribe to structural events plus per-pane
/// agent-status events, re-fetch the snapshot on each event, and poll slowly as
/// a safety net. Reconnects (with a fresh pane list) whenever panes come or go.
fn local_watcher(tx: mpsc::Sender<Msg>) {
    const STRUCTURAL: &[&str] = &[
        "workspace.created",
        "workspace.updated",
        "workspace.renamed",
        "workspace.moved",
        "workspace.reordered",
        "workspace.closed",
        "workspace.focused",
        "workspace.metadata_updated",
        "tab.created",
        "tab.closed",
        "tab.focused",
        "tab.renamed",
        "tab.moved",
        "pane.created",
        "pane.closed",
        "pane.updated",
        "pane.focused",
        "pane.moved",
        "pane.exited",
        "pane.agent_detected",
    ];
    let mut pane_ids: Vec<String> = vec![];
    loop {
        let subs: Vec<Value> = STRUCTURAL
            .iter()
            .map(|t| json!({"type": t}))
            .chain(
                pane_ids
                    .iter()
                    .map(|id| json!({"type": "pane.agent_status_changed", "pane_id": id})),
            )
            .collect();
        let conn = UnixStream::connect(socket_path()).ok().and_then(|mut s| {
            let req = json!({"id": "goto-sub", "method": "events.subscribe", "params": {"subscriptions": subs}});
            s.write_all(format!("{req}\n").as_bytes()).ok()?;
            s.set_read_timeout(Some(Duration::from_millis(250))).ok();
            let mut r = BufReader::new(s);
            let mut line = String::new();
            r.read_line(&mut line).ok()?;
            parse_response(&line).ok().map(|_| r)
        });
        let Some(mut reader) = conn else {
            let _ = tx.send(Msg::Live(false));
            thread::sleep(Duration::from_secs(1));
            if let Ok(m) = load_local() {
                pane_ids = m.pane_ids();
                if tx.send(Msg::Local(m)).is_err() {
                    return;
                }
            }
            continue;
        };
        let _ = tx.send(Msg::Live(true));

        let mut last = Instant::now();
        let mut dirty = true; // refresh right after (re)subscribing
        let mut resubscribe = false;
        loop {
            let mut line = String::new();
            match reader.read_line(&mut line) {
                Ok(0) => break, // server closed the stream: reconnect
                Ok(_) => {
                    dirty = true;
                    let ev = serde_json::from_str::<Value>(&line).ok();
                    let kind = ev
                        .as_ref()
                        .and_then(|v| v.get("event"))
                        .and_then(Value::as_str)
                        .unwrap_or("");
                    if matches!(
                        kind,
                        "pane_created" | "pane_closed" | "pane_agent_detected" | "workspace_closed"
                    ) {
                        resubscribe = true;
                    }
                    thread::sleep(Duration::from_millis(40)); // coalesce bursts
                    continue;
                }
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut
                    ) => {}
                Err(_) => break,
            }
            if dirty || last.elapsed() > LOCAL_FALLBACK_POLL {
                match load_local() {
                    Ok(m) => {
                        let ids = m.pane_ids();
                        if ids != pane_ids {
                            pane_ids = ids;
                            resubscribe = true;
                        }
                        if tx.send(Msg::Local(m)).is_err() {
                            return;
                        }
                    }
                    Err(_) => break,
                }
                last = Instant::now();
                dirty = false;
                if resubscribe {
                    break;
                }
            }
        }
    }
}

/// Publish the cached tree, then poll. Live groups wake the watcher immediately
/// so changes to completions or pins are reflected when entering the group.
fn remote_watcher(
    name: String,
    tx: mpsc::Sender<Msg>,
    poll_rx: mpsc::Receiver<bool>,
    mut poll_live: bool,
) {
    let cache = remote_cache_path(&name);
    if let Some(machine) = read_cached_remote(&name) {
        if tx
            .send(Msg::Remote {
                name: name.clone(),
                result: Ok(machine),
                stale: true,
            })
            .is_err()
        {
            return;
        }
    }
    loop {
        let result = fetch_remote_snapshot(&name).map(|snap| {
            if fs::create_dir_all(cache_dir()).is_ok() {
                let tmp = cache.with_extension("json.tmp");
                if fs::write(&tmp, snap.to_string()).is_ok() {
                    let _ = fs::rename(&tmp, &cache);
                }
            }
            parse_snapshot(&snap, &name, true, app_name() == "herdr-native")
        });
        if tx
            .send(Msg::Remote {
                name: name.clone(),
                result,
                stale: false,
            })
            .is_err()
        {
            return;
        }
        let interval = if poll_live {
            REMOTE_LIVE_POLL
        } else {
            REMOTE_POLL
        };
        match poll_rx.recv_timeout(interval) {
            Ok(enabled) => {
                poll_live = poll_rx.try_iter().last().unwrap_or(enabled);
            }
            Err(mpsc::RecvTimeoutError::Timeout) => {}
            Err(mpsc::RecvTimeoutError::Disconnected) => return,
        }
    }
}

/// Resolves worktrees for local repos. One `worktree.list` per distinct cwd;
/// re-runs only when the workspace set changes or every 10s (external
/// `git worktree add` shows up on the next pass).
fn worktree_worker(rx: mpsc::Receiver<WtReq>, tx: mpsc::Sender<Msg>) {
    let mut last_cwds: Vec<String> = vec![];
    let mut last_at: Option<Instant> = None;
    while let Ok(mut req) = rx.recv() {
        while let Ok(newer) = rx.try_recv() {
            req = newer;
        }
        let mut by_cwd: HashMap<String, String> = HashMap::new(); // cwd -> one ws id
        for (ws, cwd) in &req {
            if !cwd.is_empty() {
                by_cwd.entry(cwd.clone()).or_insert_with(|| ws.clone());
            }
        }
        let mut cwds: Vec<String> = by_cwd.keys().cloned().collect();
        cwds.sort();
        if cwds == last_cwds && last_at.is_some_and(|t| t.elapsed() < REMOTE_POLL) {
            continue;
        }
        let mut repos: HashMap<String, Repo> = HashMap::new();
        let mut ws_repo: HashMap<String, String> = HashMap::new();
        let mut cwd_repo: HashMap<String, String> = HashMap::new();
        for (cwd, ws) in &by_cwd {
            if let Some((key, repo)) = fetch_worktrees(ws) {
                cwd_repo.insert(cwd.clone(), key.clone());
                repos.insert(key, repo);
            }
        }
        for (ws, cwd) in &req {
            if let Some(k) = cwd_repo.get(cwd) {
                ws_repo.insert(ws.clone(), k.clone());
            }
        }
        last_cwds = cwds;
        last_at = Some(Instant::now());
        if tx.send(Msg::Worktrees { repos, ws_repo }).is_err() {
            return;
        }
    }
}

/// Serves preview requests; always works on the newest request only.
fn preview_worker(rx: mpsc::Receiver<PreviewReq>, tx: mpsc::Sender<Msg>) {
    while let Ok(mut req) = rx.recv() {
        while let Ok(newer) = rx.try_recv() {
            req = newer;
        }
        let text = fetch_preview(&req.machine, req.remote, &req.pane_id, req.lines);
        if tx.send(Msg::Preview { key: req.key, text }).is_err() {
            return;
        }
    }
}

// ---------------------------------------------------------------- view model

#[derive(Clone, Copy, PartialEq, Eq)]
enum Filter {
    All,
    Pinned,
    Blocked,
    Working,
    Idle,
    Done,
}

impl Filter {
    const ORDER: [Self; 6] = [
        Self::All,
        Self::Pinned,
        Self::Done,
        Self::Idle,
        Self::Blocked,
        Self::Working,
    ];

    fn label(self) -> &'static str {
        match self {
            Filter::All => "all",
            Filter::Pinned => "pinned",
            Filter::Blocked => "blocked",
            Filter::Working => "working",
            Filter::Idle => "idle",
            Filter::Done => "done",
        }
    }
    fn title(self) -> &'static str {
        match self {
            Self::All => "All",
            Self::Pinned => "Pinned",
            Self::Done => "Done",
            Self::Idle => "Wait",
            Self::Blocked => "Block",
            Self::Working => "Working",
        }
    }
    fn from_label(s: &str) -> Option<Filter> {
        Self::ORDER.into_iter().find(|f| f.label() == s)
    }
    fn cycle(self, backwards: bool) -> Self {
        let index = Self::ORDER
            .iter()
            .position(|&filter| filter == self)
            .unwrap();
        let count = Self::ORDER.len();
        let step = if backwards { count - 1 } else { 1 };
        Self::ORDER[(index + step) % count]
    }
    fn needs_live_snapshot(self) -> bool {
        matches!(self, Self::Pinned | Self::Done)
    }
    fn accepts(self, pane: &Pane, machine: &Machine) -> bool {
        let pinned = pane.pinned_at.is_some();
        match self {
            Self::All => true,
            Self::Pinned => pinned && !machine.stale,
            _ if pinned => false,
            Self::Blocked => pane.status == "blocked",
            Self::Working => pane.status == "working",
            Self::Idle => pane.status == "idle",
            Self::Done => !machine.stale && pane.status == "done",
        }
    }
}

#[derive(Clone, Debug)]
enum Row {
    Workspace {
        m: usize,
        w: usize,
        collapsed: bool,
        shown: usize,
    },
    /// `last`: last pane in its workspace (tree glyph). `hits`: matched char
    /// indices into the search label (flat search mode only).
    Pane {
        m: usize,
        w: usize,
        p: usize,
        last: bool,
        hits: Vec<usize>,
    },
    /// A worktree of workspace `w`'s repo that herdr has not opened yet.
    Worktree {
        m: usize,
        w: usize,
        repo: String,
        i: usize,
        last: bool,
        hits: Vec<usize>,
    },
}

/// Use the same searchable prefix for matching and drawing.
fn workspace_label(machine: &Machine, workspace: &Workspace, all_machines: bool) -> String {
    if all_machines {
        format!("{} · {}", machine.name, workspace.label)
    } else {
        workspace.label.clone()
    }
}

/// Tab zero is the aggregate; the remaining tabs are one-based machine indices.
fn machine_in_tab(tab: usize, machine: usize) -> bool {
    tab == 0 || tab == machine + 1
}

/// Workspaces on the machines in `tab`, most recently used first. Ones never
/// visited keep their machine and number order at the end.
fn mru_order(machines: &[Machine], tab: usize, recency: &[WsRef]) -> Vec<(usize, usize)> {
    let rank: HashMap<(&str, &str), usize> = recency
        .iter()
        .enumerate()
        .map(|(i, r)| ((r.machine.as_str(), r.ws.as_str()), i))
        .collect();
    let mut out: Vec<(usize, usize)> = machines
        .iter()
        .enumerate()
        .filter(|(mi, _)| machine_in_tab(tab, *mi))
        .flat_map(|(mi, m)| (0..m.workspaces.len()).map(move |wi| (mi, wi)))
        .collect();
    out.sort_by_key(|&(mi, wi)| {
        let m = &machines[mi];
        rank.get(&(m.name.as_str(), m.workspaces[wi].workspace_id.as_str()))
            .copied()
            .unwrap_or(usize::MAX)
    });
    out
}

/// Row to select when stepping `delta` workspaces from row `selected`, given
/// the rows that are workspace headers. Wraps at both ends.
fn cycle_target(headers: &[usize], selected: usize, delta: i32) -> Option<usize> {
    let current = headers.iter().rposition(|&i| i <= selected).unwrap_or(0) as i32;
    let len = i32::try_from(headers.len()).ok().filter(|&n| n > 0)?;
    Some(headers[(current + delta).rem_euclid(len) as usize])
}

struct Preview {
    on: bool,
    cache: HashMap<String, (Instant, Result<String, String>)>,
    sent: Option<(String, Instant)>,
    changed_at: Instant,
    lines: usize,
}

struct App {
    machines: Vec<Machine>,
    machine_tab: usize,
    branches: HashMap<String, Option<String>>, // cwd -> branch
    branches_pending: HashSet<String>,
    matcher: SkimMatcherV2,
    live: bool,
    query: String,
    help: bool,       // `?` overlay
    page_rows: usize, // visible rows in the tree, set by draw()
    filter: Filter,
    remote_polling: Vec<mpsc::Sender<bool>>,
    collapsed: HashSet<String>, // row keys of folded machines / workspaces
    rows: Vec<Row>,
    selected: Option<usize>,
    table: TableState,
    message: Option<String>,
    recency: Vec<WsRef>,
    alternate: Option<WsRef>,             // the "last" workspace for Ctrl-O
    viewed: String,                       // machine the TUI shows now (moves when cycling peeks)
    peeked: bool,                         // cycling already switched the TUI
    hold: bool,                           // Alt+S cycling with the modifier down; release opens
    initial_pending: bool,                // alternate not visible yet (machine still loading)
    user_moved: bool,                     // cursor touched by the user; stop auto-placement
    here_machine: String,                 // machine the herdr TUI is showing (see viewed_machine)
    here_ws: String,                      // its focused workspace as last seen
    machine_ids: HashMap<String, String>, // saved machine name -> profile id
    preview: Preview,
    repos: HashMap<String, Repo>,     // repo_key -> worktrees
    ws_repo: HashMap<String, String>, // local workspace id -> repo_key
    wtx: mpsc::Sender<WtReq>,
}

impl App {
    fn worktree(&self, repo: &str, i: usize) -> &Worktree {
        &self.repos[repo].worktrees[i]
    }

    /// The worktree entry backing a local workspace, if it is a linked worktree.
    fn linked_worktree_of(&self, m: &Machine, w: &Workspace) -> Option<&Worktree> {
        if m.remote {
            return None;
        }
        let repo = self.repos.get(self.ws_repo.get(&w.workspace_id)?)?;
        repo.worktrees
            .iter()
            .find(|t| t.linked && t.open_ws.as_deref() == Some(&w.workspace_id))
    }

    /// Closed worktrees to list under workspace (m, w): only under the first
    /// workspace of that repo, so each worktree shows once.
    fn closed_worktrees_for(&self, m: usize, w: usize) -> Option<(String, Vec<usize>)> {
        let machine = &self.machines[m];
        if machine.remote {
            return None;
        }
        let key = self.ws_repo.get(&machine.workspaces[w].workspace_id)?;
        let first = machine
            .workspaces
            .iter()
            .position(|x| self.ws_repo.get(&x.workspace_id) == Some(key))?;
        if first != w {
            return None;
        }
        let idx: Vec<usize> = self
            .repos
            .get(key)?
            .worktrees
            .iter()
            .enumerate()
            .filter(|(_, t)| t.open_ws.is_none())
            .map(|(i, _)| i)
            .collect();
        (!idx.is_empty()).then(|| (key.clone(), idx))
    }

    fn set_machine(&mut self, tab: usize) {
        if tab > self.machines.len() || tab == self.machine_tab {
            return;
        }
        let previous_tab = self.machine_tab;
        let previous_selection = self.selection_key();
        self.machine_tab = tab;
        self.update_remote_polling(previous_tab, self.filter);
        self.table = TableState::default();
        self.initial_pending = false;
        self.user_moved = true;
        self.preview.changed_at = Instant::now();
        self.rebuild_with_selection(previous_selection.as_deref());
        if previous_selection
            .as_deref()
            .and_then(|key| self.position_of_key(key))
            .is_none()
        {
            let machine = tab.checked_sub(1).or_else(|| self.here_machine_index());
            if let Some(row) = machine.and_then(|i| self.focused_pane_row(i)) {
                self.select(Some(row));
            }
        }
    }

    fn update_remote_polling(&self, previous_tab: usize, previous_filter: Filter) {
        for (remote, watcher) in self.remote_polling.iter().enumerate() {
            let machine = remote + 1;
            let was_polling =
                previous_filter.needs_live_snapshot() && machine_in_tab(previous_tab, machine);
            let poll =
                self.filter.needs_live_snapshot() && machine_in_tab(self.machine_tab, machine);
            if was_polling != poll {
                let _ = watcher.send(poll);
            }
        }
    }

    /// Status filter is remembered across launches (~/.cache/herdr/goto/filter).
    fn set_filter(&mut self, f: Filter) {
        let previous = self.filter;
        self.filter = f;
        self.update_remote_polling(self.machine_tab, previous);
        save_filter_pref(f);
        self.rebuild();
    }

    fn scoped_machines(&self) -> impl Iterator<Item = (usize, &Machine)> {
        self.machines
            .iter()
            .enumerate()
            .filter(|(i, _)| machine_in_tab(self.machine_tab, *i))
    }

    fn pane_prefix(&self, machine: &Machine, workspace: &Workspace) -> String {
        format!(
            "{} › ",
            workspace_label(machine, workspace, self.machine_tab == 0)
        )
    }

    fn here_machine_index(&self) -> Option<usize> {
        self.machines
            .iter()
            .position(|machine| machine.name == self.here_machine)
    }

    fn request_worktrees(&self) {
        let req: WtReq = self
            .machines
            .iter()
            .filter(|m| !m.remote)
            .flat_map(|m| {
                m.workspaces
                    .iter()
                    .map(|w| (w.workspace_id.clone(), w.cwd.clone()))
            })
            .collect();
        let _ = self.wtx.send(req);
    }

    // ---- keys identifying rows across rebuilds
    fn ws_key(&self, m: usize, w: usize) -> String {
        format!(
            "w:{}/{}",
            self.machines[m].name, self.machines[m].workspaces[w].workspace_id
        )
    }
    fn row_key(&self, r: &Row) -> String {
        match r {
            Row::Workspace { m, w, .. } => self.ws_key(*m, *w),
            Row::Pane { m, w, p, .. } => {
                format!(
                    "p:{}/{}",
                    self.machines[*m].name, self.machines[*m].workspaces[*w].panes[*p].pane_id
                )
            }
            Row::Worktree { repo, i, .. } => format!("t:{}/{}", repo, self.worktree(repo, *i).path),
        }
    }

    fn selection_key(&self) -> Option<String> {
        self.selected
            .and_then(|i| self.rows.get(i))
            .map(|r| self.row_key(r))
    }

    fn rebuild(&mut self) {
        self.rebuild_with_selection(self.selection_key().as_deref());
    }

    fn uses_flat_list(&self) -> bool {
        self.filter == Filter::Pinned || !self.query.is_empty()
    }

    fn ordered_workspaces(&self) -> Vec<(usize, usize)> {
        mru_order(&self.machines, self.machine_tab, &self.recency)
    }

    /// The "last" workspace: the most recent one, on any machine, that still
    /// exists and is not where the TUI is now.
    fn find_alternate(&self) -> Option<WsRef> {
        self.recency
            .iter()
            .find(|r| {
                !(r.machine == self.here_machine && r.ws == self.here_ws)
                    && self.machines.iter().any(|m| {
                        m.name == r.machine && m.workspaces.iter().any(|w| w.workspace_id == r.ws)
                    })
            })
            .cloned()
    }

    fn rebuild_with_selection(&mut self, previous: Option<&str>) {
        self.alternate = self.find_alternate();
        self.rows = if self.uses_flat_list() {
            self.search_rows()
        } else {
            self.tree_rows()
        };
        self.select(
            previous
                .and_then(|key| self.position_of_key(key))
                .or_else(|| (!self.rows.is_empty()).then_some(0)),
        );
    }

    /// Browsing shows workspaces and panes for the current machine scope,
    /// most recently used workspace first.
    fn tree_rows(&self) -> Vec<Row> {
        let mut rows = vec![];
        for (mi, wi) in self.ordered_workspaces() {
            let machine = &self.machines[mi];
            let workspace = &machine.workspaces[wi];
            let visible: Vec<usize> = workspace
                .panes
                .iter()
                .enumerate()
                .filter(|(_, pane)| self.filter.accepts(pane, machine))
                .map(|(i, _)| i)
                .collect();
            if visible.is_empty() && self.filter != Filter::All {
                continue;
            }
            let collapsed = self.collapsed.contains(&self.ws_key(mi, wi));
            rows.push(Row::Workspace {
                m: mi,
                w: wi,
                collapsed,
                shown: visible.len(),
            });
            if collapsed {
                continue;
            }
            let closed = (self.filter == Filter::All)
                .then(|| self.closed_worktrees_for(mi, wi))
                .flatten();
            let count = visible.len();
            for (i, pi) in visible.into_iter().enumerate() {
                rows.push(Row::Pane {
                    m: mi,
                    w: wi,
                    p: pi,
                    last: i + 1 == count && closed.is_none(),
                    hits: vec![],
                });
            }
            if let Some((repo, idx)) = closed {
                let count = idx.len();
                for (i, worktree) in idx.into_iter().enumerate() {
                    rows.push(Row::Worktree {
                        m: mi,
                        w: wi,
                        repo: repo.clone(),
                        i: worktree,
                        last: i + 1 == count,
                        hits: vec![],
                    });
                }
            }
        }
        rows
    }

    /// Search results are ranked by fuzzy score. The Pinned group uses the same
    /// layout, ordered by pin time to match the native sidebar.
    fn search_rows(&self) -> Vec<Row> {
        let q = self.query.as_str();
        let mut hits: Vec<(i64, usize, Row)> = vec![];
        for (mi, wi) in self.ordered_workspaces() {
            let m = &self.machines[mi];
            let w = &m.workspaces[wi];
            for (pi, p) in w.panes.iter().enumerate() {
                if !self.filter.accepts(p, m) {
                    continue;
                }
                let label = format!("{}{}", self.pane_prefix(m, w), p.title);
                let scored = if q.is_empty() {
                    Some((0, vec![]))
                } else {
                    self.matcher.fuzzy_indices(&label, q).or_else(|| {
                        let meta =
                            format!("{} {}", p.agent.as_deref().unwrap_or("terminal"), p.status);
                        self.matcher.fuzzy_match(&meta, q).map(|s| (s / 2, vec![]))
                    })
                };
                if let Some((score, idx)) = scored {
                    let order = hits.len();
                    hits.push((
                        score,
                        order,
                        Row::Pane {
                            m: mi,
                            w: wi,
                            p: pi,
                            last: true,
                            hits: idx,
                        },
                    ));
                }
            }
            if let Some((repo, idx)) = (self.filter == Filter::All)
                .then(|| self.closed_worktrees_for(mi, wi))
                .flatten()
            {
                for i in idx {
                    let t = self.worktree(&repo, i);
                    let label = format!("{}⎇ {}", self.pane_prefix(m, w), t.branch);
                    if let Some((score, h)) = self.matcher.fuzzy_indices(&label, q) {
                        let order = hits.len();
                        hits.push((
                            score,
                            order,
                            Row::Worktree {
                                m: mi,
                                w: wi,
                                repo: repo.clone(),
                                i,
                                last: true,
                                hits: h,
                            },
                        ));
                    }
                }
            }
        }
        if self.filter == Filter::Pinned {
            hits.sort_by_key(|(_, _, row)| match row {
                Row::Pane { m, w, p, .. } => self.machines[*m].workspaces[*w].panes[*p].pinned_at,
                _ => None,
            });
        } else {
            hits.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
        }
        hits.into_iter().map(|(_, _, r)| r).collect()
    }

    // ---- selection helpers
    fn select(&mut self, i: Option<usize>) {
        self.selected = i.filter(|&i| i < self.rows.len());
        self.table.select(self.selected);
    }

    fn position_of_key(&self, key: &str) -> Option<usize> {
        self.rows.iter().position(|r| self.row_key(r) == key)
    }

    /// Find the focused pane if it is visible in the current results.
    fn focused_pane_row(&self, tab: usize) -> Option<usize> {
        let machine = &self.machines[tab];
        self.position_of_key(&format!("p:{}/{}", machine.name, machine.focused_pane))
    }

    /// First visible pane in a workspace, or its header in a folded or empty tree.
    fn workspace_entry_row(&self, r: &WsRef) -> Option<usize> {
        let (mi, m) = self
            .machines
            .iter()
            .enumerate()
            .find(|(_, m)| m.name == r.machine)?;
        let wi = m.workspaces.iter().position(|w| w.workspace_id == r.ws)?;
        if self.uses_flat_list() {
            return self
                .rows
                .iter()
                .position(|row| matches!(row, Row::Pane { m, w, .. } if *m == mi && *w == wi));
        }
        let header = self.position_of_key(&self.ws_key(mi, wi))?;
        match self.rows.get(header + 1) {
            Some(Row::Pane { m: pm, w: pw, .. }) if *pm == mi && *pw == wi => Some(header + 1),
            _ => Some(header),
        }
    }

    /// Prefer a recent workspace on this tab, then the focused pane.
    fn select_initial(&mut self) {
        if self.user_moved {
            self.initial_pending = false;
            return;
        }
        let current = self
            .machine_tab
            .checked_sub(1)
            .or_else(|| self.here_machine_index());
        self.initial_pending = current.is_some_and(|i| {
            let machine = &self.machines[i];
            machine.stale || matches!(machine.load, Load::Loading)
        });
        if let Some(row) = self
            .alternate
            .as_ref()
            .and_then(|alt| self.workspace_entry_row(alt))
            .or_else(|| current.and_then(|i| self.focused_pane_row(i)))
        {
            self.select(Some(row));
        }
    }

    /// The viewed remote's live snapshot arrived: if its focus differs from
    /// the cached one, re-stamp MRU and re-place the cursor (unless moved).
    fn refresh_here(&mut self) {
        let Some(ws) = self
            .machines
            .iter()
            .find(|m| m.name == self.here_machine)
            .map(|m| m.focused_workspace.clone())
        else {
            return;
        };
        // while cycling, focus changes are our own; the origin stays put
        if self.peeked || ws.is_empty() || ws == self.here_ws {
            return;
        }
        self.here_ws = ws.clone();
        let here = WsRef {
            machine: self.here_machine.clone(),
            ws,
        };
        stamp_recency(&mut self.recency, here);
        self.rebuild();
        if !self.user_moved {
            self.select_initial();
        }
    }

    /// Bounce between the last-used workspace and where focus is now.
    fn jump_alternate(&mut self) {
        let Some(alt) = self.alternate.clone() else {
            self.message = Some("no previous workspace".into());
            return;
        };
        let in_alt = matches!(self.current_ws(), Some(r) if r == alt);
        let name = if in_alt {
            &self.here_machine
        } else {
            &alt.machine
        };
        let Some(tab) = self.machines.iter().position(|m| &m.name == name) else {
            self.message = Some("previous machine is unavailable".into());
            return;
        };
        if !machine_in_tab(self.machine_tab, tab) {
            self.set_machine(tab + 1);
        }
        let target = if in_alt {
            self.focused_pane_row(tab)
        } else {
            self.workspace_entry_row(&alt)
        };
        match target {
            Some(i) => self.select(Some(i)),
            None => self.message = Some("previous workspace is not visible".into()),
        }
    }

    fn move_sel(&mut self, delta: i32) {
        if self.rows.is_empty() {
            self.select(None);
            return;
        }
        let len = self.rows.len() as i32;
        let cur = self.selected.unwrap_or(0) as i32;
        self.select(Some((((cur + delta) % len + len) % len) as usize));
    }

    fn page(&mut self, delta: i32) {
        if self.rows.is_empty() {
            return;
        }
        let cur = self.selected.unwrap_or(0) as i32;
        self.select(Some(
            (cur + delta).clamp(0, self.rows.len() as i32 - 1) as usize
        ));
    }

    fn select_edge(&mut self, first: bool) {
        if self.rows.is_empty() {
            return;
        }
        self.select(Some(if first { 0 } else { self.rows.len() - 1 }));
    }

    /// Alt+S: step to the next (or previous) workspace in MRU order, wrapping.
    /// Lands on the workspace itself so opening it restores its own focus.
    fn cycle_workspace(&mut self, delta: i32) {
        let headers: Vec<usize> = self
            .rows
            .iter()
            .enumerate()
            .filter(|(_, r)| matches!(r, Row::Workspace { .. }))
            .map(|(i, _)| i)
            .collect();
        match cycle_target(&headers, self.selected.unwrap_or(0), delta) {
            Some(row) => self.select(Some(row)),
            // flat lists (search, Pinned) have no workspace rows
            None => self.move_sel(delta),
        }
    }

    /// Select the previous or next workspace header.
    fn move_workspace(&mut self, delta: i32) {
        let ws_rows: Vec<usize> = self
            .rows
            .iter()
            .enumerate()
            .filter(|(_, r)| matches!(r, Row::Workspace { .. }))
            .map(|(i, _)| i)
            .collect();
        if ws_rows.is_empty() {
            return;
        }
        let sel = self.selected.unwrap_or(0);
        let next = if delta > 0 {
            ws_rows
                .iter()
                .copied()
                .find(|&i| i > sel)
                .unwrap_or(ws_rows[0])
        } else {
            ws_rows
                .iter()
                .copied()
                .rfind(|&i| i < sel)
                .unwrap_or(*ws_rows.last().unwrap())
        };
        self.select(Some(next));
    }

    // ---- folding
    fn toggle_fold(&mut self, key: String) {
        if !self.collapsed.remove(&key) {
            self.collapsed.insert(key);
        }
        self.rebuild();
    }

    /// Select the parent workspace or collapse an open workspace.
    fn tree_left(&mut self) {
        let Some(i) = self.selected else { return };
        match self.rows[i].clone() {
            Row::Pane { m, w, .. } | Row::Worktree { m, w, .. } => {
                let k = self.ws_key(m, w);
                self.select(self.position_of_key(&k));
            }
            Row::Workspace {
                m,
                w,
                collapsed: false,
                ..
            } => self.toggle_fold(self.ws_key(m, w)),
            Row::Workspace { .. } => {}
        }
    }

    /// Folded header -> unfold; open header -> first child.
    fn tree_right(&mut self) {
        let Some(i) = self.selected else { return };
        match self.rows[i].clone() {
            Row::Workspace {
                m,
                w,
                collapsed: true,
                ..
            } => self.toggle_fold(self.ws_key(m, w)),
            Row::Workspace { .. } => {
                if i + 1 < self.rows.len() {
                    self.select(Some(i + 1));
                }
            }
            Row::Pane { .. } | Row::Worktree { .. } => {}
        }
    }

    // ---- current selection
    fn current_pane(&self) -> Option<(&Machine, &Workspace, &Pane)> {
        match self.selected.and_then(|i| self.rows.get(i)) {
            Some(Row::Pane { m, w, p, .. }) => {
                let m = &self.machines[*m];
                let w = &m.workspaces[*w];
                Some((m, w, &w.panes[*p]))
            }
            _ => None,
        }
    }

    fn current_ws(&self) -> Option<WsRef> {
        match self.selected.and_then(|i| self.rows.get(i))? {
            Row::Workspace { m, w, .. } | Row::Pane { m, w, .. } | Row::Worktree { m, w, .. } => {
                Some(WsRef {
                    machine: self.machines[*m].name.clone(),
                    ws: self.machines[*m].workspaces[*w].workspace_id.clone(),
                })
            }
        }
    }

    // ---- background plumbing
    fn request_branches(&mut self, tx: &mpsc::Sender<Msg>) {
        let todo: Vec<String> = self
            .machines
            .iter()
            .filter(|m| !m.remote)
            .flat_map(|m| m.workspaces.iter().map(|w| w.cwd.clone()))
            .filter(|c| {
                !c.is_empty()
                    && !self.branches.contains_key(c)
                    && !self.branches_pending.contains(c)
            })
            .collect::<HashSet<_>>()
            .into_iter()
            .collect();
        if todo.is_empty() {
            return;
        }
        self.branches_pending.extend(todo.iter().cloned());
        let tx = tx.clone();
        thread::spawn(move || {
            let map: HashMap<String, Option<String>> = todo
                .into_iter()
                .map(|c| {
                    let b = git_branch(&c);
                    (c, b)
                })
                .collect();
            let _ = tx.send(Msg::Branches(map));
        });
    }

    /// Ask the preview worker for the selected pane when the selection changed
    /// (debounced) or the cached text is getting old.
    fn pump_preview(&mut self, ptx: &mpsc::Sender<PreviewReq>) {
        if !self.preview.on {
            return;
        }
        let Some((m, _, p)) = self.current_pane() else {
            return;
        };
        let key = format!("{}/{}", m.name, p.pane_id);
        let req = PreviewReq {
            key: key.clone(),
            machine: m.name.clone(),
            remote: m.remote,
            pane_id: p.pane_id.clone(),
            lines: self.preview.lines,
        };
        let fresh_enough = self
            .preview
            .cache
            .get(&key)
            .is_some_and(|(t, _)| t.elapsed() < PREVIEW_REFRESH);
        let already_sent = self
            .preview
            .sent
            .as_ref()
            .is_some_and(|(k, t)| *k == key && t.elapsed() < PREVIEW_REFRESH);
        if already_sent || fresh_enough {
            return;
        }
        if self.preview.changed_at.elapsed() < PREVIEW_DEBOUNCE
            && !self.preview.cache.contains_key(&key)
        {
            return;
        }
        let _ = ptx.send(req);
        self.preview.sent = Some((key, Instant::now()));
    }

    fn apply(&mut self, msg: Msg, tx: &mpsc::Sender<Msg>) {
        match msg {
            Msg::Local(m) => {
                let previous = self.selection_key();
                self.machines[0] = m;
                self.request_branches(tx);
                self.request_worktrees();
                if machine_in_tab(self.machine_tab, 0) {
                    self.rebuild_with_selection(previous.as_deref());
                }
            }
            Msg::Remote {
                name,
                result,
                stale,
            } => {
                let Some(tab) = self.machines.iter().position(|m| m.name == name) else {
                    return;
                };
                let current = machine_in_tab(self.machine_tab, tab);
                let previous = current.then(|| self.selection_key()).flatten();
                let slot = &mut self.machines[tab];
                match result {
                    // Never let a cached snapshot overwrite live data.
                    Ok(_) if stale && !slot.stale && matches!(slot.load, Load::Ready) => return,
                    Ok(m) => *slot = m,
                    Err(e) => {
                        slot.stale |= matches!(slot.load, Load::Ready);
                        slot.load = Load::Failed(e);
                    }
                }
                if current {
                    self.rebuild_with_selection(previous.as_deref());
                }
                if name == self.here_machine && !stale {
                    self.refresh_here();
                }
                if current && self.initial_pending {
                    self.select_initial();
                }
            }
            Msg::Branches(map) => {
                for k in map.keys() {
                    self.branches_pending.remove(k);
                }
                self.branches.extend(map);
            }
            Msg::Live(on) => self.live = on,
            Msg::Preview { key, text } => {
                self.preview.cache.insert(key, (Instant::now(), text));
            }
            Msg::Worktrees { repos, ws_repo } => {
                let previous = self.selection_key();
                self.repos = repos;
                self.ws_repo = ws_repo;
                if machine_in_tab(self.machine_tab, 0) {
                    self.rebuild_with_selection(previous.as_deref());
                }
            }
        }
    }
}

// ---------------------------------------------------------------- rendering

fn status_style(status: &str) -> Style {
    match status {
        "working" => Style::new().fg(Color::Yellow),
        "blocked" => Style::new().fg(Color::Red).bold(),
        "done" => Style::new().fg(Color::Green),
        _ => Style::new().fg(Color::DarkGray),
    }
}

/// Render `text` char by char, highlighting the chars whose index is in `hits`.
/// Chars before `prefix_chars` get the dim style (search-mode context).
fn highlighted(
    text: &str,
    hits: &[usize],
    prefix_chars: usize,
    base: Style,
    dim: Style,
) -> Vec<Span<'static>> {
    let hl = Style::new().fg(Color::Cyan).bold();
    let mut spans: Vec<Span> = vec![];
    let mut buf = String::new();
    let mut cur: Option<Style> = None;
    for (i, ch) in text.chars().enumerate() {
        let st = if hits.binary_search(&i).is_ok() {
            hl
        } else if i < prefix_chars {
            dim
        } else {
            base
        };
        if cur != Some(st) {
            if let Some(c) = cur {
                if !buf.is_empty() {
                    spans.push(Span::styled(std::mem::take(&mut buf), c));
                }
            }
            cur = Some(st);
        }
        buf.push(ch);
    }
    if let (Some(c), false) = (cur, buf.is_empty()) {
        spans.push(Span::styled(buf, c));
    }
    spans
}

/// Worst agent status in a workspace, for folded headers.
fn summary_status<'a>(panes: impl Iterator<Item = &'a Pane> + Clone) -> Option<&'static str> {
    ["blocked", "working", "done", "idle"]
        .into_iter()
        .find(|s| panes.clone().any(|p| p.status == *s))
}

#[derive(Default)]
struct MouseLayout {
    machines: Vec<(usize, Rect)>,
    groups: Vec<(Filter, Rect)>,
    tree: Rect,
}

fn draw(f: &mut Frame, app: &mut App) -> MouseLayout {
    // no frame: a one-cell blank margin all around instead of a titled border
    let inner = f.area().inner(Margin::new(1, 1));

    let chunks = Layout::vertical([
        Constraint::Length(1), // machines
        Constraint::Length(1), // status groups
        Constraint::Length(1), // search
        Constraint::Min(1),    // tree (+ preview)
        Constraint::Length(3), // selection, cwd, shortcuts
    ])
    .split(inner);
    let (tree_area, preview_area) = if app.preview.on && inner.width >= 80 {
        let columns = Layout::horizontal([Constraint::Percentage(55), Constraint::Percentage(45)])
            .split(chunks[3]);
        (columns[0], Some(columns[1]))
    } else {
        (chunks[3], None)
    };
    app.page_rows = tree_area.height.max(1) as usize;
    app.preview.lines =
        preview_area.map_or(0, |area| area.height.saturating_sub(2).max(1) as usize);
    let dim = Style::new().fg(Color::DarkGray);
    let mut mouse_layout = MouseLayout {
        tree: tree_area,
        ..Default::default()
    };

    let machine_area = chunks[0];
    let machine_labels: Vec<_> = std::iter::once(" 0 All ".to_owned())
        .chain(app.machines.iter().enumerate().map(|(tab, machine)| {
            let health = if matches!(machine.load, Load::Failed(_)) {
                " !"
            } else {
                ""
            };
            if tab < 9 {
                format!(" {} {}{health} ", tab + 1, machine.name)
            } else {
                format!(" {}{health} ", machine.name)
            }
        }))
        .collect();
    let machine_width = |label: &String| Line::raw(label.as_str()).width().min(24) as u16;
    let mut used = machine_width(&machine_labels[app.machine_tab]);
    let mut first = app.machine_tab;
    while let Some(previous) = first.checked_sub(1) {
        let width = machine_width(&machine_labels[previous]);
        if used.saturating_add(width) > machine_area.width {
            break;
        }
        used += width;
        first = previous;
    }
    let visible_width = machine_labels[first..]
        .iter()
        .map(machine_width)
        .fold(0_u16, u16::saturating_add)
        .min(machine_area.width);
    let mut x = machine_area.right() - visible_width;
    for (i, label) in machine_labels.iter().enumerate().skip(first) {
        let width = machine_width(label).min(machine_area.right().saturating_sub(x));
        if width == 0 || machine_area.height == 0 {
            break;
        }
        let rect = Rect::new(x, machine_area.y, width, 1);
        let style = if i == app.machine_tab {
            Style::new().bold().add_modifier(Modifier::REVERSED)
        } else {
            Style::new()
        };
        f.render_widget(Paragraph::new(label.as_str()).style(style), rect);
        mouse_layout.machines.push((i, rect));
        x += width;
    }

    let machine = app.machine_tab.checked_sub(1).map(|i| &app.machines[i]);
    let group_area = chunks[1];
    let title_width: usize = Filter::ORDER
        .iter()
        .map(|filter| filter.title().len() + 2)
        .sum();
    let group_labels = if group_area.width as usize >= title_width {
        Filter::ORDER.map(Filter::title)
    } else {
        ["A", "P", "D", "W", "B", "Run"]
    };
    let visible_width = group_labels
        .iter()
        .map(|label| label.len() as u16 + 2)
        .sum::<u16>()
        .min(group_area.width);
    let mut x = group_area.right() - visible_width;
    for (filter, label) in Filter::ORDER.into_iter().zip(group_labels) {
        let width = (label.len() as u16 + 2).min(group_area.right().saturating_sub(x));
        if width == 0 || group_area.height == 0 {
            break;
        }
        let rect = Rect::new(x, group_area.y, width, 1);
        let style = if filter == app.filter {
            Style::new()
                .fg(Color::Magenta)
                .bold()
                .add_modifier(Modifier::REVERSED)
        } else {
            Style::new()
        };
        f.render_widget(Paragraph::new(format!(" {label} ")).style(style), rect);
        mouse_layout.groups.push((filter, rect));
        x += width;
    }

    let connection = match machine.map(|m| (&m.load, m.stale, m.remote)) {
        None => Span::styled(format!("{} machines", app.machines.len()), dim),
        Some((Load::Loading, ..)) => Span::styled("loading", dim),
        Some((Load::Failed(_), stale, _)) => Span::styled(
            if stale {
                "offline · cached"
            } else {
                "offline"
            },
            Style::new().fg(Color::Red),
        ),
        Some((Load::Ready, true, _)) => Span::styled("cached", dim),
        Some((Load::Ready, false, remote)) if remote || app.live => {
            Span::styled("live", Style::new().fg(Color::Green))
        }
        Some((Load::Ready, ..)) => Span::styled("polling", dim),
    };
    let visible = app
        .rows
        .iter()
        .filter(|row| matches!(row, Row::Pane { .. }))
        .count();
    let total: usize = app.scoped_machines().map(|(_, m)| m.pane_count()).sum();
    let right = Line::from(vec![
        connection,
        Span::styled(format!("  {visible}/{total} terminals"), dim),
    ])
    .right_aligned();
    let right_width = (right.width() as u16 + 1).min(chunks[2].width / 2);
    let search =
        Layout::horizontal([Constraint::Min(1), Constraint::Length(right_width)]).split(chunks[2]);
    let mut search_spans = vec![
        Span::styled("/ ", dim),
        Span::raw(app.query.clone()),
        Span::styled("▏", Style::new().fg(Color::Gray)),
    ];
    if app.query.is_empty() {
        search_spans.push(Span::styled("Search agents and terminals", dim));
    }
    f.render_widget(Paragraph::new(Line::from(search_spans)), search[0]);
    f.render_widget(Paragraph::new(right), search[1]);

    // --- tree / search list
    let flat_list = app.uses_flat_list();
    let alt = app.alternate.clone();
    let rows: Vec<TRow> = app
        .rows
        .iter()
        .map(|r| match r {
            Row::Workspace {
                m: mi,
                w: wi,
                collapsed,
                shown,
            } => {
                let m = &app.machines[*mi];
                let w = &m.workspaces[*wi];
                let is_alt = alt
                    .as_ref()
                    .is_some_and(|a| a.machine == m.name && a.ws == w.workspace_id);
                let is_focused = m.focused_workspace == w.workspace_id;
                let mut branch = app
                    .branches
                    .get(&w.cwd)
                    .cloned()
                    .flatten()
                    .unwrap_or_default();
                let linked = app.linked_worktree_of(m, w);
                if let Some(t) = linked {
                    if branch.is_empty() {
                        branch = t.branch.clone();
                    }
                    branch = format!("⎇ {branch}");
                }
                let arrow = if *collapsed { "▸ " } else { "▾ " };
                let mut name = vec![
                    Span::styled(format!("  {arrow}"), dim),
                    Span::styled(
                        workspace_label(m, w, app.machine_tab == 0),
                        Style::new().bold(),
                    ),
                ];
                if is_focused {
                    name.push(Span::styled(" ●", Style::new().fg(Color::Green)));
                }
                if is_alt {
                    name.push(Span::styled(" '", Style::new().fg(Color::Magenta)));
                }
                if *collapsed {
                    name.push(Span::styled(format!("  ({shown})"), dim));
                }
                let mid = if *collapsed {
                    summary_status(w.panes.iter().filter(|pane| app.filter.accepts(pane, m)))
                        .map(|s| Span::styled(s.to_string(), status_style(s)))
                        .unwrap_or_default()
                } else {
                    Span::raw("")
                };
                TRow::new(vec![
                    Cell::from(Line::from(name)),
                    Cell::from(mid),
                    Cell::from(
                        Line::from(Span::styled(branch, Style::new().bold()))
                            .alignment(Alignment::Right),
                    ),
                ])
            }
            Row::Pane {
                m,
                w,
                p,
                last,
                hits,
            } => {
                let ws = &app.machines[*m].workspaces[*w];
                let pane = &ws.panes[*p];
                let (icon, icon_style) = if pane.pinned_at.is_some() {
                    ("📌", Style::new())
                } else if pane.agent.is_some() {
                    (
                        "○",
                        Style::new().fg(if pane.status == "working" {
                            Color::Yellow
                        } else {
                            Color::Green
                        }),
                    )
                } else {
                    ("·", dim)
                };
                let title_style = if pane.focused {
                    Style::new().bold()
                } else {
                    Style::new()
                };
                let mut spans = vec![];
                if flat_list {
                    let prefix = app.pane_prefix(&app.machines[*m], ws);
                    spans.push(Span::styled(icon, icon_style));
                    spans.push(Span::raw(" "));
                    let label = format!("{prefix}{}", pane.title);
                    spans.extend(highlighted(
                        &label,
                        hits,
                        prefix.chars().count(),
                        title_style,
                        dim,
                    ));
                } else {
                    let glyph = if *last { "└─" } else { "├─" };
                    spans.push(Span::styled(format!("    {glyph} "), dim));
                    spans.push(Span::styled(icon, icon_style));
                    spans.push(Span::raw(" "));
                    spans.push(Span::styled(pane.title.clone(), title_style));
                }
                spans.push(Span::styled(format!(" · {}", pane.tab_number), dim));
                let kind = pane.agent.clone().unwrap_or_else(|| "terminal".into());
                let kind_style = if pane.agent.is_some() {
                    Style::new()
                } else {
                    dim
                };
                TRow::new(vec![
                    Cell::from(Line::from(spans)),
                    Cell::from(Span::styled(kind, kind_style)),
                    Cell::from(Span::styled(
                        pane.status.clone(),
                        status_style(&pane.status),
                    )),
                ])
            }
            Row::Worktree {
                m,
                w,
                repo,
                i,
                last,
                hits,
            } => {
                let t = app.worktree(repo, *i);
                let ws = &app.machines[*m].workspaces[*w];
                let mut spans = vec![];
                if flat_list {
                    let prefix = app.pane_prefix(&app.machines[*m], ws);
                    spans.push(Span::styled("▫ ", dim));
                    let label = format!("{prefix}⎇ {}", t.branch);
                    spans.extend(highlighted(&label, hits, prefix.chars().count(), dim, dim));
                } else {
                    let glyph = if *last { "└─" } else { "├─" };
                    spans.push(Span::styled(format!("    {glyph} ▫ ⎇ {}", t.branch), dim));
                }
                let short = t
                    .path
                    .strip_prefix(&home())
                    .map(|r| format!("~{r}"))
                    .unwrap_or_else(|| t.path.clone());
                spans.push(Span::styled(format!("  {short}"), dim));
                let note = if t.prunable { "prunable" } else { "closed" };
                TRow::new(vec![
                    Cell::from(Line::from(spans)),
                    Cell::from(Span::styled("worktree", dim)),
                    Cell::from(Span::styled(note, dim)),
                ])
            }
        })
        .collect();

    if rows.is_empty() {
        let loading = app.scoped_machines().any(|(_, m)| {
            matches!(m.load, Load::Loading)
                || (app.filter.needs_live_snapshot() && m.stale && matches!(m.load, Load::Ready))
        });
        let empty = match machine.map(|m| &m.load) {
            Some(Load::Failed(error)) => format!(" Machine offline: {error}"),
            _ if loading => " Loading live results…".into(),
            _ if !app.query.is_empty() => " No matches in this view".into(),
            _ if app.filter == Filter::All => " No terminals in this view".into(),
            _ => format!(" No terminals in {}", app.filter.title()),
        };
        f.render_widget(Paragraph::new(empty).style(dim), tree_area);
    } else {
        let table = Table::new(
            rows,
            [
                Constraint::Min(20),
                Constraint::Length(10),
                Constraint::Length(9),
            ],
        )
        .column_spacing(2)
        .row_highlight_style(
            Style::new()
                .bg(Color::Rgb(0x8c, 0x9c, 0xd6))
                .fg(Color::Black)
                .bold(),
        );
        f.render_stateful_widget(table, tree_area, &mut app.table);
    }

    // --- preview
    if let Some(parea) = preview_area {
        let (title, body): (String, Text) = match app.current_pane() {
            Some((m, _, p)) => {
                let key = format!("{}/{}", m.name, p.pane_id);
                let body = match app.preview.cache.get(&key) {
                    Some((_, Ok(text))) => {
                        let want = parea.height.saturating_sub(2) as usize;
                        let lines: Vec<&str> = text.lines().collect();
                        let start = lines.len().saturating_sub(want);
                        Text::from(
                            lines[start..]
                                .iter()
                                .map(|l| Line::raw(l.to_string()))
                                .collect::<Vec<_>>(),
                        )
                    }
                    Some((_, Err(e))) => {
                        Text::styled(format!("preview failed: {e}"), Style::new().fg(Color::Red))
                    }
                    None => Text::styled("loading…", dim),
                };
                (format!(" {} · {} ", p.pane_id, p.title), body)
            }
            None => (" preview ".into(), Text::styled("select a pane", dim)),
        };
        let block = Block::default()
            .borders(Borders::ALL)
            .border_style(dim)
            .title(title);
        f.render_widget(Paragraph::new(body).block(block), parea);
    }

    // --- footer
    let (l1, l2) = match app.selected.and_then(|i| app.rows.get(i)) {
        Some(Row::Pane { m, w, p, .. }) => {
            let (m, w) = (&app.machines[*m], &app.machines[*m].workspaces[*w]);
            let p = &w.panes[*p];
            let path = if m.remote {
                format!(
                    "{} · {} / {} / {}",
                    m.name, w.label, p.tab_number, p.pane_id
                )
            } else {
                format!("{} / {} / {}", w.label, p.tab_number, p.pane_id)
            };
            (path, p.cwd.clone())
        }
        Some(Row::Workspace { m, w, .. }) => {
            let (m, w) = (&app.machines[*m], &app.machines[*m].workspaces[*w]);
            let path = if m.remote {
                format!("{} · {}", m.name, w.label)
            } else {
                w.label.clone()
            };
            (
                format!("{path}  ({} panes)  enter: focus workspace", w.panes.len()),
                w.cwd.clone(),
            )
        }
        Some(Row::Worktree { repo, i, .. }) => {
            let t = app.worktree(repo, *i);
            (
                format!(
                    "{} ⎇ {}  enter: open worktree as workspace",
                    app.repos[repo].name, t.branch
                ),
                t.path.clone(),
            )
        }
        None => (String::new(), String::new()),
    };
    let help = app.message.as_deref().unwrap_or(
        "0–9 machine · Tab/Shift+Tab group · ↑/↓ select · Enter open · Esc close · F1 help",
    );
    let footer = Layout::vertical([Constraint::Length(1); 3]).split(chunks[4]);
    f.render_widget(
        Paragraph::new(l1).style(Style::new().fg(Color::Gray)),
        footer[0],
    );
    f.render_widget(Paragraph::new(l2).style(dim), footer[1]);
    let help_style = if app.message.is_some() {
        Style::new().fg(Color::Red)
    } else {
        dim
    };
    f.render_widget(Paragraph::new(help).style(help_style), footer[2]);

    if app.help {
        draw_help(f, f.area());
    }
    mouse_layout
}

const KEY_HELP: &[(&str, &str)] = &[
    ("0 / 1 / 2–9", "all machines / Local / remote machine"),
    ("Alt+← / Alt+→", "previous / next machine"),
    ("Type / Alt+0–9", "search this machine / type a number"),
    ("Backspace", "delete last character"),
    ("Ctrl-W / Ctrl-U", "delete last word / clear search"),
    ("Tab / Shift+Tab", "next / previous status group"),
    ("↑ / ↓ or Ctrl-P / Ctrl-N", "previous / next result"),
    ("← / →", "previous / next workspace"),
    ("Ctrl-← / Ctrl-→", "fold / unfold tree"),
    ("Page Up / Page Down", "scroll a page"),
    ("Home / End", "first / last result"),
    ("Ctrl-O", "select the last-used workspace"),
    (
        "Alt+S / Alt+Shift+S",
        "next / previous recent workspace; release to open",
    ),
    ("F2", "toggle pane preview"),
    ("Enter", "open the selected item"),
    (
        "Click / double-click",
        "select a machine, group or row / open row",
    ),
    ("Click arrow / wheel", "fold or unfold / scroll"),
    ("F1", "toggle this help"),
    ("Esc / Ctrl-C", "close the picker"),
];

fn draw_help(f: &mut Frame, area: Rect) {
    let dim = Style::new().fg(Color::DarkGray);
    let key_w = KEY_HELP
        .iter()
        .map(|(k, _)| k.chars().count())
        .max()
        .unwrap_or(10) as u16;
    let lines: Vec<Line> = KEY_HELP
        .iter()
        .map(|(k, d)| {
            if d.is_empty() {
                Line::from(Span::styled(
                    k.to_string(),
                    Style::new().fg(Color::Magenta).bold(),
                ))
            } else {
                Line::from(vec![
                    Span::styled(
                        format!("{k:<w$}", w = key_w as usize),
                        Style::new().fg(Color::Cyan),
                    ),
                    Span::styled(format!("  {d}"), Style::new()),
                ])
            }
        })
        .collect();
    let height = (lines.len() as u16 + 2).min(area.height);
    let width = (key_w
        + 2
        + KEY_HELP
            .iter()
            .map(|(_, d)| d.chars().count())
            .max()
            .unwrap_or(20) as u16
        + 4)
    .min(area.width);
    let popup = Rect {
        x: area.x + (area.width.saturating_sub(width)) / 2,
        y: area.y + (area.height.saturating_sub(height)) / 2,
        width,
        height,
    };
    f.render_widget(Clear, popup);
    let block = Block::default()
        .borders(Borders::ALL)
        .border_style(dim)
        .title(" keys ")
        .title_bottom(Line::from(Span::styled(" F1 close help ", dim)).right_aligned());
    f.render_widget(Paragraph::new(lines).block(block), popup);
}

// ---------------------------------------------------------------- keys

enum Action {
    None,
    Quit,
    Open,
    Peek,
    Commit,
}

#[derive(PartialEq, Eq)]
enum MouseTarget {
    Machine(usize),
    Group(Filter),
    Row(String),
    Fold(String),
}

#[derive(Default)]
struct MouseInput {
    layout: MouseLayout,
    pressed: Option<MouseTarget>,
    last_row_click: Option<(String, Instant)>,
}

impl MouseInput {
    fn target(&self, app: &App, position: Position) -> Option<MouseTarget> {
        if let Some((tab, _)) = self
            .layout
            .machines
            .iter()
            .find(|(_, rect)| rect.contains(position))
        {
            return Some(MouseTarget::Machine(*tab));
        }
        if let Some((filter, _)) = self
            .layout
            .groups
            .iter()
            .find(|(_, rect)| rect.contains(position))
        {
            return Some(MouseTarget::Group(*filter));
        }
        if !self.layout.tree.contains(position) {
            return None;
        }
        // The table has no header and each row occupies one cell vertically.
        let index = app.table.offset() + usize::from(position.y - self.layout.tree.y);
        let row = app.rows.get(index)?;
        let column = position.x - self.layout.tree.x;
        let key = app.row_key(row);
        Some(match (row, column) {
            (Row::Workspace { .. }, 2) => MouseTarget::Fold(key),
            _ => MouseTarget::Row(key),
        })
    }

    fn handle(&mut self, app: &mut App, mouse: MouseEvent) -> Action {
        if app.help {
            return Action::None;
        }
        let position = Position::new(mouse.column, mouse.row);
        match mouse.kind {
            MouseEventKind::Down(MouseButton::Left) => {
                self.pressed = self.target(app, position);
                Action::None
            }
            MouseEventKind::Drag(MouseButton::Left) => {
                self.reset_clicks();
                Action::None
            }
            MouseEventKind::Up(MouseButton::Left) => {
                let target = self.target(app, position);
                if self.pressed.take() != target {
                    self.last_row_click = None;
                    return Action::None;
                }
                self.click(app, target)
            }
            MouseEventKind::ScrollUp | MouseEventKind::ScrollDown
                if self.layout.tree.contains(position) =>
            {
                self.reset_clicks();
                self.scroll(app, mouse.kind == MouseEventKind::ScrollDown);
                Action::None
            }
            _ => Action::None,
        }
    }

    fn reset_clicks(&mut self) {
        self.pressed = None;
        self.last_row_click = None;
    }

    fn click(&mut self, app: &mut App, target: Option<MouseTarget>) -> Action {
        let previous = self.last_row_click.take();
        let Some(target) = target else {
            return Action::None;
        };
        app.message = None;
        app.user_moved = true;
        app.preview.changed_at = Instant::now();
        match target {
            MouseTarget::Machine(tab) => app.set_machine(tab),
            MouseTarget::Group(filter) => app.set_filter(filter),
            MouseTarget::Fold(key) => {
                app.select(app.position_of_key(&key));
                app.toggle_fold(key);
            }
            MouseTarget::Row(key) => {
                app.select(app.position_of_key(&key));
                if previous.is_some_and(|(last, time)| {
                    last == key && time.elapsed() <= Duration::from_millis(400)
                }) {
                    return Action::Open;
                }
                self.last_row_click = Some((key, Instant::now()));
            }
        }
        Action::None
    }

    fn scroll(&self, app: &mut App, down: bool) {
        if app.rows.is_empty() {
            return;
        }
        let page = usize::from(self.layout.tree.height);
        let offset = app.table.offset();
        let offset = if down {
            offset.saturating_add(3)
        } else {
            offset.saturating_sub(3)
        };
        let offset = offset.min(app.rows.len().saturating_sub(page));
        let last_visible = (offset + page).min(app.rows.len()) - 1;
        let selected = app.selected.unwrap_or(offset).clamp(offset, last_visible);
        *app.table.offset_mut() = offset;
        if app.selected != Some(selected) {
            app.select(Some(selected));
            app.preview.changed_at = Instant::now();
        }
        app.user_moved = true;
    }
}

struct MouseCapture;

impl Drop for MouseCapture {
    fn drop(&mut self) {
        let _ = crossterm::execute!(io::stdout(), event::DisableMouseCapture);
    }
}

fn handle_key(app: &mut App, key: KeyEvent) -> Action {
    if key.kind != KeyEventKind::Press {
        return Action::None;
    }
    let ctrl = key.modifiers.contains(KeyModifiers::CONTROL);
    match (key.code, ctrl) {
        (KeyCode::Esc, _) | (KeyCode::Char('c'), true) => return Action::Quit,
        (KeyCode::F(1), _) => {
            app.help = !app.help;
            return Action::None;
        }
        _ if app.help => return Action::None,
        _ => {}
    }

    app.message = None;
    let before = app.selected;
    let full = app.page_rows.max(1) as i32;
    let alt = key.modifiers.contains(KeyModifiers::ALT);
    let was_holding = std::mem::take(&mut app.hold);
    match (key.code, ctrl) {
        // The popup's own binding pressed again: walk the MRU list. With the
        // modifier still down this is alt-tab; run() opens on its release.
        (KeyCode::Char(c @ ('s' | 'S')), false) if alt => {
            let backwards = c == 'S' || key.modifiers.contains(KeyModifiers::SHIFT);
            app.cycle_workspace(if backwards { -1 } else { 1 });
            let held = modifier_held();
            app.hold = was_holding || held == Some(true);
            qlog(&format!(
                "cycle back={backwards} held={held:?} hold={} sel={:?}",
                app.hold, app.selected
            ));
            if app.hold {
                app.message = Some("release to stay, Esc to go back".into());
                app.preview.changed_at = Instant::now();
                app.user_moved = true;
                return Action::Peek;
            }
        }
        (KeyCode::Char(digit @ '0'..='9'), false) if key.modifiers.is_empty() => {
            app.set_machine(usize::from(digit as u8 - b'0'));
        }
        (KeyCode::Left, false) if alt => {
            let previous = app.machine_tab.checked_sub(1).unwrap_or(app.machines.len());
            app.set_machine(previous);
        }
        (KeyCode::Right, false) if alt => {
            app.set_machine((app.machine_tab + 1) % (app.machines.len() + 1))
        }
        (KeyCode::Tab | KeyCode::BackTab, false) => {
            let backwards =
                key.code == KeyCode::BackTab || key.modifiers.contains(KeyModifiers::SHIFT);
            app.set_filter(app.filter.cycle(backwards));
        }
        (KeyCode::Up, _) | (KeyCode::Char('p' | 'k'), true) => app.move_sel(-1),
        (KeyCode::Down, _) | (KeyCode::Char('n' | 'j'), true) => app.move_sel(1),
        (KeyCode::Left, true) if app.query.is_empty() => app.tree_left(),
        (KeyCode::Right, true) if app.query.is_empty() => app.tree_right(),
        (KeyCode::Left, false) => app.move_workspace(-1),
        (KeyCode::Right, false) => app.move_workspace(1),
        (KeyCode::Home, _) => app.select_edge(true),
        (KeyCode::End, _) => app.select_edge(false),
        (KeyCode::PageUp, _) | (KeyCode::Char('b'), true) => app.page(-full),
        (KeyCode::PageDown, _) | (KeyCode::Char('f'), true) => app.page(full),
        (KeyCode::Char('d'), true) => app.page((full / 2).max(1)),
        (KeyCode::Char('o'), true) => app.jump_alternate(),
        (KeyCode::F(2), _) => {
            app.preview.on = !app.preview.on;
            save_preview_pref(app.preview.on);
        }
        (KeyCode::Enter, _) => return Action::Open,
        (KeyCode::Backspace, _) => {
            app.query.pop();
            app.rebuild();
        }
        (KeyCode::Char('u'), true) => {
            app.query.clear();
            app.rebuild();
        }
        (KeyCode::Char('w'), true) => {
            let cut = app
                .query
                .trim_end()
                .trim_end_matches(|c: char| !c.is_whitespace())
                .len();
            app.query.truncate(cut);
            app.rebuild();
        }
        (KeyCode::Char(c), false)
            if !c.is_control() && !key.modifiers.contains(KeyModifiers::SUPER) =>
        {
            app.query.push(c);
            app.rebuild();
        }
        _ => {}
    }
    if app.selected != before {
        app.preview.changed_at = Instant::now();
        app.user_moved = true;
    }
    Action::None
}

// ---------------------------------------------------------------- main

fn main() -> io::Result<()> {
    // local first, synchronously, so the popup opens with content
    let local = match load_local() {
        Ok(m) => m,
        Err(e) => {
            eprintln!("herdr-goto: cannot read local herdr session: {e}");
            std::process::exit(1);
        }
    };
    let quick = std::env::args().skip(1).any(|a| a == "--quick");
    let saved = list_machines();
    let here_machine = viewed_machine(&saved);
    let remote_names: Vec<String> = saved.iter().map(|(_, n)| n.clone()).collect();
    let machine_ids: HashMap<String, String> = saved.into_iter().map(|(id, n)| (n, id)).collect();
    let mut machines = vec![local];
    machines.extend(remote_names.iter().map(|n| {
        // cached remotes are read up front so the MRU order and the cursor
        // are right from the first frame
        read_cached_remote(n).unwrap_or_else(|| Machine::placeholder(n))
    }));

    let (tx, rx) = mpsc::channel::<Msg>();
    let (ptx, prx) = mpsc::channel::<PreviewReq>();
    let (wtx, wrx) = mpsc::channel::<WtReq>();
    {
        let tx = tx.clone();
        thread::spawn(move || local_watcher(tx));
    }
    {
        let tx = tx.clone();
        thread::spawn(move || preview_worker(prx, tx));
    }
    {
        let tx = tx.clone();
        thread::spawn(move || worktree_worker(wrx, tx));
    }
    // Always open on tab 0 (All machines), whichever machine Herdr is showing.
    let machine_tab = 0;
    let filter = load_filter_pref();
    let mut remote_polling = Vec::new();
    for (index, name) in remote_names.iter().cloned().enumerate() {
        let tx = tx.clone();
        let (poll_tx, poll_rx) = mpsc::channel();
        remote_polling.push(poll_tx);
        let poll_live = filter.needs_live_snapshot() && machine_in_tab(machine_tab, index + 1);
        thread::spawn(move || remote_watcher(name, tx, poll_rx, poll_live));
    }

    // MRU: stamp where we are now; the entry below it is the "last" workspace
    let mut recency = load_recency();
    let here = WsRef {
        machine: here_machine.clone(),
        ws: machines
            .iter()
            .find(|m| m.name == here_machine)
            .map(|m| m.focused_workspace.clone())
            .unwrap_or_default(),
    };
    let here_ws = here.ws.clone();
    qlog(&format!(
        "start here={here_machine}/{} machines={remote_names:?}",
        here.ws
    ));
    if !here.ws.is_empty() {
        stamp_recency(&mut recency, here.clone());
    }

    let mut app = App {
        machines,
        machine_tab,
        branches: HashMap::new(),
        branches_pending: HashSet::new(),
        matcher: SkimMatcherV2::default().ignore_case(),
        live: false,
        query: String::new(),
        help: false,
        page_rows: 20,
        filter,
        remote_polling,
        collapsed: HashSet::new(),
        rows: vec![],
        selected: None,
        table: TableState::default(),
        message: None,
        recency,
        alternate: None,
        viewed: here_machine.clone(),
        peeked: false,
        hold: false,
        initial_pending: false,
        user_moved: false,
        here_machine,
        here_ws,
        machine_ids,
        preview: Preview {
            on: load_preview_pref(),
            cache: HashMap::new(),
            sent: None,
            changed_at: Instant::now(),
            lines: 20,
        },
        repos: HashMap::new(),
        ws_repo: HashMap::new(),
        wtx,
    };
    app.request_branches(&tx);
    app.request_worktrees();
    app.rebuild();
    app.select_initial();

    let mut terminal = ratatui::init();
    if quick {
        let _ = crossterm::execute!(io::stdout(), crossterm::event::EnableFocusChange);
    }
    let result = {
        let _mouse_capture = MouseCapture;
        crossterm::execute!(io::stdout(), event::EnableMouseCapture)
            .and_then(|()| run(&mut terminal, &mut app, &tx, rx, &ptx, quick))
    };
    if quick {
        let _ = crossterm::execute!(io::stdout(), crossterm::event::DisableFocusChange);
    }
    ratatui::restore();
    result.map(|_| ())
}

fn run(
    terminal: &mut ratatui::DefaultTerminal,
    app: &mut App,
    tx: &mpsc::Sender<Msg>,
    rx: mpsc::Receiver<Msg>,
    ptx: &mpsc::Sender<PreviewReq>,
    quick: bool,
) -> io::Result<bool> {
    // Ghostty reports the current focus state right after focus reporting is
    // enabled; a window that is still appearing may say "lost" first. Only a
    // loss after a gain means the quick terminal was really hidden.
    let mut focused = false;
    let mut mouse = MouseInput::default();
    let mut up_since: Option<Instant> = None;
    loop {
        while let Ok(msg) = rx.try_recv() {
            app.apply(msg, tx);
        }
        app.pump_preview(ptx);

        terminal.draw(|f| mouse.layout = draw(f, app))?;

        // while cycling with the modifier down, watch closely for its release
        let wait = Duration::from_millis(if app.hold { 15 } else { 100 });
        // A remapped key can drop the modifier for an instant; only a release
        // that lasts counts.
        if app.hold && modifier_held() == Some(false) {
            up_since.get_or_insert_with(Instant::now);
        } else {
            up_since = None;
        }
        let released = up_since.is_some_and(|t| t.elapsed() >= RELEASE_SETTLE);
        if !released && !event::poll(wait)? {
            continue;
        }
        let action = if released {
            qlog("modifier released -> open");
            app.hold = false;
            up_since = None;
            Action::Commit
        } else {
            match event::read()? {
                Event::Key(key) => {
                    mouse.reset_clicks();
                    handle_key(app, key)
                }
                Event::Mouse(input) => mouse.handle(app, input),
                // --quick (Ghostty quick terminal): hidden == done, so a stale
                // navigator never lingers behind the next toggle
                Event::FocusGained => {
                    qlog("focus gained");
                    focused = true;
                    continue;
                }
                Event::FocusLost if quick && focused => {
                    qlog("focus lost -> exit");
                    return Ok(false);
                }
                Event::FocusLost | Event::Resize(_, _) => {
                    mouse.reset_clicks();
                    continue;
                }
                _ => continue,
            }
        };
        match action {
            Action::None => {}
            Action::Quit => {
                qlog("quit");
                // cancelled after cycling moved the TUI: put it back
                if app.peeked {
                    let origin = app.machines.iter().enumerate().find_map(|(m, machine)| {
                        (machine.name == app.here_machine).then_some(())?;
                        let w = machine
                            .workspaces
                            .iter()
                            .position(|w| w.workspace_id == app.here_ws)?;
                        Some(Row::Workspace {
                            m,
                            w,
                            collapsed: false,
                            shown: 0,
                        })
                    });
                    if let Some(row) = origin {
                        let _ = activate(app, &row);
                    }
                }
                return Ok(false);
            }
            Action::Open => {
                let Some(row) = app.selected.and_then(|i| app.rows.get(i)).cloned() else {
                    continue;
                };
                match activate(app, &row) {
                    Ok(Some(r)) => {
                        stamp_recency(&mut app.recency, r);
                        return Ok(true);
                    }
                    Ok(None) => {}
                    Err(e) => app.message = Some(format!("focus failed: {e}")),
                }
            }
            // Cycling with the modifier down: show the workspace right away.
            Action::Peek => {
                let row = app.selected.and_then(|i| app.rows.get(i)).cloned();
                if let Some(row) = row.filter(|r| !matches!(r, Row::Worktree { .. })) {
                    match activate(app, &row) {
                        Ok(Some(_)) => app.peeked = true,
                        Ok(None) => {}
                        Err(e) => app.message = Some(format!("focus failed: {e}")),
                    }
                }
            }
            // The modifier came up: keep what is showing, or open the selection.
            Action::Commit => {
                if let Some(r) = app.current_ws().filter(|_| app.peeked) {
                    qlog(&format!("commit {r:?}"));
                    stamp_recency(&mut app.recency, r);
                    return Ok(true);
                }
                let Some(row) = app.selected.and_then(|i| app.rows.get(i)).cloned() else {
                    continue;
                };
                match activate(app, &row) {
                    Ok(Some(r)) => {
                        stamp_recency(&mut app.recency, r);
                        return Ok(true);
                    }
                    Ok(None) => {}
                    Err(e) => app.message = Some(format!("focus failed: {e}")),
                }
            }
        }
    }
}

/// Focus `row` in the herdr TUI. Returns the workspace reached, or `None`
/// when there was nothing to switch to.
fn activate(app: &mut App, row: &Row) -> Result<Option<WsRef>, String> {
    // (workspace reached, what the TUI should focus there). A
    // selection on the machine the TUI shows is focused through
    // that machine's API; one on another machine is left to the
    // TUI, which switches machine and focuses in one step.
    let result: Result<Option<(WsRef, JumpTarget)>, String> = match &row {
        Row::Pane { m, w, p, .. } => {
            let (m, w) = (&app.machines[*m], &app.machines[*m].workspaces[*w]);
            let pane = &w.panes[*p];
            let here = m.name == app.viewed;
            (if here { focus_pane(m, w, pane) } else { Ok(()) }).map(|_| {
                Some((
                    WsRef {
                        machine: m.name.clone(),
                        ws: w.workspace_id.clone(),
                    },
                    JumpTarget::Pane(pane.pane_id.clone()),
                ))
            })
        }
        Row::Workspace { m, w, .. } => {
            let (m, w) = (&app.machines[*m], &app.machines[*m].workspaces[*w]);
            let here = m.name == app.viewed;
            (if here { focus_workspace(m, w) } else { Ok(()) }).map(|_| {
                Some((
                    WsRef {
                        machine: m.name.clone(),
                        ws: w.workspace_id.clone(),
                    },
                    JumpTarget::Workspace(w.workspace_id.clone()),
                ))
            })
        }
        Row::Worktree { m, repo, i, .. } => {
            let path = app.worktree(repo, *i).path.clone();
            let machine = app.machines[*m].name.clone();
            open_worktree(&path).map(|ws| {
                ws.map(|ws| {
                    let target = JumpTarget::Workspace(ws.clone());
                    (WsRef { machine, ws }, target)
                })
            })
        }
    };
    qlog(&format!("open {row:?} -> {result:?}"));
    let reached = result.and_then(|opened| {
        let Some((r, target)) = opened else {
            return Ok(None);
        };
        if r.machine != app.viewed {
            let endpoint = if app
                .machines
                .iter()
                .any(|m| m.name == r.machine && !m.remote)
            {
                "local"
            } else {
                app.machine_ids
                    .get(&r.machine)
                    .map(String::as_str)
                    .ok_or_else(|| format!("no saved machine named {}", r.machine))?
            };
            request_jump(endpoint, &target)?;
        }
        Ok(Some(r))
    });
    if let Ok(Some(r)) = &reached {
        app.viewed = r.machine.clone();
    }
    reached
}

#[cfg(test)]
mod tests {
    use super::*;

    fn machine_with(name: &str, ids: &[&str]) -> Machine {
        let mut m = Machine::placeholder(name);
        m.workspaces = ids
            .iter()
            .enumerate()
            .map(|(i, id)| Workspace {
                workspace_id: id.to_string(),
                number: i as u64 + 1,
                label: id.to_string(),
                cwd: String::new(),
                panes: vec![],
            })
            .collect();
        m
    }

    fn ws_ref(machine: &str, ws: &str) -> WsRef {
        WsRef {
            machine: machine.into(),
            ws: ws.into(),
        }
    }

    #[test]
    fn workspaces_are_ordered_by_recency_across_machines() {
        let machines = [
            machine_with("Local", &["a", "b", "c"]),
            machine_with("gx10", &["a", "x"]),
        ];
        let recency = [
            ws_ref("gx10", "x"),
            ws_ref("Local", "c"),
            ws_ref("Local", "gone"),
            ws_ref("Local", "a"),
        ];
        // all machines: recent first, then unvisited in machine order
        assert_eq!(
            mru_order(&machines, 0, &recency),
            [(1, 1), (0, 2), (0, 0), (0, 1), (1, 0)]
        );
        // a machine tab keeps the same order within its scope
        assert_eq!(mru_order(&machines, 1, &recency), [(0, 2), (0, 0), (0, 1)]);
    }

    #[test]
    fn cycling_steps_between_workspace_headers_and_wraps() {
        let headers = [0, 3, 7];
        assert_eq!(cycle_target(&headers, 4, 1), Some(7)); // from a pane inside the 2nd
        assert_eq!(cycle_target(&headers, 7, 1), Some(0));
        assert_eq!(cycle_target(&headers, 1, -1), Some(7));
        assert_eq!(cycle_target(&[], 0, 1), None);
    }

    #[test]
    fn app_name_prefers_bin_path_then_goto_app() {
        assert_eq!(
            resolve_app_name(Some("/opt/bin/herdr-native"), Some("herdr")),
            "herdr-native"
        );
        assert_eq!(
            resolve_app_name(Some("/usr/local/bin/herdr"), Some("herdr-native")),
            "herdr"
        );
        assert_eq!(resolve_app_name(None, Some("herdr-native")), "herdr-native");
        assert_eq!(resolve_app_name(Some("/tmp/weird"), None), "herdr");
        assert_eq!(resolve_app_name(None, Some("")), "herdr");
    }

    #[test]
    fn selection_maps_hc_and_ssh_to_machine_list_ids() {
        let hc = json!({"version": 1, "selected_profile": null,
            "selected_shared": {"registry_core_id": "r1", "core_id": "m9"}});
        assert_eq!(selected_endpoint_id(&hc).as_deref(), Some("hc:r1/m9"));
        let ssh = json!({"version": 1, "selected_profile": "aa"});
        assert_eq!(selected_endpoint_id(&ssh).as_deref(), Some("aa"));
        let local = json!({"version": 1, "selected_profile": null});
        assert_eq!(selected_endpoint_id(&local), None);
    }

    #[test]
    fn done_filter_follows_live_pane_status_without_reusing_cached_done() {
        let mut snapshot = json!({
            "workspaces": [{"workspace_id": "w1"}],
            "panes": [{"pane_id": "p1", "workspace_id": "w1", "agent": "codex", "agent_status": "done"}]
        });
        let mut remote = parse_snapshot(&snapshot, "remote", true, false);
        assert!(Filter::Done.accepts(&remote.workspaces[0].panes[0], &remote));

        remote.stale = true;
        assert!(!Filter::Done.accepts(&remote.workspaces[0].panes[0], &remote));
        assert!(Filter::All.accepts(&remote.workspaces[0].panes[0], &remote));

        snapshot["panes"][0]["agent_status"] = json!("idle");
        let refreshed = parse_snapshot(&snapshot, "remote", true, false);
        assert!(!Filter::Done.accepts(&refreshed.workspaces[0].panes[0], &refreshed));
    }

    #[test]
    fn native_done_excludes_baseline_and_pinned_agents() {
        let panes = ["baseline", "fresh", "pinned", "legacy"].map(|id| {
            json!({"pane_id": id, "workspace_id": "w1", "agent": "codex", "agent_status": "done"})
        });
        let snap = json!({
            "workspaces": [{"workspace_id": "w1"}],
            "panes": panes,
            "agents": [
                {"pane_id": "baseline", "state_change_seq": 0, "completion_seq": 0},
                {"pane_id": "fresh", "state_change_seq": 8, "completion_seq": 8},
                {"pane_id": "pinned", "state_change_seq": 4, "completion_seq": 4, "tokens": {"herdr-pin": "1"}},
                {"pane_id": "legacy"}
            ]
        });
        let done_ids = |native| {
            let machine = parse_snapshot(&snap, "remote", true, native);
            machine.workspaces[0]
                .panes
                .iter()
                .filter(|pane| Filter::Done.accepts(pane, &machine))
                .map(|pane| pane.pane_id.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(done_ids(true), ["fresh", "legacy"]);
        assert_eq!(done_ids(false), ["baseline", "fresh", "pinned", "legacy"]);
    }

    #[test]
    fn pinned_group_matches_native_agent_tokens_and_hides_stale_pins() {
        let snap = json!({
            "workspaces": [{"workspace_id": "w1"}],
            "panes": [
                {"pane_id": "p1", "workspace_id": "w1", "agent": "codex", "agent_status": "working"},
                {"pane_id": "p2", "workspace_id": "w1", "agent": "pi", "agent_status": "idle", "tokens": {"herdr-pin": ""}},
                {"pane_id": "p3", "workspace_id": "w1", "tokens": {"herdr-pin": "1"}}
            ],
            "agents": [{"pane_id": "p1", "tokens": {"herdr-pin": "42"}}]
        });
        let mut machine = parse_snapshot(&snap, "remote", true, true);
        let panes = &machine.workspaces[0].panes;
        assert_eq!(panes[0].pinned_at, Some(42));
        assert_eq!(panes[1].pinned_at, Some(u64::MAX));
        assert!(Filter::Pinned.accepts(&panes[0], &machine));
        assert!(Filter::Pinned.accepts(&panes[1], &machine));
        assert!(!Filter::Pinned.accepts(&panes[2], &machine));
        assert!(!Filter::Working.accepts(&panes[0], &machine));
        assert!(!Filter::Idle.accepts(&panes[1], &machine));
        assert!(Filter::All.accepts(&panes[0], &machine));
        machine.stale = true;
        assert!(!Filter::Pinned.accepts(&machine.workspaces[0].panes[0], &machine));
    }

    #[test]
    fn sidebar_panes_are_ignored() {
        let sidebar = json!({"pane_id": "w3:p9", "workspace_id": "w3", "tab_id": "w3:t1", "label": "Sidebar",
            "cwd": "/u/.config/herdr/plugins/local/herdr-sidebar",
            "tokens": {"herdr-sidebar-git": "1"}});
        let shell = json!({"pane_id": "w3:p1", "workspace_id": "w3", "tab_id": "w3:t1", "cwd": "/u/herdr-goto", "tokens": {}});
        assert!(is_ignored_pane(&sidebar));
        assert!(!is_ignored_pane(&shell));
        let snap = json!({"workspaces": [{"workspace_id": "w3", "number": 1}],
            "tabs": [{"tab_id": "w3:t1", "number": 1}],
            "panes": [sidebar.clone(), shell.clone()]});
        let m = parse_snapshot(&snap, "Local", false, false);
        let ids: Vec<&str> = m
            .workspaces
            .iter()
            .flat_map(|w| &w.panes)
            .map(|p| p.pane_id.as_str())
            .collect();
        assert_eq!(ids, vec!["w3:p1"]);
    }

    #[test]
    fn machine_list_keeps_hc_ids() {
        let out = "aa\tleon\tleon\tdefault\tenabled\nhc:r1/m9\tgx10\tgx10\thcs-1\tconnected\n";
        assert_eq!(
            parse_machine_list(out),
            vec![
                ("aa".to_string(), "leon".to_string()),
                ("hc:r1/m9".to_string(), "gx10".to_string())
            ]
        );
    }

    #[test]
    fn machine_list_keeps_ids_and_skips_disabled() {
        let out = "aa\tgx10\tgx10\tdefault\tenabled\nbb\tleon\tleon\tdefault\tdisabled\n\n";
        assert_eq!(
            parse_machine_list(out),
            vec![("aa".to_string(), "gx10".to_string())]
        );
    }

    #[test]
    fn jump_request_names_exactly_one_target() {
        let pane = jump_request_body("local", &JumpTarget::Pane("w30:p1".into()), 1794291489675);
        assert_eq!(
            pane,
            json!({"version": 1, "endpoint": "local", "pane_id": "w30:p1", "ts": 1794291489675u64})
        );
        let ws = jump_request_body("aa", &JumpTarget::Workspace("w4".into()), 7);
        assert_eq!(
            ws,
            json!({"version": 1, "endpoint": "aa", "workspace_id": "w4", "ts": 7})
        );
    }
}
