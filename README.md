# herdr-goto

A tree navigator popup for [herdr](https://herdr.dev): machine › workspace › pane,
with live agent status, fuzzy search, keyboard and mouse navigation, a "last workspace" jump,
pane preview and git worktrees. A Rust/ratatui re-implementation of herdr's
built-in `goto` widget, extended with the things I kept wishing it had.

```
 0 All   1 Local   2 gx10   3 leon
 All   Pinned   Done   Wait   Block   Working
 / Search agents and terminals                               live  3/3 terminals

   ▾ dotfiles ●                                                            main
     ├─ ○ fix ls on macOS · 1                                   claude   working
     └─ · shell · 1                                           terminal     shell
     ▫ ⎇ feature/x                                           worktree    closed
```

## Features

- **Live**: subscribes to herdr's event stream; statuses, titles, panes and
  workspaces update while the popup is open.
- **Machine tabs**: `0` opens all machines, `1` opens Local, and `2`–`9` select
  remote machines in the order shown. The picker always opens on `0` (all machines);
  the cursor still starts at the workspace viewed in Herdr.
  Remote trees can appear from cache while live data loads.
- **Fuzzy search** ranks `workspace › title` within the selected machine scope and
  status group. The query and group stay selected when switching machines.
- **Status groups** cycle All → Pinned → Done → Wait → Block → Working with
  `Tab`, or backwards with `Shift+Tab`. Wait uses Herdr's idle status. Pinned
  follows herdr-native's pinned agents in pin order. Pinned and Done use live
  results and refresh visible remote machines every second.
- **Most recent first**: workspaces are listed by when you last used them,
  across machines; ones never visited follow in machine order.
- **Alt-tab** (`Alt+S` again while the picker is open): step through recent
  workspaces, `Alt+Shift+S` to go back. With Option (or Command) still down
  each step switches Herdr to that workspace right away; let go to stay
  there, or press `Esc` to return to where you started. Without the modifier
  held it only moves the cursor and `Enter` opens. The held modifier is read
  from macOS, so the live switch works where the picker runs on the Mac you
  are typing on.
- **Last workspace** (`Ctrl-O`): bounce between the most recently used workspace
  and the current pane.
- **Preview** (`F2`): the selected pane's recent output beside the tree.
- **Worktrees**: workspaces that are linked worktrees show `⎇ branch`; worktrees
  herdr has not opened yet are listed under their repo and `Enter` opens them.

## Install

With [mise](https://mise.jdx.dev) (downloads the prebuilt binary from the
GitHub release for your platform):

```sh
mise use -g github:king0980692/herdr-goto@latest
```

From source:

```sh
cargo install --git https://github.com/king0980692/herdr-goto
```

## Bind it in herdr

Add to `~/.config/herdr/config.toml`. Keybinding commands run on whichever
machine's server the TUI is showing, so install the binary and this binding on
each machine you switch to.

```toml
[keys]
goto = ""   # free alt+s from the built-in navigator (optional)

[[keys.command]]
key = "alt+s"
type = "popup"
description = "Go to"
command = "herdr-goto"
width = "80%"
height = "80%"
```

## Keys

| Key | Action |
| --- | --- |
| `0` / `1` / `2`–`9`, `Alt+←` / `Alt+→` | all machines / Local / numbered remote machine, previous / next machine |
| Type to search, `Alt+0`–`Alt+9` | filter agents and terminals, enter a reserved digit in the query |
| `Backspace`, `Ctrl-W`, `Ctrl-U` | delete a character, delete a word, clear search |
| `↑` / `↓` or `Ctrl-P` / `Ctrl-N` | move through results |
| `←` / `→` | previous / next workspace |
| `Ctrl-←` / `Ctrl-→` | fold / unfold the tree |
| `Page Up` / `Page Down`, `Home` / `End` | page through results, first / last result |
| `Ctrl-O` | last-used workspace ⇄ current pane |
| `Alt+S` / `Alt+Shift+S` | next / previous recent workspace, switching live while the modifier is held |
| `Tab` / `Shift+Tab` | cycle status groups forward / backward |
| `F2` | toggle preview |
| `Enter` | focus pane / workspace, open worktree |
| `F1` | toggle key help |
| `Esc` / `Ctrl-C` | close the picker (after a live switch: go back first) |

Click a machine or group tab to change the scope. Click a row to select it, double-click
to open it, or click a tree arrow to fold or unfold. Scroll with the mouse wheel
or trackpad.

## How it talks to herdr

Everything goes through herdr's socket API (`$HERDR_SOCKET_PATH`):
`session.snapshot`, `events.subscribe`, `pane.focus`, `pane.read`,
`worktree.list`, `worktree.open`. Remote machines are reached with
`herdr --machine <name> …`. State lives in `~/.cache/<app>/goto/`
(remote snapshot cache, MRU log, filter and preview preferences).

Jumping to a pane on another machine writes `client/jump-request.json` in
the app's state dir (`$HERDR_STATE_DIR`, else `~/.local/state/<app>`); the
herdr client switches machine and focuses it.

### herdr-native and other Herdr apps

Inside a Herdr pane or popup, goto follows that app: its socket
(`$HERDR_SOCKET_PATH`), binary (`$HERDR_BIN_PATH`) and state dir. Outside
Herdr (e.g. a quick terminal) there is no such env, so set the app:

```sh
HERDR_GOTO_APP=herdr-native herdr-goto
```

This uses `~/.config/herdr-native/herdr.sock`, `~/.local/state/herdr-native`, `~/.cache/herdr-native`
and the `herdr-native` binary (XDG dirs respected).

## License

MIT
