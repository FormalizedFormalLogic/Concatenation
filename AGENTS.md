# Working in Concatenation

The contract for AI agents working in this repository. [`README.md`](README.md) says what the project is.

## Directions

The directions in [autoreview](https://github.com/FormalizedFormalLogic/autoreview) are binding here. Before writing Lean code, refactoring, reviewing, or opening a pull request, read its [`AGENTS.md`](https://github.com/FormalizedFormalLogic/autoreview/blob/main/AGENTS.md), which says which files your task needs, and then those files in full. Where they disagree with this file, this file wins.

If they are not available as a local checkout, clone the repository outside this project. If you cannot reach it, say so instead of guessing what it says.

## Setup

Proof work uses the `lean4` plugin (marketplace `lean4-skills`, providing `/lean4:autoprove` etc.)
and the `lean-lsp` MCP server (defined in `.mcp.json`; requires `uv` and `ripgrep`):

```
/plugin marketplace add cameronfreer/lean4-skills
/plugin install lean4@lean4-skills
```

This file is the only instruction file here; no `CLAUDE.md` is checked in. Claude Code reads
`AGENTS.md` through its built-in `agents-md` plugin, whose default mode steps in only for a project
with no instruction file of its own — a `CLAUDE.md`, `.claude/CLAUDE.md` or `CLAUDE.local.md`
anywhere from the filesystem root down to the working directory makes it stand down and leaves this
file unread; never create one of them.

## Local working material: `.local/`

Everything that is not for the repository — reference texts, proof notes, plans, agent briefs,
per-clone notes, scratch files, worktrees — lives in `.local/` of the **main checkout**, which is
git-ignored. Do not put any of it in `.claude/`, which holds only the configuration that Claude Code
reads from there (`settings.json`, `commands/`).

Nothing loads `.local/` automatically. At the start of a session read `.local/AGENTS.md`, the
per-clone operating notes, if it exists; it extends this file. From a worktree, `.local/` is that of
the main checkout, whose path is `dirname "$(git rev-parse --path-format=absolute --git-common-dir)"`:
never write notes to a `.local/` inside a worktree, which is lost with it.

| Path | Contents |
| --- | --- |
| `.local/AGENTS.md` | Per-clone operating notes |
| `.local/references/` | Reference texts, named by citation key (`Grz05.pdf`) |
| `.local/proofs/` | Proof notes in Typst; its `README.md` fixes how they are written |
| `.local/agents/` | Roles to hand to subagents: proof writing, proof refactoring |
| `.local/skills/` | Writing guides, read as plain files |
| `.local/scripts/` | Checks and helpers for the notes and the references |
| `.local/worktrees/` | Git worktrees |

## Particular to Concatenation

- **Code goes only in `Concatenation/` and `Concatenation.lean`**, the root module. `.github/`, `lakefile.toml`, `Justfile`, `lefthook.yml`, `README.md` and `AGENTS.md` are human-owned.
- **Directories**: the theories of concatenation, which Foundation does not have, are directories of their own directly under `Concatenation/` (`TC/`, `WTC/`, …).
- **Generic material**: `Concatenation/ToFoundation/` takes what is destined for Foundation, which is anything stated in an `FFL.*` namespace or about Foundation's syntax, semantics, theories or hierarchy. `Concatenation/ToMathlib/` takes what mentions none of that.
- **Search before defining**: Foundation, AlphaCentauri and Mathlib.
- **Definability**: a formula of the language of concatenation is tied to its relation by `ℒ⌢-relation[V] R via φ` and `ℒ⌢-predicate[V] P via φ`.
- **Before a pull request**, build with `lake build Concatenation --wfail`.
- **The pre-push hook** runs the checks of CI. Install it once per clone with `just hooks` (needs [lefthook](https://lefthook.dev)).
- **Reference texts** are `.local/references/<key>.pdf` for the keys of `references.yml`.
