# [S] Adopt dev-shell-exec for named Nix subshells in sh/dispatch.sh, justfile, and admin docs

## Goal

Route `sh/dispatch.sh` and `justfile`'s named Nix subshell invocations (`ctgrind`, `msrv`, `msrv-*`, `aarch64`, `armv7`, `ct-vartime`, `wasm`, `miri`, `dart`, `openssl`, `site`), as well as the documented agent/developer entry points for `.#prove`, `.#hol-light`, `.#vg`, `.#bench`, and `admin/ct-*` (`admin/prove`, `proofs/README.md`, `CONTRIBUTING.md`, and `admin/` headers), through a shared `sh/subshell.sh` wrapper that invokes `dev-shell-exec <subshell> -- <cmd...>` when installed and transparently falls back to `nix develop .#<subshell> --command <cmd...>` otherwise, eliminating repeated Nix flake evaluations on workstations and agent hosts.

Non-goals: adding a persistent Lean 4 LSP daemon (`lean-server-pool` / `lean-check`), changing HOL Light per-unit batching ([kixel-ai/rind#1716](https://github.com/kixel-ai/rind/pull/1716)), duplicating `quest.toml` task caching ([quest-task-cache](/quest/m0/quest-task-cache.md)), or changing hosted GitHub Actions workflows (which lack `dotfiles`'s `dev-shell-exec` and stay on `nix develop`).

## Plan

Decided 2026-12-10 PST (maintainer, `/quest-import` of [kixel-ai/rind#1760](https://github.com/kixel-ai/rind/issues/1760)):

- ✅ Scope this quest solely to adopting `dev-shell-exec` across `sh/dispatch.sh`, `justfile`, and `admin/`/`proofs/`/`CONTRIBUTING.md` entry points with a `nix develop` fallback once `kixel-ai/dotfiles`'s `quest/m0/dev-shell-subshells.md` lands, dropping the persistent Lean 4 LSP daemon proposal (which pins gigabytes of Mathlib RAM per worktree on memory-tight hosts, needs invalidation/eviction lifecycle management, and does not replace `lake build` or `kernel-replay`) (rejected: planning both `dev-shell-exec` and a Lean 4 LSP daemon; closing without adopting `dev-shell-exec`).
- Kept at `quest/m0/` root rather than under [dev-speed](/quest/m0/dev-speed/README.md) because this quest waits on `kixel-ai/dotfiles` and should not block `dev-speed`'s epic closeout.
- The other two items in [kixel-ai/rind#1760](https://github.com/kixel-ai/rind/issues/1760) are already done or in flight: per-unit forked HOL Light caching over one loaded base image landed in [kixel-ai/rind#1716](https://github.com/kixel-ai/rind/pull/1716), and `quest.toml` task caching is tracked in [quest-task-cache](/quest/m0/quest-task-cache.md) ([kixel-ai/rind#1752](https://github.com/kixel-ai/rind/pull/1752)).

Baseline (Dec 4 to 10, 2026 PST across agent hosts): `rind` invoked `nix develop .#<subshell>` `2,032` times (`40.8 CPU-h` and `37 wait-h`), paying full flake evaluation on each subshell entry because `bin/dev-shell-hook` cached only `devShells.default`.

Implementation guidance:

1. **Shared wrapper (`sh/subshell.sh`):**
   - Add a small bash helper `sh/subshell.sh <subshell> -- <command> [args...]` that validates the `<subshell>` argument and `--` separator, runs `exec dev-shell-exec "$subshell" -- "$@"` when `command -v dev-shell-exec >/dev/null 2>&1` (unless an escape hatch like `RIND_NO_DEV_SHELL_EXEC=1` is set for cold testing), and otherwise runs `exec nix develop ".#$subshell" --command "$@"`.
   - Keep `justfile` recipes as one-line menu entries per its header convention (`sh/subshell.sh armv7 -- sh/armv7.sh`, `sh/subshell.sh "{{SHELL}}" -- sh/qemu.sh`, `sh/subshell.sh wasm -- sh/wasm.sh`, `sh/subshell.sh miri -- sh/miri.sh {{TARGET}}`).
2. **Switch `sh/dispatch.sh` named-subshell calls:**
   - Replace all 13 `run nix develop .#<name> --command ...` sites in `sh/dispatch.sh` (`ctgrind` at line 556, `msrv` / `msrv-<ver>` at lines 676, 685, and 691, `aarch64` at line 704, `armv7` at line 712, `ct-vartime` at lines 823, 826, and 827, `dart` at lines 885 and 888, `openssl` at line 886, and `site` at line 887) with `run sh/subshell.sh <name> -- ...`.
   - Verify caller environment overrides such as `RUSTC_WORKSPACE_WRAPPER=''` (`sh/dispatch.sh:556`) and `mbx` Cargo shims remain intact when executed through `dev-shell-exec` (since `dev-shell-exec` undoes the default shell diff before applying the subshell diff).
   - Mirror the wrapper in `quest.toml` if [quest-task-cache](/quest/m0/quest-task-cache.md) has already landed on `main` when this quest starts.
3. **Wire proof, benchmark, and admin entry points (`admin/`, `proofs/README.md`, `CONTRIBUTING.md`):**
   - Update the documented command invocations that agents and developers run directly so they use `sh/subshell.sh <name> -- ...` (keeping `nix develop .#<name> --command ...` noted as the built-in fallback when `dev-shell-exec` is absent):
     - `admin/prove:55,78-80` and `proofs/README.md:9,156,167,781,796` (`.#prove`, `.#hol-light`, `.#vg`),
     - `CONTRIBUTING.md:29,36` (`.#bench`),
     - `admin/aes-cbc-vaes`, `admin/ct-binsec`, `admin/ct-qemu`, `admin/ct-sde`, `admin/ct-vartime`, `admin/ctgrind`, `admin/regenerate`, `admin/timing`, and `admin/x86-cpu` usage headers.
4. **Validation:**
   - Extend `sh/test-dispatch.sh` (or add a unit test invoked by `check:shell`) testing both paths of `sh/subshell.sh`: stubbing `dev-shell-exec` on `PATH` verifies dispatch and argument/env preservation (including `RUSTC_WORKSPACE_WRAPPER=''`), and omitting `dev-shell-exec` verifies fallback to `nix develop .#<subshell> --command ...`.
   - Run `shellcheck` on `sh/subshell.sh` and `sh/dispatch.sh`, `just check`, and `just ci`.
   - Benchmark a cold miss versus warm hit of both a dispatch-wired subshell (`sh/subshell.sh ct-vartime -- true`) and a proof subshell (`sh/subshell.sh prove -- true`) on a Linux host with `dev-shell-exec` installed, confirming zero flake evaluations on warm hits and recording before/after wall and CPU times in the PR body.

## Waiting

- kixel-ai/dotfiles: `quest/m0/dev-shell-subshells.md` lands (`gh api repos/kixel-ai/dotfiles/contents/quest/m0/dev-shell-subshells.md` returns 404) and `dev-shell-exec` is installed on agent hosts (`command -v dev-shell-exec` succeeds).

## Closes

- [#1760](https://github.com/kixel-ai/rind/issues/1760)

## Related

- [Cut local development and merge-queue CPU and memory 10x](/quest/m0/dev-speed/README.md) - complementary `rind` compile/check speedup epic
- [Adopt quest.toml task caching for local and merge-queue checks](/quest/m0/quest-task-cache.md) - content-addressed pass caching that calls the same named subshells
