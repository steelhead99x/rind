# [S] Negative self-tests guard admin/ledger, prove-bytes, vg-bytes, and check_quote

## Goal

Fast negative self-tests run in `just ci` / `prove.yml` beside the existing `admin/test-*` suites to verify that `admin/ledger`, `admin/prove-bytes`, `admin/vg-bytes`, and `admin/prove`'s `check_quote` fail closed on targeted mutations (injected `sorry`/`native_decide`/unlisted `axiom` across tricky Lean syntax, a flipped object-code byte or missing symbol, and a drifted Rust quote), without adding a slow Lean-semantics mutation runner or duplicating existing `admin/test-*` coverage.

## Plan

Decided 2026-12-08 (maintainer, `/quest-plan`, borrowing from [google/anneal](https://github.com/google/anneal)'s `check_guard_mutation.py`): ✅ add fast negative self-tests for `rind`'s untested TCB boundary scripts (`admin/ledger`, `admin/prove-bytes`, `admin/vg-bytes`, and `admin/prove`'s `check_quote`) (rejected: dropping; building a heavy full-Lean guard-mutation runner). Why: `rind` already has negative tests for `admin/kernel-replay.lean` (`proofs/KernelReplayFixture.lean`), `admin/hol-axioms` (`admin/test-hol-axioms` and `admin/test-hol-axioms.lean`), `admin/vg-binding` (`admin/test-vg-binding`), `admin/dalek-closure` (`admin/dalek-test`), `admin/lean-modules` (`admin/lean-modules-test`), and `admin/apple-bytes` (`admin/apple-bytes-test`), leaving `admin/ledger`, `admin/prove-bytes`, `admin/vg-bytes`, and `check_quote` as the exact TCB guards where a refactor could silently stop catching violations.

- **`admin/ledger` negative tests (in `sh/dispatch.sh`'s `check:ledger`):**
  - Follow `admin/apple-bytes-test`'s `unittest` + `importlib.machinery.SourceFileLoader` pattern on synthetic inputs in temp directories so tests run in milliseconds with zero Lean/Rust build.
  - Extend `admin/ledger-test`, which already covers `strip()`'s edge cases and rejects an injected `sorry`, `admit`, `sorryAx`, `native_decide`, `decide +native`, and `(native := true)`, with rejections for unlisted `axiom` files, stale `proofs/README.md` ledger blocks, and missing `AUDIT.md` ledger links. If [olean-tcb-audit](/quest/m2/confidence/olean-tcb-audit.md) has landed, also cover its `implemented_by`/`extern`/`csimp`/`debug.skipKernelTC`/`Lean.trustCompiler` rejections.
- **`check_quote` negative tests (in `sh/dispatch.sh`'s `check:ledger`):**
  - `check_quote` (in `admin/prove`) and its `items` awk helper are currently bash functions embedded inside `admin/prove`. Extract them into a small standalone helper script (or sourceable shell library under `admin/`) that both `admin/prove` and the negative test invoke directly, so the test exercises the real implementation rather than a copy.
  - Assert that a one-token drift in a quoted Rust line, a missing quote block, or a dropped expected item fails loudly with a non-zero exit, while an exact quote passes.
- **`admin/prove-bytes` and `admin/vg-bytes` negative tests:**
  - Exercise `admin/prove-bytes` against mutations: a single flipped instruction byte, a missing/wrong relocation target or addend, an unexpected extra instruction, an unlisted absent `_SAFE` routine, and a missing clobber declaration.
  - Reuse and extend `admin/vg-bytes:449`'s existing `self_test()` (which already tests symbol resolution, instruction grouping, and invalid relocation targets) rather than duplicating it, adding missing negative cases for a flipped machine-code byte in a routine, a mis-targeted branch or call, and a mutated static table byte or length.
- **Dispatch wiring:** Always wire the `admin/ledger` and `check_quote` negative tests into `sh/dispatch.sh`'s `check:ledger` (`just ci`). Wire the `admin/prove-bytes` and `admin/vg-bytes` synthetic self-tests into `sh/dispatch.sh` too, and add flipped-byte smoke mutations to `admin/prove bytes` (a mutated `.bin` artifact) and `admin/prove vg` (an instruction byte flipped in a temporary copy of a checked `.rcgu.o` file, since `vg` disassembles those, not `.bin` files) (mirroring `admin/test-hol-axioms` and `admin/test-vg-binding`).

Decided 2026-12-09 (maintainer, /quest-run): synthetic unit tests in `just ci` plus flipped-byte smoke mutations in `admin/prove bytes` and `admin/prove vg` (rejected: `just ci` only, which misses the live driver wiring; `prove.yml` only, which loses fast PR feedback).

## Related

- [Compiled .olean and ledger checks audit compiler overrides and kernel bypasses](/quest/m2/confidence/olean-tcb-audit.md) - expands `admin/ledger` with compiler-override guards that these negative tests also cover
