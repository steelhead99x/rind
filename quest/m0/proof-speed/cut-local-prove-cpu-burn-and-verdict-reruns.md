# [M] Cut local just prove lean CPU burn, double-run verdict refreshes, and over-broad fanout

## Goal

Cut the dominant local CPU burn in `rind` development (`sh/subshell.sh`: **793.5h CPU / 1,047.8h wall** across 2,861 runs in 7 days — **83.6% of all local gate CPU**, avg 22m / p90 72m) without weakening pre-PR or release soundness (`AGENTS.md`):

1. **Fail-closed single-pass `--update-verdicts` for `just prove lean --changed`:** Eliminate the mandatory full second run documented in `CONTRIBUTING.md:208-221` for strictly improving or metadata-only shard updates (such as source line shifts or discharged assumptions/footnotes/blockers), while failing closed (exiting non-zero with the diff for review) whenever any theorem gains a new axiom, trust footnote, open hypothesis (`assumes`), or blocker, or regresses a `✓` mark. Preserve `admin/lean-modules`'s `snapshot_refresh()` (`admin/lean-modules:387-408, 570-585`) `verdicts-full` escalation on unauthenticated committed shard edits.
2. **Fast inner-loop elaboration mode (`--fast` / `--no-replay`):** Add an explicit inner-loop mode to `just prove lean --changed --fast` that runs translation, `slean` build, stock `PIN_CHECK` witnesses, and `panic-guard`, skipping `apple-bytes`, `kernel-replay`, `cake_lpr`, `olean-audit`, and `replay_fixtures` while labeling output `partial (inner loop — run without --fast before PR)` so agents iterate in seconds–minutes and run full `--changed` once before opening/updating a PR.
3. **Narrow safe `admin/lean-modules` fanout and short-circuit no-op runs in `sh/prove.sh`:**
   - Run `python3 admin/lean-modules --changed` in `sh/prove.sh` preflight **before** acquiring a `quest gate` slot or entering `nix develop .#prove`, so no-op `--changed` calls exit 0 in <1s with zero gate/Nix overhead.
   - Narrow `CHECKS["apple"]` and `CHECKS["axioms"]` in `admin/lean-modules:256-267` off pure-Rust `rind/src/mid/` and `rind/src/high/` edits onto `rind/src/low/{x86_64,aarch64}/` (plus build/script/proof inputs), stopping pure-Rust edits from running 2 Darwin release builds (`apple-bytes`) and assembly wrapper checks—while **keeping `CHECKS["isa"]` covering all non-portable Rust** so embedded-type layout changes (like `Sha256State` in `rind/src/mid/sha2.rs` affecting `HmacKey`'s drop glue) are never missed.
   - Narrow `admin/lean-modules:712-716` so primitive-specific files in `rind/src/low/generic/` (`aes_nohw.rs`, `ghash_nohw.rs`, `poly1305_32.rs`, etc.) map to their owning extraction families instead of fanning out to all 59 families.
4. **Per-target `charon_inputs` cache keys (`admin/prove_lib/extract.py:217-230`):** Stop hashing unrelated target backends (`rind/src/low/<other_arch>/`) into every Charon translation key so an `x86_64`-only edit never invalidates `aarch64`/`portable` Charon caches.

Non-goals: weakening `just prove lean --changed` pre-PR soundness, weakening `snapshot_refresh()`'s escalation on hand-edited `benchmarks/lean-proofs/` shards, narrowing `CHECKS["isa"]` off embedded types in `mid/`/`high/`, weakening nightly/weekly `kernel-replay` or `cake_lpr` or `olean-audit`, duplicating per-module `kernel-replay` (fix-nightly-prove-lean-timeout, PR `#3294`), duplicating `lake env` / `PIN_CHECK` / `check-bv-lrat` caching ([eliminate-replay-lake-env-and-olean-reloads](/quest/m0/proof-speed/eliminate-replay-lake-env-and-olean-reloads.md), PR `#3305`), or duplicating non-x86_64 `find_skipped()` fail-fast and AArch64/x86_64 `isa` splitting ([classify-and-bound-local-prove-failures](/quest/m0/proof-speed/classify-and-bound-local-prove-failures.md), PR `#3255`).

## Plan

Decided 2027-01-01 (Orchestrator, `/quest-plan` CPU dev-cycle audit): ✅ keep full pre-PR `--changed` soundness, `CHECKS["isa"]` embedded-type coverage, and `snapshot_refresh()` escalation intact while adding fail-closed `--update-verdicts` (exit 0 only when no axiom/footnote/assumption/blocker is added and no `✓` regresses), opt-in inner-loop `--fast`, `sh/prove.sh` no-op short-circuit, narrowed `apple`/`axioms`/`low/generic/` fanout, and per-backend `charon_inputs` hashing (rejected: auto-exiting 0 on widened trust bases; suppressing `snapshot_refresh()` escalation on committed shards; narrowing `CHECKS["isa"]` off `mid/`/`high/` embedded types).

Implementation steps (coordinate cleanly with open PR `#3255` on `admin/prove_lib/lean.py` and `admin/lean-modules`, PR `#3294` on `admin/kernel-replay.lean`, and PR `#3305` on `admin/prove_lib/lake.py`):

1. **Fail-closed single-pass `--update-verdicts` (`admin/prove_lib/cli.py`, `admin/prove_lib/lean.py`, `CONTRIBUTING.md`):**
   - Add `--update-verdicts` for `admin/prove lean --changed`: when every proof, replay, LRAT check, and `olean-audit` passes and only `benchmarks/lean-proofs/` shards differ, atomically replace `benchmarks/lean-proofs/` from `.tmp/prove/changed-replay/lean-proofs`, run `admin/bench-report check`, and print the per-theorem diff summary.
   - Exit 0 **only** when the diff is strictly improving or metadata-only (no theorem adds a new axiom, trust footnote, open hypothesis in `assumes`, or blocker, and no `✓` mark regresses); otherwise leave the written shards for inspection and exit non-zero so the caller explicitly reviews any widened trust base or regression.
   - Keep `snapshot_refresh()` (`admin/lean-modules:387-408, 570-585`) unchanged so any subsequent run still escalates hand-edited `assumes` or theorem-key changes to `verdicts-full`; add negative tests in `admin/prove-lib-test` and `admin/lean-modules-test` proving (a) `--update-verdicts` refuses when any proof failed, any check was skipped, `--fast` is set, or any theorem gains an axiom/footnote/assumption/blocker, and (b) a hand-edited `assumes` in `benchmarks/lean-proofs/` still escalates to `verdicts-full`.
2. **Fast inner-loop mode (`--fast` for `lean --changed`) & `sh/prove.sh` no-op short-circuit:**
   - In `sh/prove.sh`, when `mode == lean` and `--changed` is passed (without `--key-only`), run `python3 admin/lean-modules --changed <base>` in preflight outside `quest gate` and outside `nix develop .#prove`; if it outputs zero `module` and zero `check` lines, print the `left` summary and exit 0 immediately.
   - Add `--fast` (or `--no-replay`) to `admin/prove lean --changed` to run translation, `slean` build, stock `PIN_CHECK`, and `panic-guard` while skipping `apple-bytes`, `kernel-replay`, `cake_lpr`, `olean-audit`, and `replay_fixtures`, exiting 0 with an explicit `partial inner-loop check` banner (and refusing to write verdict shards or passing keys). Update `CONTRIBUTING.md` Quick Commands to show `--fast` for iteration and full `--changed` before PR.
3. **Narrow safe `admin/lean-modules` fanout (`admin/lean-modules`, `admin/lean-modules-test`):**
   - Narrow `CHECKS["apple"]` and `CHECKS["axioms"]` off `rind/src/mid/` and `rind/src/high/` onto `rind/src/low/{x86_64,aarch64}/` (plus `rind/build.rs`, `admin/apple-bytes`, `admin/prove-bytes`, `admin/assembly-wrapper-bindings`, `admin/wrapper-abi/`, and proof metadata), verifying mechanically against `admin/prove-bytes list` and `admin/assembly-wrapper-bindings` that no `mid/` or `high/` file defines a checked routine.
   - Keep `CHECKS["isa"]` covering all non-portable Rust (preserving drop-glue coverage for embedded types like `Sha256State` in `rind/src/mid/sha2.rs`, with PR `#3255`'s arch split handling AArch64-only edits).
   - Narrow `admin/lean-modules:712-716` so primitive-specific files under `rind/src/low/generic/` (such as `aes_nohw.rs`, `ghash_nohw.rs`, `poly1305_32.rs`) select only their owning extraction families rather than all 59 families, keeping truly shared helpers (`zeroise.rs`, `zeroable_box.rs`, `wait_once.rs`, `mod.rs`) full-fanout.
4. **Per-target `charon_inputs` hashing (`admin/prove_lib/extract.py`, `admin/translation-cache-test`):**
   - Hash `rind/src/` per extraction target so `x86_64`-only files under `rind/src/low/x86_64/` do not enter `aarch64`/`portable` Charon cache keys (and vice versa), verifying `rind/build.rs` and `rind/src/low/mod.rs` cfg gating guarantees isolation.
   - Measure before/after Charon cache hit rate and local `--changed` CPU-seconds on representative single-family Rust and Lean edits, and record the numbers in the PR body.
5. **Verify:**
   - Run `admin/lean-modules-test`, `admin/prove-lib-test`, `admin/translation-cache-test`, `sh/test-prove.sh`, `just prove lean --changed`, and `just ci`.

## Hosts

- linux - runs `admin/prove`, `sh/prove.sh`, and Charon cache benchmarks
- x86_64 - validates full `just prove lean --changed --update-verdicts` on `azure-x64`

## Related

- [Classify and bound local prove failure burn and VG/HOL concurrency](/quest/m0/proof-speed/classify-and-bound-local-prove-failures.md) - coordinate edits to `admin/prove_lib/lean.py` and `admin/lean-modules` (PR `#3255`)
- [Eliminate repeated lake env startups and per-module .olean reloads across Lean replay and audits](/quest/m0/proof-speed/eliminate-replay-lake-env-and-olean-reloads.md) - complementary replay/audit startup speedup (PR `#3305`)
- [Gate merge queue on scoped Lean proofs (just prove lean --changed)](/quest/m0/proof-speed/queue-scoped-lean-gate.md) - Draft PR `#3267` should stay paused until warm `--changed` CPU/wall drops cleanly
