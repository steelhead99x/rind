# [S] Parallelize replay_fixtures, shard olean-audit, and profile/optimize lean_dependencies.py

## Goal

Cut the `9.6m` (`578s`) serial pre- and post-replay tails in `admin/prove lean` (`replay_fixtures` `199s`, `olean-audit` `90s`, `admin/lean_dependencies.py` `289s`) down to `~1–1.5m` without weakening any fixture check, `.olean` audit rule, or evidence checksum, preserving byte-for-byte identical `benchmarks/lean-proofs.json` output.

Non-goals: weakening negative fixture checks in `replay_fixtures`, altering `admin/tcb-allowlist` or `admin/lean_foundations.py` classifications, or changing `benchmarks/lean-proofs.json`'s schema or checksum formula.

## Plan

Observed Dec 24 baseline (`51653317889` `prove / lean` on `kx-async`):
- `replay_fixtures` (`admin/prove:2429-2496`): `199s` (`8,037s..8,236s`) — compiles 9 `.lean` fixtures and runs 10 `lake env lean --run ../admin/kernel-replay.lean` checks serially.
- `olean-audit` (`admin/prove:2385-2394`): `90.3s` (`13,878s..13,968s`) — checks 6,162 modules in one single-threaded Lean process.
- `admin/lean_dependencies.py` (`13,968s..14,258s`): `289.1s` single-threaded Python (`--inputs` alone was locally profiled at `1.61s` across 9,129 files via `quest gate`, so the 289s is inside `summarize()` / `evidence_of()` on the full replay graphs).

Now that the MlDsaSeed witnesses are sharded and replay chunks weighted, once `read-only-r2-and-single-pass-lean` lands to cut `prove / lean` to `~25–35m`, these `9.6m` serial tails become ~30% of total wall time.

Implementation guidance:
1. **Parallelize `replay_fixtures` (`admin/prove:2454-2496`)**:
   - Compile independent fixtures (`AuditFixture`, `SorryFixture`, `CleanFixture`, `MutualDep`, `BvDep`, `KernelReplayFixture`) concurrently, then run the second wave (`BothFixture`, `ImportFixture`, `MutualFixture`, `BvFixture`), and run the 8 independent negative `kernel-replay.lean` checks in parallel (each writing to its own log file and failing the whole on any mismatch).
2. **Shard `olean-audit` (`admin/prove:2385-2394`)**:
   - Split `@$dir/modules` across `min(8, nproc)` parallel `lean_check --run "$root/admin/olean-audit.lean"` workers (preserving exact exit-code aggregation and diagnostic output) or parallelize module loading inside `admin/olean-audit.lean` with `IO.asTask`.
3. **Profile first, then optimize `admin/lean_dependencies.py`**:
   - Per `quest context perf`, capture a `cProfile` breakdown of `admin/lean_dependencies.py` on a real full `.tmp/prove/kernel-replay/dependencies` directory on `azure-x64` or `azure-arm` before changing Python code.
   - Address the measured top limiters (expected suspects: `Graph.meaning()` at `admin/lean_dependencies.py:253-268` running `json.dumps(..., sort_keys=True)` + SHA-256 per AST node, uncached disk reads in `source_text()` at line `624`, and serial `replay_groups()` processing at line `638`).
   - Verify byte-for-byte identical output against committed `benchmarks/lean-proofs.json` and pass `admin/test-lean-dependencies` + `just ci`.

## Hosts

- linux - profiles `admin/lean_dependencies.py` on full replay output and tests `admin/prove` on `azure-x64` or `azure-arm`

## Related

- [Proof checks run fast on pushes and dev, with strict full verification on release gates](/quest/m0/proof-speed/README.md) - overarching proof speedup epic
