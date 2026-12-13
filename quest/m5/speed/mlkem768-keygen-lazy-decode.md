# [M] ML-KEM-768 keygen closes the Apple silicon gap without regressing decaps

## Goal

`mlkem768-keygen` closes the remaining gap against `pyca/verified-garbage` on Apple silicon (`kixtop`'s M4, `mini`'s M5 Pro) recorded in `benchmarks/gaps.toml`, and a report refresh confirms x86_64 without AVX-512 (`desktop`, `nixos`) closed. Preserve `mlkem768-decaps`, `mlkem768-combined`, and TLS 1.3 `X25519MLKEM768` handshake performance.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ optimize rind's `kpke_keygen` and decode/transpose `A^T` lazily on decaps so neither keygen nor combined TLS handshakes regress (rejected: switching keygen to VG on non-AVX-512/M4 and accepting VG's slower decaps; keeping the current `gaps.toml` decision).

Decided 2026-11-29 (maintainer, `/quest-run`): ✅ keep `H(ek)` eager and optimize Keccak in keygen sampling. Reuse packed SHAKE128 states across the first three blocks and batch matrix and noise permutations where supported. Rejected deferring `H(ek)` into decapsulation. [Decision](https://github.com/kixel-ai/rind/pull/1236#issuecomment-7265149647)

Decided 2026-11-29 (maintainer, `/quest-run`): ✅ land the AVX2 speedup on its own and keep this quest for the remaining gap. The AVX2 path samples the matrix row by row and keeps `H(ek)` eager and the decoded transposed matrix available for decapsulation. Keygen still takes 20% longer than verified-garbage on Arrow Lake and 13% longer on Zen 3. The Apple silicon gap remains open. [Decision](https://github.com/kixel-ai/rind/pull/1236#issuecomment-7267717305)

Decided 2026-12-06 (maintainer, `/quest-run`): ✅ land the verified x86 reduction by itself and keep this quest for the residual keygen work, keeping eager `H(ek)` and cached decapsulation state when profiling the next change (rejected: holding the reduction until the whole gap closes). [Decision](https://github.com/kixel-ai/rind/pull/1436#issuecomment-7462652034)

- The x86 `mlkem_reduce` loads its constants with VEX `vmovd`, carried with its HOL Light proof in rind's s2n-bignum fork ([#1436](https://github.com/kixel-ai/rind/pull/1436)). Offering it upstream belongs to [upstream reports](/quest/m5/upstream-reports.md). [Decision](https://github.com/kixel-ai/rind/pull/1436#issuecomment-7396755817)
- x86_64 without AVX-512 no longer trails: sampling `A` in place into the encapsulation key's heap-allocated decoded form, filling that form in place on parse, and a byte-wise CBD(η=2) brought Arrow Lake keygen to 1.02× verified-garbage and Zen 3 to 0.99× ([#1857](https://github.com/kixel-ai/rind/pull/1857)). The generic `kpke_keygen` that aarch64 runs got the same in-place sampling and CBD.
- Measured after #1857 (base `da9e1922`, head `31699549`, swole bench on each host, [results](https://github.com/kixel-ai/rind/pull/1857#issuecomment-7658284982)): `mini` (M5 Pro) keygen is 1.04× verified-garbage (7.193 against 6.927 µs), inside the 10% bound; `kixtop` (M4) keygen is 1.12× (6.136 against 5.470 µs), still over it. Decaps and combined improved 3-4% on both; the X25519MLKEM768 handshake held. Next: profile `kpke_keygen` on the M4; before #1857, scalar and two-way Keccak accounted for 1,251 of 2,303 samples there.
- Keep `kpke_keygen`, `decaps_rind`, and `encaps_rind` names and Aeneas-translatable structure intact, keep `H(ek)` eager, and update any affected `Decoded` proofs in the same PR. Re-check `ctgrind` and `rind/tests/zeroing.rs`.
- Remove the `mlkem768-keygen` entry from `benchmarks/gaps.toml` in the report refresh that shows it closed (`admin/bench-report render` refuses an entry that covers no gap).

## Waiting

- Maintainer (PC): profile `kpke_keygen` on `kixtop` (M4), since agents on azure cannot SSH to the Macs: for example `cargo instruments`/`samply` on `nix run .#swole -- bench --benchmarks <mlkem768_keygen::rind> -- -p rind-bench --bench mlkem`, and post where the samples land (Keccak vs sampling vs CBD) here or on the PR that picks this up.
