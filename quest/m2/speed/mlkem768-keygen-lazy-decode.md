# [M] ML-KEM-768 keygen closes the non-AVX-512 and Apple M4 gap without regressing decaps

## Goal

`mlkem768-keygen` closes the remaining gap against `pyca/verified-garbage` on x86_64 without AVX-512 (`desktop`'s P-cores) and Apple silicon (`kixtop`'s M4, `mini`'s M5 Pro) recorded in `benchmarks/gaps.toml`. Preserve `mlkem768-decaps`, `mlkem768-combined`, and TLS 1.3 `X25519MLKEM768` handshake performance.

## Plan

Decided 2026-11-28 (maintainer, `/quest-plan`): ✅ optimize rind's `kpke_keygen` and decode/transpose `A^T` lazily on decaps so neither keygen nor combined TLS handshakes regress (rejected: switching keygen to VG on non-AVX-512/M4 and accepting VG's slower decaps; keeping the current `gaps.toml` decision).

Decided 2026-11-29 (maintainer, `/quest-run`): ✅ keep `H(ek)` eager and optimize Keccak in keygen sampling. Reuse packed SHAKE128 states across the first three blocks and batch matrix and noise permutations where supported. Rejected deferring `H(ek)` into decapsulation. [Decision](https://github.com/kixel-ai/rind/pull/1236#issuecomment-7265149647)

Decided 2026-11-29 (maintainer, `/quest-run`): ✅ land the AVX2 speedup on its own and keep this quest for the remaining gap. The AVX2 path samples the matrix row by row and keeps `H(ek)` eager and the decoded transposed matrix available for decapsulation. Keygen still takes 20% longer than verified-garbage on Arrow Lake and 13% longer on Zen 3. The Apple silicon gap remains open. [Decision](https://github.com/kixel-ai/rind/pull/1236#issuecomment-7267717305)

Decided 2026-12-06 (maintainer, `/quest-run`): ✅ land the verified x86 reduction by itself and keep this quest for the residual keygen work, keeping eager `H(ek)` and cached decapsulation state when profiling the next change (rejected: holding the reduction until the whole gap closes). [Decision](https://github.com/kixel-ai/rind/pull/1436#issuecomment-7462652034)

- The x86 `mlkem_reduce` loads its constants with VEX `vmovd`, carried with its HOL Light proof in rind's s2n-bignum fork ([#1436](https://github.com/kixel-ai/rind/pull/1436)). Offering it upstream belongs to [upstream reports](/quest/m5/upstream-reports.md). [Decision](https://github.com/kixel-ai/rind/pull/1436#issuecomment-7396755817)
- Profile the residual on Arrow Lake (`desktop`) and Zen 3 (`nixos`). Measure packed rejection sampling and row encoding if they still account for enough of the gap. Profile `kpke_keygen` and `decaps_rind` separately on Apple M4 (`kixtop`) and M5 Pro (`mini`), where the x86 reduction change does not apply. Recheck `mlkem768-keygen`, `mlkem768-decaps`, `mlkem768-combined`, and `rustls-full-handshake-group/x25519mlkem768` against the same controls.
- Keep `kpke_keygen`, `decaps_rind`, and `encaps_rind` names and Aeneas-translatable structure intact. If profiling supports deferring matrix allocation or transposition, give `decaps_mitigated` an explicit dispatch flag so a lazily decoded rind key never falls back to repeated `Self::decode(&dk, true)` (`SampleNTT`). `decaps_mitigated` already takes the key pair's encapsulation key, which `DecapKey::split_encapsulation_key` moves the decoded form into wherever VG does not encapsulate, so a cache must stay reachable through either half. Update any affected `Decoded` and `DecodedHolds` proofs in the same PR.
- Re-check `ctgrind`, `ct-binsec`, and `rind/tests/zeroing.rs` (whole-value wipe of `DecapKey` and any cached decoded state), and remove the `mlkem768-keygen` entry from `benchmarks/gaps.toml` once closed.

### Measurements on 2026-11-29

- The baseline keygen profiles attribute about two-thirds of the work to Keccak-f1600 (Arrow Lake `perf` cycles and Zen 3 Callgrind instructions). Memory copies account for about 5–8%. Keygen uses Keccak when it samples `A` and the noise polynomials and hashes `ek`.
- Keeping `A` in row order and transposing a stack copy for re-encryption moved M5 Pro keygen from 6.34 to 6.31 µs, against 5.13 µs for verified-garbage. Decapsulation moved from 3.91 to 3.95 µs and the combined row moved from 15.09 to 15.56 µs.
- Sampling `A` directly into its heap allocation and deferring the transpose moved M5 Pro keygen from 6.87 to 6.43 µs in a separate run, against 5.79 µs for verified-garbage. Decapsulation moved from 4.41 to 4.30 µs, the combined row from 15.95 to 15.77 µs, and the TLS handshake from 144.5 to 144.5 µs. On Zen 3 the keygen ratio to its same-build verified-garbage row moved from 1.29× to 1.26× under concurrent load.
- Deferring `H(ek)` and computing it in parallel with the implicit-rejection hash `J(z || c)` moved Arrow Lake keygen from 6.73 to 5.33 µs, against 4.93 µs for verified-garbage. Decapsulation moved from 4.71 to 5.67 µs, the combined row from 16.44 to 16.06 µs, and the TLS handshake from 155.6 to 156.1 µs. The Arrow Lake measurements used median CPU time pinned to one logical CPU.
- The same paired hash moved M5 Pro keygen from 6.72 to 5.47 µs, against 5.78 µs for verified-garbage. Decapsulation moved from 4.49 to 5.01 µs. Concurrent load made the M5 Pro combined and TLS rows too noisy to assess.

### Packed sampling with eager `H(ek)`

The prototype kept the four SHAKE128 states packed across three blocks and batched the final matrix polynomial with the six SHAKE256 noise inputs. On Arrow Lake, keygen moved from 6.67 to 6.24 µs, against 4.90 µs for verified-garbage and 8.30 µs for aws-lc-rs. Decapsulation moved from 4.70 to 4.64 µs, and combined from 16.42 to 16.65 µs. On Zen 3, keygen moved from 8.78 to 8.47 µs, against 6.83 µs for verified-garbage and 9.56 µs for aws-lc-rs. Decapsulation moved from 6.14 to 6.17 µs, and combined from 21.03 to 21.06 µs. These are median CPU times with the Linux runs pinned to one logical CPU. The remaining keygen gap is 24–27% on these two hosts.

The Arrow Lake X25519MLKEM768 handshake moved from 157.8 to 155.9 µs. Zen 3 handshake timings varied with concurrent load, including the aws-lc-rs control. The M5 Pro trial waited on host admission and the M4 host was unreachable.

### Keygen phase comparison

Zen 3 Callgrind counts below are thousands of guest instructions per key for the pinned baseline and verified-garbage at `0aa40d6c`. Arrow Lake `perf` sampled cycles on logical CPU 0. Verified-garbage's fused phases share a permutation, so the profile counts that work once.

| Phase | Rind on Zen 3 | Verified-garbage on Zen 3 |
| --- | ---: | ---: |
| Matrix sampling, noise sampling and `H(ek)` | 132.5 | 92.6 |
| Matrix sampling | 70.9 | 21.2 for row 0 with two noise PRFs and 43.0 for rows 1–2 with five hash blocks |
| Noise sampling and CBD | 17.8 | 7.8 outside the matrix work |
| `H(ek)` | 43.8 | 20.5 for the last four permutations |
| NTT | 4.2 | 5.7 |
| Row multiply | 4.0 | 4.9 |
| Encoding | 2.2 | 1.5 |

On Arrow Lake, scalar and four-way Keccak took 61% of rind's sampled cycles, with rejection sampling and CBD taking another 9%. Rind spent 2.7% in the NTT kernel, 1.7% in row multiplication and Montgomery conversion, and 0.6% in packing. The reduction kernel used by the product and private-key encoding accounted for 9.3%. Verified-garbage spent 57% in matrix sampling fused with noise or hash blocks, 7% in standalone noise work, 16% in scalar seed hashing and the final hash tail, 6.8% in NTT, 5.8% in row multiplication and 0.9% in encoding.

Verified-garbage fills the fourth lane of row 0 with two SHAKE256 noise inputs. It encodes each public-key row as soon as it has multiplied it, which supplies two SHA3-256 blocks for row 1 and three for row 2. The remaining four SHA3-256 permutations finish eagerly. See [the pinned verified-garbage schedule](https://github.com/pyca/verified-garbage/blob/0aa40d6c21fd02943fe5b38a5b69b6213d07764d/lean/VerifiedGarbage/Impl/MlKem/X86_64/KeyGenH16.lean).

Rind's x86 checkpoint uses the same schedule with its existing four-way permutation, rejection sampler and arithmetic. It keeps the decoded transposed matrix for decapsulation. A packed-intrinsics prototype with the same schedule took 6.09 µs on Arrow Lake and 7.75 µs on Zen 3. Using rind's existing four-way permutation in that prototype took 6.01 µs and 6.93 µs, respectively.

### AVX2 checkpoint

These are median CPU times in µs with the Swole processes pinned to logical CPU 0 and interleaved with the baseline within each benchmark row. The verified-garbage and aws-lc-rs controls came from the checkpoint's benchmark binary.

| Host | Rind keygen | Verified-garbage keygen | aws-lc-rs keygen | Rind decaps | Rind combined |
| --- | ---: | ---: | ---: | ---: | ---: |
| Arrow Lake | 6.67 → 5.88 | 4.91 | 8.23 | 4.70 → 4.55 | 16.40 → 15.68 |
| Zen 3 | 8.61 → 7.68 | 6.78 | 9.55 | 6.09 → 6.08 | 20.39 → 19.20 |

Arrow Lake's rustls X25519MLKEM768 full handshake went from 153.93 to 153.25 µs. Zen 3's TLS timings varied with host load. The checkpoint still takes 20% longer than verified-garbage on Arrow Lake and 13% longer on Zen 3. On Arrow Lake, the checkpoint spends 44% of sampled cycles in the four-way permutation, 13% in the scalar permutation, 10% in polynomial reduction and 8% in memory copies. The remaining cost spans the sampling and arithmetic kernels and the work to retain rind's decoded key. The Apple silicon gap remains open.

A separate Arrow Lake `perf stat` run pinned 250,000 keygens per binary to CPU 0. In a scratch copy of the checkpoint binary, encoding two scalar-to-vector moves as VEX `vmovd` in s2n-bignum's `mlkem_reduce` cut AVX/SSE transition assists from 2,999,998 to zero and reduced total core cycles by 9.0%. CPU time per key was 6.249 µs for the checkpoint, 5.610 µs for the scratch binary and 4.950 µs for verified-garbage. The substitution accounts for part of the gap, with a 13% residual in that run. Rind's vendored fork now carries the two VEX moves and their HOL Light byte assertion.

The upstream candidate changes both assembly syntaxes and the two four-byte instructions in `x86/proofs/mlkem_reduce.ml` at upstream commit [67f472f](https://github.com/awslabs/s2n-bignum/commit/67f472f3217d5b734e1e7a05d4cbc1477e7eec38). The targeted HOL Light proof passed for both ABIs, including the safety theorems. Both assembly syntaxes emitted the same 859 proof bytes, and the AVX2 routine agreed with integer remainder modulo 3329 for all 65,536 signed coefficient values.

### Vendored reduction

On Arrow Lake, the two VEX moves reduced median paired CPU time by 8.9% for keygen, 14.9% for decapsulation, 8.5% for combined, and 1.4% for the X25519MLKEM768 handshake. On Zen 3 the reductions were 3.5% and 16.6% for keygen and decapsulation. Combined and TLS varied with host load.

The remaining x86 keygen cost is concentrated in Keccak (64.5% of sampled cycles on Arrow Lake and 57.0% on Zen 3). Public-matrix rejection sampling accounted for 5.6% and 8.7%, respectively. On M4 the existing code took 6.001 µs per key against 5.183 µs for verified-garbage, with scalar and two-way Keccak accounting for 1,251 of 2,303 samples. [Profiles and provider comparisons](https://github.com/kixel-ai/rind/pull/1436)
