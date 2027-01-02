# Prune vendored VG proofs to owned high-win routines

## Goal

`rind` stops blindly mirroring `pyca/verified-garbage`'s 4,015-file transitive `Artifacts.*` closure: `proofs/verified-garbage/` holds only VG's `TCB/` ISA models (`X86_64`, `AArch64`), the specific high-benchmark-win VG routines `rind` keeps (pruning every VG routine whose non-VG audited `s2n-bignum`/`aws-lc`/`BoringSSL`/`mlkem-native` fallback is within `AGENTS.md`'s 20% threshold), and their minimal pruned, kernel-checked Lean proofs owned directly in this repository—completely severing unrelated algorithms (Blowfish, RC4, SM4/SM4-GCM, BrainpoolP256–P512, P-224, Camellia, RC2, FFDH) and unused variants. Unchanged pruned VG modules hit the unified per-module `kernel-replay` cache automatically without a second VG-specific cache layer. VG is never trusted as an axiom.

Non-goals: trusting VG as an unverified upstream axiom, dropping VG's `TCB/` ISA models used by `RindIsa`/`ArmPilot`, adding a bespoke VG-only verdict cache that bypasses `admin/kernel-replay.lean`, or leaving unbridged hand-restated VG axioms on kept routines.

## Plan

Split on 2026-12-28 (`/quest-plan` parallel-unblocking audit, with `trim-unused-vg-declarations` sequenced last on 2026-12-29) into three parallel routine-pruning `[M]` child quests followed by declaration trimming:
- [drop-aarch64-under-20pct](https://github.com/kixel-ai/rind/pull/3176) (done) — dropped already-measured `<20%` AArch64 VG P-256 and PBKDF2 routines (retained `vg_rsa_public_precompute` for the `52.9–79.1%` RSA-2048 SPKI load row)
- [drop-x86-64-under-20pct](https://github.com/kixel-ai/rind/pull/3183) (done) — dropped x86_64 VG P-256 stored ECDH and retained RSA ADX precompute for the `131.92%` RSA-2048 SPKI load row
- [measure-remaining-vg-routines](/quest/m0/proof-speed/prune-vg-proofs/measure-remaining-vg-routines.md) — benchmark the unmeasured VG routines under the 20% bar on target hardware and drop any that miss 20% (runs in parallel)
- [trim-unused-vg-declarations](/quest/m0/proof-speed/prune-vg-proofs/trim-unused-vg-declarations.md) — prune up to 8,557 unused declarations from kept `VerifiedGarbage/` modules and record final cold/warm `admin/prove lean` times (runs after the three routine-dropping quests settle which modules remain)

The historical measurements and decisions from Slices 1–10 below are shared reference evidence for all four child quests.

Slice 3 moved the shared Blowfish, RC4 and RC2 helpers into `VgOwned`, split Brainpool and P-224 from the retained curve modules, and removed the resulting unreachable VG modules. The implementation PR is https://github.com/kixel-ai/rind/pull/2363.

Slice 7 measured every AArch64 row on two cores, dropped the two ML-KEM-768 encapsulations that only non-Apple cores ran, moved the registrations into `VgOwned/Artifacts/` and cut 76 modules no kept proof uses. The implementation PR is https://github.com/kixel-ai/rind/pull/2486.

Slice 8 cut the modules only unused declarations kept, and those declarations. The implementation PR is https://github.com/kixel-ai/rind/pull/2583.

Slice 9 measured, on one Zen 3+ CPU, the 12 x86_64 routines it reaches without AVX-512.

Slice 10 dropped the baseline, AVX and AVX2 routines for ML-KEM-768 encapsulation given `H(ek)`, which take about twice rind's own time from the decoded key. The implementation PR is https://github.com/kixel-ai/rind/pull/2859.

The Zen 5 follow-up below records a prehashed-key ML-KEM-768 encapsulation
measurement. Its AVX2-tier rows corroborate Slice 10's decision, while its
AVX-512 rows document a retained routine.

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit, amending the 2026-12-14 3% bar to match `AGENTS.md`'s 20% verification-first threshold from [PR #2601](https://github.com/kixel-ai/rind/pull/2601)): ✅ raise VG pruning from 3% to **20%** on published `docs/benchmarks.md` rows and drop every unaudited VG routine whose audited fallback stays within 20% (rejected: keeping the 3% bar).

**Decisions on already-measured VG routines**
- **AArch64** (from Slice 7 measurements on Neoverse V3 and Apple M5 Pro — **done in [PR #3176](https://github.com/kixel-ai/rind/pull/3176)**): dropped P-256 ECDH (`5.3–5.9%` V3, `2.8–3.5%` M5), P-256 ECDSA (`9.7–11.8%` V3, `6.6–13.0%` M5), and PBKDF2 (`6.4–16.0%` V3, `5.1–18.5%` M5), deleting `VgP256` and `VgPbkdf2` axioms/hand-models on AArch64 and routing directly onto audited `s2n-bignum` / `aws-lc`; retained `vg_rsa_public_precompute` because the published `RSA-2048 public key load, SPKI` row (`52.9–79.1%`) clears the 20% bar.
- **x86_64** (from Ryzen 9 9950X and [PR #2720](https://github.com/kixel-ai/rind/pull/2720) measurements): dropped AES-GCM (`1.26–5.16%` in [PR #3080](https://github.com/kixel-ai/rind/pull/3080)), P-256 stored ECDH (`16.69%` in [PR #3183](https://github.com/kixel-ai/rind/pull/3183)), and ML-KEM-768 encapsulation without AVX2 (`8.6–10.6%`, Slice 11). Retained `rsa_vg_precompute_ffi` because the fallback takes `131.92%` longer on the published RSA-2048 SPKI load row, despite taking only `8.17–19.55%` longer on verify.
- **Keep (`>20%` wins):** AVX-512 IFMA X25519/Ed25519/RSA/ChaCha20-Poly1305, SVE2 ChaCha20-Poly1305, AArch64 Apple M5 Pro ML-KEM-768 encapsulation (`23.8%` on the published `mini` ML-KEM-768 encapsulate row; `VgMlKem` stays on AArch64), P-384 ECDSA (`28–139%`), P-256 x86_64 IFMA verify and keygen (`35–102%`; the Ryzen 9 9950X never runs `vg_ecdsa_p256_verify_adx`), x86_64 ML-KEM-768 (`50–88%`), and AES-CTR (`40–100%`).

Remaining work. The first needs x86_64 and aarch64 hosts:

- Measure AArch64 SHA-384/512 (`VgSha512`, whose Slice 7 figures compared against `aws-lc` rather than `rind`'s own fallback), x86_64 HMAC on AVX-512 FP16, and prehashed ML-KEM encapsulation on AVX-512 together with key generation and decapsulation, since only a key pair rind generates keeps the decoded form its own encapsulation needs, against `rind`'s own non-VG fallback under the 20% bar, and drop any that miss 20%. The Zen 5 prehashed-key encapsulation timing below is recorded now. A second AVX-512 CPU measurement is strictly additive and can follow without blocking this record.
- Cut the declarations no kept proof mentions from the modules that stay: up to 8,557 of them, 86,810 lines in 1,079 modules. `admin/vg-unused.toml` can name them, but five times the names it holds now may cost more to read than owning those files in `VgOwned/`.
- Record cold and warm `admin/prove lean` times for the final tree.

Slice 1 removed 218 modules by registering only AArch64 RSA public precomputation.
Slice 2 keeps every assembly routine and replaces the remaining 28 registration lists with direct proofs for
61 symbols. Together with the first registration and four internal proofs
this covers all 66 roots. Dropping unused proofs and separating SM4-GCM
and RC4 dependencies removes another 389 modules. The `VerifiedGarbage/`
tree including both generated tables goes from 3,932 modules and 1,230,118
lines to 3,543 modules and 1,091,888 lines. The separate `VgOwned/` library
now holds four modules. The deleted modules account for 459,472,539 bytes
of local Lean library outputs. The reused build directory still contains
stale files. Packaging two copies of the same source archive with the old
and new license notices produced 5,405,949 and 5,405,925 bytes with
`cargo package -p rind --no-verify --offline`. Only `LICENSE` differed
among the 1,276 entries.

On a Ryzen 9 9950X, these are the median changes in elapsed time for
rind's fallback relative to native dispatch across five paired Swole runs.
Ranges span the row medians. Stream sizes are 1,200 B, 1,350 B and 16 KB
unless stated otherwise. These are whole operations, so shared helpers
such as AES-GCM preparation have no separate timing.

| Published row | Fallback time change |
|---|---:|
| P-256 stored ECDH / ECDSA verify / key generation | 16.69% / 35.41% / 102.14% |
| P-384 ECDSA verify / key generation | 28.49% / 72.55% |
| RSA-2048 SPKI load | 131.92% |
| RSA PKCS#1 verify, 1024 / 2048 / 3072 bits, ADX precomputation | 8.17% / 15.92% / 19.55% |
| RSA PKCS#1 verify, 4096 / 6144 / 8192 bits, ADX precomputation | 17.99% / 9.40% / 9.56% |
| AES-GCM seal / open at 16 KB, AES-128/192/256 | 1.26–1.93% / 3.44–5.16% |
| AES-CTR, AES-128/192/256 | 39.70–100.20% |
| ChaCha20 | 96.51–342.53% |
| ChaCha20-Poly1305 seal / open at 512 B | -0.03% / 4.51% |
| ChaCha20-Poly1305 seal / open from 1,200 B | 8.04–60.65% / 22.96–60.60% |
| Ed25519 key generation / sign / verify | 85.95% / 77.23% / 47.95% |
| X25519 key generation / stored ECDH / ECDH | 95.80% / 83.99% / 86.75% |
| ML-KEM-768 key generation / encapsulation / decapsulation / combined | 50.14% / 87.94% / 50.40% / 59.86% |
| RSA IFMA public / private, 2048/3072/4096 bits | 83.11–114.86% / 140.42–254.31% |

To reproduce, use `swole bench HEAD -- -p rind-bench --bench <target> ...`
in the bench shell with the rows above and their available aws-lc-rs
controls. Compare rind's head/base ratios. Use two separate temporary
edits under `rind/src/low/x86_64/`.

1. For `p256`, `p384` and `rsa_pub`, return `None` from the four `check`
   methods in `{p256,p384,rsa}_vg.rs`. This isolates RSA precomputation.
2. For `aes_gcm`, `cipher`, `chacha20poly1305`, `ed25519`, `x25519`, `mlkem`,
   `rsa_priv` and `rsa_pub`, disable the VG choice in `aes_gcm::vg` and
   `ChaCha20::new`. Return `None` from the `check` methods in
   `curve25519_{,avx_}ifma.rs` and `mlkem768_vg.rs`, the VAES CTR and
   RSA IFMA token checks and the IFMA ChaCha20-Poly1305 seal/open checks.
   Keep RSA precomputation enabled.

With only the VG call in `aes_gcm::seal` removed, five more paired runs
at 16 KB gave AES-128/192/256 median fallback costs of 1.64%, 1.99% and
0.56%. Their ranges were 1.15–13.90%, 1.78–7.99% and −0.23–10.53%.
The spread crosses 3% for each key size. [PR #3080](https://github.com/kixel-ai/rind/pull/3080)
retired AES-GCM after two further rounds there, which put its win at 6.75–16.92% from 9 to 16 KB. Both ChaCha20-Poly1305 operations win at
the larger sizes. No CPU sampling profile was available.

Decided 2026-12-14 (maintainer, `/quest-plan`, superseding the 2026-12-04 raw-mirror and no-drop rulings in [verified](/quest/m2/verified/README.md)): ✅ take ownership of a pruned subset of VG (keep only high-win routines + minimal kernel-checked proofs + `TCB/` ISA models; sever the 4,015-file upstream mirror), rely on the single unified `main`-only per-module Lean verdict cache in verdict-cache-and-streaming-replay rather than a separate VG cache layer, and apply `AGENTS.md`'s amended <3% simplicity-versus-speed threshold when deciding which VG routines earn their proof and tarball cost (rejected: dropping all 60+ VG assembly routines completely; keeping the full 4,015-file raw mirror behind a `REV` cache; maintaining a second VG-specific verdict cache). Why: VG is AI-generated code and cannot be trusted as an axiom, so we must check its Lean proofs ourselves—but mirroring `VerifiedGarbage.Artifacts.*` pulled 4,015 files / 1.24M LOC / 4.77 GiB of `.olean`+IR (including Blowfish, RC4, 44 SM4 modules, Brainpool, P-224, and 69 FFDH modules) into every strict Lean run, pushing warm `admin/prove lean` past 90 minutes and blocking releases.

- **Benchmark audit derived dynamically from `ROOTS` (`admin/import-vg`; the aarch64 half is done):**
  - Measure every VG root in `admin/import-vg`'s `ROOTS` against `rind`'s existing non-VG `s2n-bignum`/`aws-lc`/`BoringSSL`/`mlkem-native` implementation across its dispatched sizes using `swole`.
  - Drop VG routines whose non-VG alternative stays within 20% on published rows (per the 2026-12-24 amendment above, superseding the 2026-12-14 3% bar), removing their `.byte` files under `rind/src/low/{x86_64,aarch64}/vg/`, dispatch branches, and proof axioms; keep only routines exceeding 20% as listed under the 2026-12-24 decision above.
- **Prune `proofs/verified-garbage/`:** the raw mirror and its unrelated algorithms are gone. For each further cut, update `proofs/docs/`, `docs/audit/overview.md`, `ALGORITHMS.md`, and `benchmarks/verified.toml`. Preserve the binding between checked programs and printed assembly, ISA cosimulation, and the ledger checks against handwritten VG axioms outside the FFI seam and any axioms in `Vg*Ct.lean`.
- **Validation:** report before/after module count, `.lean` LOC, `.lake/build` bytes, crates.io tarball size, and warm/cold `admin/prove lean` wall time; verify `admin/ledger`, `admin/vg-bytes`, `admin/prove vg`, and `admin/prove lean` pass with zero `sorry` and zero unbridged VG axioms on kept routines.

### Slice 4

Slice 4 extracted the five generic list and region lemmas that AES-GCM was
borrowing from `Proof.AesSiv.X86_64.Verified` into
`VgOwned.Proof.Framework.RegionList`. This severs the unused x86 AES-SIV proof and its
unreachable CMAC-AES stream helpers, while preserving the retained AES-GCM
proofs. `admin/import-vg-models` now applies the same owned-helper import rewrite on
regeneration.

The `VerifiedGarbage/` source tree falls from 3,520 tracked modules and 1,087,426
lines to 3,497 tracked modules and 1,076,749 lines. The deleted modules account for
2,892,752 bytes of existing `.olean` outputs on this host. The build output
still contains stale files until a clean rebuild. No ArmPilot, VgLinked curve
constructor, or x86 AES-GCM Rust path was changed.

### Slice 5

The 40 x86-64 and 26 AArch64 assembly roots are unchanged. AES-CTR now
uses only the whole-block scrub proof and the shared counter lemmas.
AES-GCM uses the buffer and block-call lemmas directly. SHA-3 retains the
Keccak literals and ML-KEM caller proofs. These cuts remove CCM, CFB,
CFB8, ECB, OCB, OFB, SIV, the unused mode proofs and the ML-DSA
implementation. The importer still roots the ML-DSA spec for `Rind.VgMlDsa`
and VAES CBC decryption for Rind. Retained registrations and their callees
still use `Proof.Variants`.

| Tracked Lean sources | Modules before → after | Lines before → after |
|---|---:|---:|
| `VerifiedGarbage/` | 3,497 → 3,385 | 1,076,749 → 1,051,550 |
| `VgOwned/` | 10 → 15 | 794 → 1,200 |

Together these libraries shed 107 modules, 24,793 lines and 8,933,968 bytes
of `.olean` files (585,159,320 → 576,225,352 bytes). To reproduce, build
`lake build VgOwned VerifiedGarbage` from `proofs/` with Lean 4.36.0 on
each revision after `admin/import-vg-models --tables`. For each tracked
`.lean` file in those two trees, count newlines and sum the matching
`.olean` size under `proofs/verified-garbage/.lake/build/lib/lean/`.
This excludes stale outputs, generated P-256 tables, IR and sidecars.

### Slice 6

All 66 assembly roots remain. PBKDF2 uses SHA descriptors from
`VgOwned.Spec.ShaHashes`. CBC reuses the AES-NI address constructor and
the block lemmas in `VgOwned.Proof.Aes.X86_64.Blocks`. GCM uses the
offset and append lemmas in `VgOwned.Proof.Framework.BytesAt`. This
removes MD5, MGF1, BLAKE2, CMAC-AES, streaming CMAC and Triple DES.
The curve tables no longer pull in P-192, secp256k1 or ECDSA P-521,
and X25519's exchange proof no longer imports X448.

ML-KEM-768 drops the separate ML-KEM-1024 key checks. Its sampling,
layout and wipe proofs still reference ML-KEM-1024. The shared SHA
stream proofs use MdStream, Poly1305 uses Mcdt, X25519 uses Xdh and
AArch64 Montgomery arithmetic uses the P-521 primality proof. CBC,
CTR and GCM still use CMAC's byte and block lemmas.

| Tracked Lean sources | Modules before → after | Lines before → after |
|---|---:|---:|
| `VerifiedGarbage/` | 3,385 → 3,352 | 1,051,550 → 1,045,781 |
| `VgOwned/` | 15 → 17 | 1,200 → 1,323 |

Using Slice 5's measurement procedure on both revisions, the combined
trees shed 31 modules, 5,646 lines and 2,079,232 bytes of `.olean`
files (576,225,352 → 574,146,120 bytes).

### Slice 7

The AArch64 rows, as the change in elapsed time of rind's fallback relative
to native dispatch, from paired Swole runs on a Neoverse V3 (Azure) and an
Apple M5 Pro. Each has one run of whole operations but ML-KEM's five on the
V3. Swole's 95% intervals were within ±1 point but where a range is given.

| Published row | Neoverse V3 | Apple M5 Pro |
|---|---:|---:|
| P-256 ECDH / stored ECDH | 5.32–5.92% / 4.27–4.69% | 2.79–3.49% / 1.48–2.30% |
| P-256 ECDSA verify / sign / key generation | 10.5% / 9.7% / 11.8% | 13.0% / 6.6% / 8.3% |
| P-384 ECDSA verify / sign / key generation | 47.2% / 104% / 130% | 36.7% / 104% / 139% |
| RSA-2048 SPKI load / verify | 79.1% / 8.5% | 52.9% / 8.1% |
| PBKDF2 SHA-1 / 256 / 384 / 512 | 10.8% / 16.0% / 6.4% / 7.1% | 18.5% / 5.1% / 7.2% / 8.8% |
| ChaCha20, SVE2 over NEON, 1,200 B–16 KB | 44.3–53.4% | no SVE2 |
| ChaCha20-Poly1305 seal / open, SVE2 over NEON | 23.3–59.1% / 15.5–38.2% | no SVE2 |
| ChaCha20 / ChaCha20-Poly1305, VG over none | 139–199% / 22.7–86.1% | not measured |
| ML-KEM-768 encapsulation / combined | **−6.02 to −5.91%** / −2.36 to −2.13% | 23.8% / 7.1% |

P-256 ECDH shares its routines with no other row. It misses 3% on Apple's
cores alone, so it stays for the V3. SHA-384/512's compression has no row
rind can switch alone. Its published rows beat aws-lc's by 4–5% on the V3
and 17–20% on the M5. https://github.com/kixel-ai/rind/pull/2490 dropped
AES-192-GCM without SHA-3, 4.9–9.3% slower on the V3 from 1,200 B, which
the maintainer approved.

So only ML-KEM-768's two encapsulations for other cores left, for 64 roots.
`Encaps::check` now asks `HaveSha3::check_fast`, which the theorems leave
open, so they still cover Apple's path. To reproduce, return `None` from the
`check` methods in `rind/src/low/aarch64/*_vg.rs`, and `HaveSve2::check` for
SVE2 alone.

`UNUSED` in `admin/import-vg-models` drops 38 modules no kept proof mentions,
and with them 38 only they reach.

| Tracked Lean sources | Modules before → after | Lines before → after |
|---|---:|---:|
| `VerifiedGarbage/` | 3,360 → 3,251 | 1,047,791 → 1,030,344 |
| `VgOwned/` | 17 → 46 | 1,323 → 2,249 |

By Slice 5's procedure, `.olean` files go from 575,418,960 to 569,447,536
bytes. The crate tarball goes from 5,405,373 to 5,393,461 bytes.

### Slice 8

All 64 assembly roots and the Rust stay as they were. A module stayed
before if a module that stays imported it, even where only a declaration
nothing uses named it. `admin/vg-unused.toml` now lists those modules and
declarations, found by walking what the compiled terms of every kept proof
mention. The importer cuts them, gives their clients the imports they passed
on, and fails on an entry that matches nothing. A missing piece fails the
build. This replaces Slice 7's import edits for each client.

VG's own axiom audit (`TCB/AuditRecords`), `TaintCT` and `LitHidden` go too.
Nothing kept ran them, and with them go nine pins of `admin/tcb-allowlist`
and the exception that let a file of VG's register initializers.

| Tracked Lean sources | Modules before → after | Lines before → after |
|---|---:|---:|
| `VerifiedGarbage/` | 3,251 → 2,860 | 1,030,343 → 893,375 |
| `VgOwned/` | 46 → 42 | 2,249 → 1,959 |

By Slice 5's procedure, `.olean` files go from 569,447,536 to 495,885,608
bytes. The crate does not change.

### Slice 9

The x86_64 rows without AVX-512, as the change in elapsed time of rind's
fallback relative to native dispatch, from paired pinned Swole samples on a
Ryzen 5 7535HS (Zen 3+: AVX2, ADX and VAES) at `227763bd6b`. Each range is
the 95% interval of the median of 40–60 pairs over six runs, and one over
several sizes runs from the lowest to the highest. Breakpoint counts
confirmed that each row calls its VG routine natively and not in the
fallback build. The medians of an identical copy of the native build stayed
within 0.5%, or 1.6% on P-384 key generation, signing and loading.

This is one CPU, and the intervals leave out code layout: relinking alone
moved P-256 key generation and signing, which call no VG here, by about 7%.
So P-256 ECDSA verify, near 18%, is weak evidence for either side of the 20%
bar on its own.

| Routine | Row | Fallback time change |
|---|---|---:|
| `vg_ecdh_p256_adx` | P-256 stored ECDH | 8.32–9.00% |
| `vg_ecdsa_p256_verify_adx` | P-256 ECDSA verify | 17.61–18.45% |
| `vg_ec_p384_public_key_avx2` | P-384 key generation / sign | 101.28–103.04% / 73.22–75.26% |
| `vg_ecdsa_p384_verify_avx2` | P-384 ECDSA verify | 48.87–49.96% |
| `vg_rsa_public_precompute_adx` | RSA-2048 SPKI load / PKCS#1 verify | 89.01–90.55% / 7.90–8.46% |
| `vg_aes_ctr_vaes` | AES-CTR, 1,200 B–16 KB | 38.26–112.04% |
| `vg_chacha20_init`, `vg_chacha20_apply_avx2` | ChaCha20, 1,200 B–16 KB | 34.33–79.05% |
| `vg_poly1305_update_avx2` | ChaCha20-Poly1305 sealer, 1,350 B / 16 KB pieces | 10.71–11.37% / 30.75–31.38% |
| `vg_mlkem768_check_ek_avx2`, `vg_mlkem768_encaps_avx2` | ML-KEM-768 encapsulation | 31.76–33.21% |
| `vg_mlkem768_encaps_h_avx2` | ML-KEM-768 encapsulation to a key pair's own public key | **−55.20 to −54.81%** |

The two pairs of routines in one line were only switched together. No
published row times the last line: it needs a benchmark that calls
`pair.public_key().encapsulate()`. A key pair rind generated already holds
its decoded key and matrix, which the fallback can reuse and VG's routine,
taking the encoded key, cannot. That is the likely cause, not a profiled
one. Ignoring the stored hash instead, so that VG's other encapsulation
runs, takes 20.21–21.67% longer than today.

`VG_MIN_BLOCKS` in `rind/src/low/x86_64/aes_ctr.rs` is 16, the measured
switch point on this CPU. At `0d729d531`, timed at every count from 2 to 32
blocks a call and at 39, 47 and 63, the fallback is faster at every count
from 2 to 15 and VG's routine at 16. For AES-128 and AES-256, VG takes 9–67%
longer than the fallback at 4 to 15 blocks, in both AES-CTR and the AES-GCM
sealer. The fallback also wins at a few counts from 21 to 31 that leave a
long remainder modulo 8, by up to 20%. Of 4, 8, 16 and 24, 16 loses the least
time over all sizes but for the AES-256 sealer, where 24 is about as good. No
published AES-CTR row is 4 to 15 blocks. This run covered only one CPU.
The measurements in #2822 also cover Arrow Lake and Zen 5.

This CPU cannot reach the other 30 of the 42 x86_64 roots. To reproduce,
use the edits listed after the Ryzen 9 9950X table, and return `None` from
the sealer's Poly1305 VG check alone for its row. Lower `VG_MIN_BLOCKS` in
the native build to time VG at 2 to 15 blocks, which otherwise take the
fallback.

### Slice 11

The routines for x86_64 CPUs with fewer features, as the change in elapsed
time of rind's fallback relative to VG's routine, on the Ryzen 5 7535HS of
Slice 9 at `48138812f7`. `RIND_CPU_DISABLE_*` denied the features the weekly
benchmark's tiers deny, in a release build with `--cfg rind_cpu_disable`, so
this is a Zen 3+ core on older code paths and not an older CPU.

One binary ran both sides, with a temporary variable that turned the VG
checks off, so code layout is the same in both. Each figure is the median of
54 pairs over three runs pinned to one core, with its 95% interval.
Breakpoints confirmed that each row calls the routine named with VG on, and no
VG routine with it off. A second run with VG on stayed within 0.4%.

| Routine | Row | Tier | Fallback time change |
|---|---|---|---:|
| `vg_ec_p384_public_key` | P-384 key generation | no ADX | 34.59% (33.80–34.86%) |
| | | no AVX2 | 34.09% (33.09–34.71%) |
| | | no AVX | 34.38% (34.01–34.87%) |
| | | SSE2 | 34.13% (33.88–34.58%) |
| | P-384 PKCS#8 load | no ADX | 33.22% (32.68–33.57%) |
| | | no AVX2 | 33.71% (33.07–34.28%) |
| | | no AVX | 33.10% (32.46–33.73%) |
| | | SSE2 | 33.74% (32.89–34.34%) |
| | P-384 ECDSA sign | no ADX | 27.01% (26.49–27.75%) |
| | | no AVX2 | 27.13% (26.64–27.49%) |
| | | no AVX | 26.71% (26.28–27.24%) |
| | | SSE2 | 26.88% (26.69–27.14%) |
| | P-384 ECDH | no ADX | 5.53% (5.35–5.80%) |
| | | no AVX2 | 5.52% (4.88–5.92%) |
| | | no AVX | 5.45% (5.12–5.84%) |
| | | SSE2 | 5.36% (5.06–5.76%) |
| `vg_mlkem768_check_ek`, `vg_mlkem768_encaps_avx` | ML-KEM-768 encapsulation | no AVX2 | 10.56% (10.01–10.99%) |
| `vg_mlkem768_check_ek`, `vg_mlkem768_encaps` | ML-KEM-768 encapsulation | no AVX | 8.69% (8.38–8.93%) |
| | | no AES-NI | 8.64% (8.30–9.09%) |
| | | SSE2 | 8.66% (8.32–9.13%) |

`vg_ec_p384_public_key` clears the 20% bar on three rows and stays. The three
ML-KEM-768 routines miss it, so this slice drops them, with the 10 helpers only
they reached, and CPUs without AVX2 run rind's own encapsulation.

### Slice 12

The two P-256 routines without AVX-512, as the change in elapsed time of
rind's fallback relative to VG's routine, on an Intel Core Ultra 9 275HX at
`48138812f7`. It has no AVX-512 and two kinds of core, so each was timed. The
method is Slice 11's: one binary, paired and pinned, with breakpoints
confirming each row calls its routine with VG on and not with it off. Each
range covers three runs, and a second run with VG on stayed within 0.51%.

| Routine | Row | Performance core | Efficiency core |
|---|---|---:|---:|
| `vg_ec_p256_public_key_adx` | P-256 key generation | 96.58–98.41% | 111.45–112.10% |
| | P-256 ECDSA key generation | 91.70–92.65% | 106.12–106.72% |
| | P-256 ECDSA sign | 71.62–72.37% | 82.13–82.58% |
| `vg_ecdsa_p256_verify_adx` | P-256 ECDSA verify | 20.88–21.18% | 32.34–32.57% |
| | P-256 ECDSA verify, DER | 20.73–21.13% | 32.05–32.52% |

Key generation stays. Verify clears the 20% bar here and misses it on the
Ryzen 5 7535HS: 17.61–18.45% in Slice 9, and 17.0–17.2% with Slice 11's
method. The bar doesn't say how to weigh two CPUs that disagree. Every
routine dropped after timing on two CPUs missed it on both, so verify stays.

### Historical prehashed-key ML-KEM-768 encapsulation on Zen 5

ML-KEM-768 encapsulation to a key pair's own public key
(`pair.public_key().encapsulate()`, which holds `H(ek)` from key generation
and no published row times), as the change in elapsed time of head relative
to base across six paired Swole runs pinned to CPU 0 (a Zen 5 core, governor
`performance`) on an AMD Ryzen AI 9 HX 470 (Zen 5, family 1Ah model 24h
stepping 0; AVX-512 F/BW/VL/IFMA/VAES/VPCLMULQDQ, no AVX-512 FP16) at
`86a989e54d`. Hardware counters (`instructions:u`, `cycles:u`) and `gdb`
breakpoint counts on the release benchmark binary confirmed that every
configuration dispatched only to its intended symbols.

| Base → head (`pair.public_key().encapsulate()`) | Median change | Run medians (6 runs) | Median 95% CI | Base → head |
|---|---:|---:|---:|---:|
| Identical-build control (`vg_mlkem768_encaps_h_avx512` → same) | −0.33% | −2.89% to +1.08% | −1.30% to +0.52% | 2.89 → 2.87 µs |
| `vg_mlkem768_encaps_h_avx512` → `vg_mlkem768_encaps_avx512` (`h = None`) | +24.62% | +24.23% to +31.18% | +22.77% to +26.05% | 2.88 → 3.61 µs |
| `vg_mlkem768_encaps_h_avx512` → rind fallback (`Encaps::check = None`, VG keygen) | +135.81% | +133.67% to +139.15% | +129.53% to +141.09% | 2.97 → 7.02 µs |
| `vg_mlkem768_encaps_h_avx512` → rind fallback (`Encaps` and `KeyPair` = `None`, rind keygen) | **−42.67%** | −46.12% to −41.89% | −43.06% to −42.29% | 2.86 → 1.62 µs |
| `vg_mlkem768_encaps_h_avx2` → rind fallback (AVX-512 VL Keccak on) | **−61.89%** | −62.16% to −61.45% | −62.21% to −61.65% | 4.20 → 1.61 µs |
| `vg_mlkem768_encaps_h_avx2` → rind fallback (AVX-512 VL Keccak off) | **−55.58%** | −55.97% to −55.44% | −56.17% to −55.22% | 4.30 → 1.89 µs |

In the identical-build control, the two companion rows stayed within noise
(`mlkem768_encaps::rind` −0.28%, −0.53% to +0.79%; an unchanged
`aws_lc_rs` pre-parsed encapsulation row −0.20%, −0.75% to +0.25%). Across
all five active comparisons, the unchanged `aws_lc_rs` control stayed
between −0.27% and +0.21% median (run medians −2.06% to +0.57%), and
`mlkem768_encaps::rind` stayed at −0.53% (−1.68% to +0.29%) under `h = None`
where it is unaffected. On the published decode-and-encapsulate row
(`mlkem768_encaps::rind`), VG's encapsulation still won by +85.31% (+83.03%
to +92.86%) and +82.75% (+82.28% to +83.10%) on AVX-512, and by +28.60%
(+27.16% to +29.09%) and +28.03% (+25.33% to +28.26%) on AVX2.

What the counters and breakpoints show for the two routines:

- `vg_mlkem768_encaps_avx512`, which hashes `ek` again, takes 24.62% longer
  than `vg_mlkem768_encaps_h_avx512` (35.2k → 49.0k user instructions, 14.4k →
  19.7k cycles, 0 heap allocations). At the measured commit, AVX-512 kept VG key generation
  (`KeyPair::check` is `Some`), a generated key pair holds `decoded = None`,
  so disabling `Encaps::check` alone forces `Decoded::new` and
  `EncapKey::new` to re-decode `t_hat`, re-sample the 3×3 matrix `A^` and
  re-hash `ek` on every call (35.1k → 125.4k instructions, 14.8k → 36.7k
  cycles, 0 → 2 heap allocations, +135.81%). Rind's fallback beats
  `vg_mlkem768_encaps_h_avx512` (−42.67%; 35.1k → 29.3k instructions, 14.4k
  → 8.2k cycles) only when VG key generation is also disabled so rind keygen
  pre-decodes the key. The ~50% key-generation and decapsulation wins cited
  here are the Ryzen 9 9950X results in the table above, not measurements from
  this HX 470. Those two operations were not timed on the HX 470, so this
  encapsulation-only comparison does not replace the joint measurement.
- At the measured commit, `vg_mlkem768_encaps_h_avx2` on the simulated
  AVX2 tier re-sampled from the encoded key and lost by −55.58% when
  `HaveAvx512Vl` was disabled so rind's `sample_poly_cbd` ran its 4-way AVX2
  Keccak (84.1k → 36.9k instructions, 21.8k → 10.2k cycles), and by −61.89%
  with `HaveAvx512Vl` left enabled (8-way AVX-512 Keccak, `permute8`, matching
  the `avx2-vl` tier without AVX-512 BW; 84.2k → 29.3k instructions, 21.7k →
  8.2k cycles). Slice 10 subsequently removed this routine.

This historical comparison is one Zen 5 CPU. Disabling AVX-512 on Zen 5
simulates the AVX2 tier on an AMD Zen 5 microarchitecture rather than timing
hardware without AVX-512 or an Intel core. The AVX2-tier rows corroborate
Slice 10's removal. They do not settle a future AVX-512 decision by themselves.

To reproduce at `86a989e54d`, add a temporary benchmark module in
`rind-bench/benches/mlkem.rs` calling `pair.public_key().encapsulate()` on a
`DecapsulationKey::<MlKem768>::generate()` setup (plus an unchanged
`aws_lc_rs` pre-parsed encapsulation row), build a detached base commit for
each base configuration via `git commit-tree`, and run six paired
`taskset -c 0 swole bench <base> --benchmarks <list> -- -p rind-bench
--bench mlkem` runs for each temporary edit in
`rind/src/low/x86_64/mlkem768_vg.rs` (and `cpu.rs` for the last row):

1. `h = None` in `Encaps::encaps` (`vg_mlkem768_encaps_avx512`).
2. `Encaps::check() -> None`, keeping `KeyPair::check()` (rind fallback with
   `decoded = None`).
3. Both `Encaps::check() -> None` and `KeyPair::check() -> None` (rind
   fallback with pre-decoded key).
4. Base with `HaveAvx512ForVgMlKem::check()` replaced by `None` in
   `Width::all` and `KeyPair::check` (`vg_mlkem768_encaps_h_avx2`), against
   head from (3).
5. Both base and head of (4) with `HaveAvx512Vl::check() -> None` in
   `rind/src/low/x86_64/cpu.rs` (pure AVX2 Keccak fallback).
