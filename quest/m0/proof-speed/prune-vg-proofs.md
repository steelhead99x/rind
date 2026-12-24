# [L] Prune vendored VG proofs to owned high-win routines

## Goal

`rind` stops blindly mirroring `pyca/verified-garbage`'s 4,015-file transitive `Artifacts.*` closure: `proofs/verified-garbage/` holds only VG's `TCB/` ISA models (`X86_64`, `AArch64`), the specific high-benchmark-win VG routines `rind` keeps (pruning routines whose non-VG `s2n-bignum`/`aws-lc`/`BoringSSL`/`mlkem-native` fallback is within the 3% threshold decided below), and their minimal pruned, kernel-checked Lean proofs owned directly in this repository—completely severing unrelated algorithms (Blowfish, RC4, SM4/SM4-GCM, BrainpoolP256–P512, P-224, Camellia, RC2, FFDH) and unused variants. Unchanged pruned VG modules hit the unified per-module `kernel-replay` cache in [verdict-cache-and-streaming-replay](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) automatically without a second VG-specific cache layer. VG is never trusted as an axiom.

Non-goals: trusting VG as an unverified upstream axiom, dropping VG's `TCB/` ISA models used by `RindIsa`/`ArmPilot`, adding a bespoke VG-only verdict cache that bypasses `admin/kernel-replay.lean`, or leaving unbridged hand-restated VG axioms on kept routines.

## Plan

Slice 3 moved the shared Blowfish, RC4 and RC2 helpers into `VgOwned`, split Brainpool and P-224 from the retained curve modules, and removed the resulting unreachable VG modules. The implementation PR is https://github.com/kixel-ai/rind/pull/2363.

Slice 7 measured every AArch64 row on two cores, dropped the two ML-KEM-768 encapsulations that only non-Apple cores ran, moved the registrations into `VgOwned/Artifacts/` and cut 76 modules no kept proof uses. The implementation PR is https://github.com/kixel-ai/rind/pull/2486.

Slice 8 cut the modules only unused declarations kept, and those declarations. The implementation PR is https://github.com/kixel-ai/rind/pull/2583.

Remaining work. The first two need x86_64 hosts:

- Measure x86_64 without AVX-512, HMAC on AVX-512 FP16 and ML-KEM encapsulation with a prehashed key, and drop what misses 3%.
- Profile the Zen 5 AES-GCM seal variance before changing that path.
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
The spread crosses 3% for each key size. Profile the 16 KB AES-GCM seal
variance on Zen 5 before retiring that routine. Both ChaCha20-Poly1305 operations win at
the larger sizes. No CPU sampling profile was available.

Decided 2026-12-14 (maintainer, `/quest-plan`, superseding the 2026-12-04 raw-mirror and no-drop rulings in [verified](/quest/m2/verified/README.md)): ✅ take ownership of a pruned subset of VG (keep only high-win routines + minimal kernel-checked proofs + `TCB/` ISA models; sever the 4,015-file upstream mirror), rely on the single unified `main`-only per-module Lean verdict cache in [verdict-cache-and-streaming-replay](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) rather than a separate VG cache layer, and apply `AGENTS.md`'s amended <3% simplicity-versus-speed threshold when deciding which VG routines earn their proof and tarball cost (rejected: dropping all 60+ VG assembly routines completely; keeping the full 4,015-file raw mirror behind a `REV` cache; maintaining a second VG-specific verdict cache). Why: VG is AI-generated code and cannot be trusted as an axiom, so we must check its Lean proofs ourselves—but mirroring `VerifiedGarbage.Artifacts.*` pulled 4,015 files / 1.24M LOC / 4.77 GiB of `.olean`+IR (including Blowfish, RC4, 44 SM4 modules, Brainpool, P-224, and 69 FFDH modules) into every strict Lean run, pushing warm `admin/prove lean` past 90 minutes and blocking releases.

- **Benchmark audit derived dynamically from `ROOTS` (`admin/import-vg`, currently 40 x86_64 + 24 aarch64 = 64 roots; the aarch64 half is done):**
  - Measure every VG root in `admin/import-vg`'s `ROOTS` against `rind`'s existing non-VG `s2n-bignum`/`aws-lc`/`BoringSSL`/`mlkem-native` implementation across its dispatched sizes using `swole`.
  - Drop VG routines whose non-VG alternative ties within noise or loses by <3% across dispatched sizes (per the 2026-12-14 decision above), removing their `.byte` files under `rind/src/low/{x86_64,aarch64}/vg/`, dispatch branches, and proof axioms; keep clear material winners (>3%, e.g., AVX-512 IFMA curves/RSA, standout ML-KEM-768 / ChaCha20-Poly1305 / AES-GCM / P-256 / P-384 wins).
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
and 17–20% on the M5. AES-192-GCM without SHA-3 belongs to
[quick-verified-wins](/quest/m1/foundations/quick-verified-wins-and-drop-harmful-vg.md).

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

## Related

- [Cache per-module kernel-replay verdicts via main-only actions/cache](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md) - provides the single unified per-module replay cache covering unchanged VG modules
