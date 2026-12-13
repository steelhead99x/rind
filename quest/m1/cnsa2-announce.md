# [S] The maintainer announces that rind's CNSA 2.0 post-quantum algorithms are proven and fast

## Goal

The maintainer writes and publishes a blog post saying that ML-KEM-1024 and ML-DSA-87, CNSA 2.0's key-establishment and signature algorithms, are formally verified and faster than aws-lc-rs in rind, using the stub and numbers below. Delete this quest once the post is out.

Non-goals: LMS/HSS and XMSS (rind doesn't implement them); armv7 and the other cold tiers; FIPS validation; an agent drafting the post's prose.

## Plan

Planned with the maintainer on 2026-12-03 (/quest-plan), after NSA advisory PP-26-4956 (2026-12-02, "Immediate Actions to Push Toward Post-Quantum"). The engineering is done:

- Proofs: [kixel-ai/rind#1521](https://github.com/kixel-ai/rind/pull/1521) (ML-DSA) and [kixel-ai/rind#1569](https://github.com/kixel-ai/rind/pull/1569) (ML-KEM-512 and ML-KEM-1024) prove every `mlkem1024-*` and `mldsa87-*` operation on x86_64 (AVX2, which the AVX-512 tier also runs) and aarch64. [kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740) removed the sampling assumption for ML-KEM-1024. Its key generation and decapsulation earn the strict ✓, as do ML-DSA's operations ([kixel-ai/rind#1741](https://github.com/kixel-ai/rind/pull/1741) and [kixel-ai/rind#1743](https://github.com/kixel-ai/rind/pull/1743)). The saved ML-KEM-1024 encapsulation measurements predate the change to check the modulus before sampling and retain `?`. The post waits for [tls-pq-proofs](/quest/m1/tls-pq-proofs/README.md) to confirm the strict ✓ (maintainer, 2026-12-07, `/quest-plan`; rejected: posting now with the `?` stated).
- TLS: rind-rustls offers pure `kx_group::MLKEM1024`, CNSA 2.0's choice. [The `SecP384r1MLKEM1024` hybrid](/quest/m4/rustls-p384-mlkem1024.md) waits on rustls and doesn't hold the post.
- Speed: rind leads aws-lc-rs on every operation of both algorithms on every host measured, below.

### Numbers

Measured 2026-12-06 on commit f241384df with `admin/bench-report collect --match '^(mlkem1024|mldsa87)-'`, on reserved cores (`nixos`, `desktop`, `fedora`, `mini`) or an idle host (`kixtop`); no run was flagged noisy. rind's time, then aws-lc-rs's, in µs.

| operation | nixos (Zen 3) | desktop (Arrow Lake) | fedora (Zen 5, AVX-512) | kixtop (M4) | mini (M5 Pro) |
|---|---|---|---|---|---|
| ML-KEM-1024 keygen | 13.14 / 13.96 | 9.79 / 11.45 | 6.85 / 15.32 | 9.82 / 10.03 | 9.12 / 9.44 |
| ML-KEM-1024 encaps | 13.18 / 14.81 | 9.78 / 11.99 | 6.75 / 15.88 | 9.55 / 10.99 | 8.98 / 10.20 |
| ML-KEM-1024 decaps | 8.59 / 17.37 | 6.00 / 12.71 | 5.84 / 18.61 | 5.48 / 11.02 | 5.05 / 10.41 |
| ML-DSA-87 keygen | 48.82 / 58.05 | 35.91 / 42.92 | 22.41 / 47.24 | 37.26 / 38.29 | 34.94 / 35.22 |
| ML-DSA-87 sign | 64.48 / 129.59 | 45.35 / 94.81 | 37.35 / 109.53 | 41.23 / 80.78 | 37.92 / 74.69 |
| ML-DSA-87 verify (loaded key) | 9.24 / 51.50 | 6.21 / 39.10 | 6.57 / 43.61 | 5.51 / 33.13 | 5.13 / 30.80 |
| ML-DSA-87 load and verify | 44.46 / 51.49 | 32.00 / 39.64 | 21.16 / 42.30 | 32.88 / 33.21 | 30.55 / 31.07 |

- libcrux and OpenSSL (ML-DSA only) are slower than rind on every row; rerun the command above for every library's times, in each `<host>.json` it writes (`summary` shows only rind's ratio to the fastest).
- `desktop`'s efficiency cores, timed in a pass of their own, show rind ahead of aws-lc-rs on every row too.
- verified-garbage's ML-DSA-87 keygen beats rind's by about 7% on the two Apple hosts (32.59 against 34.94 µs on `mini`), under the report's 10% gap rule.
- rind's loaded `PublicKey` caches its expanded matrix, which aws-lc-rs's parsed key doesn't, so "verify (loaded key)" is where rind gains most; "load and verify" times both from the encoded key.
- The report no longer has Haswell hosts. `ovh-iad` and `ovh-sea` left it in [kixel-ai/rind#1480](https://github.com/kixel-ai/rind/pull/1480), and their last ML-KEM-1024 rows (rind 0.3.2, at [`8656d89b`](https://github.com/kixel-ai/rind/commit/8656d89bd9ade57720e72802fd6096b8b2bcdc82)) showed rind ahead (decapsulation 17.33 against 41.94 µs on `ovh-iad`).

### Post stub

Headings and notes only; the maintainer writes the prose.

- **The news**
  - NSA PP-26-4956 (2026-12-02): NSS owners and vendors move to CNSA 2.0 now.
  - It asks for TLS 1.3 with post-quantum or hybrid key exchange, PQC certificates, and quantum-resistant firmware signing.
- **What rind ships for it**
  - ML-KEM-1024 (FIPS 203) and ML-DSA-87 (FIPS 204), CNSA 2.0's algorithms.
  - TLS 1.3's pure `MLKEM1024` group in rind-rustls; the P-384 hybrid follows once rustls ships it.
  - Not covered: LMS/XMSS firmware signing.
- **What's proven**
  - Lean proofs of the whole API path, key parsing to implicit rejection, against FIPS 203/204 specs: [MlKemApi.lean](https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/MlKemApi.lean), [MlDsaApi.lean](https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/MlDsaApi.lean), [MlDsaKeyPair.lean](https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/MlDsaKeyPair.lean), [MlDsaSignApi.lean](https://github.com/kixel-ai/rind/blob/main/proofs/Rind/X86_64/MlDsaSignApi.lean).
  - Composed with s2n-bignum's and mlkem-native's HOL Light proofs of the assembly, and rind's own for the object code its build emits.
  - Per-tier detail: [ALGORITHMS.md](https://github.com/kixel-ai/rind/blob/main/ALGORITHMS.md), and `benchmarks/verified.toml`'s proof statements.
- **How fast**
  - The table above, against aws-lc-rs, libcrux, and OpenSSL.
  - Headline: ML-DSA-87 signing about 2-3× aws-lc-rs, ML-KEM-1024 decapsulation about 2-3×.
- **What's not proven yet**
  - Cold tiers: ML-DSA on x86_64 without AVX2, armv7, and the portable backend (ML-KEM-1024 on x86_64 without AVX2 is covered by the unified `Simd` proof).
  - Trust base: Aeneas's translation, the hand models of the Params impls and of `ReuseCache`, the AVX-512 intrinsic models, upstream HOL Light theorems taken as axioms. Where a sampling loop never finishes, rind runs forever, as FIPS 203's and FIPS 204's own loops do, with two exceptions: ML-DSA signing stops after its 65535/ℓ attempt limit (above Appendix C's 814) and returns an error, and ML-DSA verification refuses a signature of the wrong length or with an out-of-range `z` before sampling.
- **Try it**
  - rind-rustls: `kx_group::MLKEM1024`.
  - `rind::ml_dsa::KeyPair<MlDsa87>` for signing; rind-signature for the RustCrypto traits.

## Waiting

- Maintainer (action): write and publish the CNSA 2.0 post from the stub and numbers above (no agent drafts its prose), then delete this quest.

## Required

- [TLS 1.3's post-quantum operations earn the strict ✓](/quest/m1/tls-pq-proofs/README.md) - the post claims the strict ✓ these proofs earn

## Related

- [SecP384r1MLKEM1024 hybrid](/quest/m4/rustls-p384-mlkem1024.md) - CNSA 2.0's hybrid TLS group, tracked on its own
