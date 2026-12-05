# [S] rind's CNSA 2.0 post-quantum algorithms are proven and fast, and the maintainer announces it

## Goal

ML-KEM-1024 and ML-DSA-87, CNSA 2.0's key-establishment and signature algorithms, hold `benchmarks/verified.toml`'s strict ✓ on the hot tiers of x86_64 and aarch64. They are at least as fast as aws-lc-rs on every host in the report. rind-rustls already offers TLS 1.3's pure `MLKEM1024` group, CNSA 2.0's own choice. The maintainer has a stub and the numbers for a blog post, and gets asked to write it.

Non-goals: LMS/HSS and XMSS (CNSA 2.0's firmware-signing algorithms, which rind doesn't implement); ML-KEM-512/768, ML-DSA-44/65, X-Wing and SLH-DSA beyond what the required quests prove anyway; armv7 and the other cold tiers; FIPS validation; drafting the post's prose.

## Plan

Planned with the maintainer on 2026-12-03 (/quest-plan), after NSA advisory PP-26-4956 (2026-12-02, "Immediate Actions to Push Toward Post-Quantum") told National Security System owners and vendors to move to CNSA 2.0 now: TLS 1.3 with post-quantum or hybrid key exchange, PQC certificates, and quantum-resistant firmware signatures. The maintainer asked to be told once rind's post-quantum algorithms are optimized and formally verified, so they can write a post on the back of the news.

- Scope ✅ ML-KEM-1024 and ML-DSA-87 proven end to end (rejected: all of CNSA 2.0 including LMS/XMSS, which only firmware signing needs and rind's consumers don't do; every post-quantum set rind ships, which delays the post; dropping the plan, since the 2026-12-02 m1 plan covers only the KEMs).
- Speed was already met at planning time. rind led aws-lc-rs on every measured host for ML-KEM-1024 (decapsulation 5–17 µs against 10–42 µs across the report's hosts) and for ML-DSA-65 (signing 56 µs against 99 µs on `nixos`). The report had no ML-DSA-87 rows.
- TLS ✅ pure ML-KEM-1024, which CNSA 2.0 specifies and rind-rustls already offers as `kx_group::MLKEM1024` (rejected: also requiring [the `SecP384r1MLKEM1024` hybrid](/quest/m2/adoption/rustls-p384-mlkem1024.md), which waits on [rustls#3493](https://github.com/rustls/rustls/pull/3493) and a rustls 0.24 release, and so shouldn't hold the post. Also rejected: offering it upstream). The hybrid quest is tracked on its own in m2.
- The gap is the proofs. No ML-KEM or ML-DSA operation held the ✓ on any tier. They come from ML-DSA's proof quest, which [kixel-ai/rind#1521](https://github.com/kixel-ai/rind/pull/1521) finished, proving all three ML-DSA sets on AVX2 and NEON, and the required [ML-KEM-512 and ML-KEM-1024](/quest/m4/verified/mlkem-512-1024.md) proves ML-KEM-1024 on AVX2, AVX-512 and aarch64 on top of ML-KEM-768's construction proof.
- When this quest unblocks:
  1. Check that the ✓ rows for `mlkem1024-*` and `mldsa87-*` exist in `benchmarks/verified.toml` on x86_64 and aarch64. Register `mldsa87-keygen`, `mldsa87-sign` and `mldsa87-verify` in `admin/bench-report`, and badge them in `benchmarks/verified.toml`, if the ML-DSA quest has not.
  2. Refresh the report rows for both algorithms on every host, and confirm rind is at least as fast as aws-lc-rs. File any gap as an m2 speed quest; that quest doesn't hold this one unless the maintainer says so.
  3. Put a stub for the post in this quest's PR: headings and bullet notes only, never drafted prose. Cover what the advisory asks; what rind ships for it; which proofs cover what, with links to the proof files and to `ALGORITHMS.md`; the speed table against aws-lc-rs, OpenSSL and libcrux; what's still unproven (cold tiers and the trust base); and how to try it (rind-rustls's `MLKEM1024` group, and the ML-DSA-87 API).
  4. Then ask the maintainer, through `## Waiting`, to write and publish the post. Delete this quest once they have.

## Required

- [ML-KEM-512 and ML-KEM-1024 are proven](/quest/m4/verified/mlkem-512-1024.md) - ML-KEM-1024's ✓ on x86_64 and aarch64
