# TLS 1.3's post-quantum operations earn the strict ✓

## Goal

Every post-quantum operation a TLS 1.3 handshake through rind-rustls runs earns `benchmarks/verified.toml`'s strict ✓ on the hot x86_64 tiers (AVX2 and up) and on aarch64, so a handshake's key exchange and certificate signatures are proven end to end. That is ML-KEM-768 and ML-KEM-1024 key generation, encapsulation, and decapsulation, behind the `X25519MLKEM768`, `SECP256R1MLKEM768`, `MLKEM768`, and `MLKEM1024` groups (`rind-rustls/src/kx_group.rs`), and ML-DSA-44, -65, and -87 key generation, one-shot signing, and verification, for certificates. ML-KEM-512 shares their proofs, so it earns the ✓ alongside them.

Non-goals: X-Wing and the CFRG hybrids, which TLS doesn't use; ML-DSA's streaming `Signer` and `Verifier`, which rind-rustls never calls; loading an ML-DSA PKCS#8 key that holds only the expanded form (`from_secret_key`), which runs once at setup and has no report row; and separate proof work for cold tiers: ML-DSA on x86_64 without AVX2, armv7, and the portable backend ([m5](/quest/m5/README.md)). (ML-KEM's `!avx2` rows in `benchmarks/verified.toml` earn the strict ✓ at no extra proof cost through the unified `Simd` proof, so [kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740) and `mlkem-halts-glue` update those marks directly; decided 2026-12-09 when folding deleted `quest/m4/verified/mlkem-portable-halts.md`.) The handshake's classical pieces (RSA verification, ChaCha20-Poly1305) are also out.

## Plan

Planned with the maintainer on 2026-12-07 (`/quest-plan`): ✅ rank these proofs above all non-urgent work by putting them in m1, behind only m0's urgent fixes (rejected: m0, which would put long proofs ahead of the CI and nightly fixes every proof agent depends on; dropping the reprioritization). ✅ TLS's post-quantum path only (rejected: adding the streaming ML-DSA API or X-Wing).

[kixel-ai/rind#1558](https://github.com/kixel-ai/rind/pull/1558) proved the glue around verified-garbage's ML-KEM-768 routines: encapsulation on x86_64 with AVX2 and on aarch64 with the SHA-3 instructions, and key generation and decapsulation with AVX-512. [kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740) removed the sampling-loop assumption from rind's own ML-KEM arithmetic. So the only assumption left in the ML-KEM entries is the one this epic's children remove: that the sampling loops finish in verified-garbage's ML-KEM-768 fallback branches. ML-DSA's entries have none.
