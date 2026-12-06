# [M] X-Wing is proven on x86_64 and aarch64 with SHA3 instructions

## Goal

The three X-Wing rows for key generation, encapsulation, and decapsulation earn their verification marks on m4's x86_64 tiers and on aarch64 cores with SHA3 instructions.

## Plan

- Instantiate the X-Wing construction theorem per operation. On aarch64 cores with SHA3 instructions, encapsulation uses verified-garbage (VG). On x86_64 trace the per-key VG choice and its fallback to rind's arithmetic when the sampler reaches VG's bound. `proofs/Rind/X86_64/MlKemVg.lean` (`KeyVg`, x86_64 only) and `MlKemVgEncaps.lean` (`EkVg`, which `admin/prove` also writes for aarch64) prove ML-KEM-768's VG paths and fallbacks to instantiate. A benchmark that generates its key outside the timer still needs a valid cached-key invariant.
- Match the SHA3-256, SHAKE256 and X25519 contracts to each route, including the distinction between the base-point routine used in key generation and the ladder used with a peer share. Carry the underlying proofs' sampling, CPU and object-code restrictions through to the coverage description.
- Pin concrete theorems in both axiom ledgers. The entry points timed in `rind-bench/benches/xwing.rs` include generating the cached public key in `xwing-keygen`, parsing it again in `xwing-encaps`, and parsing the input ciphertext in `xwing-decaps`. Tie each `benchmarks/verified.toml` entry to the whole timed path, update the proof documentation and regenerate the report with `admin/bench-report render`. These rows measure `rind::kem::XWing`. TLS's `X25519MLKEM768` uses its own share and secret concatenation.

## Required

- [X-Wing on aarch64 without SHA3 instructions](/quest/m4/verified/xwing-aarch64.md) - supplies the shared public-wrapper theorem to instantiate on the remaining tiers
- [Portable ML-KEM arithmetic](/quest/m4/verified/mlkem-portable.md) - discharges the x86_64 fallback without AVX2
- [AVX-IFMA curve25519](/quest/m4/verified/avx-ifma-curve25519.md) - covers the peer-share ladder where x86_64 runs that variant
