# [M] X-Wing is proven on x86_64 and aarch64 with SHA3 instructions

## Goal

The three X-Wing rows for key generation, encapsulation, and decapsulation earn their verification marks on x86_64 and on aarch64 cores with SHA3 instructions.

## Plan

- Instantiate the X-Wing construction theorem per operation. On aarch64 cores with SHA3 instructions, encapsulation uses verified-garbage (VG). On x86_64 trace the per-key VG choice and its fallback to rind's arithmetic when the sampler reaches VG's bound. A benchmark that generates its key outside the timer still needs a valid cached-key invariant.
- Match the SHA3-256, SHAKE256 and X25519 contracts to each route, including the distinction between the base-point routine used in key generation and the ladder used with a peer share. Carry the underlying proofs' sampling, CPU and object-code restrictions through to the coverage description. rind's own ML-KEM samplers already hold without `Halts` ([kixel-ai/rind#1740](https://github.com/kixel-ai/rind/pull/1740), `proofs/Rind/X86_64/MlKemSample.lean`), as the aarch64 `!sha3` tier composes them in `proofs/Rind/Aarch64/XWingNoSha3.lean`.
- Pin concrete theorems in both axiom ledgers. The entry points timed in `rind-bench/benches/xwing.rs` include generating the cached public key in `xwing-keygen`, parsing it again in `xwing-encaps`, and parsing the input ciphertext in `xwing-decaps`. Tie each `benchmarks/verified.toml` entry to the whole timed path, update the proof documentation and regenerate the report with `admin/bench-report render`. These rows measure `rind::kem::XWing`. TLS's `X25519MLKEM768` uses its own share and secret concatenation.

## Related

- [mlkem-halts-glue](/quest/m1/tls-pq-proofs/mlkem-halts-glue.md) - removes `Halts` from the VG ML-KEM glue used on x86_64 and aarch64+SHA3
