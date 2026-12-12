# m1: PQ and TLS proofs, proof trust, and release readiness

## Goal

Prove every hot-tier post-quantum and TLS algorithm (functional correctness and
constant time, HPKE included) under a trustworthy Lean kernel pipeline
(independent external kernels, `.olean` and guard audits, satisfiability
witnesses, and vendored checked VG proofs), publish the CNSA 2.0 announcement,
land the scheduled post-merge CI/cache measurements and externally blocked
release-runner legs moved out of m0, and run the repository's recurring audits.

## Plan

- MoQ coverage finished when MoQ switched in [moq-dev/moq#8250](https://github.com/moq-dev/moq/pull/8250).
- Prioritizes post-quantum proofs (ML-KEM, ML-DSA, X-Wing, HPKE-PQ, and Lean `ConstantTime` for uncovered PQ assembly), hot-tier TLS proofs (x86_64 ChaCha20-Poly1305, RSA signing/verification/key loading, P-521), and proof-trust foundations (`vg-proofs`, `external-lean-kernels`, `olean-tcb-audit`, `hypothesis-witnesses`) directly behind `m0` urgent CI and velocity work.
