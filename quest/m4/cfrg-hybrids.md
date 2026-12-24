# [S] MLKEM768-P256 and MLKEM1024-P384 hybrid KEMs

## Goal

`rind::kem` offers draft-irtf-cfrg-concrete-hybrid-kems's MLKEM768-P256 and MLKEM1024-P384, and `hpke` offers them as the KEMs draft-ietf-hpke-pq registers, `0x0050` and `0x0051`, which the MLS post-quantum ciphersuites `0x0012` to `0x0014` use.

## Plan

From the scope, 2026-11-06.

- Both instantiate the CFRG's CG framework with a SHAKE256 key expansion and a SHA3-256 combiner, as X-Wing does for X25519, over rind's P-256 and P-384 ECDH and ML-KEM. Share the combiner with X-Wing's, in `rind/src/mid/xwing.rs`; no new arithmetic.
- Add both to `hpke` beside its ML-KEM and MLKEM768-X25519 KEMs. IANA's registry already lists `0x0050` and `0x0051`, against draft-ietf-hpke-pq-04; the construction behind them is what this waits for.
- Test against draft-ietf-hpke-pq's Appendix A vectors and the CFRG draft's own (`test-vectors.json` in [its repository](https://github.com/cfrg/draft-irtf-cfrg-concrete-hybrid-kems)). aws-lc-rs has neither KEM, so differential tests run against hpke-rs's libcrux backend, which the `crosschecks_hpke` test target already runs and which has both under its `draft-ietf-hpke-pq` feature (check that it follows the final draft), that repository's Rust `reference-implementation`, or [rozbb/rust-hpke](https://github.com/rozbb/rust-hpke)'s `src/kem/mlkem_nistp.rs` if a release carries it by then, as `AGENTS.md`'s differential-testing rule for algorithms aws-lc-rs lacks allows. ctgrind covers key generation from the seed, the one new secret path, and decapsulation.
- **Verification & TCB:** compose functional-correctness + Rust panic-freedom proofs over existing P-256/P-384/ML-KEM/SHA-3 + X-Wing combiner proofs while minimizing untrusted Lean spec LOC; register `benchmarks/verified.toml` status accurately (no `✓` until any non-upstream spec/shim in the statement closure is grounded or hash-pinned in `HUMAN_REVIEWED_FOUNDATIONS`), and track constant-time proof status under the separate CT badge/column.
- Waits for the draft rather than building against -04 (maintainer, 2026-11-07).

## Waiting

- IRTF CFRG: draft-irtf-cfrg-concrete-hybrid-kems reaches the RFC Editor queue, so its key expansion and combiner are fixed. On 2026-11-09 it is at -04 (dated 2026-07-06), in IRTF state "Waiting for Document Shepherd" with a revised draft needed. Check its [datatracker](https://datatracker.ietf.org/doc/draft-irtf-cfrg-concrete-hybrid-kems/) state.
