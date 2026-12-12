# [S] admin/spec-tests covers RFC 6979

## Goal

`admin/spec-tests` and `proofs/Rind/SpecTest/Server.lean` test rind's Lean specification for RFC 6979 (ECDSA deterministic nonces, extended to multi-block PRF output for P-521 as well as P-256 and P-384) against its published test vectors and randomized cross-checks against `rind`, removing the RFC 6979 exception from `proofs/README.md`'s TCB & Axiom Ledger.

## Plan

Rescoped 2026-12-11 (maintainer, `/quest-plan`): ✅ narrow this quest from four RFCs to RFC 6979 only because [remove-niche-protocols](/quest/m0/slim-down/remove-niche-protocols.md) removes RFC 9381 (ECVRF), RFC 9497 (OPRF/VOPRF), and RFC 9591 (FROST) and their Lean specifications from `rind`.

- **Expose complete executable RFC 6979 spec endpoint in `proofs/Rind/SpecTest/`:**
  - `proofs/Rind/Rfc6979.lean` currently emits a single PRF block per candidate, which cannot supply the 521 bits needed for P-521 over SHA-512. Extend `Rfc6979.lean` to accumulate multiple PRF blocks per RFC 6979 section 3.2(h) (preserving existing single-block equivalence lemmas for P-256 and P-384) so all three NIST curves' RFC 6979 vectors run, or explicitly narrow and document any unmodeled curve as a ledger exception if out of scope for the proof.
- **Wire vectors and randomized checks in `admin/spec-tests`:** Run the official RFC 6979 vectors already synced under `rind/`'s vector tree through `spec-server`, plus randomized differential cases against `rind`, failing on any mismatch.
- **Update ledger and CI:** Update `proofs/README.md`'s TCB table so every transliterated spec in `proofs/` is backed by `admin/spec-tests`, and confirm `admin/prove spec-tests` stays well within `prove.yml`'s time budget.

## Related

- [Compiled Lean spec-server runs as a differential fuzzer oracle](/quest/m2/confidence/lean-spec-fuzzer.md) - reuses `Server.lean`'s handlers as a fuzzing oracle
