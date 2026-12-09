# [M] admin/spec-tests covers RFC 6979, RFC 9381, RFC 9497, and RFC 9591

## Goal

`admin/spec-tests` and `proofs/Rind/SpecTest/Server.lean` test rind's Lean specifications for RFC 6979 (ECDSA deterministic nonces, extended to multi-block PRF output for P-521 as well as P-256 and P-384), RFC 9381 (both Edwards25519 and P-256 ECVRF), RFC 9497 (OPRF and VOPRF), and RFC 9591 (FROST) against their published test vectors and randomized cross-checks against `rind`, removing the four-RFC exception from `proofs/README.md`'s TCB & Axiom Ledger.

## Plan

Decided 2026-12-07 (maintainer, `/quest-plan`): ✅ add executable Lean spec-tests for the four remaining untested RFC specifications (`proofs/README.md` TCB table row for transliterated specs) as an independently landable quest beside wiring `spec-server` into fuzzing (rejected: leaving the four RFC specs vector-untested in Lean; dropping).

- **Expose complete executable spec endpoints in `proofs/Rind/SpecTest/`:**
  - **RFC 6979:** `proofs/Rind/Rfc6979.lean` currently emits a single PRF block per candidate, which cannot supply the 521 bits needed for P-521 over SHA-512. Extend `Rfc6979.lean` to accumulate multiple PRF blocks per RFC 6979 section 3.2(h) (preserving existing single-block equivalence lemmas for P-256 and P-384) so all three NIST curves' RFC 6979 vectors run, or explicitly narrow and document any unmodeled curve as a ledger exception if out of scope for the proof.
  - **RFC 9381:** Expose both `proofs/Rind/Vrf.lean` (Edwards25519) and `proofs/Rind/X86_64/VrfP256.lean` (P-256, moving/sharing its pure spec cleanly if needed) so both ECVRF suites' published vectors are checked.
  - **RFC 9497 & RFC 9591:** Expose `proofs/Rind/Oprf.lean` / `proofs/Rind/OprfSuites.lean` and `proofs/Rind/Frost.lean` via executable twins in `SpecTest/` and handlers in `Server.lean` without adding axioms or `unsafe` to proven modules.
- **Wire vectors and randomized checks in `admin/spec-tests`:** Run the official RFC 6979, RFC 9381, RFC 9497, and RFC 9591 vectors already synced under `rind/`'s vector tree through `spec-server`, plus randomized differential cases against `rind`, failing on any mismatch.
- **Update ledger and CI:** Update `proofs/README.md`'s TCB table so every transliterated spec in `proofs/` is backed by `admin/spec-tests`, and confirm `admin/prove spec-tests` stays well within `prove.yml`'s time budget.

## Related

- [Compiled Lean spec-server runs as a differential fuzzer oracle](/quest/m2/confidence/lean-spec-fuzzer.md) - reuses `Server.lean`'s handlers, including these four RFCs, as a fuzzing oracle
- [Regroup spec-tests](/quest/m2/confidence/spec-tests-regroup.md) - shares `admin/spec-tests` harness structure
