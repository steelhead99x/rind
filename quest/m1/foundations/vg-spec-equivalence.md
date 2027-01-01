# [M] Eliminate VG specifications from top-level Rind theorems

## Goal

No top-level Rind theorem or `benchmarks/verified/` proof depends on `proofs/verified-garbage/VerifiedGarbage/Spec/*` in its statement or trust base: every standard specification is owned as one minimal spec in Rind (grounded in verbatim vendored upstream Lean such as `Rind.SymCrypt.*`, or proven equal to a transliteration of an upstream spec such as Vale FIPS 197), and every VG routine theorem bridges via a Lean proof of spec equivalence.

## Plan

- Inventory every top-level Rind theorem that still reaches a `VerifiedGarbage.Spec.*` definition. No per-routine `*_ffi` axiom is left, so none may remain in a trusted axiom type.
- Replace any remaining direct references to `VerifiedGarbage.Spec.*` in top-level statements with Rind's single canonical spec per algorithm, preferring verbatim vendored upstream Lean specs (`microsoft/SymCrypt`'s `feature/verifiedcrypto` Lean specs for FIPS 202 SHA-3, FIPS 203 ML-KEM, and FIPS 197 AES/AES-GCM CLMUL) over LLM-transliterated non-Lean upstream specs (`Vale`'s FIPS 197) or Rind-owned specs (which carry footnote ⁴ until grounded).
- Prove `VG.Spec.X = Rind.Spec.X` in Lean inside the glue modules so VG's specs drop out of every top-level theorem's TCB completely.
- Verify through the compiled dependency manifest (`benchmarks/lean-proofs.json`) that zero top-level Rind theorem statements or trusted axiom closures reference `VerifiedGarbage.Spec`.

- ✅ [Maintainer](https://github.com/kixel-ai/rind/pull/2169#issuecomment-7787152657) — require VG-free public statements and trusted axiom types. Checked proofs may use VG. Rejected generating canonical FFI contracts here because the shared ABI axioms replace those contracts.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Related

- [Discharge VG's AArch64 ISA out of the TCB via ArmPilot Sail refinement](/quest/m1/foundations/armpilot-discharge-vg.md) - discharges the ISA half on AArch64
- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - discharges the ISA half on x86_64
