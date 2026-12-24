# [M] Quarantine Rind's proof foundations under proofs/Foundations/

## Goal

Every Rind-authored trusted definition—specifications, Rust hand-models, ungrounded ISA semantics, and axioms—lives under `proofs/Foundations/` (`Specs/`, `RustModels/`, `Isa/`, `Axioms/Audited/`, `Axioms/Unaudited/`), stripped of proof scripts and helper lemmas, and `admin/ledger` fails if any `axiom` declaration appears outside `proofs/Foundations/Axioms/` or outside vendored upstream contracts.

## Plan

- Separate pure trusted definitions from proof scripts in `proofs/Rind/` so an auditor can inspect one small, clean directory instead of ~666 files mixed with proofs (`admin/audit-scope` currently relies on a filename regex to guess what is TCB).
- Partition `proofs/Foundations/` cleanly:
  - `Specs/`: minimal, pure mathematical definitions of RFC/FIPS standards (move all lemmas and proofs back to `proofs/Rind/`).
  - `RustModels/`: remaining hand-written Rust models, `Core.lean`, and SIMD/NEON intrinsic models.
  - `Isa/`: any Rind-authored or ungrounded ISA semantics awaiting refinement or human audit.
  - `Axioms/Audited/` vs `Axioms/Unaudited/`: every Lean `axiom` declaration (including the two ~100-line generic `SysV`/`Aapcs64` calling-convention modules from [generic-abi-descriptor](/quest/m1/foundations/generic-abi-descriptor.md), avoiding churn on the 35 bespoke `*Binding.lean` files scheduled for deletion), split by audited-foundation status.
- Update `proofs/lakefile.toml`, `.github/CODEOWNERS`, `admin/ledger`, `admin/audit-scope`, `admin/lean_foundations.py`, `admin/lean_dependencies.py`, `admin/bench-report`, `admin/hol-axioms`, `admin/hol-axioms-armv7`, `admin/vg-bridges`, `admin/assembly-wrapper-bindings`, and `docs/audit/scope.md` so generated and quoted axioms move cleanly from `proofs/Rind/<Arch>/Generated/` into `proofs/Foundations/Axioms/`, `HUMAN_REVIEWED_FOUNDATIONS` paths stay stable (with any already-signed paths updated cleanly), and the directory boundary is enforced mechanically (zero `axiom` declarations outside `proofs/Foundations/Axioms/` and vendored BAIF contracts, aligning with [axiom-generation](/quest/m2/verified/axiom-generation/README.md)).
- Add a clean audit summary view (exact file list and line counts per category) so `/rigor#foundations` and `docs/audit/scope.md` can explicitly request targeted human audits of `proofs/Foundations/`.

## Related

- [Thin non-SIMD LLM-written Rust hand-models and fuzz remaining models against Rust](/quest/m1/foundations/thin-rust-hand-models.md) - shrinks non-SIMD models in `proofs/Foundations/RustModels/`
- [Retire Rust SIMD intrinsic models and enforce asm-only low SIMD](/quest/m1/foundations/simd-to-asm/README.md) - eliminates SIMD intrinsic and kernel hand-models by moving `low/{x86_64,aarch64}` SIMD Rust to assembly
- [Replace bespoke ABI bindings with one generic calling-convention descriptor per architecture](/quest/m1/foundations/generic-abi-descriptor.md) - collapses 35 bespoke `*Binding.lean` files into two ~100-line generic rules housed under `proofs/Foundations/`
- [Maintainer reviews and hash-pins the post-quarantine wave of tiny specs, generic ABI rules, and reached closures](/quest/m1/foundations/maintainer-review-tiny-foundations.md) - signs off the quarantined foundations once paths stabilize
