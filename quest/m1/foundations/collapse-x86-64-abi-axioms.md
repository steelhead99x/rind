# [S] Collapse x86_64 per-family ABI axioms to one per audited ISA

## Goal

Collapse the per-family x86_64 ABI axioms (`sysv_x86_64_call.*` in `proofs/Rind/X86_64/Abi/<Family>.lean`) into **one** audited Kraken axiom (`sysv_x86_64_call.kraken`) plus **one** quarantined ungrounded x86_64 axiom (`sysv_x86_64_call.ungrounded`) for AVX-512/VAES/IFMA families until grounded, shrinking the maintainer's x86_64 ABI axiom signing surface to 1–2 axioms.

Non-goals: collapsing AArch64 `aapcs64_call.*` axioms (split into [collapse-aarch64-abi-axioms](/quest/m1/foundations/collapse-aarch64-abi-axioms.md)), changing 16-byte `ct_compare_16` assembly, weakening `#check_spec_boundary` satisfiability checks, or merging ungrounded `RindIsa`/VG x86_64 routines into the audited Kraken axiom.

## Plan

Decided 2026-12-24 (maintainer, `/quest-plan` hand-rolled axioms/models audit):
- ✅ Collapse all audited ABI family axioms into one axiom per architecture once their families sit on `CallDesc` and audited ISA semantics (`Sail` on AArch64, `Kraken` on x86_64), keeping only ungrounded x86_64 families separate so they never taint audited `✓` rows (rejected: keeping 42 separate per-family ABI axioms to sign).

- Once [x86-kraken-isa-refinement](/quest/m1/foundations/x86-kraken-isa-refinement.md) moves every Kraken-coverable x86_64 family onto `Kraken.Call` (every other family already targets `SysV` `CallDesc`), collapse every Kraken-grounded family into one single `sysv_x86_64_call.kraken` axiom, and collapse remaining ungrounded `RindIsa`/VG families (AVX-512/VAES/IFMA) into one single `sysv_x86_64_call.ungrounded` axiom so ungrounded ISA semantics never taint audited Kraken `✓` theorems.
- Retire `sysv_x86_64_call.ungrounded` once its remaining instructions are grounded against Kraken or `s2n-bignum`'s `x86.ml`.
- Delete the retired per-family names from `proofs/allowed-axioms.jsonl` and refresh `admin/ledger`.
- Validate with `just prove lean --changed`, `admin/ledger check`, `admin/test-lean-dependencies`, and `just ci`.

## Hosts

- linux - Lean proof checking runs on Linux (`azure-x64` or `azure-arm`)

## Required

- [Ground Lean's x86_64 ISA semantics against AeneasVerif/kraken](/quest/m1/foundations/x86-kraken-isa-refinement.md) - moves Kraken-coverable x86_64 families (Keccak, RSA Montgomery, ML-DSA, SHA-1, VPAES, etc.) onto `Kraken.Call` before collapse so `sysv_x86_64_call.ungrounded` holds only genuinely ungrounded AVX-512/VAES/IFMA families

## Related

- [Collapse AArch64 per-family ABI axioms to one audited Sail axiom](/quest/m1/foundations/collapse-aarch64-abi-axioms.md) - sibling AArch64 ABI collapse running independently of x86_64
- Shrinks the x86-64 ABI axiom surface shown on `/foundations` from 22+ per-family axioms to a single collapsed axiom.
