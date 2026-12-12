# [L] x86_64 ISA models are hardened via edge-case cosimulation and HOL Light cross-checking

## Goal

`admin/prove` hardens `RindIsa/X86_64` and vendored `VerifiedGarbage/TCB/X86_64` beyond random cosimulation through two standing checks: (1) adversarial edge-case cosimulation in `proofs/verified-garbage/Cosim/` covering systematic boundary operands, flag-corner matrices, 32-bit upper-half zero-extension, AVX/AVX-512 upper-lane zeroing and opmask/zero-masking semantics, and overlapping/unaligned memory accesses against real x86_64 CPUs and Intel SDE; and (2) an automated cross-model equivalence check comparing `RindIsa/X86_64` against s2n-bignum's human-audited HOL Light x86 semantics for every instruction both models decode, catching any semantic divergence loudly.

## Plan

Decided 2026-12-11 (maintainer, `/quest-plan`): ✅ combine adversarial edge-case cosimulation in `Cosim/` with cross-checking `RindIsa/X86_64` against s2n-bignum's HOL Light x86 semantics for shared instructions (rejected: edge-case cosimulation only; HOL Light cross-check only). Unlike AArch64 (which has Arm's official machine-readable ASL via [sail-lean-aarch64](/quest/m2/tcb/sail-lean-aarch64.md)), x86_64 has no official ASL spec, and random cosimulation alone can miss rare flag/masking/aliasing bugs in LLM-written VG instruction models.

- **Adversarial edge-case cosimulation (`proofs/verified-garbage/Cosim/X86_64.lean`, `Cosim/RindX86_64.lean`):**
  - Extend `vg-cosim` with deterministic corner-case generators run alongside random inputs on every modeled x86_64 instruction:
    - integer boundary pool (`0`, `1`, `2`, `0x7f..f`, `0x80..0`, `0xff..e`, `0xff..f`, single-bit shifts, carry-in `CF ∈ {0,1}` and `OF ∈ {0,1}` combinations for `adc`/`sbb`/`adcx`/`adox`/`add`/`sub`/`cmp`/`imul`/`mulx`/`shl`/`shr`/`sar`/`shrd`/`rorx`);
    - 32-bit destination register writes starting from nonzero upper 32 bits (verifying architectural zero-extension);
    - VEX/EVEX vector instructions starting from nonzero upper YMM/ZMM lanes (verifying zeroing vs preservation) and all masking modes (zeroing vs merging opmasks `k0`..`k7`, including `k = 0`, single-lane, and all-ones masks);
    - memory instructions with unaligned addresses, overlapping source/destination registers (such as `dst = base` or `src = dst`), and negative/boundary displacements.
  - Keep `admin/prove vg` within its existing CI time budget by capping the deterministic matrix per instruction class and reporting per-instruction edge-case coverage.
- **Cross-model equivalence against s2n-bignum's HOL Light x86 model:**
  - Identify every x86_64 instruction form decoded by both `thirdparty/s2n-bignum/x86/proofs/` (upstream HOL Light semantics, excluding rind-only fork additions) and `VerifiedGarbage/TCB/X86_64` + `RindIsa/X86_64`.
  - Add a checker under `admin/` (wired into `admin/prove`) that extracts the shared instruction encodings and evaluates/checks both models on the full deterministic corner-case matrix (or proves bit-exact equivalence via `bv_decide` where a Lean translation of the HOL Light clause is feasible), failing on any register, flag, or memory discrepancy (accounting explicitly for documented undefined flags such as `OF`/`CF` after shifts or `imul`).
  - Document the grounded vs cosimulated x86_64 instruction coverage in `proofs/README.md`'s TCB & Axiom Ledger.

## Related

- [Ground RindIsa AArch64 instruction semantics against Arm ASL via sail-lean](/quest/m2/tcb/sail-lean-aarch64.md) - sibling AArch64 ISA grounding quest
- [pyca/verified-garbage's proofs are vendored and checked by rind](/quest/m1/vg-proofs/README.md) - checks VG's proofs over these ISA models
