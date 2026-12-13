# [L] Prove that RindIsa execution ignores memory outside the regions it accesses

## Goal

Lean proves that changing bytes outside the readable and writable regions of
an x86_64 RindIsa execution preserves its trace, registers and results and
leaves those changed bytes untouched. Use the lemma to remove the code
overlay from the trusted `MulP521.Corresponds` in
[the P-521 transfer](/proofs/Rind/X86_64/MulP521.lean), keeping the inline
contract applicable to memory without the original code image.

## Plan

Decided with the maintainer in [kixel-ai/rind#1812](https://github.com/kixel-ai/rind/pull/1812#issuecomment-7657805603).

- Prove the frame property for `VG.Exec` by lifting the instruction cases
  through program composition. Keep the changed region outside `rd` and
  `wr` throughout execution, including the stack as it grows and shrinks.
  Account for the arbitrary contents of released stack bytes.
- Apply correspondence to the original program with matching HOL and
  RindIsa memories holding the original bytes. Use the lemma in `transfer`
  to restore the caller's bytes and carry the execution back to the real
  state. Preserve the bisimulation and the generated wrapper contract.
- Check the P-521 axiom guards and kernel replay and update the TCB ledger
  to show exactly what remains trusted.
