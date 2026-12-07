import AvxIfma.Exchange

/-!
# What the AVX-IFMA proofs rest on

`exchange_verified` rests on Lean's standard axioms alone, and takes VG's
theorem of its own exchange as a hypothesis: `lake build AvxIfma`, which
`admin/prove vg` runs, fails if a `sorry` or another axiom enters it.
-/

/--
info: 'AvxIfma.exchange_verified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AvxIfma.exchange_verified
