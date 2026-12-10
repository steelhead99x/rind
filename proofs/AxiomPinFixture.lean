import Lean
import Rind.Armv7.BvAxioms

/-! `admin/external-kernels --fixtures`'s inputs for its audit of axioms,
each a theorem of `True` from one axiom. Those of `PinFixture.A.pinned` and
of `PinFixture.Open.Shadowed`'s theorems are pinned. The others' stand for
what must not pass for a pin: one commented out, one of a theorem declared
after a pin whose identifier would now name it, one of another axiom with the same short name, one of another module's
axiom with the same full name (`ExternalKernelFixture` has a
`pinnedAssumption` too), and one of `sorryAx`, which no pin admits. No library
builds it, so its axioms are no part of the trust base `admin/ledger` lists;
`admin/prove` compiles it alone. -/

open Lean in
run_meta do
  for n in [`PinFixture.A.shared, `PinFixture.B.shared, `PinFixture.commented, `pinnedAssumption,
      `PinFixture.bv, `PinFixture.guarded, `PinFixture.laterBv, `PinFixture.laterGuarded] do
    addDecl <| .axiomDecl { name := n, levelParams := [], type := mkConst ``True, isUnsafe := false }
  addDecl <| .thmDecl {
    name := `PinFixture.sorried, levelParams := [], type := mkConst ``True
    value := mkApp2 (mkConst (.mkSimple "sorryAx") [.zero]) (mkConst ``True) (mkConst ``true) }

namespace PinFixture.A

theorem pinned : True := shared

/-- info: 'PinFixture.A.pinned' depends on axioms: [shared] -/
#guard_msgs in
#print axioms pinned

end PinFixture.A

namespace PinFixture.B

theorem unpinned : True := shared

end PinFixture.B

theorem PinFixture.onlyCommented : True := PinFixture.commented

/-
/-- info: 'PinFixture.onlyCommented' depends on axioms: [PinFixture.commented] -/
#guard_msgs in
#print axioms PinFixture.onlyCommented
-/

/-- info: 'PinFixture.sorried' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms PinFixture.sorried

theorem PinFixture.sameName : True := pinnedAssumption

/-- info: 'PinFixture.sameName' depends on axioms: [pinnedAssumption] -/
#guard_msgs in
#print axioms PinFixture.sameName

theorem PinFixture.Open.Shadowed.bv : True := PinFixture.bv

theorem PinFixture.Open.Shadowed.guarded : True := PinFixture.guarded

section

open PinFixture.Open

#bv_axioms Shadowed.bv PinFixture.bv

/-- info: 'PinFixture.Open.Shadowed.guarded' depends on axioms: [PinFixture.guarded] -/
#guard_msgs in
#print axioms Shadowed.guarded

end

/-! From here on, the two pins' identifiers name these theorems in their own scope. -/

theorem Shadowed.bv : True := PinFixture.laterBv

theorem Shadowed.guarded : True := PinFixture.laterGuarded
