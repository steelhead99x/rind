module
public import Rind.Portable.MlKemApi
@[expose] public section
open Aeneas Aeneas.Std Result Spec.MLKEM rind.portable.mlkem

namespace rind.portable.MlKemApi

/-! The shared API proof splits on each CPU probe. The portable translation
always returns `none`, including at rank three, which discharges the CPU
checks and the condition encapsulation key parsing still places on VG's
dispatch, the only one the API's statements keep. -/

/-- Every portable parameter set uses rind's own arithmetic in both directions. -/
theorem portable_dispatch (ps : ParameterSet) :
    MlKemLayout.Simd ∧ VgKeyPairChecks ps ∧ MlKemKem.VgEncapsChecks ps ∧
    mid.mlkem.vg_key_pair (base ps) = ok none ∧ mid.mlkem.vg_encaps (base ps) = ok none := by
  have hkp : ∀ p, mid.mlkem.vg_key_pair (base p) = ok none := by
    intro p
    unfold mid.mlkem.vg_key_pair
    simp only [(base_set _).K, bind_ok]
    cases p <;> rfl
  have hek : MlKemKem.NoVgEncaps ps := fun _ => rfl
  exact ⟨trivial, fun _ => ⟨none, hkp _⟩, hek.checks, hkp ps,
    MlKemKem.vg_encaps_none ps hek _ (base_set ps)⟩

end rind.portable.MlKemApi
