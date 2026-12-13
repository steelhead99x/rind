module
public import Rind.Aarch64.XWingApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.aarch64.mlkem

namespace rind.aarch64.XWingApi

open MlKemApi (base base_set)

/-- VG never generates or decapsulates a key on aarch64. -/
theorem vgKeyPairNone : mid.mlkem.vg_key_pair (base .ML_KEM_768) = ok none := by
  unfold mid.mlkem.vg_key_pair
  simp only [(base_set _).K, bind_ok]
  rfl

theorem vgKeyPairChecks : MlKemApi.VgKeyPairChecks .ML_KEM_768 := fun _ => ⟨none, vgKeyPairNone⟩

/-- VG checks the modulus and encapsulates exactly on cores with SHA3.
The probe is the same one the SHA-3 sponge needs. -/
theorem vgEncaps (h3 : RunsSha3) :
    low.aarch64.mlkem768_vg.Encaps.check = low.aarch64.cpu.HaveSha3.check := by
  obtain ⟨t, ht⟩ := h3.2.2.2.1
  unfold low.aarch64.mlkem768_vg.Encaps.check
  rw [ht, bind_ok]
  cases t <;> simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem vgEncapsChecks (h3 : RunsSha3) : MlKemKem.VgEncapsChecks .ML_KEM_768 := by
  intro _
  obtain ⟨t, ht⟩ := h3.2.2.2.1
  exact ⟨t, (vgEncaps h3).trans ht⟩

end rind.aarch64.XWingApi
