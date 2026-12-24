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

theorem vgKeyPairChecks : MlKemApi.VgKeyPairChecks .ML_KEM_768 := trivial

/-- VG checks the modulus and encapsulates where Keccak-f runs on the SHA3
instructions, on Apple's cores, so SHA-3's own checks answer for it. -/
theorem vgEncapsChecks (h3 : RunsSha3) : MlKemKem.VgEncapsChecks .ML_KEM_768 := fun _ => h3.2.2.1

end rind.aarch64.XWingApi
