import Rind.SpecTest.MlKem
import Rind.XWing

/-!
# X-Wing, over ML-KEM's twins

`Rind.XWing` was compiled calling `KeyGen_internal`, `Encaps_internal`, and
`Decaps_internal`, which sample ML-KEM's matrix in a loop
(`Rind.SpecTest.MlKem`), and SHA-3 over the bit permutation, both too slow to
test. The `C` twins below are its functions over ML-KEM's twins and compiled
after `Rind.SpecTest.Keccak`'s permutation, each proven equal to the
function it copies. The spec tests (`Rind.SpecTest.Server`) run these.
-/

open scoped Spec.Notations

namespace rind.spec.xwing

open Spec Spec.MLKEM

/-- `combiner`, compiled with the fast permutation. -/
def combinerC (ssM ssX ctX pkX : 𝔹 32) : 𝔹 32 := SHA3.sha3_256 (ssM ‖ ssX ‖ ctX ‖ pkX ‖ label)

/-- `expandDecapsulationKey`, over `KeyGen_internalC`. -/
def expandDecapsulationKeyC (X : Nat → Nat → Nat) (sk : 𝔹 32) : Expanded :=
  let e := SHA3.shake256 sk 96
  let kp := KeyGen_internalC .ML_KEM_768 (slice e 0 32) (slice e 32 32)
  { skM := kp.2, skX := slice e 64 32, pkM := kp.1, pkX := x25519 X (slice e 64 32) base }

/-- `publicKey`, over `expandDecapsulationKeyC`. -/
def publicKeyC (X : Nat → Nat → Nat) (sk : 𝔹 32) : 𝔹 1216 :=
  let e := expandDecapsulationKeyC X sk
  e.pkM ‖ e.pkX

/-- `encapsulateDerand`, over `Encaps_internalC`. -/
def encapsulateDerandC (X : Nat → Nat → Nat) (pk : 𝔹 1216) (eseed : 𝔹 64) :
    Option (𝔹 32 × 𝔹 1120) :=
  if Encaps.KeyCheck .ML_KEM_768 (slice pk 0 1184) then
    let pkX := slice pk 1184 32
    let ekX := slice eseed 32 32
    let ctX := x25519 X ekX base
    let r := Encaps_internalC .ML_KEM_768 (slice pk 0 1184) (slice eseed 0 32)
    some (combinerC r.1 (x25519 X ekX pkX) ctX pkX, r.2 ‖ ctX)
  else none

/-- `decapsulate`, over `Decaps_internalC`. -/
def decapsulateC (X : Nat → Nat → Nat) (ct : 𝔹 1120) (sk : 𝔹 32) : 𝔹 32 :=
  let e := expandDecapsulationKeyC X sk
  let ctX := slice ct 1088 32
  combinerC (Decaps_internalC .ML_KEM_768 e.skM (slice ct 0 1088)) (x25519 X e.skX ctX) ctX e.pkX

theorem expandDecapsulationKey_eq (X : Nat → Nat → Nat) (sk : 𝔹 32) :
    expandDecapsulationKey X sk = expandDecapsulationKeyC X sk := by
  simp only [expandDecapsulationKey, expandDecapsulationKeyC, expanded, KeyGen_internal_eq]

theorem publicKey_eq (X : Nat → Nat → Nat) (sk : 𝔹 32) : publicKey X sk = publicKeyC X sk := by
  simp only [publicKey, publicKeyC, expandDecapsulationKey_eq]

theorem encapsulateDerand_eq (X : Nat → Nat → Nat) (pk : 𝔹 1216) (eseed : 𝔹 64) :
    encapsulateDerand X pk eseed = encapsulateDerandC X pk eseed := by
  simp only [encapsulateDerand, encapsulateDerandC, encapsulateChecked, combiner, combinerC,
    Encaps_internal_eq]

theorem decapsulate_eq (X : Nat → Nat → Nat) (ct : 𝔹 1120) (sk : 𝔹 32) :
    decapsulate X ct sk = decapsulateC X ct sk := by
  simp only [decapsulate, decapsulateC, combiner, combinerC, expandDecapsulationKey_eq,
    Decaps_internal_eq]

end rind.spec.xwing
