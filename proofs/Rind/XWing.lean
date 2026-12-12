module
public import Rind.SymCrypt.MlKem
public import Mathlib.Data.Nat.Digits.Defs
@[expose] public section

/-!
# X-Wing

draft-connolly-cfrg-xwing-kem's deterministic algorithms, transliterated from
the draft as rind pins it,
https://github.com/dconnolly/draft-connolly-cfrg-xwing-kem/blob/984c2f7a93b8f8d8f8073ebb53f9f4ce50b5babd/draft-connolly-cfrg-xwing-kem.md,
over FIPS 203's ML-KEM-768 and FIPS 202's SHAKE256 and SHA3-256 as SymCrypt's
specs state them (`Rind.SymCrypt.MlKem`, `Rind.SymCrypt.Sha3`).

RFC 7748's X25519 is two parameters: `X`, the function of the numbers the
scalar and the u-coordinate encode, little-endian, which clamps the scalar and
masks the u-coordinate's top bit, as `Rind.Spec`'s `rfcx25519` is, and `Xb`,
X25519 of a scalar and the base point, 9. The proofs pass the X25519 the CPU
runs; every proven path supplies `rfcx25519` and `rfcx25519 · 9`, its
base-point and ladder routines' specs proven equal to it where they differ, as
on x86_64 with AVX-IFMA alone; the spec tests RFC 7748 section 5's ladder for
both, `Xb k` being `X k 9`.

The draft's `ML-KEM-768.Decapsulate` is FIPS 203's `ML-KEM.Decaps` without
the decapsulation key check, which the draft does not require: its ciphertext
check is the length the types fix, so it is `Decaps_internal`. Its `Encaps`
and `Encaps_internal` perform the encapsulation key check, and
`encapsulateDerand` is `none` where it fails.
-/

namespace rind.spec.xwing

open Spec Spec.MLKEM
open scoped Spec.Notations

/-- The number little-endian bytes encode. -/
def numLE {n : Nat} (b : 𝔹 n) : Nat := Nat.ofDigits 256 (b.toList.map (·.toNat))

/-- The `n` little-endian bytes of `x` mod 256ⁿ. -/
def bytesLE (n x : Nat) : 𝔹 n := Vector.ofFn fun i => BitVec.ofNat 8 (x / 256 ^ i.val)

/-- `X25519(k, u)` on 32-byte strings, from `X` on the numbers they encode. -/
def x25519 (X : Nat → Nat → Nat) (k u : 𝔹 32) : 𝔹 32 := bytesLE 32 (X (numLE k) (numLE u))

/-- `X25519(k, X25519_BASE)` on 32-byte strings, `X25519_BASE` being 9, from
`Xb` on the scalar's number. -/
def x25519Base (Xb : Nat → Nat) (k : 𝔹 32) : 𝔹 32 := bytesLE 32 (Xb (numLE k))

/-- `XWingLabel`, the ASCII `\./` then `/^\`. -/
def label : 𝔹 6 := #v[0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c]

/-- `Combiner(ss_M, ss_X, ct_X, pk_X)`. -/
def combiner (ssM ssX ctX pkX : 𝔹 32) : 𝔹 32 := SHA3.sha3_256 (ssM ‖ ssX ‖ ctX ‖ pkX ‖ label)

/-- The expanded decapsulation key `(sk_M, sk_X, pk_M, pk_X)`. -/
structure Expanded where
  skM : 𝔹 2400
  skX : 𝔹 32
  pkM : 𝔹 1184
  pkX : 𝔹 32

/-- The 96 bytes `expandDecapsulationKey` draws from `sk`. -/
def expanded (sk : 𝔹 32) : 𝔹 96 := SHA3.shake256 sk 96

/-- `expandDecapsulationKey(sk)`. -/
def expandDecapsulationKey (Xb : Nat → Nat) (sk : 𝔹 32) : Expanded :=
  let e := expanded sk
  let kp := KeyGen_internal .ML_KEM_768 (slice e 0 32) (slice e 32 32)
  { skM := kp.2, skX := slice e 64 32, pkM := kp.1, pkX := x25519Base Xb (slice e 64 32) }

/-- `GenerateKeyPairDerand(sk)`'s encapsulation key, `pk_M ‖ pk_X`. -/
def publicKey (Xb : Nat → Nat) (sk : 𝔹 32) : 𝔹 1216 :=
  let e := expandDecapsulationKey Xb sk
  e.pkM ‖ e.pkX

/-- `EncapsulateDerand(pk, eseed)` on a key that passed
`ML-KEM-768.Encaps_internal`'s encapsulation key check: the shared secret and
the ciphertext. -/
def encapsulateChecked (X : Nat → Nat → Nat) (Xb : Nat → Nat) (pk : 𝔹 1216) (eseed : 𝔹 64) : 𝔹 32 × 𝔹 1120 :=
  let pkM := slice pk 0 1184
  let pkX := slice pk 1184 32
  let ekX := slice eseed 32 32
  let ctX := x25519Base Xb ekX
  let ssX := x25519 X ekX pkX
  let r := Encaps_internal .ML_KEM_768 pkM (slice eseed 0 32)
  (combiner r.1 ssX ctX pkX, r.2 ‖ ctX)

/-- `EncapsulateDerand(pk, eseed)`, `none` where `ML-KEM-768.Encaps_internal`'s
encapsulation key check fails. -/
def encapsulateDerand (X : Nat → Nat → Nat) (Xb : Nat → Nat) (pk : 𝔹 1216) (eseed : 𝔹 64) :
    Option (𝔹 32 × 𝔹 1120) :=
  if Encaps.KeyCheck .ML_KEM_768 (slice pk 0 1184) then some (encapsulateChecked X Xb pk eseed) else none

/-- `Decapsulate(ct, sk)`. -/
def decapsulate (X : Nat → Nat → Nat) (Xb : Nat → Nat) (ct : 𝔹 1120) (sk : 𝔹 32) : 𝔹 32 :=
  let e := expandDecapsulationKey Xb sk
  let ctM := slice ct 0 1088
  let ctX := slice ct 1088 32
  let ssM := Decaps_internal .ML_KEM_768 e.skM ctM
  let ssX := x25519 X e.skX ctX
  combiner ssM ssX ctX e.pkX

end rind.spec.xwing
