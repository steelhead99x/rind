module
public import Rind.Spec
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Defs
@[expose] public section
open Aeneas Aeneas.Std

/-!
# What rind's OPRF and VOPRF compute

RFC 9497's OPRF and VOPRF modes, sections 2.2 and 3, over `Suite`: what a
ciphersuite of section 4 fixes, its prime-order group with scalars as numbers
below the order, its encodings, and its hashes. The random scalars that
`Blind` and `GenerateProof` draw are arguments.

Each function is `none` where the RFC raises an error. The VOPRF functions
take each encoded element as it arrived, since `DeserializeElement` accepts
only canonical encodings, which `SerializeElement` gives back.
-/

namespace rind.spec.oprf

/-- What a ciphersuite of RFC 9497 section 4 fixes. -/
structure Suite where
  /-- The group's elements, or representatives of them in a larger group. -/
  E : Type
  [grp : AddCommGroup E]
  /-- The identifier that ends section 3.1's `contextString`. -/
  identifier : List U8
  /-- The group's prime order. -/
  order : Nat
  /-- Whether an element is the identity. -/
  isIdentity : E → Prop
  generator : E
  /-- `SerializeElement`. -/
  serialize : E → List U8
  /-- `DeserializeElement`: `none` unless the bytes encode an element other
  than the identity. -/
  deserialize : List U8 → Option E
  /-- `SerializeScalar`. -/
  serializeScalar : Nat → List U8
  /-- `DeserializeScalar`: `none` unless the bytes encode a number below the
  order. -/
  deserializeScalar : List U8 → Option Nat
  /-- `Hash`. -/
  hash : List U8 → List U8
  /-- `HashToGroup` of a message under a DST. -/
  hashToGroup : List U8 → List U8 → E
  /-- `HashToScalar` of a message under a DST. -/
  hashToScalar : List U8 → List U8 → Nat

attribute [instance] Suite.grp

variable (S : Suite)

/-- The low byte of `n`. -/
def byte (n : Nat) : U8 := @UScalar.mk UScalarTy.U8 (BitVec.ofNat 8 n)

/-- `I2OSP(n, 2)`. -/
def i2osp2 (n : Nat) : List U8 := [byte (n / 256), byte n]

/-- `I2OSP(len(x), 2) || x`. -/
def framed (x : List U8) : List U8 := i2osp2 x.length ++ x

/-- Section 3.1's `contextString`, `"OPRFV1-" || I2OSP(mode, 1) || "-" ||
identifier`, for the mode 0x00 (OPRF) or 0x01 (VOPRF). -/
def Suite.contextString (mode : U8) : List U8 :=
  [79#u8, 80#u8, 82#u8, 70#u8, 86#u8, 49#u8, 45#u8, mode, 45#u8] ++ S.identifier

/-- `HashToGroup`'s DST, `"HashToGroup-" || contextString`. -/
def Suite.hashToGroupDst (mode : U8) : List U8 :=
  [72#u8, 97#u8, 115#u8, 104#u8, 84#u8, 111#u8, 71#u8, 114#u8, 111#u8, 117#u8, 112#u8, 45#u8] ++
    S.contextString mode

/-- `HashToScalar`'s default DST, `"HashToScalar-" || contextString`. -/
def Suite.hashToScalarDst (mode : U8) : List U8 :=
  [72#u8, 97#u8, 115#u8, 104#u8, 84#u8, 111#u8, 83#u8, 99#u8, 97#u8, 108#u8, 97#u8, 114#u8, 45#u8] ++
    S.contextString mode

/-- Section 3.2.1's DST, `"DeriveKeyPair" || contextString`. -/
def Suite.deriveKeyPairDst (mode : U8) : List U8 :=
  [68#u8, 101#u8, 114#u8, 105#u8, 118#u8, 101#u8, 75#u8, 101#u8, 121#u8, 80#u8, 97#u8, 105#u8, 114#u8] ++
    S.contextString mode

/-- Section 2.2.1's `seedDST`, `"Seed-" || contextString`, in the VOPRF mode. -/
def Suite.seedDst : List U8 := [83#u8, 101#u8, 101#u8, 100#u8, 45#u8] ++ S.contextString 1#u8

/-- `ScalarInverse`. -/
def Suite.inverse (s : Nat) : Nat := ((s : ZMod S.order)⁻¹).val

/-- Section 3.2.1's `DeriveKeyPair(seed, info)`'s private key: the first
counter's `HashToScalar` that is not zero, or `none`
(`DeriveKeyPairError`) if no counter up to 255 gives one. -/
def Suite.deriveKeyPair (mode : U8) (seed info : List U8) : Option Nat :=
  (List.range 256).findSome? fun counter =>
    let skS := S.hashToScalar (seed ++ framed info ++ [byte counter]) (S.deriveKeyPairDst mode)
    if skS = 0 then none else some skS

open Classical in
/-- Section 3.3.1's `Blind(input)` with `blind` the scalar `RandomScalar`
draws: the blinded element, or `none` (`InvalidInputError`) if `input`
hashes to the identity. -/
noncomputable def Suite.blind (mode : U8) (input : List U8) (blind : Nat) : Option S.E :=
  let inputElement := S.hashToGroup input (S.hashToGroupDst mode)
  if S.isIdentity inputElement then none else some (blind • inputElement)

/-- Section 3.3.1's `BlindEvaluate(skS, blindedElement)`, of the encoded
blinded element: `none` (`DeserializeError`) unless it decodes. -/
def Suite.blindEvaluate (skS : Nat) (blinded : List U8) : Option S.E :=
  (S.deserialize blinded).map (skS • ·)

/-- `Hash(I2OSP(len(input), 2) || input || I2OSP(len(element), 2) || element
|| "Finalize")`, which `Finalize` and `Evaluate` return. -/
def Suite.finalizeHash (input element : List U8) : List U8 :=
  S.hash (framed input ++ framed element ++
    [70#u8, 105#u8, 110#u8, 97#u8, 108#u8, 105#u8, 122#u8, 101#u8])

/-- Section 3.3.1's `Finalize(input, blind, evaluatedElement)`. -/
def Suite.finalize (input : List U8) (blind : Nat) (evaluated : S.E) : List U8 :=
  S.finalizeHash input (S.serialize (S.inverse blind • evaluated))

open Classical in
/-- Section 3.3.1's `Evaluate(skS, input)`: `none` (`InvalidInputError`) if
`input` hashes to the identity. -/
noncomputable def Suite.evaluate (mode : U8) (skS : Nat) (input : List U8) : Option (List U8) :=
  let inputElement := S.hashToGroup input (S.hashToGroupDst mode)
  if S.isIdentity inputElement then none
  else some (S.finalizeHash input (S.serialize (skS • inputElement)))

/-- Section 2.2.1's `seed` for the encoded public key `Bm`. -/
def Suite.compositeSeed (Bm : List U8) : List U8 :=
  S.hash (framed Bm ++ framed S.seedDst)

/-- Section 2.2.1's weight `d_i` of the `i`th encoded pair `Ci` and `Di`. -/
def Suite.compositeWeight (seed : List U8) (i : Nat) (Ci Di : List U8) : Nat :=
  S.hashToScalar (framed seed ++ i2osp2 i ++ framed Ci ++ framed Di ++
    [67#u8, 111#u8, 109#u8, 112#u8, 111#u8, 115#u8, 105#u8, 116#u8, 101#u8]) (S.hashToScalarDst 1#u8)

/-- The weights `d_0, ..., d_(m-1)` of the encoded pairs. -/
def Suite.compositeWeights (Bm : List U8) (C D : List (List U8)) : List Nat :=
  (List.range C.length).zipWith (fun i (cd : List U8 × List U8) =>
    S.compositeWeight (S.compositeSeed Bm) i cd.1 cd.2) (C.zip D)

/-- `Σ d_i X_i`, from the identity, as `M = d_i * C[i] + M` sums. -/
def Suite.composite (weights : List Nat) (X : List S.E) : S.E :=
  (weights.zip X).foldl (fun M dx => dx.1 • dx.2 + M) 0

/-- Section 2.2.1's challenge `c` of the encodings of `B`, `M`, `Z`, `t2`,
and `t3`. -/
def Suite.challenge (Bm a0 a1 a2 a3 : List U8) : Nat :=
  S.hashToScalar (framed Bm ++ framed a0 ++ framed a1 ++ framed a2 ++ framed a3 ++
    [67#u8, 104#u8, 97#u8, 108#u8, 108#u8, 101#u8, 110#u8, 103#u8, 101#u8]) (S.hashToScalarDst 1#u8)

/-- Section 2.2.1's `GenerateProof(k, G, B, C, D)` with
`ComputeCompositesFast` and the nonce `r`, for the public key `B`, the
blinded elements `C`, and their encodings `Cs` and `Ds` with those of the
evaluated elements: `[c, s]`. -/
def Suite.generateProof (k : Nat) (B : S.E) (C : List S.E) (Cs Ds : List (List U8)) (r : Nat) :
    Nat × Nat :=
  let Bm := S.serialize B
  let M := S.composite (S.compositeWeights Bm Cs Ds) C
  let Z := k • M
  let t2 := r • S.generator
  let t3 := r • M
  let c := S.challenge Bm (S.serialize M) (S.serialize Z) (S.serialize t2) (S.serialize t3)
  (c, (r + (S.order - c) * k) % S.order)

/-- Section 2.2.2's `VerifyProof(G, B, C, D, proof)` with
`ComputeComposites`, for the proof's scalars `c` and `s`. -/
def Suite.verifyProof (B : S.E) (C D : List S.E) (Cs Ds : List (List U8)) (c s : Nat) : Prop :=
  let Bm := S.serialize B
  let weights := S.compositeWeights Bm Cs Ds
  let M := S.composite weights C
  let Z := S.composite weights D
  let t2 := s • S.generator + c • B
  let t3 := s • M + c • Z
  S.challenge Bm (S.serialize M) (S.serialize Z) (S.serialize t2) (S.serialize t3) = c

open Classical in
/-- Section 3.3.2's `BlindEvaluate`, over a batch as section 2.2.1's
`GenerateProof` allows, with the nonce `r`, of the encoded blinded elements:
the encoded evaluated elements and the encoded proof, or `none` if one does
not decode (`DeserializeError`) or the composite element is the identity,
which `SerializeElement` refuses. -/
noncomputable def Suite.blindEvaluateBatch (k : Nat) (B : S.E) (blinded : List (List U8)) (r : Nat) :
    Option (List (List U8) × List U8) :=
  (blinded.mapM S.deserialize).bind fun C =>
    let Cs := C.map S.serialize
    let Ds := C.map fun Ci => S.serialize (k • Ci)
    if S.isIdentity (S.composite (S.compositeWeights (S.serialize B) Cs Ds) C) then none
    else some (Ds, S.serializeScalar (S.generateProof k B C Cs Ds r).1 ++
      S.serializeScalar (S.generateProof k B C Cs Ds r).2)

open Classical in
/-- Section 3.3.2's `Finalize` over a batch, for the input and blind of each
of the client's requests, the blinded elements `C` it sent, the encoded
evaluated elements `Ds`, and the proof's scalars `c` and `s`: the outputs, or
`none` unless each evaluated element decodes and `VerifyProof` accepts, with
`SerializeElement` refusing the identity in each element it encodes. -/
noncomputable def Suite.finalizeBatch (B : S.E) (reqs : List (List U8 × Nat)) (C : List S.E)
    (Ds : List (List U8)) (c s : Nat) : Option (List (List U8)) :=
  (Ds.mapM S.deserialize).bind fun D =>
    let Cs := C.map S.serialize
    let w := S.compositeWeights (S.serialize B) Cs Ds
    if S.verifyProof B C D Cs Ds c s ∧ ¬S.isIdentity (S.composite w C) ∧ ¬S.isIdentity (S.composite w D) ∧
        ¬S.isIdentity (s • S.generator + c • B) ∧ ¬S.isIdentity (s • S.composite w C + c • S.composite w D)
    then some ((reqs.zip D).map fun x => S.finalize x.1.1 x.1.2 x.2)
    else none

end rind.spec.oprf
