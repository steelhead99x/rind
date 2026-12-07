module
public import Rind.Ed25519
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
@[expose] public section
open Aeneas Aeneas.Std

/-!
# What rind's FROST computes

RFC 9591's FROST over `Suite`: what a ciphersuite of section 6 fixes, its
prime-order group with scalars as numbers below the order, its encodings,
and its hashes. The random coefficients of Appendix C's trusted dealer and
the random bytes of section 4.1's `nonce_generate` are arguments.

Each function is `none` where the RFC raises an error. A commitment list is
the participants' `(identifier, hiding_nonce_commitment,
binding_nonce_commitment)` triples, in the identifiers' order.
-/

namespace rind.spec.frost

/-- What a ciphersuite of RFC 9591 section 6 fixes. -/
structure Suite where
  /-- The prime-order group. -/
  E : Type
  [grp : AddCommGroup E]
  /-- `contextString`. -/
  contextString : List U8
  /-- The group's prime order. -/
  order : Nat
  generator : E
  /-- `SerializeElement`, of an element other than the identity. -/
  serialize : E → List U8
  /-- `DeserializeElement`: `none` unless the bytes encode an element other
  than the identity. -/
  deserialize : List U8 → Option E
  /-- Whether `SerializeScalar` is little-endian; every suite here encodes a
  scalar in 32 bytes. -/
  littleEndian : Bool
  /-- `H`, the hash of `H4` and `H5`. -/
  hash : List U8 → List U8
  /-- `H1` and `H3`, by their tag, `"rho"` or `"nonce"`. -/
  hashToScalar : List U8 → List U8 → Nat
  /-- `H2`. -/
  H2 : List U8 → Nat

attribute [instance] Suite.grp

variable (S : Suite)

/-- `"rho"`. -/
def rhoTag : List U8 := [114#u8, 104#u8, 111#u8]

/-- `"nonce"`. -/
def nonceTag : List U8 := [110#u8, 111#u8, 110#u8, 99#u8, 101#u8]

/-- `"msg"`. -/
def msgTag : List U8 := [109#u8, 115#u8, 103#u8]

/-- `"com"`. -/
def comTag : List U8 := [99#u8, 111#u8, 109#u8]

/-- `SerializeScalar`. -/
def Suite.serializeScalar (n : Nat) : List U8 :=
  if S.littleEndian then leBytesOf 32 n else (leBytesOf 32 n).reverse

/-- The number 32 bytes encode in the suite's byte order. -/
def Suite.scalarNum (b : List U8) : Nat := if S.littleEndian then leNat b else beNat b

/-- `DeserializeScalar`: `none` unless 32 bytes encode a number below the
order. -/
def Suite.deserializeScalar (b : List U8) : Option Nat :=
  if b.length = 32 ∧ S.scalarNum b < S.order then some (S.scalarNum b) else none

/-- `H1`. -/
def Suite.H1 (m : List U8) : Nat := S.hashToScalar rhoTag m

/-- `H3`. -/
def Suite.H3 (m : List U8) : Nat := S.hashToScalar nonceTag m

/-- `H4`, `H(contextString || "msg" || m)`. -/
def Suite.H4 (m : List U8) : List U8 := S.hash (S.contextString ++ msgTag ++ m)

/-- `H5`, `H(contextString || "com" || m)`. -/
def Suite.H5 (m : List U8) : List U8 := S.hash (S.contextString ++ comTag ++ m)

/-- Appendix C.1's `polynomial_evaluate(x, coeffs)`, by Horner's rule from
the highest coefficient. -/
def Suite.polynomialEvaluate (x : Nat) (coeffs : List Nat) : Nat :=
  coeffs.foldr (fun c acc => (acc * x + c) % S.order) 0

/-- Appendix C's `trusted_dealer_keygen` with the polynomial's coefficients,
the group's signing key first: each participant's identifier from 1 to
`maxSigners` with its signing share, and the VSS commitment. -/
def Suite.deal (coeffs : List Nat) (maxSigners : Nat) : List (Nat × Nat) × List S.E :=
  ((List.range maxSigners).map fun k => (k + 1, S.polynomialEvaluate (k + 1) coeffs),
    coeffs.map (· • S.generator))

/-- Appendix C.2's `S_i'`, the public key of participant `i` that the VSS
commitment `vss` gives: `Σ_j i^j vss[j]`. -/
def Suite.publicShare (vss : List S.E) (i : Nat) : S.E :=
  (vss.mapIdx fun j C => (i ^ j % S.order) • C).sum

/-- Appendix C.2's `vss_verify((i, sk_i), vss_commitment)`. -/
def Suite.vssVerify (i sk : Nat) (vss : List S.E) : Prop :=
  sk • S.generator = S.publicShare vss i

/-- Section 4.1's `nonce_generate(secret)` with its 32 random bytes. -/
def Suite.nonceGenerate (random : List U8) (secret : Nat) : Nat :=
  S.H3 (random ++ S.serializeScalar secret)

/-- Section 4.3's `encode_group_commitment_list`. -/
def Suite.encodeCommitments (l : List (Nat × S.E × S.E)) : List U8 :=
  l.flatMap fun c => S.serializeScalar c.1 ++ S.serialize c.2.1 ++ S.serialize c.2.2

/-- Section 4.4's `compute_binding_factors(group_public_key,
commitment_list, msg)`: each participant's identifier and binding factor. -/
def Suite.bindingFactors (pk : S.E) (l : List (Nat × S.E × S.E)) (msg : List U8) : List (Nat × Nat) :=
  let pre := S.serialize pk ++ S.H4 msg ++ S.H5 (S.encodeCommitments l)
  l.map fun c => (c.1, S.H1 (pre ++ S.serializeScalar c.1))

/-- Section 4.5's `compute_group_commitment` of the binding factors section
4.4 computes. -/
def Suite.groupCommitment (pk : S.E) (l : List (Nat × S.E × S.E)) (msg : List U8) : S.E :=
  ((l.zip (S.bindingFactors pk l msg)).map fun x => x.1.2.1 + x.2.2 • x.1.2.2).sum

/-- Section 4.6's `compute_challenge(group_commitment, group_public_key,
msg)`. -/
def Suite.challenge (R pk : S.E) (msg : List U8) : Nat :=
  S.H2 (S.serialize R ++ S.serialize pk ++ msg)

/-- Section 4.2's `derive_interpolating_value(L, x_i)`, for `x_i` in `L`
and `L` without repeats. -/
def Suite.interpolatingValue (L : List Nat) (x : Nat) : Nat :=
  let others := L.filter (· ≠ x)
  ((others.map fun xj : Nat => (xj : ZMod S.order)).prod *
    ((others.map fun xj : Nat => (xj : ZMod S.order) - x).prod)⁻¹).val

/-- Section 5.2's `sign(identifier, sk_i, group_public_key, nonce_i, msg,
commitment_list)`: the signature share, or `none` if `identifier` has no
binding factor. -/
def Suite.sign (i sk : Nat) (pk : S.E) (hidingNonce bindingNonce : Nat) (msg : List U8)
    (l : List (Nat × S.E × S.E)) : Option Nat :=
  ((S.bindingFactors pk l msg).lookup i).map fun rho =>
    (hidingNonce + bindingNonce * rho +
      S.interpolatingValue (l.map (·.1)) i * sk * S.challenge (S.groupCommitment pk l msg) pk msg) %
      S.order

/-- Section 5.3's `aggregate`'s scalar, the sum of the signature shares. -/
def Suite.aggregateZ (shares : List Nat) : Nat := shares.sum % S.order

/-- Section 5.4's `verify_signature_share(identifier, PK_i, comm_i,
sig_share_i, commitment_list, group_public_key, msg)`, for `identifier` in
the list. -/
def Suite.verifyShare (i : Nat) (PKi hidingC bindingC : S.E) (z : Nat) (pk : S.E)
    (l : List (Nat × S.E × S.E)) (msg : List U8) : Prop :=
  z • S.generator = hidingC + ((S.bindingFactors pk l msg).lookup i).getD 0 • bindingC +
    (S.challenge (S.groupCommitment pk l msg) pk msg * S.interpolatingValue (l.map (·.1)) i %
      S.order) • PKi

/-- Appendix B's `prime_order_verify(msg, sig, PK)`, for the signature
`(R, z)`. -/
def Suite.verify (msg : List U8) (R : S.E) (z : Nat) (pk : S.E) : Prop :=
  z • S.generator = R + S.challenge R pk msg • pk

/-- A signature's encoding, `SerializeElement(R) || SerializeScalar(z)`. -/
def Suite.signature (R : S.E) (z : Nat) : List U8 := S.serialize R ++ S.serializeScalar z

end rind.spec.frost
