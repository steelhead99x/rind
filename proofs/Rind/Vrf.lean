module
public import Rind.Ed25519
@[expose] public section
open Aeneas Aeneas.Std

/-!
# What rind's ECVRF computes

RFC 9381's ECVRF-EDWARDS25519-SHA512-TAI: section 5's proving, verification,
and output, with section 5.5's suite, over `Rind.Ed25519`'s points of
`edwards25519_group` and its RFC 8032 encoding. The suite's `suite_string` is
0x03, its hash SHA-512, `ptLen` and `qLen` 32, `cLen` 16, and its integers
little-endian.
-/

namespace rind.spec

open Classical in
/-- RFC 9381 section 5.5's `string_to_point` for this suite, RFC 8032 section
5.1.3's decoding: the point a 32-byte string encodes, or `none`. -/
noncomputable def edStringToPoint (s : List U8) : Option EdPoint :=
  if edValidEncode (leNat s) then some (edDecode (leNat s)) else none

/-- RFC 9381 section 5.5's `point_to_string` for this suite, RFC 8032 section
5.1.2's encoding. -/
def edPointToString (P : EdPoint) : List U8 := leBytesOf 32 (edEncode P)

open Classical in
/-- One try of RFC 9381 section 5.4.1.1's
`ECVRF_encode_to_curve_try_and_increment`, with the public key's string as
`encode_to_curve_salt` and counter `ctr`: the multiple by the cofactor 8 of
the point the hash's first 32 bytes encode, or `none` if they encode none or
that multiple is the identity. -/
noncomputable def vrfEdTry (pk alpha : List U8) (ctr : Nat) : Option EdPoint :=
  (edStringToPoint ((sha512 ([3#u8, 1#u8] ++ pk ++ alpha ++ leBytesOf 1 ctr ++ [0#u8])).take 32)).bind
    fun P => if edPow P 8 = (0, 1) then none else some (edPow P 8)

/-- RFC 9381 section 5.4.1.1's `ECVRF_encode_to_curve_try_and_increment`: the
first counter's `vrfEdTry` that finds a point, or `none` if no counter up to
255, the largest `int_to_string(ctr, 1)` takes, does. -/
noncomputable def vrfEdEncodeToCurve (pk alpha : List U8) : Option EdPoint :=
  (List.range 256).findSome? (vrfEdTry pk alpha)

/-- RFC 9381 section 5.4.3's `ECVRF_challenge_generation`: the first `cLen`
bytes of the hash of the five points' strings, `int_to_string(c, cLen)`. -/
def vrfEdChallenge (P1 P2 P3 P4 P5 : EdPoint) : List U8 :=
  (sha512 ([3#u8, 2#u8] ++ edPointToString P1 ++ edPointToString P2 ++ edPointToString P3 ++
    edPointToString P4 ++ edPointToString P5 ++ [0#u8])).take 16

/-- RFC 9381 section 5.1's `ECVRF_prove` under the RFC 8032 private key
`seed`, whose secret scalar is `ed25519Scalar seed` and public key
`ed25519PublicKey seed`, with section 5.4.2.2's nonce: the proof
`Gamma || c || s`, or `none` if encode-to-curve finds no point. -/
noncomputable def vrfEdProve (seed alpha : List U8) : Option (List U8) :=
  let x := ed25519Scalar seed
  let Y := edPow edB x
  (vrfEdEncodeToCurve (edPointToString Y) alpha).map fun H =>
    let Gamma := edPow H x
    let k := leNat (sha512 ((sha512 seed).drop 32 ++ edPointToString H)) % n25519
    let c := vrfEdChallenge Y H Gamma (edPow edB k) (edPow H k)
    edPointToString Gamma ++ c ++ leBytesOf 32 ((k + leNat c * x) % n25519)

/-- RFC 9381 section 5.4.4's `ECVRF_decode_proof`: `Gamma`, `c`, and `s`, or
`none` unless `pi` is `ptLen + cLen + qLen` bytes whose first `ptLen` encode
a point and whose last `qLen` are an integer below the order. -/
noncomputable def vrfEdDecodeProof (pi : List U8) : Option (EdPoint × Nat × Nat) :=
  if pi.length = 80 ∧ leNat (pi.drop 48) < n25519 then
    (edStringToPoint (pi.take 32)).map fun Gamma =>
      (Gamma, leNat ((pi.drop 32).take 16), leNat (pi.drop 48))
  else none

/-- RFC 9381 section 5.2's `ECVRF_proof_to_hash`: the hash of `Gamma` times
the cofactor 8, or `none` if `pi` does not decode. -/
noncomputable def vrfEdProofToHash (pi : List U8) : Option (List U8) :=
  (vrfEdDecodeProof pi).map fun D =>
    sha512 ([3#u8, 3#u8] ++ edPointToString (edPow D.1 8) ++ [0#u8])

/-- RFC 9381 section 5.4.5's `ECVRF_validate_key`: `pk` is 32 bytes that
encode a point whose multiple by the cofactor 8 is not the identity. -/
def vrfEdValidKey (pk : List U8) : Prop :=
  pk.length = 32 ∧ ∃ Y, edStringToPoint pk = some Y ∧ edPow Y 8 ≠ (0, 1)

open Classical in
/-- RFC 9381 section 5.3's `ECVRF_verify`, steps 7 through 10, for the proof
`pi` decoded to `Gamma`, `c`, and `s`, under the public key's point `Y` with
`H` its encode-to-curve point: `ECVRF_proof_to_hash(pi)` if the challenge of
`U = s*B - c*Y` and `V = s*H - c*Gamma` is `c`, and otherwise `none`. -/
noncomputable def vrfEdCheck (pi : List U8) (Y H Gamma : EdPoint) (c s : Nat) : Option (List U8) :=
  let U := edMul (edPow edB s) (edNeg (edPow Y c))
  let V := edMul (edPow H s) (edNeg (edPow Gamma c))
  if leNat (vrfEdChallenge Y H Gamma U V) = c then vrfEdProofToHash pi else none

/-- RFC 9381 section 5.3's `ECVRF_verify` of the proof `pi` for the input
`alpha` under the public key `pk`, once `vrfEdValidKey` has accepted it:
`vrfEdCheck` once the key, the proof, and encode-to-curve succeed, and
otherwise `none`. -/
noncomputable def vrfEdVerify (pk alpha pi : List U8) : Option (List U8) :=
  (edStringToPoint pk).bind fun Y => (vrfEdDecodeProof pi).bind fun D =>
    (vrfEdEncodeToCurve pk alpha).bind fun H => vrfEdCheck pi Y H D.1 D.2.1 D.2.2

end rind.spec
