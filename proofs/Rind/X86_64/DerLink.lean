module
public import Rind.X86_64.Types
public import Rind.Der.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.x86_64

/-! DER key containers' decoding, which every target runs as the same Rust
and so translates once, in `Rind.Der`, where `Rind.Der.Keys` proves it, as
`der_to_fixed` is. Its types are that translation's of the same Rust:
an `ObjectId` and a `Decoded` hold the same fields, and its errors are the
same enums, mapped variant to variant.
-/

/-- A `high::asn1::Error` of `Rind.Der`'s, as this translation's. -/
def asn1ErrOfDer : rind.der.high.asn1.Error → high.asn1.Error
  | .UnexpectedTag => .UnexpectedTag
  | .UnexpectedEof => .UnexpectedEof
  | .UnexpectedTrailingData => .UnexpectedTrailingData
  | .NonCanonicalEncoding => .NonCanonicalEncoding
  | .UnhandledEnumValue => .UnhandledEnumValue
  | .IntegerOutOfRange => .IntegerOutOfRange
  | .IllegalNull => .IllegalNull
  | .UnsupportedLargeObjectId => .UnsupportedLargeObjectId
  | .UnsupportedLargeObjectLength => .UnsupportedLargeObjectLength
  | .UnhandledBitString => .UnhandledBitString

/-- A `KeyFormatError` of `Rind.Der`'s, as this translation's. -/
def keyErrOfDer : rind.der.error.KeyFormatError → error.KeyFormatError
  | .Asn1 e => .Asn1 (asn1ErrOfDer e)
  | .WrongLength => .WrongLength
  | .LeadingZero => .LeadingZero
  | .Compressed => .Compressed
  | .PointEncoding => .PointEncoding
  | .NotOnCurve => .NotOnCurve
  | .SmallOrder => .SmallOrder
  | .ScalarOutOfRange => .ScalarOutOfRange
  | .RsaModulus => .RsaModulus
  | .RsaExponent => .RsaExponent
  | .RsaPrimes => .RsaPrimes
  | .MultiPrimeRsa => .MultiPrimeRsa
  | .MlKemModulus => .MlKemModulus
  | .MlDsaSecretKey => .MlDsaSecretKey
  | .MismatchedMlDsaSeed => .MismatchedMlDsaSeed
  | .UnsupportedPkcs8Version => .UnsupportedPkcs8Version
  | .MismatchedPkcs8Algorithm => .MismatchedPkcs8Algorithm
  | .MismatchedPkcs8Parameters => .MismatchedPkcs8Parameters
  | .MismatchedPkcs8PublicKey => .MismatchedPkcs8PublicKey
  | .MismatchedPublicKey => .MismatchedPublicKey
  | .MismatchedRsaComponents => .MismatchedRsaComponents
  | .MismatchedSec1Curve => .MismatchedSec1Curve
  | .MismatchedSec1PublicKey => .MismatchedSec1PublicKey
  | .MismatchedSpkiAlgorithm => .MismatchedSpkiAlgorithm
  | .UnknownPkcs8Algorithm => .UnknownPkcs8Algorithm
  | .UnsupportedCurve => .UnsupportedCurve
  | .X25519CannotSign => .X25519CannotSign

/-- An `Error` of `Rind.Der`'s, as this translation's. -/
def errOfDer : rind.der.error.Error → error.Error
  | .WrongLength => .WrongLength
  | .KeyRejected e => .KeyRejected (keyErrOfDer e)
  | .BadSignature => .BadSignature
  | .DecryptFailed => .DecryptFailed
  | .RngFailed => .RngFailed
  | .NotEqual => .NotEqual
  | .Fault => .Fault
  | .MessageLimitReached => .MessageLimitReached
  | .Unsupported => .Unsupported
  | .OutOfMemory => .OutOfMemory

/-- An `ObjectId` of `Rind.Der`'s, as this translation's. -/
def oidOfDer (o : rind.der.high.asn1.ObjectId) : high.asn1.ObjectId := ⟨o.buf, o.used⟩

/-- An `ObjectId`, as `Rind.Der`'s. -/
def oidToDer (o : high.asn1.ObjectId) : rind.der.high.asn1.ObjectId := ⟨o.buf, o.used⟩

abbrev high.asn1.Any := rind.der.high.asn1.Any
abbrev high.pkcs8.Key := rind.der.high.pkcs8.Key
abbrev high.pkcs8.Key.into_parts := rind.der.high.pkcs8.Key.into_parts

def high.asn1.oid.id_ed25519 : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_ed25519
  ok (oidOfDer r)

def high.asn1.oid.id_X25519 : Result high.asn1.ObjectId := do
  let r ← rind.der.high.asn1.oid.id_X25519
  ok (oidOfDer r)

def oidsToDer (s : Slice high.asn1.ObjectId) : Slice rind.der.high.asn1.ObjectId :=
  .from (s.val.map oidToDer) (by simp)

def resultOfDer {α : Type} : core.result.Result α rind.der.error.Error → core.result.Result α error.Error
  | .Ok a => .Ok a
  | .Err e => .Err (errOfDer e)

def high.spki.decode (der : Slice Std.U8) (ids : Slice high.asn1.ObjectId) (params : Option high.asn1.Any) :
    Result (core.result.Result (Slice Std.U8) error.Error) := do
  let r ← rind.der.high.spki.decode der (oidsToDer ids) params
  ok (resultOfDer r)

def high.pkcs8.Key.decode (der : Slice Std.U8) (ids : Slice high.asn1.ObjectId) (params : Option high.asn1.Any) :
    Result (core.result.Result high.pkcs8.Key error.Error) := do
  let r ← rind.der.high.pkcs8.Key.decode der (oidsToDer ids) params
  ok (resultOfDer r)

def high.pkcs8.decode_curve (der : Slice Std.U8) (id : high.asn1.ObjectId) :
    Result (core.result.Result (Slice Std.U8 × Option (Slice Std.U8)) error.Error) := do
  let r ← rind.der.high.pkcs8.decode_curve der (oidToDer id)
  ok (resultOfDer r)

/-- All the wrappers compare the embedded public key by slice equality. -/
theorem public_bytes_ne (inst : core.cmp.PartialEq (Slice U8) (Slice U8))
    (he : inst.eq = core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8)
    (hn : inst.ne = core.cmp.PartialEq.ne.trait_default inst) (x y : Slice U8) :
    core.cmp.impls.PartialEqShared.ne inst x y ⦃ b => b ↔ x ≠ y ⦄ := by
  unfold core.cmp.impls.PartialEqShared.ne
  rw [hn]
  apply core.cmp.PartialEq.ne.trait_default.spec
  rw [he]
  exact core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 x y (fun a b => by simp [liftFun2])

/-- A `sec1::decode` or `decode_pkcs8` result of `Rind.Der`'s, as this
translation's. -/
def decodedOfDer : core.result.Result rind.der.high.sec1.Decoded rind.der.error.Error →
    core.result.Result high.sec1.Decoded error.Error
  | .Ok d => .Ok ⟨d.private_key, d.public_key⟩
  | .Err e => .Err (errOfDer e)

/-- `high::ecdsa::der_to_fixed`, DER ECDSA signatures' decoding, which every
target runs as the same Rust and so translates once, in `Rind.Der`, where
`Rind.Der.EcdsaSig` proves it. -/
def high.ecdsa.der_to_fixed : Slice Std.U8 → Slice Std.U8 → Result (Bool × Slice Std.U8) :=
  rind.der.high.ecdsa.der_to_fixed

/-- `sec1::decode`, `Rind.Der`'s. -/
def high.sec1.decode (der : Slice Std.U8) (curve : high.asn1.ObjectId) :
    Result (core.result.Result high.sec1.Decoded error.Error) := do
  let r ← rind.der.high.sec1.decode der (oidToDer curve)
  ok (decodedOfDer r)

/-- `sec1::decode_pkcs8`, `Rind.Der`'s. -/
def high.sec1.decode_pkcs8 (der : Slice Std.U8) (curve : high.asn1.ObjectId) :
    Result (core.result.Result high.sec1.Decoded error.Error) := do
  let r ← rind.der.high.sec1.decode_pkcs8 der (oidToDer curve)
  ok (decodedOfDer r)

/-! `C::oid()` clones the curve's OID, which `Rind.Der.Oid` evaluates:

```rust
    fn oid() -> asn1::ObjectId {
        asn1::oid::id_prime256v1.clone()
    }

    fn oid() -> asn1::ObjectId {
        asn1::oid::secp384r1.clone()
    }

    fn oid() -> asn1::ObjectId {
        asn1::oid::secp521r1.clone()
    }

```
-/

/-- `P256::oid`, `Rind.Der`'s `id_prime256v1`; its clone is the identity. -/
def high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :
    Result high.asn1.ObjectId := do
  let o ← rind.der.high.asn1.oid.id_prime256v1
  ok (oidOfDer o)

/-- `P384::oid`, `Rind.Der`'s `secp384r1`; its clone is the identity. -/
def high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :
    Result high.asn1.ObjectId := do
  let o ← rind.der.high.asn1.oid.secp384r1
  ok (oidOfDer o)

/-- `P521::oid`, `Rind.Der`'s `secp521r1`; its clone is the identity. -/
def high.curve.P521.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid :
    Result high.asn1.ObjectId := do
  let o ← rind.der.high.asn1.oid.secp521r1
  ok (oidOfDer o)

end rind.x86_64
