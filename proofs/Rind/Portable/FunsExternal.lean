module
public import Aeneas
public import Rind.Hide
public import Rind.Portable.Types
public import Rind.Portable.Compare
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the portable translation leaves opaque, beside the compares
`Rind.Portable.Compare` models. No proof assumes anything about them beyond
what each theorem takes as a hypothesis.
-/

namespace rind.portable

/-! SHA-1's block function, whose contract `Rind.Portable.ShaBlocks` states as
a hypothesis. -/

opaque low.generic.sha1.sha1_compress_blocks
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block, or `core::hint::black_box` where rind has none, that
hides its operand from the compiler and returns it unchanged, so the identity
here. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::ct::opaque_u32`, `opaque_u64`'s barrier on a 32-bit word, which the
ML-KEM reduction's sign mask runs: the identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

/-! The entry guard, which reads no input. -/

opaque low.entry.Entry.new_secret : Result low.entry.Entry

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-! AES, which no proof covers on this backend. -/

opaque mid.aes.Aes.new
  : cipher.Algorithm → Slice Std.U8 → Result (core.result.Result mid.aes.Aes error.Error)

opaque mid.aes.Aes.encrypt_block
  : mid.aes.Aes → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque mid.aes.Aes.header_protection_mask
  : mid.aes.Aes → Array Std.U8 16#usize → Result (Array Std.U8 5#usize)

/-- `low::generic::hide::hide`, the barrier MD5's steps run, which
`Rind.Hide` models. -/
abbrev low.generic.hide.hide := rind.hide

/-! RSA's DER key decoding, which every target runs as the same Rust and so
translates once, in `Rind.Der`, where `Rind.Der.Keys` proves it. Its errors
are the same enums, mapped variant to variant. -/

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
  | .DuplicateIdentifier => .DuplicateIdentifier
  | .UnknownIdentifier => .UnknownIdentifier
  | .MismatchedCommitments => .MismatchedCommitments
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

/-- An RSA modulus and exponent `Rind.Der` decoded, as this translation's
result: the same slices. -/
def componentsOfDer :
    core.result.Result (Slice Std.U8 × Slice Std.U8) rind.der.error.Error →
    core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error
  | .Ok p => .Ok p
  | .Err e => .Err (errOfDer e)

/-- `rsa::pkcs1_components`, `Rind.Der`'s. -/
def high.rsa.pkcs1_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.pkcs1_components der
  ok (componentsOfDer r)

/-- `rsa::spki_components`, `Rind.Der`'s. -/
def high.rsa.spki_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components der
  ok (componentsOfDer r)

/-! RSA's PKCS#1 encoding, which a key keeps and no theorem reads. -/

opaque high.rsa.VerifyingKey.to_pkcs1_der
  : high.rsa.VerifyingKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

/-- `ZeroableRef::new`: its value, as `low.generic.zeroise.ZeroableRef` models
it. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

end rind.portable
