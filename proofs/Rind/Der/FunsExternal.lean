module
public import Rind.Core
public import Rind.Der.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The functions the DER translation, `Rind.Der.Funs`, leaves opaque: the
encoding methods and encoded lengths of the `Type` impls it reaches, over the
opaque encoder, and their `Debug` impls, which no decoding calls. `Rind.Core`
models the standard library the decoding calls. -/

namespace rind.der

/-- `low::ct::into_public`, the identity, at `u64`, the one type this
translation takes it at: `Integer::minimum_magnitude_check` reveals a word,
which `low::ct::is_zero` computes. -/
def low.ct.into_public (v : Std.U64) : Result Std.U64 := ok v

/-- `low::ct::is_zero`: 1 if `x` is zero, else 0, its value barriers being the
identity, as `is_zero_spec` proves of each target's translation of it. -/
def low.ct.is_zero (x : Std.U64) : Result Std.U64 :=
  ok (if x.val = 0 then 1#u64 else 0#u64)

/-- `Type::encode`'s default, `self.encode_with_tag(encoder, Self::TAG)`,
whose body `impl_def` unfolds to build each impl. -/
@[trait_default]
def high.asn1.Type.encode.default {Self : Type} (TypeInst : high.asn1.Type Self) (self : Self)
    (encoder : high.asn1.Encoder) : Result ((core.result.Result Std.Usize high.asn1.Error) ×
      high.asn1.Encoder × (high.asn1.Encoder → high.asn1.Encoder)) := do
  let tag ← TypeInst.TAG
  TypeInst.encode_with_tag self encoder tag

/-- `EcdsaSigValue`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.EcdsaSigValue.Insts.RindHighAsn1Type.encode_with_tag :
    high.asn1.pkix.EcdsaSigValue → high.asn1.Encoder → high.asn1.Tag →
      Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
        (high.asn1.Encoder → high.asn1.Encoder))

/-- `Integer`'s `Type::encode_with_tag`. -/
opaque high.asn1.Integer.Insts.RindHighAsn1Type.encode_with_tag :
    high.asn1.Integer → high.asn1.Encoder → high.asn1.Tag →
      Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
        (high.asn1.Encoder → high.asn1.Encoder))

/-- `Integer`'s derived `Debug`. -/
opaque high.asn1.Integer.Insts.CoreFmtDebug.fmt :
    high.asn1.Integer → core.fmt.Formatter →
      Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `EcdsaSigValue`'s derived `Debug`. -/
opaque high.asn1.pkix.EcdsaSigValue.Insts.CoreFmtDebug.fmt :
    high.asn1.pkix.EcdsaSigValue → core.fmt.Formatter →
      Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `core::option::Option<T>`'s derived `Debug`. -/
opaque core.option.Option.Insts.CoreFmtDebug.fmt
  {T : Type} (fmtDebugInst : core.fmt.Debug T) :
  Option T → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- `RSAPublicKey`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.RSAPublicKey → Result Std.Usize

/-- `RSAPublicKey`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.RSAPublicKey.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.RSAPublicKey → high.asn1.Encoder → high.asn1.Tag →
    Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder
    × (high.asn1.Encoder → high.asn1.Encoder))

/-- `Integer`'s `Type::encoded_len`. -/
opaque high.asn1.Integer.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.Integer → Result Std.Usize

/-- `RSAPublicKey`'s derived `Debug`. -/
opaque high.asn1.pkix.RSAPublicKey.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.RSAPublicKey → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `OneAsymmetricKey`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.OneAsymmetricKey.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.OneAsymmetricKey → Result Std.Usize

/-- `OneAsymmetricKey`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.OneAsymmetricKey.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.OneAsymmetricKey → high.asn1.Encoder → high.asn1.Tag →
    Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder
    × (high.asn1.Encoder → high.asn1.Encoder))

/-- `SetOf`'s `Type::encoded_len`. -/
opaque high.asn1.SetOf.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.SetOf → Result Std.Usize

/-- `SetOf`'s `Type::encode_with_tag`. -/
opaque high.asn1.SetOf.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.SetOf → high.asn1.Encoder → high.asn1.Tag → Result
    ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
    (high.asn1.Encoder → high.asn1.Encoder))

/-- `SetOf`'s derived `Debug`. -/
opaque high.asn1.SetOf.Insts.CoreFmtDebug.fmt
  :
  high.asn1.SetOf → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- `BitString`'s `Type::encoded_len`. -/
opaque high.asn1.BitString.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.BitString → Result Std.Usize

/-- `BitString`'s `Type::encode_with_tag`. -/
opaque high.asn1.BitString.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.BitString → high.asn1.Encoder → high.asn1.Tag → Result
    ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
    (high.asn1.Encoder → high.asn1.Encoder))

/-- `BitString`'s derived `Debug`. -/
opaque high.asn1.BitString.Insts.CoreFmtDebug.fmt
  :
  high.asn1.BitString → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- `OctetString`'s `Type::encoded_len`. -/
opaque high.asn1.OctetString.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.OctetString → Result Std.Usize

/-- `OctetString`'s `Type::encode_with_tag`. -/
opaque high.asn1.OctetString.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.OctetString → high.asn1.Encoder → high.asn1.Tag → Result
    ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
    (high.asn1.Encoder → high.asn1.Encoder))

/-- `OctetString`'s derived `Debug`. -/
opaque high.asn1.OctetString.Insts.CoreFmtDebug.fmt
  :
  high.asn1.OctetString → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- `Context`'s `Type::encoded_len`. -/
opaque high.asn1.Context.Insts.RindHighAsn1Type.encoded_len
  {T : Type} {ID : Std.U8} {EXPLICIT : Bool} (TypeInst : high.asn1.Type T) :
  high.asn1.Context T ID EXPLICIT → Result Std.Usize

/-- `Context`'s `Type::encode_with_tag`. -/
opaque high.asn1.Context.Insts.RindHighAsn1Type.encode_with_tag
  {T : Type} {ID : Std.U8} {EXPLICIT : Bool} (TypeInst : high.asn1.Type T) :
  high.asn1.Context T ID EXPLICIT → high.asn1.Encoder → high.asn1.Tag →
    Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder
    × (high.asn1.Encoder → high.asn1.Encoder))

/-- `Context`'s derived `Debug`. -/
opaque high.asn1.Context.Insts.CoreFmtDebug.fmt
  {T : Type} {ID : Std.U8} {EXPLICIT : Bool} (corefmtDebugInst :
  core.fmt.Debug T) (TypeInst : high.asn1.Type T) :
  high.asn1.Context T ID EXPLICIT → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `AlgorithmIdentifier`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.AlgorithmIdentifier.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.AlgorithmIdentifier → Result Std.Usize

/-- `AlgorithmIdentifier`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.AlgorithmIdentifier.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.AlgorithmIdentifier → high.asn1.Encoder → high.asn1.Tag
    → Result ((core.result.Result Std.Usize high.asn1.Error) ×
    high.asn1.Encoder × (high.asn1.Encoder → high.asn1.Encoder))

/-- `ObjectId`'s `Type::encoded_len`. -/
opaque high.asn1.ObjectId.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.ObjectId → Result Std.Usize

/-- `ObjectId`'s `Type::encode_with_tag`. -/
opaque high.asn1.ObjectId.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.ObjectId → high.asn1.Encoder → high.asn1.Tag → Result
    ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
    (high.asn1.Encoder → high.asn1.Encoder))

/-- `ObjectId`'s derived `Debug`. -/
opaque high.asn1.ObjectId.Insts.CoreFmtDebug.fmt
  :
  high.asn1.ObjectId → core.fmt.Formatter → Result ((core.result.Result
    Unit core.fmt.Error) × core.fmt.Formatter)

/-- `core::option::Option<T>`'s `Type::encoded_len`. -/
opaque core.option.Option.Insts.RindHighAsn1Type.encoded_len
  {T : Type} (TypeInst : high.asn1.Type T) : Option T → Result Std.Usize

/-- `core::option::Option<T>`'s `Type::encode_with_tag`. -/
opaque core.option.Option.Insts.RindHighAsn1Type.encode_with_tag
  {T : Type} (TypeInst : high.asn1.Type T) :
  Option T → high.asn1.Encoder → high.asn1.Tag → Result
    ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
    (high.asn1.Encoder → high.asn1.Encoder))

/-- `Any`'s `Type::encoded_len`. -/
opaque high.asn1.Any.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.Any → Result Std.Usize

/-- `Any`'s `Type::encode_with_tag`. -/
opaque high.asn1.Any.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.Any → high.asn1.Encoder → high.asn1.Tag → Result
    ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
    (high.asn1.Encoder → high.asn1.Encoder))

/-- `Null`'s `Type::encoded_len`. -/
opaque high.asn1.Null.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.Null → Result Std.Usize

/-- `Null`'s `Type::encode_with_tag`. -/
opaque high.asn1.Null.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.Null → high.asn1.Encoder → high.asn1.Tag → Result
    ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
    (high.asn1.Encoder → high.asn1.Encoder))

/-- `Null`'s derived `Debug`. -/
opaque high.asn1.Null.Insts.CoreFmtDebug.fmt
  :
  high.asn1.Null → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- `Any`'s derived `Debug`. -/
opaque high.asn1.Any.Insts.CoreFmtDebug.fmt
  :
  high.asn1.Any → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)

/-- `AlgorithmIdentifier`'s derived `Debug`. -/
opaque high.asn1.pkix.AlgorithmIdentifier.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.AlgorithmIdentifier → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `Pkcs8Version`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.Pkcs8Version.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.Pkcs8Version → Result Std.Usize

/-- `Pkcs8Version`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.Pkcs8Version.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.Pkcs8Version → high.asn1.Encoder → high.asn1.Tag →
    Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder
    × (high.asn1.Encoder → high.asn1.Encoder))

/-- `Pkcs8Version`'s derived `Debug`. -/
opaque high.asn1.pkix.Pkcs8Version.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.Pkcs8Version → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `OneAsymmetricKey`'s derived `Debug`. -/
opaque high.asn1.pkix.OneAsymmetricKey.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.OneAsymmetricKey → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `EcPrivateKey`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.EcPrivateKey.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.EcPrivateKey → Result Std.Usize

/-- `EcPrivateKey`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.EcPrivateKey.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.EcPrivateKey → high.asn1.Encoder → high.asn1.Tag →
    Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder
    × (high.asn1.Encoder → high.asn1.Encoder))

/-- `EcPrivateKeyVer`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.EcPrivateKeyVer.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.EcPrivateKeyVer → Result Std.Usize

/-- `EcPrivateKeyVer`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.EcPrivateKeyVer.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.EcPrivateKeyVer → high.asn1.Encoder → high.asn1.Tag →
    Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder
    × (high.asn1.Encoder → high.asn1.Encoder))

/-- `EcPrivateKeyVer`'s derived `Debug`. -/
opaque high.asn1.pkix.EcPrivateKeyVer.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.EcPrivateKeyVer → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `EcPrivateKey`'s derived `Debug`. -/
opaque high.asn1.pkix.EcPrivateKey.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.EcPrivateKey → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `SubjectPublicKeyInfo`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.SubjectPublicKeyInfo.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.SubjectPublicKeyInfo → Result Std.Usize

/-- `SubjectPublicKeyInfo`'s `Type::encode_with_tag`. -/
opaque
  high.asn1.pkix.SubjectPublicKeyInfo.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.SubjectPublicKeyInfo → high.asn1.Encoder → high.asn1.Tag
    → Result ((core.result.Result Std.Usize high.asn1.Error) ×
    high.asn1.Encoder × (high.asn1.Encoder → high.asn1.Encoder))

/-- `SubjectPublicKeyInfo`'s derived `Debug`. -/
opaque high.asn1.pkix.SubjectPublicKeyInfo.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.SubjectPublicKeyInfo → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `RSAPrivateKey`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.RSAPrivateKey.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.RSAPrivateKey → Result Std.Usize

/-- `RSAPrivateKey`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.RSAPrivateKey.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.RSAPrivateKey → high.asn1.Encoder → high.asn1.Tag →
    Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder
    × (high.asn1.Encoder → high.asn1.Encoder))

/-- `RSAPrivateKey`'s derived `Debug`. -/
opaque high.asn1.pkix.RSAPrivateKey.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.RSAPrivateKey → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `MlDsaSeedAndKey`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.MlDsaSeedAndKey.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.MlDsaSeedAndKey → Result Std.Usize

/-- `MlDsaSeedAndKey`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.MlDsaSeedAndKey.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.MlDsaSeedAndKey → high.asn1.Encoder → high.asn1.Tag →
    Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder
    × (high.asn1.Encoder → high.asn1.Encoder))

/-- `MlDsaSeedAndKey`'s derived `Debug`. -/
opaque high.asn1.pkix.MlDsaSeedAndKey.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.MlDsaSeedAndKey → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `MlDsaPrivateKey`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.MlDsaPrivateKey.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.MlDsaPrivateKey → Result Std.Usize

/-- `MlDsaPrivateKey`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.MlDsaPrivateKey.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.MlDsaPrivateKey → high.asn1.Encoder → high.asn1.Tag →
    Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder
    × (high.asn1.Encoder → high.asn1.Encoder))

/-- `MlDsaPrivateKey`'s derived `Debug`. -/
opaque high.asn1.pkix.MlDsaPrivateKey.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.MlDsaPrivateKey → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `Version`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.Version.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.Version → Result Std.Usize

/-- `Version`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.Version.Insts.RindHighAsn1Type.encode_with_tag
  :
  high.asn1.pkix.Version → high.asn1.Encoder → high.asn1.Tag →
    Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder
    × (high.asn1.Encoder → high.asn1.Encoder))

/-- `Version`'s derived `Debug`. -/
opaque high.asn1.pkix.Version.Insts.CoreFmtDebug.fmt
  :
  high.asn1.pkix.Version → core.fmt.Formatter → Result
    ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `EcdsaSigValue`'s `Type::encoded_len`. -/
opaque high.asn1.pkix.EcdsaSigValue.Insts.RindHighAsn1Type.encoded_len
  : high.asn1.pkix.EcdsaSigValue → Result Std.Usize

end rind.der
