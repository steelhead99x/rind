module
public import Rind.Core
public import Rind.Der.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The functions the DER translation, `Rind.Der.Funs`, leaves opaque: the
encoding methods of the `Type` impls it reaches, over the opaque encoder, and
their `Debug` impls. No decoding calls them; `Rind.Core` models the standard
library the decoding does call. -/

namespace rind.der

/-- `low::ct::into_public`, the identity, at `bool`, the one type this
translation takes it at: Aeneas writes its argument, a `==`, as a `Prop`,
which this signature reads as a `Bool` through `decide`. -/
def low.ct.into_public (v : Bool) : Result Bool := ok v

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

end rind.der
