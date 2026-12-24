module
public import Rind.X86_64.Curve25519.Funs
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.Curves.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The functions the x86_64 cross-curve translation, `Rind.X86_64.Curves.Funs`,
leaves opaque beyond those its sibling families' translations, the target's,
and their `FunsExternal`s define, in the namespace above its own, where they
keep the target's names. The key encoders remain opaque.
`admin/prove` writes the aarch64 copy.
-/

namespace rind.x86_64

open rind.x86_64.curves rind.x86_64.curve25519 rind.x86_64.nist

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.x25519.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p256.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p384.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p521.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

end rind.x86_64

