module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The type the DER translation, `Rind.Der.Funs`, leaves opaque: the encoder,
whose methods hold nested mutable borrows Aeneas cannot translate and which
no DER decoding reaches. -/

namespace rind.der

/-- `high::asn1::Encoder`. -/
opaque high.asn1.Encoder : Type

end rind.der
