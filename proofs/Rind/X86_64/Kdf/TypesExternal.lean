module
public import Rind.X86_64.HmacDispatch
public import Rind.X86_64.QuicDispatch
public import Rind.X86_64.AeadDispatch
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The types the x86_64 HKDF and PBKDF2 translation, `Rind.X86_64.Kdf.Funs`,
leaves opaque: the HMAC and digest APIs' and the entry
guard, which it reaches as `Rind.X86_64.HmacDispatch` and the translation below
define them, in the namespace above its own. -/

namespace rind.x86_64.kdf

-- BEGIN symmetric (x86_64 and aarch64 share the Symmetric dispatch family)
abbrev aead.quic.Algorithm := rind.x86_64.symmetric.aead.quic.Algorithm
abbrev aead.quic.HeaderProtectionKey := rind.x86_64.symmetric.aead.quic.HeaderProtectionKey
abbrev aead.Algorithm := rind.x86_64.symmetric.aead.Algorithm
abbrev aead.Key := rind.x86_64.symmetric.aead.Key
abbrev aead.Tag := rind.x86_64.symmetric.aead.Tag

/-- Each KEM static supplies a constructor table. Keep its type and the
tables opaque together, so witnesses can supply one without assuming
anything about the functions or the equality of two tables. -/
opaque high.hpke.tables : Σ T : Type, U16 → T := ⟨U16, id⟩

/-- The schedule reads the KEM identifier without calling its constructors. -/
abbrev high.hpke.Ops := high.hpke.tables.1
-- END symmetric

-- BEGIN vg (x86_64 and portable only: aarch64 translates `mid::pbkdf2_vg`)
/-- `mid::pbkdf2_vg::Algorithm` and `Key`: PBKDF2 on pyca/verified-garbage's
routine, which no CPU of this target runs. -/
opaque mid.pbkdf2_vg.Algorithm : Type
opaque mid.pbkdf2_vg.Key : Type
-- END vg

end rind.x86_64.kdf
