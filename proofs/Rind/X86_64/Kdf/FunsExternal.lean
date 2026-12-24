module
public import Rind.X86_64.HkdfExpand
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The functions the x86_64 HKDF and PBKDF2 translation leaves opaque, beside
the HMAC API's, which `Rind.X86_64.HmacDispatch` models, and HKDF-Expand's
loop, which `Rind.X86_64.HkdfExpand` does: each as the Rust standard library
or rind defines it. -/

namespace rind.x86_64.kdf

/-- `Digest`'s derived `Clone`, which copies its algorithm and bytes. -/
def high.digest.Digest.Insts.CoreCloneClone.clone (d : high.digest.Digest) :
    Result high.digest.Digest :=
  ok d

-- BEGIN aead (requires the target's HPKE translation, which needs its AEAD model)
/-- Wiping a value, which no proof observes: the translation ignores drops.
HPKE's `Exporter` drops through it, under this translation's own copy of the
`Zeroable` trait. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T
-- END aead

-- BEGIN vg (x86_64 and portable only: aarch64 translates `mid::pbkdf2_vg`)
/-! PBKDF2 on pyca/verified-garbage's routine (`mid::pbkdf2_vg`), which no CPU
of this target runs, left opaque. -/

/-- `pbkdf2_vg::Key::new`. -/
opaque mid.pbkdf2_vg.Key.new (algorithm : mid.pbkdf2_vg.Algorithm) (secret : Slice Std.U8) :
    Result (Option mid.pbkdf2_vg.Key)

/-- `pbkdf2_vg::Key::derive`. -/
opaque mid.pbkdf2_vg.Key.derive (self : mid.pbkdf2_vg.Key)
    (iterations : core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner)
    (salt out : Slice Std.U8) :
    Result ((core.result.Result Unit error.Error) × (Slice Std.U8))

/-- `pbkdf2_vg::Key::verify`. -/
opaque mid.pbkdf2_vg.Key.verify (self : mid.pbkdf2_vg.Key)
    (iterations : core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner)
    (salt previously_derived : Slice Std.U8) :
    Result (core.result.Result Unit error.Error)
-- END vg

/-! The header and AEAD models, lifted into what this translation calls them
in. Each lift is what the Rust does: `key_len` is pure, and the `new`s return
the error type this translation defines, not the models' own copy of it.
Refusing a key is `fail .panic`, which is what `expect` does when the KeyType
impls call them, so each KeyType impl panics exactly where it does. -/

/-- `quic::Algorithm::key_len`. -/
def aead.quic.Algorithm.key_len (self : aead.quic.Algorithm) : Result Usize :=
  ok (rind.x86_64.symmetric.aead.quic.Algorithm.key_len self)

/-- `HeaderProtectionKey::new`, refusing as `expect` panics. -/
def aead.quic.HeaderProtectionKey.new (algorithm : aead.quic.Algorithm) (key : Slice Std.U8) :
    Result (core.result.Result aead.quic.HeaderProtectionKey error.Error) := do
  let r ← rind.x86_64.symmetric.aead.quic.HeaderProtectionKey.new algorithm key
  match r with
  | .Ok k => ok (.Ok k)
  | .Err _ => fail .panic

-- BEGIN aead (requires the target's AEAD model)
/-- The symmetric pass's AEAD errors, in the KDF pass's copy of Error.
Any other error would invalidate the AEAD contract. -/
def aead.result {T : Type} : core.result.Result T rind.x86_64.error.Error →
    Result (core.result.Result T error.Error)
  | .Ok v => ok (.Ok v)
  | .Err .WrongLength => ok (.Err .WrongLength)
  | .Err .DecryptFailed => ok (.Err .DecryptFailed)
  | .Err _ => fail .panic

def aead.Tag.Insts.CoreConvertAsRefSliceU8.as_ref (tag : aead.Tag) : Result (Slice U8) :=
  ok tag.bytes.to_slice

def aead.Key.seal_in_place_separate_tag (key : aead.Key) (nonce : aead.Nonce)
    (aad buf : Slice U8) : Result (core.result.Result aead.Tag error.Error × Slice U8) := do
  let (r, out) ← rind.x86_64.symmetric.aead.Key.seal_in_place_separate_tag key ⟨nonce⟩ aad buf
  let result ← aead.result r
  ok (result, out)

/-- The returned mutable borrow covers the plaintext prefix. On failure the
caller sees the AEAD's output, including any erasure, with the tag untouched. -/
def aead.Key.open_in_place (key : aead.Key) (nonce : aead.Nonce) (aad buf : Slice U8) :
    Result (core.result.Result (Slice U8) error.Error ×
      (core.result.Result (Slice U8) error.Error → Slice U8)) := do
  let (r, out) ← rind.x86_64.symmetric.aead.Key.open_in_place key ⟨nonce⟩ aad buf
  let result ← aead.result r
  ok (result, fun returned => buf.setSlice! 0 (match result, returned with
    | .Ok _, .Ok body => body.val
    | _, _ => out.val))

/-- `Algorithm::key_len`. -/
def aead.Algorithm.key_len (self : aead.Algorithm) : Result Usize :=
  ok (rind.x86_64.symmetric.aead.Algorithm.key_len self)

/-- `Key::new`, refusing as `expect` panics. -/
def aead.Key.new (algorithm : aead.Algorithm) (key : Slice Std.U8) :
    Result (core.result.Result aead.Key error.Error) := do
  let r ← rind.x86_64.symmetric.aead.Key.new algorithm key
  match r with
  | .Ok k => ok (.Ok k)
  | .Err _ => fail .panic
-- END aead

end rind.x86_64.kdf
