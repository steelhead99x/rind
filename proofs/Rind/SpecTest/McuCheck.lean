module
public import Rind.SpecTest.Framing
public import Rind.Mcu.CipherConstants
public import Rind.Mcu.GcmKey
public import Rind.Mcu.RsaDispatch
@[expose] public section

/-!
# The 32-bit microcontroller's hand models of Rust code, run

This translation runs the AEADs, and its RSA loader `Buffer::write`. It has an
executable of its own, as `Rind.SpecTest.PortableCheck` says. `proofs/docs/hand-models.md` lists which
request covers which model.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.server

namespace rind.spec.mcuModel
open rind.mcu rind.mcu.aes rind.mcu.symmetric rind.mcu.rsa

deriving instance Repr for high.asn1.Error
deriving instance Repr for error.KeyFormatError
deriving instance Repr for error.Error

/-- An open's result and the bytes it leaves before the tag. -/
def opened (r : core.result.Result (Slice U8) error.Error × Slice U8) : String :=
  s!"{outcome hexOf r.1} {hexOf r.2}"

/-- The AEAD statics, in the order `hand.rs` lists them. -/
def aeads : List aead.Algorithm :=
  [aead.AES_128_GCM, aead.AES_192_GCM, aead.AES_256_GCM, aead.CHACHA20_POLY1305]

/-- `message` sealed with its tag apart and appended, then `sealed` opened
with its last 16 bytes as the tag, in place and apart. -/
def aead (algorithm : aead.Algorithm) (key aad message sealed : Slice U8)
    (nonce : Std.Array U8 12#usize) : Result String := do
  let key ← aead.Key.new algorithm key
  match key with
  | .Err e => ok s!"0 {errorWord e}"
  | .Ok key =>
    let nonce := aead.Nonce.assume_unique_for_key nonce
    let (tag, body) ← aead.Key.seal_in_place_separate_tag key nonce aad message
    let (appended, whole) ← aead.Key.seal_in_place_append_tag VecAsMut VecExtend key nonce aad
      (coreModel.asVec message)
    let inPlace ← aead.Key.open_in_place key nonce aad sealed
    let body' := sealed.val.take (sealed.length - 16)
    let tag' := coreModel.array 16#usize (sealed.val.drop (sealed.length - 16))
    let apart ← aead.Key.open_in_place_separate_tag key nonce aad ⟨tag'⟩
      (Slice.from body' (by have := sealed.property; simp [body']; omega))
    ok (String.intercalate " " [outcome (fun t => hexOf t.bytes.to_slice) tag, hexOf body,
      verdict appended, hexOf whole.deref, opened inPlace, opened apart])

/-- The custom-IV key's AES statics and tag lengths, in the order `hand.rs` lists them. -/
def ciphers : List cipher.Algorithm := [cipher.AES_128, cipher.AES_192, cipher.AES_256]
def tagLengths : List aead.gcm.TagLength :=
  [.Full, .Truncated120, .Truncated112, .Truncated104, .Truncated96, .Truncated64, .Truncated32]

/-- As `aead`, for `aead::gcm::Key`, whose separate tag is `tag`. -/
def gcm (algorithm : cipher.Algorithm) (length : aead.gcm.TagLength)
    (key iv aad message sealed tag : Slice U8) : Result String := do
  let key ← aead.gcm.Key.new algorithm key length
  match key with
  | .Err e => ok s!"0 {errorWord e}"
  | .Ok key =>
    let (sealedTag, body) ← aead.gcm.Key.seal_in_place_separate_tag key ⟨iv⟩ aad message
    let (appended, whole) ← aead.gcm.Key.seal_in_place_append_tag VecAsMut VecExtend key ⟨iv⟩ aad
      (coreModel.asVec message)
    let inPlace ← aead.gcm.Key.open_in_place key ⟨iv⟩ aad sealed
    let apart ← aead.gcm.Key.open_in_place_separate_tag key ⟨iv⟩ aad tag message
    ok (String.intercalate " " [outcome (fun t => hexOf (aead.gcm.Tag.as_ref t)) sealedTag, hexOf body,
      verdict appended, hexOf whole.deref, opened inPlace, opened apart])

/-- XChaCha20-Poly1305's open. Its seal draws a nonce, so nothing here runs it. -/
def xchacha (key : Std.Array U8 32#usize) (nonce : Std.Array U8 24#usize) (aad sealed : Slice U8) :
    Result String := do
  let key ← aead.RandomizedNonceKey.new key
  let result ← aead.RandomizedNonceKey.open_in_place key (aead.RandomNonce.from nonce) aad sealed
  ok (opened result)

section
open high.signature.rsa

/-- The verification statics, in `rind::rsa::verify`'s order. -/
def algorithms : List VerificationAlgorithm := [
  verify.PKCS1_SHA256, verify.PKCS1_SHA384, verify.PKCS1_SHA512,
  verify.PSS_SHA256, verify.PSS_SHA384, verify.PSS_SHA512,
  verify.PSS_SHA256_ANY_SALT, verify.PSS_SHA384_ANY_SALT, verify.PSS_SHA512_ANY_SALT,
  verify.legacy.PKCS1_SHA1, verify.legacy.PKCS1_1024_SHA1, verify.legacy.PKCS1_1024_SHA256,
  verify.legacy.PKCS1_1024_SHA512, verify.legacy.PKCS1_3072_SHA384]

/-- A public key loaded, its PKCS#1 DER, and `signature` verified with it. -/
def rsa (load : Result (core.result.Result PublicKey error.Error))
    (algorithm : VerificationAlgorithm) (message signature : Slice U8) : Result String := do
  let key ← load
  match key with
  | .Err e => ok s!"0 {errorWord e}"
  | .Ok key =>
    -- `from_key` runs the same `write` but keeps none of what it wrote.
    let der ← high.signature.Buffer.write 1088#usize (high.rsa.VerifyingKey.to_pkcs1_der key.key)
    let der ← match der with
      | .Ok der => high.signature.Buffer.Insts.CoreConvertAsRefSliceU8.as_ref der
      | .Err _ => fail .panic
    let checked ← PublicKey.verify key algorithm message signature
    ok s!"1 {hexOf der} {verdict checked}"

end

def answer (args : List Arg) (_ : Bool) : Except String String := do
  match args with
  | [.text "aead-model", algorithm, key, nonce, aad, message, sealed] =>
    let some algorithm := aeads[← nat algorithm]? | throw "no such algorithm"
    modelOutput id (aead algorithm (← slice key) (← slice aad) (← slice message) (← slice sealed)
      (← arrayN 12#usize nonce))
  | [.text "gcm-model", algorithm, length, key, iv, aad, message, sealed, tag] =>
    let some algorithm := ciphers[← nat algorithm]? | throw "no such algorithm"
    let some length := tagLengths[← nat length]? | throw "no such tag length"
    modelOutput id (gcm algorithm length (← slice key) (← slice iv) (← slice aad) (← slice message)
      (← slice sealed) (← slice tag))
  | [.text "xchacha-model", key, nonce, aad, sealed] =>
    modelOutput id (xchacha (← arrayN 32#usize key) (← arrayN 24#usize nonce) (← slice aad)
      (← slice sealed))
  | .text "rsa-model" :: algorithm :: message :: signature :: key =>
    let some algorithm := algorithms[← nat algorithm]? | throw "no such algorithm"
    let load ← match key with
      | [.text "pkcs1", der] => pure (high.signature.rsa.PublicKey.from_pkcs1 (← slice der))
      | [.text "spki", der] => pure (high.signature.rsa.PublicKey.from_spki (← slice der))
      | [.text "components", n, e] =>
        pure (high.signature.rsa.PublicKey.from_components (← slice n) (← slice e))
      | _ => throw "no such key"
    modelOutput id (rsa load algorithm (← slice message) (← slice signature))
  | _ => throw s!"no request {args.map Arg.asText}"

end rind.spec.mcuModel

open rind.spec in
def main := server.serve "mcu-check" mcuModel.answer
