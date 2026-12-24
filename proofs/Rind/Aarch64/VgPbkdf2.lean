module
public import Rind.Aarch64.HmacApi
public import Rind.Aarch64.Generated.VgPbkdf2
public import Rind.Aarch64.Abi
public import Rind.VgPbkdf2
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# pyca/verified-garbage's PBKDF2 contracts on aarch64

`low::aarch64::pbkdf2_vg::Pbkdf2::derive` calls one of four of VG's routines,
by the hash its `Pbkdf2` names: `vg_pbkdf2_hmac_sha1_sha2` and
`vg_pbkdf2_hmac_sha256_sha2` on the crypto extension, and
`vg_pbkdf2_hmac_sha384_sha512` and `vg_pbkdf2_hmac_sha512_sha512` on the
SHA-512 instructions. Only `VgPbkdf2Audit` imports the registrations. It
supplies the execution proofs to `vg_derive_spec`, which relates the machine
result to RFC 8018 through `Rind.VgPbkdf2`.

The ABI rule binds the seven arguments and the output slice to machine
memory. The caller passes the normalized HMAC key (at most 128 bytes), a
Rust salt slice shorter than 2^63 bytes and at most 2^32 − 1 digest blocks
of output. Together they fit alongside the largest frame (3488 bytes).
The entry layout reserves the stack and separates writes from both inputs.
The low-level routine accepts an empty output, which `Key::derive` rejects.
-/

namespace rind.aarch64

/-- The routine `Pbkdf2::derive` runs for each HMAC algorithm. -/
def vgHash : high.hmac.Algorithm → low.aarch64.pbkdf2_vg.Hash
  | .HMAC_SHA1 => .Sha1
  | .HMAC_SHA256 => .Sha256
  | .HMAC_SHA384 => .Sha384
  | .HMAC_SHA512 => .Sha512

/-- VG's streaming hash for each HMAC algorithm. -/
def vgS : high.hmac.Algorithm → VG.Spec.Hmac.StreamingHash
  | .HMAC_SHA1 => VG.Spec.Hmac.sha1S
  | .HMAC_SHA256 => VG.Spec.Hmac.sha256S
  | .HMAC_SHA384 => VG.Spec.Hmac.sha384S
  | .HMAC_SHA512 => VG.Spec.Hmac.sha512S

theorem bv_ofBv (m : List Byte) : bv (ofBv m) = m := by
  simp [bv, ofBv, List.map_map, Function.comp_def]

theorem sha384Bytes_eq : VG.Spec.Sha512.sha384 = sha384Bytes := by
  funext m
  conv_lhs => rw [← bv_ofBv m]
  rw [sha384Bytes, bv, vg.sha384_eq, bv]

theorem sha512Bytes_eq : VG.Spec.Sha512.sha512 = sha512Bytes := by
  funext m
  conv_lhs => rw [← bv_ofBv m]
  rw [sha512Bytes, bv, vg.sha512_eq, bv]

theorem vgS_H (a : high.hmac.Algorithm) : (vgS a).H = ⟨hmacBlock a, hmacHash a⟩ := by
  cases a <;> simp only [vgS, VG.Spec.Hmac.sha1S, VG.Spec.Hmac.sha256S, VG.Spec.Hmac.sha384S,
    VG.Spec.Hmac.sha512S, VG.Spec.Hmac.sha1, VG.Spec.Hmac.sha256, VG.Spec.Hmac.sha384,
    VG.Spec.Hmac.sha512, hmacBlock, hmacHash, sha384Bytes_eq, sha512Bytes_eq]
  · rw [show VG.Spec.Sha1.hash = sha1.hash from funext vg.sha1_eq]
  · rw [show VG.Spec.Sha256.hash = sha256.hash from funext vg.sha256_eq]

theorem vgS_digestBytes (a : high.hmac.Algorithm) : (vgS a).digestBytes = tagLen a := by
  cases a <;> rfl

/-- VG's PBKDF2 under `a`'s hash is rind's, for an output it accepts. -/
theorem pbkdf2Hmac_eq (a : high.hmac.Algorithm) (P S : List Byte) (c L : Nat)
    (hL : L ≤ (2 ^ 32 - 1) * tagLen a) :
    VG.Spec.Pbkdf2.pbkdf2Hmac (vgS a) P S c L = some (pbkdf2 (hmacOf a) (tagLen a) P S c L) := by
  have hprf : VG.Spec.Hmac.hmac (vgS a).H = hmacOf a := by
    funext key text
    rw [vgS_H, vg.hmac_eq, hmacOf]
  rw [VG.Spec.Pbkdf2.pbkdf2Hmac, hprf, vgS_digestBytes, vg.pbkdf2_eq]
  simp only [show ¬ (2 ^ 32 - 1) * tagLen a < L by omega, ite_false]

/-- The low-level dispatch contract used by both derive and verify. -/
def RunsPbkdf2 : Prop :=
  ∀ (a : high.hmac.Algorithm) (password salt : Slice U8) (c : U32) (out : Slice U8),
    password.length ≤ 128 → salt.length < 2 ^ 63 →
    0 < c.val → out.length ≤ (2 ^ 32 - 1) * tagLen a →
    low.aarch64.pbkdf2_vg.Pbkdf2.derive (vgHash a) password salt c out ⦃ r =>
      r.length = out.length ∧
      bv r.val = pbkdf2 (hmacOf a) (tagLen a) (bv password.val) (bv salt.val) c.val out.length ⦄

theorem vg_derive_spec (run : ∀ a, Pbkdf2Exec (vgHash a) (vgS a)) : RunsPbkdf2 := by
  intro a password salt c out hp hs hc hl
  have hd : pbkdf2Digest (vgHash a) = tagLen a := by cases a <;> rfl
  apply WP.spec_mono (pbkdf2_ffi _ _ (run a) password salt c out hp hs hc (by rw [hd]; exact hl)
    (aapcs64_call.vgpbkdf2 (.derive _ _ _ _ _ hp hs hc _)))
  rintro r ⟨hr, post⟩
  rw [pbkdf2Hmac_eq a _ _ _ _ hl] at post
  exact ⟨hr, (Option.some.inj post).symm⟩

end rind.aarch64
