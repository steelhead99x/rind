module
public import Rind.Portable.AesSchedule
public import Rind.Portable.Entry
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# The portable `mid::aes` keys

`mid::aes`'s key expansion over `low::portable::aes`'s keys, under the names x86_64's cipher
proofs read, which `admin/prove` copies over this module. It copies this one for the MCUs.
-/

namespace rind.portable.aes
open rind.portable.low.portable.aes_nohw

/-- A byte array's bytes. -/
abbrev bvs (l : List U8) : List (BitVec 8) := l.map (·.bv)

theorem bvs_inj (x y : List U8) : bvs x = bvs y ↔ x = y :=
  (List.map_injective_iff.mpr fun a b h => by cases a; cases b; simp_all).eq_iff

/-- The key holds FIPS 197's round keys of `key`. -/
def AesIs (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) : Prop :=
  ScheduleIs alg (seqNat8ToSeqNat32LE key) k

/-- The decryption key holds the same round keys, which the inverse cipher runs backwards. -/
def AesDecIs (alg : Algorithm) (key : List (BitVec 8)) (k : low.portable.aes.AesDecKey) : Prop :=
  ScheduleIs alg (seqNat8ToSeqNat32LE key) k

/-- The entry guards pass. This backend checks no CPU feature. -/
abbrev RunsAes : Prop := Runs

private theorem keyLen {alg : Algorithm} {key : Slice U8} (hk : key.length = 4 * nk alg) : KeyLen alg key.length := by
  cases alg <;> simp_all [KeyLen, nk]

private theorem expand_copy_eq (n : Usize) (key : Slice U8) (hn : n.val ≤ 32) (hk : key.length = n.val) :
    mid.aes.expand_copy n key = low.portable.aes.AesKey.new key := by
  have h1 : n.val ≤ (Std.Array.repeat 32#usize 0#u8).to_slice.length := by simpa using hn
  simp only [mid.aes.expand_copy, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, h1, ite_true, bind_ok,
    core.slice.Slice.copy_from_slice, low.ct.secret_slice]
  simp
  split
  · simp only [bind_ok]
  · rename_i hne
    exact absurd (by apply UScalar.eq_of_val_eq; simpa [List.slice, hn] using hk.symm) hne

/-- `mid::aes::expand_key` passes `AesKey::new` its key unchanged. -/
theorem expand_key_eq (key : Slice U8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    mid.aes.expand_key key = low.portable.aes.AesKey.new key := by
  rcases hk with hk | hk | hk <;> have hv : key.len.val = _ := (Slice.len_val key).trans hk
  · have h : key.len = 16#usize := by scalar_tac
    unfold mid.aes.expand_key
    simp (config := { decide := true }) [h, expand_copy_eq 16#usize key (by decide) hk]
  · have h : key.len = 24#usize := by scalar_tac
    unfold mid.aes.expand_key
    simp (config := { decide := true }) [h, expand_copy_eq 24#usize key (by decide) hk]
  · have h : key.len = 32#usize := by scalar_tac
    unfold mid.aes.expand_key
    simp (config := { decide := true }) [h, expand_copy_eq 32#usize key (by decide) hk]

/-- `mid::aes::expand_dec_key` passes `AesDecKey::new` its key unchanged. -/
theorem expand_dec_key_eq (key : Slice U8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    mid.aes.expand_dec_key key = low.portable.aes.AesDecKey.new key := by
  rcases hk with hk | hk | hk <;>
    simp (config := { decide := true }) [mid.aes.expand_dec_key, mid.aes.copy_dec_key,
      core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      core.slice.Slice.copy_from_slice, low.ct.secret_slice, hk]
  all_goals
    split
    · simp only [bind_ok]
    · rename_i hne
      exact absurd (by apply UScalar.eq_of_val_eq; simp [hk]) hne

/-- `AesKey::new` of a key of `alg`'s length holds its round keys. -/
theorem enc_key_new_mode_spec (_h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    low.portable.aes.AesKey.new key ⦃ k => AesIs alg (bvs key.val) k ⦄ :=
  aes_key_new_spec alg key (keyLen hk)

/-- `expand_key` of a key of `alg`'s length holds its round keys. -/
theorem expand_key_mode_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => AesIs alg (bvs key.val) k ⦄ := by
  rw [expand_key_eq key (by cases alg <;> simp only [nk] at hk <;> omega)]
  exact enc_key_new_mode_spec h alg key hk

/-- `AesDecKey::new` of a key of `alg`'s length holds its round keys. -/
theorem dec_key_new_mode_spec (_h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    low.portable.aes.AesDecKey.new key ⦃ k => AesDecIs alg (bvs key.val) k ⦄ :=
  aes_dec_key_new_spec alg key (keyLen hk)

private theorem result_eq {α : Type} {m : Result α} {x : α} (h : m ⦃ r => r = x ⦄) : m = ok x := by
  cases m with
  | ret r => exact congrArg ok ((WP.spec_ok r).mp h)
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-- Encryption under the key is FIPS 197's cipher. -/
theorem aes_encrypt (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k)
    (b : Std.Array U8 16#usize) :
    low.portable.aes.AesKey.encrypt_block k b =
      ok (storeBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 (bvs b.val)))) :=
  result_eq (aes_key_encrypt_block_spec hk b)

/-- Decryption under the key is FIPS 197's inverse cipher. -/
theorem aes_decrypt (alg : Algorithm) (key : List (BitVec 8)) (k : low.portable.aes.AesDecKey)
    (hk : AesDecIs alg key k) (b : Std.Array U8 16#usize) :
    low.portable.aes.AesDecKey.decrypt_block k b =
      ok (storeBytes (aesDecrypt alg (seqNat8ToSeqNat32LE key) (loadBytes b.val))) :=
  result_eq (aes_dec_key_decrypt_block_spec hk b)

end rind.portable.aes
