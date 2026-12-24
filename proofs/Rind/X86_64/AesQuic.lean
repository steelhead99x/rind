module
public import Rind.X86_64.AesCipher
public import Rind.X86_64.AesQuicDispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# `cipher::Aes` and AES header protection

`Rind.X86_64.AesKey` proves key expansion and block encryption for the
backends in `RunsAes` against FIPS 197. These theorems compose them through `mid::aes`,
for AES-128, AES-192, and AES-256, and, for header protection, which RFC 9001
defines for AES-128 and AES-256 alone, through `Rind.X86_64.QuicDispatch`'s
model of `aead::quic`'s dispatch. `admin/prove` writes the aarch64, portable
and MCU copies of this file, as it does `QuicDispatch`'s.
-/

namespace rind.x86_64
open rind.x86_64.symmetric rind.x86_64.aes

/-! ## The header-protection API, through the modelled dispatch -/

/-- An AES header-protection key is refused unless it is the algorithm's
length, and otherwise holds FIPS 197's round keys for its bytes. -/
theorem aes_header_new (h : RunsAes) (alg : Algorithm) (algorithm : aead.quic.Algorithm)
    (halg : (algorithm = aead.quic.AES_128 ∧ alg = .AES_128) ∨
      (algorithm = aead.quic.AES_256 ∧ alg = .AES_256))
    (key : Slice U8) :
    aead.quic.HeaderProtectionKey.new algorithm key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok (.Aes k) ∧ AesIs alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  have hnew : ∃ c : cipher.Algorithm, c.key_len.val = 4 * nk alg ∧ algorithm.new = (fun key => do
      let r ← mid.aes.Aes.new c key
      match r with
      | .Ok a =>
        let m ← aead.quic.Masker.new a
        ok (.Ok (.Aes m))
      | .Err e => ok (.Err e)) := by
    rcases halg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨cipher.AES_128, rfl, rfl⟩
    · exact ⟨cipher.AES_256, rfl, rfl⟩
  obtain ⟨c, hc, hn⟩ := hnew
  have hx : algorithm.new key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok (.Aes k) ∧ AesIs alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
    rw [hn]
    apply WP.spec_bind (aes_new h alg c hc key)
    intro r hr
    by_cases hk : key.length = 4 * nk alg
    · rw [ite_eq_left hk] at hr
      obtain ⟨k, rfl, hk'⟩ := hr
      simp [aead.quic.Masker.new, WP.spec_ok, hk, hk']
    · rw [ite_eq_right hk] at hr
      subst hr
      simp [WP.spec_ok, hk]
  unfold aead.quic.HeaderProtectionKey.new
  apply WP.spec_bind hx
  intro r hr
  rcases r with k | e <;> exact (WP.spec_ok _).2 hr

/-- An AES header-protection key's mask for a sample: RFC 9001's, the first
five bytes of FIPS 197's cipher of the sample under the key. -/
theorem aes_header_mask (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k) (sample : Std.Array U8 16#usize) :
    aead.quic.HeaderProtectionKey.mask (.Aes k) sample ⦃ mask =>
      bvs mask.val = aesHeaderMask alg key (bvs sample.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold aead.quic.HeaderProtectionKey.mask aead.quic.Masker.mask
  simp only [mid.aes.Aes.Insts.RindAeadQuicMask.mask]
  unfold mid.aes.Aes.header_protection_mask low.ct.public_slice
  simp only [he, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, lift, bind_ok, aes_encrypt alg key k hk]
  have hl : (storeBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key)
      (leBytesToQuad32 (bvs sample.val)))).val.length = 16 := (storeBytes _).property
  step*
  rw [aesHeaderMask, aesBlock, ← store_bytes]
  apply List.ext_getElem (by simp [Std.Array.make, bvs, hl])
  intro j hj _
  have hj5 : j < 5 := by simpa [Std.Array.make, bvs] using hj
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals simp [Std.Array.make, bvs, i_post, i1_post, i2_post, i3_post, i4_post]

end rind.x86_64
