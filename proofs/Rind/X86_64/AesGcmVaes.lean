module
public import Rind.X86_64.VaesUpdate
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-GCM's key setup, seal, and open on the VAES tiers

On CPUs with VAES and VPCLMULQDQ, `AesGcm::new` keys BoringSSL's 256-bit
kernels, with Vale's routines for short opens, or with AVX-512 its 512-bit
kernels, with verified-garbage's on Zen 5. `Rind.X86_64.VaesUpdate` proves
each tier's seal and open from a table made from the hash key; this file
proves `new` makes one, and states `encrypt`, `decrypt`, and `tagged_from` in
the form `Rind.X86_64.AesGcmAead` and `Rind.X86_64.AesGcmAny` take.
-/

namespace rind.x86_64

open low.x86_64.aes_gcm_vaes

/-- rind runs a VAES tier of AES-GCM on this CPU: its entry guard passes, and
its CPU-feature checks find AES-NI and PCLMULQDQ, and then either the AVX-512
tier, with its core's Zen 5 test and lazy verified-garbage key, a cell
`LazyVgKey::with` makes empty (`VgCellEmpty`), or the AVX2 one, with AVX and
MOVBE for Vale's routines. None reads an input. -/
def RunsVaesAesGcm : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  (∃ hw, low.x86_64.cpu.HaveAesHardware.check = ok (some hw)) ∧
  (∃ s, low.x86_64.cpu.HaveSsse3.check = ok s) ∧
  ((∃ token zen5 vg, low.x86_64.cpu.HaveAvx512ForAesGcm.check = ok (some token) ∧
      low.x86_64.cpu.HaveAvx512ForAesGcm.is_zen5 token = ok zen5 ∧
      core.bool.Bool.then low.x86_64.ghash.GhashTableAvx512.new.closure.Insts.CoreOpsFunctionFnOnceTupleLazyVgKey
        zen5 token = ok vg ∧ ∀ c, vg = some c → VgCellEmpty c) ∨
    (low.x86_64.cpu.HaveAvx512ForAesGcm.check = ok none ∧
      ∃ token movbe, low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = ok (some token) ∧
        low.x86_64.cpu.HaveVaesAvx2ForAesGcm.avx_movbe token = ok movbe))

theorem RunsVaesAesGcm.aesNi (h : RunsVaesAesGcm) : RunsAesHw :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- An AES-GCM key on a VAES tier, for the AES key `kw` and `alg`: FIPS 197's
round keys, and a table made from the hash key `h`: on the AVX2 tier the
kernel's, the PCLMULQDQ powers, and, unless the key is AES-192, the powers
`hkeys_reqs_pub` requires; on the AVX-512 tier the kernel's, the PCLMULQDQ
powers, and a verified-garbage cell, if it has one, `VgCellFor` the key. -/
def VaesReady (alg : Algorithm) (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) : Prop :=
  ∃ (hk : low.x86_64.aes.HwKey) (h : U128), g.key = .Hw hk ∧ HwKeyIs alg kw hk ∧ kw.length = nk alg ∧
    toPoly h.bv = polyLE (aesEncrypt alg kw (mkfour 0 0 0 0)) ∧
    ((∃ token vale, g.gh = .VaesAvx2 (VaesKernel.new h (.Avx2 token)) vale ∧
        TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) (VaesKernel.new h (.Avx2 token)).lowPowers ∧
        (alg ≠ .AES_192 → KernelKeys alg hk kw vale)) ∨
      ∃ t token, g.gh = .Avx512 t ∧ t.vaes = VaesKernel.new h (.Avx512 token) ∧
        TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t.vaes.lowPowers ∧
        ∀ c, t.vg = some c → VgCellFor c hk)

/-- `AesGcm::new` on a VAES tier sets up FIPS 197's round keys and its table
from the hash key. -/
theorem aes_gcm_new_vaes_spec (h : RunsVaesAesGcm) (alg : Algorithm) (key : Slice U8)
    (hk : KeyLen alg key.length) :
    mid.aes_gcm.AesGcm.new key ⦃ g => VaesReady alg (seqNat8ToSeqNat32LE (bvs key.val)) g ⦄ := by
  have hni := h.aesNi
  obtain ⟨⟨e, he⟩, ⟨hw, hhw⟩, -, htier⟩ := h
  set kw := seqNat8ToSeqNat32LE (bvs key.val)
  have hkl : kw.length = nk alg := by
    rcases hk with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;> simp [kw, seqNat8ToSeqNat32LE_length, bvs, hl, nk]
  have hkey : mid.aes.expand_key key ⦃ k => ∃ hwk, k = .Hw hwk ∧ HwKeyIs alg kw hwk ⦄ := by
    rcases hk with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · exact WP.spec_mono (expand_key128_spec hni key hl) fun k ⟨k128, hk1, hk2⟩ => ⟨_, hk1, rfl, hk2⟩
    · exact WP.spec_mono (expand_key192_spec hni key hl) fun k ⟨k192, hk1, hk2⟩ => ⟨_, hk1, rfl, hk2⟩
    · exact WP.spec_mono (expand_key256_spec hni key hl) fun k ⟨k256, hk1, hk2⟩ => ⟨_, hk1, rfl, hk2⟩
  unfold mid.aes_gcm.AesGcm.new
  rw [he, bind_ok]
  apply WP.spec_bind hkey
  rintro _ ⟨hwk, rfl, hwk_is⟩
  simp only [encrypt_zero hwk alg kw hwk_is, bind_ok, lift]
  generalize hdef : core.num.U128.from_be_bytes (storeBytes (aesEncrypt alg kw (mkfour 0 0 0 0))) = hash
  have hbv : hash.bv = reverseBytesQuad32 (aesEncrypt alg kw (mkfour 0 0 0 0)) := hdef ▸ from_be_bytes_store _
  have hpoly : toPoly hash.bv = polyLE (aesEncrypt alg kw (mkfour 0 0 0 0)) := by rw [hbv]; rfl
  rcases htier with ⟨token, zen5, vg, h512, hzen, hvg, hempty⟩ | ⟨h512, token, movbe, h2, hm⟩
  · obtain ⟨t, hnew, -, htc, -, htvg, hv⟩ := avx512_new_tables hash token zen5 vg hzen hvg
    simp only [low.x86_64.ghash.GhashTable.new, hhw, h512, hnew, bind_ok, WP.spec_ok]
    exact ⟨hwk, hash, rfl, hwk_is, hkl, hpoly,
      .inr ⟨t, token, rfl, hv, hpoly ▸ htc, fun c hc => .inl (hempty c (htvg ▸ hc))⟩⟩
  · obtain ⟨v, hnew, ht, hv⟩ := avx2_new_tables hash hw token movbe hhw h512 h2 hm
    rw [hnew, bind_ok, WP.spec_ok]
    refine ⟨hwk, hash, rfl, hwk_is, hkl, hpoly, .inl ⟨token, v, rfl, hpoly ▸ ht, fun h192 => ?_⟩⟩
    refine ⟨hkl, ?_, hbv ▸ hv⟩
    cases hwk with
    | Aes128 k | Aes256 k => exact hwk_is
    | Aes192 k => exact h192 hwk_is.1

/-- `AesGcm::encrypt` on a VAES tier: AAD of 2^61 bytes or more, or a message
past 2^36 - 32 bytes, is refused, the buffer and tag left as they were;
otherwise the ciphertext in place and the tag are AES-GCM's. -/
theorem aes_gcm_encrypt_vaes (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) (hg : VaesReady alg kw g)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    mid.aes_gcm.AesGcm.encrypt g nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  obtain ⟨hk, h, hkey, hhk, hkl, hh, hgt⟩ := hg
  obtain ⟨key, gh⟩ := g
  simp only at hkey
  subst hkey
  rcases hgt with ⟨token, vale, rfl, ht, -⟩ | ⟨t, token, rfl, hv, htc, hvgc⟩
  · have hc : ClmulOf (.VaesAvx2 (VaesKernel.new h (.Avx2 token)) vale) _ := .inr (.inr ⟨_, vale, rfl, rfl⟩)
    exact aes_gcm_encrypt_avx2 he alg kw hk _ _ vale rfl hhk ht nonce aad inout tag
      fun j0 y0 hy _ => vaes_cipher_of_bulk true _ hk alg kw hhk _ j0 y0 hy inout
        (avx2_bulk true h token hk alg kw hhk hh j0 inout) (hc.ghashOf (small_toPoly _) ht)
  · obtain ⟨raw, rfl, hlen⟩ : ∃ raw, kw = seqNat8ToSeqNat32LE raw ∧ raw.length = 4 * nk alg :=
      ⟨seqNat32ToSeqNat8LE kw, (seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE kw).symm, by
        simp [seqNat32ToSeqNat8LE, hkl, Nat.mul_comm]⟩
    have hp := hh ▸ avx512Powers_of t h token hv
    rw [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)]
    exact aes_gcm_encrypt_avx512 he hk alg raw hhk hlen t hp htc hvgc nonce aad inout tag
      fun j0 y0 hy hb => vaes_cipher_of_bulk true t.vaes hk alg _ hhk _ j0 y0 hy inout
        (hv ▸ avx512_bulk true h token hk alg _ hhk hh j0 inout) (avx512_ghashOf _ (small_toPoly _) t hp htc)

/-- `AesGcm::decrypt` on a VAES tier: refused as `encrypt` is, the buffer left
as it was; otherwise it succeeds exactly when the tag is AES-GCM's, leaving
the plaintext in place, and otherwise fails, leaving zeros. -/
theorem aes_gcm_decrypt_vaes (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (kw : List (BitVec 32)) (g : mid.aes_gcm.AesGcm) (hg : VaesReady alg kw g)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    mid.aes_gcm.AesGcm.decrypt g nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let out := gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
          (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨hk, h, hkey, hhk, hkl, hh, hgt⟩ := hg
  obtain ⟨key, gh⟩ := g
  simp only at hkey
  subst hkey
  rcases hgt with ⟨token, vale, rfl, ht, hvale⟩ | ⟨t, token, rfl, hv, htc, hvgc⟩
  · have hc : ClmulOf (.VaesAvx2 (VaesKernel.new h (.Avx2 token)) vale) _ := .inr (.inr ⟨_, vale, rfl, rfl⟩)
    exact aes_gcm_decrypt_avx2 he hheld alg kw hk _ _ vale rfl hhk hvale ht nonce aad inout tag
      fun j0 y0 hy _ => vaes_cipher_of_bulk false _ hk alg kw hhk _ j0 y0 hy inout
        (avx2_bulk false h token hk alg kw hhk hh j0 inout) (hc.ghashOf (small_toPoly _) ht)
  · obtain ⟨raw, rfl, hlen⟩ : ∃ raw, kw = seqNat8ToSeqNat32LE raw ∧ raw.length = 4 * nk alg :=
      ⟨seqNat32ToSeqNat8LE kw, (seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE kw).symm, by
        simp [seqNat32ToSeqNat8LE, hkl, Nat.mul_comm]⟩
    have hp := hh ▸ avx512Powers_of t h token hv
    rw [seqNat32ToSeqNat8LE_seqNat8ToSeqNat32LE raw (by omega)]
    exact aes_gcm_decrypt_avx512 he hheld hk alg raw hhk hlen t hp htc hvgc nonce aad inout tag
      fun j0 y0 hy hb => vaes_cipher_of_bulk false t.vaes hk alg _ hhk _ j0 y0 hy inout
        (hv ▸ avx512_bulk false h token hk alg _ hhk hh j0 inout) (avx512_ghashOf _ (small_toPoly _) t hp htc)

/-- On a VAES tier, `tagged_from` ciphers the message from the counter after
`j0` and computes the tag from `j0`, for either direction, and the table
hashes as GHASH under the key; its PCLMULQDQ powers are what
`initial_counter` takes. -/
theorem VaesReady.tagged {alg : Algorithm} {kw : List (BitVec 32)} {g : mid.aes_gcm.AesGcm}
    (hg : VaesReady alg kw g) :
    ∃ hk t, g.key = .Hw hk ∧ HwKeyIs alg kw hk ∧ TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t ∧
      (ClmulOf g.gh t ∨ ∃ a, g.gh = .Avx512 a ∧ a.vaes.lowPowers = t) ∧
      GhashOf (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) g.gh ∧
      ∀ (ENC : Bool) (j0 : Quad32) (y0 : Std.Array U8 16#usize), loadBytes y0.val = reverseBytesQuad32 j0 →
        ∀ aad inout : Slice U8, inout.length < 2 ^ 61 →
        low.x86_64.aes_gcm.tagged_from ENC (.Hw hk) g.gh y0 aad inout ⦃ r =>
          r.2.length = inout.length ∧
          bvs r.2.val = gctrEncrypt (inc32 j0 1) (bvs inout.val) alg kw ∧
          bvs r.1.val = gctrEncrypt j0 (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0))
            (bvs aad.val) (bvs (if ENC then r.2.val else inout.val)))) alg kw ⦄ := by
  obtain ⟨hk, h, hkey, hhk, -, hh, hgt⟩ := hg
  rcases hgt with ⟨token, vale, hgh, ht, -⟩ | ⟨t, token, hgh, hv, htc, -⟩
  · have hc : ClmulOf g.gh _ := .inr (.inr ⟨_, vale, hgh, rfl⟩)
    refine ⟨hk, _, hkey, hhk, ht, .inl hc, hc.ghashOf (small_toPoly _) ht, ?_⟩
    intro ENC j0 y0 hy aad inout hin
    rw [hgh] at hc ⊢
    exact tagged_from_of_cipher ENC hk alg kw hhk _ ht _ (.inl hc) j0 y0 hy aad inout hin
      (cipher_avx2_dispatch ENC hk alg kw hhk _ ht _ vale rfl j0 y0 hy aad inout fun _ =>
        vaes_cipher_of_bulk ENC _ hk alg kw hhk _ j0 y0 hy inout
          (avx2_bulk ENC h token hk alg kw hhk hh j0 inout) (hc.ghashOf (small_toPoly _) ht))
  · have hp := hh ▸ avx512Powers_of t h token hv
    refine ⟨hk, t.vaes.lowPowers, hkey, hhk, htc, .inr ⟨t, hgh, rfl⟩, hgh ▸ avx512_ghashOf _ (small_toPoly _) t hp htc, ?_⟩
    intro ENC j0 y0 hy aad inout hin
    rw [hgh]
    exact tagged_from_of_cipher ENC hk alg kw hhk t.vaes.lowPowers htc _ (.inr ⟨t, rfl, rfl⟩) j0 y0 hy aad inout hin
      (cipher_avx512_dispatch ENC hk alg kw hhk t hp htc j0 y0 hy aad inout fun _ =>
        vaes_cipher_of_bulk ENC t.vaes hk alg kw hhk _ j0 y0 hy inout
          (hv ▸ avx512_bulk ENC h token hk alg kw hhk hh j0 inout) (avx512_ghashOf _ (small_toPoly _) t hp htc))

end rind.x86_64
