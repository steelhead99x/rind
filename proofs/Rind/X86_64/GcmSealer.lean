module
public import Rind.X86_64.GcmBackend
public import Rind.X86_64.GcmState
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.gcm

/-!
# Incremental AES-GCM through the public API

The postcondition follows the caller through any list of updates and the
consuming finish. Each successful update contributes its input and the bytes
actually returned in place. A refusal leaves both mutable arguments intact,
so the caller can continue. Only these ghost lists span more than one slice.
-/

namespace rind.x86_64
open rind.x86_64.aes rind.x86_64.symmetric

/-- A successful bind supplies its continuation with the value actually returned. -/
private theorem bound {α β} {m : Result α} {f : α → Result β} {p : β → Prop}
    (h : Std.bind m f ⦃ p ⦄) : ∃ x, m = ok x ∧ f x ⦃ p ⦄ := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa only [bind_ok] using h⟩
  | vis e k => simp only [bind_vis, WP.spec_vis] at h
  | div => simp only [bind_div, WP.spec_div] at h

-- BEGIN assembly
/-- AES-NI CTR also reads the round count. Keep the stronger schedule fact
from the very same expansion that built the GHASH table. -/
private theorem sealer_new_spec (h : RunsAesGcm) (alg : Algorithm) (key : Slice U8)
    (hl : key.length = 4 * nk alg) :
    mid.aes_gcm.AesGcm.new key ⦃ SealerReady alg (bvs key.val) ⦄ := by
  have hk : KeyLen alg key.length := by cases alg <;> simp_all [nk, KeyLen]
  have hg := aes_gcm_new_spec h alg key hk
  have ha := expand_key_mode_spec (sealer_runs h) alg key hl
  obtain ⟨_, he⟩ := (sealer_runs h).1
  simp only [mid.aes_gcm.AesGcm.new, he, bind_ok, lift] at hg ⊢
  obtain ⟨k, hex, rest⟩ := bound hg
  rw [hex, WP.spec_ok] at ha
  obtain ⟨_, hb, rest⟩ := bound rest
  obtain ⟨_, ht, rest⟩ := bound rest
  simp only [hex, bind_ok, hb, ht, WP.spec_ok] at rest ⊢
  exact ⟨rest, ha⟩
-- END assembly

/-- The observable contract for any partition. Rejected pieces can be followed
by further calls, and only successful pieces contribute to one-shot GCM. -/
def GcmSeals (d : Spec) (s : aead.Sealer) (plain cipher : Bytes) : List (Slice U8) → Prop
  | [] => s.finish ⦃ tag =>
      (bvs cipher, bvs tag.bytes.val) = gcmEncrypt d.alg d.key (bvs d.nonce.val) (bvs plain) (bvs d.aad) ⦄
  | input :: rest => s.update input ⦃ r =>
      if limit < plain.length + input.length then
        r = (.Err .WrongLength, s, input) ∧ GcmSeals d r.2.1 plain cipher rest
      else r.1 = .Ok () ∧ r.2.2.length = input.length ∧
        GcmSeals d r.2.1 (plain ++ input.val) (cipher ++ r.2.2.val) rest ⦄

private theorem updates {d : Spec} {cap : Nat} {g : mid.aes_gcm.AesGcm}
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g))
    (he : ∃ e, low.entry.Entry.new_secret = ok e) (pieces : List (Slice U8))
    (st : mid.gcm_sealer.State) (p c : Bytes) (ho : Output d 16 p c) (hs : mid.gcm_sealer.Sealing d st c) :
    GcmSeals d (.AesGcm g st) p c pieces := by
  induction pieces generalizing st p c with
  | nil =>
    simp only [GcmSeals, aead.Sealer.finish]
    apply WP.spec_bind (mid.gcm_sealer.finish_spec he g h hs)
    rintro ⟨tag, _⟩ htag
    refine (WP.spec_ok _).2 ?_
    have hc := Output.gctr (off := 1) ho
    change (bvs c, bvs tag.val) = (gctrEncrypt (inc32 d.j 1) (bvs p) d.alg d.kw, _)
    rw [← hc]
    exact Prod.ext rfl htag
  | cons input rest ih =>
    have hlen := ho.1
    simp only [GcmSeals, aead.Sealer.update]
    apply WP.spec_bind (mid.gcm_sealer.update_spec he g h hs input)
    rintro ⟨r, next, out⟩ hr
    refine (WP.spec_ok _).2 ?_
    dsimp only at hr ⊢
    rw [hlen] at hr
    by_cases tooLong : limit < p.length + input.length
    · rw [ite_eq_left tooLong] at hr ⊢
      simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      exact ⟨rfl, ih _ p c ho hs⟩
    · rw [ite_eq_right tooLong] at hr ⊢
      obtain ⟨hr1, hout, hs'⟩ := hr
      exact ⟨hr1, hout.1, ih next _ _ (ho.append hout) hs'⟩

/-- Start from any expanded AES-GCM key with the schedule and table for these bytes. -/
theorem sealer_of_key (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (g : mid.aes_gcm.AesGcm)
    (hg : SealerReady alg key g) (nonce : aead.Nonce) (aad : Slice U8) /- armv7: (haad32 : aad.length < 2 ^ 32) -/
    (pieces : List (Slice U8)) :
    aead.Sealer.new (.AesGcm g) nonce aad ⦃ started =>
      if 2^61 ≤ aad.length then started = .Err .WrongLength
      else ∃ s, started = .Ok s ∧ GcmSeals ⟨alg, key, nonce.bytes, aad.val⟩ s [] [] pieces ⦄ := by
  let d : Spec := ⟨alg, key, nonce.bytes, aad.val⟩
  have hc := sealer_methods d g hg
  simp only [aead.Sealer.new]
  apply WP.spec_bind (mid.gcm_sealer.new_spec (d := d) he g hc aad rfl (by omega))
  intro r hr
  by_cases ha : 2^61 ≤ aad.length
  · simp only [ha, ↓reduceIte] at hr ⊢
    subst hr
    exact (WP.spec_ok _).2 rfl
  · simp only [ha, ↓reduceIte] at hr ⊢
    obtain ⟨st, rfl, hs⟩ := hr
    exact (WP.spec_ok _).2 ⟨_, rfl, updates hc he pieces st [] [] ⟨rfl, by simp⟩ hs⟩

/-- Starting with an AES-GCM key, a 96-bit nonce and any AAD, every sequence
of updates followed by finish gives Vale's one-shot ciphertext and tag.
An oversized AAD is rejected before any sealer exists. -/
theorem aes_gcm_sealer (h : RunsAesGcm) (alg : Algorithm) (algorithm : aead.Algorithm)
    (halg : (algorithm = aead.AES_128_GCM ∧ alg = .AES_128) ∨ (algorithm = aead.AES_192_GCM ∧ alg = .AES_192) ∨
      (algorithm = aead.AES_256_GCM ∧ alg = .AES_256))
    (key : Slice U8) (nonce : aead.Nonce) (aad : Slice U8) /- armv7: (haad32 : aad.length < 2 ^ 32) -/
    (pieces : List (Slice U8)) :
    aead.Key.new algorithm key ⦃ r =>
      if key.length ≠ 4 * nk alg then r = .Err .WrongLength
      else ∃ k, r = .Ok k ∧ aead.Sealer.new k nonce aad ⦃ started =>
        if 2^61 ≤ aad.length then started = .Err .WrongLength
        else ∃ s, started = .Ok s ∧ GcmSeals ⟨alg, bvs key.val, nonce.bytes, aad.val⟩ s [] [] pieces ⦄ ⦄ := by
  have hlen : algorithm.key_len.val = 4 * nk alg := by
    rcases halg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hexp : algorithm.expand = aead.Expanded.expand mid.aes_gcm.AesGcm.Insts.RindAeadCipher := by
    rcases halg with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
  unfold aead.Key.new
  by_cases hl : key.length = 4 * nk alg
  · have heq : key.len = algorithm.key_len := by scalar_tac
    simp only [heq, ne_eq, not_true_eq_false, ite_false, hexp, aead.Expanded.expand, hl, Std.bind_assoc]
    apply WP.spec_bind (sealer_new_spec h alg key hl)
    intro g hg
    simp only [mid.aes_gcm.AesGcm.Insts.RindAeadCipher.inner, bind_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    exact sealer_of_key (sealer_entry h) alg _ g hg nonce aad /- armv7: haad32 -/ pieces
  · have hne : key.len ≠ algorithm.key_len := by intro he; apply hl; rw [← hlen, ← he]; simp
    simp only [ite_eq_left hne, ite_eq_left hl, WP.spec_ok]

end rind.x86_64
