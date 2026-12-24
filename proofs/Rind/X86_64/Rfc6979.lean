module
public import Rind.X86_64.P256Ecdsa
public import Rind.X86_64.Hmac
public import Rind.X86_64.Sha512
-- BEGIN x86_64
public import Rind.X86_64.VgHmac
-- END x86_64
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist
namespace rind.x86_64
open high.hmac_drbg Rfc6979.Insts.RindMidRngRandomSource

/-! The signing generator defers the update with no data until the next
draw. Only V's length matters for the safety of the block-copy loop. -/

section
variable {H C S : Type} {inst : high.hash.Hash H C S} {hash : List Byte → List Byte}
  {B L : Nat} {Abs : List U8 → S → Prop} {Ctx : List U8 → C → Prop}
  (hs : HashSpec inst hash B L maxInput Abs Ctx)
  (keyed : ∀ key : Slice U8, key.length ≤ maxInput → /- armv7: key.length < 2 ^ 32 → -/
    high.hmac.HmacKey.with_key inst key ⦃ k => HmacKeyed Abs hash B (bv key.val) k ⦄)

private theorem asRef (s : Slice U8) :
    (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice U8)).as_ref s = ok s := rfl

include hs keyed in
private theorem round_length (st : State H C S) (sep : U8) (a b c : Slice U8)
    (hl : a.length + b.length + c.length ≤ 148) :
    State.round inst st sep a b c ⦃ st' => outLen st'.v.algorithm = L ⦄ := by
  have hB := hs.out.2.2.1
  have hmax : 512 ≤ maxInput := by unfold maxInput; scalar_tac
  have hk := outLen_le st.k.algorithm
  have hv := outLen_le st.v.algorithm
  have hl' : a.val.length + b.val.length + c.val.length ≤ 148 := hl
  unfold State.round
  step with digest_as_ref_spec st.k as ⟨s, hsl, _⟩
  step with keyed s (by omega) /- armv7: (by omega) -/ as ⟨k, hkey⟩
  step with hmac_start_spec hs _ k hkey as ⟨ctx, hctx⟩
  step with digest_as_ref_spec st.v as ⟨v, hvl, _⟩
  have hv' : v.val.length ≤ 64 := hvl.trans_le hv
  step with hmac_update_spec hs _ [] _ ctx hctx v v (asRef v)
    (by simp [Slice.length]; omega) /- armv7: (by simp [Slice.length]; omega) -/ as ⟨ctx1, h1⟩
  step with hmac_update_spec hs _ ([] ++ v.val) (Array.Insts.CoreConvertAsRefSlice U8 1#usize) ctx1 h1
    (Array.make 1#usize [sep]) (Slice.from [sep] (by scalar_tac)) rfl
    (by simp [Slice.length]; omega) /- armv7: (by simp [Slice.length]) -/ as ⟨ctx2, h2⟩
  step with hmac_update_spec hs _ _ _ ctx2 h2 a a (asRef a)
    (by simp [Slice.length]; omega) /- armv7: (by simp [Slice.length]; omega) -/ as ⟨ctx3, h3⟩
  step with hmac_update_spec hs _ _ _ ctx3 h3 b b (asRef b)
    (by simp [Slice.length]; omega) /- armv7: (by simp [Slice.length]; omega) -/ as ⟨ctx4, h4⟩
  step with hmac_update_spec hs _ _ _ ctx4 h4 c c (asRef c)
    (by simp [Slice.length]; omega) /- armv7: (by simp [Slice.length]; omega) -/ as ⟨ctx5, h5⟩
  step with hmac_finish_spec hs _ _ ctx5 h5 (by simp; omega) as ⟨d, _, _⟩
  step with digest_as_ref_spec d as ⟨s2, hs2, _⟩
  step with keyed s2 (by have := outLen_le d.algorithm; omega)
    /- armv7: (by have := outLen_le d.algorithm; omega) -/ as ⟨k1, hk1⟩
  step with hmac_sign_spec hs _ k1 hk1 v (by omega) /- armv7: (by omega) -/ as ⟨d1, hd1, _⟩
  exact hd1

include hs in
private theorem fill_loop_length (hL : 0 < L) (out : Slice U8) (d : high.digest.Digest)
    (hd : outLen d.algorithm = L) (key : high.hmac.HmacKey H C S) (K : List Byte)
    (hk : HmacKeyed Abs hash B K key) (hashlen : Usize) (hh : hashlen.val = L) :
    fill_loop inst out d key hashlen 0#usize ⦃ r =>
      r.1.length = out.length ∧ outLen r.2.algorithm = L ⦄ := by
  have hmax : 512 ≤ maxInput := by unfold maxInput; scalar_tac
  have hB := hs.out.2.2.1
  have h64 := hs.out.2.1
  unfold fill_loop
  apply loop.spec_decr_nat (fun x => out.length - x.2.2.val)
    (fun x => x.1.length = out.length ∧ outLen x.2.1.algorithm = L)
  · rintro ⟨buf, v, i⟩ ⟨hb, hv⟩
    simp only at hb hv ⊢
    simp only [fill_loop.body]
    split
    · rename_i hi
      step with digest_as_ref_spec v as ⟨s, hsl, _⟩
      step with hmac_sign_spec hs _ key hk s (by omega) /- armv7: (by omega) -/ as ⟨d', hd', _⟩
      step as ⟨left, hl⟩
      have ht : (if left < hashlen then ok left else ok hashlen) ⦃ take =>
          0 < take.val ∧ take.val ≤ L ∧ i.val + take.val ≤ buf.length ⦄ := by
        split <;> simp only [WP.spec_ok] <;> scalar_tac
      step with ht as ⟨take, hpos, hle, hfit⟩
      step as ⟨j, hj⟩
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := i, «end» := j } buf (by scalar_tac) (by simp only; scalar_tac)
        as ⟨dst, back, _, hlen, hback⟩
      step with digest_as_ref_spec d' as ⟨s', hs', _⟩
      step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := take } s'
        (by simp only; omega) as ⟨src, _, hsrc⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ dst src (by scalar_tac) as ⟨res, _⟩
      refine ⟨?_, hd', by scalar_tac⟩
      rw [hback res]
      simpa [Slice.length] using hb
    · simp [hb, hv]
  · exact ⟨rfl, hd⟩

include hs keyed in
/-- A successful instantiation and each subsequent draw preserve V's hash length. -/
theorem drbg_spec (hL : 0 < L) (zero : ∃ d, inst.zeroed_output = ok d)
    (n : Usize) (hn : n.val ≤ 66) : Drbg inst n := by
  refine ⟨fun g => outLen g.state.v.algorithm = L, ?_, ?_⟩
  · intro a b c ha hb hc
    have hl : a.length + b.length + c.length ≤ 148 := by omega
    unfold Rfc6979.new State.instantiate State.update
    obtain ⟨k, hk⟩ := zero
    rw [hk, bind_ok]
    step with digest_as_mut_spec k as ⟨pair, _, _, _⟩
    obtain ⟨s, back⟩ := pair
    step with core.slice.Slice.fill.spec core.clone.CloneU8 s 1#u8 (by simp [WP.spec_ok]) as ⟨s1, _, _⟩
    step with round_length hs keyed _ 0#u8 a b c hl as ⟨st, _⟩
    step with round_length hs keyed st 1#u8 a b c hl as ⟨st', hv⟩
    exact hv
  · intro g hg
    simp only [fill]
    apply WP.spec_bind (Pₘ := fun st => outLen st.v.algorithm = L)
    · split
      · simp only [lift, bind_ok]
        exact round_length hs keyed _ _ _ _ _ (by decide)
      · exact (WP.spec_ok _).mpr hg
    intro st hv
    step with digest_as_ref_spec st.k as ⟨s, hsl, _⟩
    step with keyed s (by rw [hsl]; exact (outLen_le _).trans (by unfold maxInput; scalar_tac))
      /- armv7: (by have := outLen_le st.k.algorithm; omega) -/ as ⟨key, hk⟩
    step with digest_as_ref_spec st.v as ⟨v, hvl, _⟩
    step with fill_loop_length hs hL _ st.v hv key _ hk v.len (by rw [Slice.len_val, hvl, hv])
      as ⟨buf, d, _, hd⟩
    exact ⟨(fun e he => nomatch he), hd⟩

end

/-- P-256's nonce generator, over SHA-256. -/
theorem drbg_sha256 (h : Sha256Blocks) : Drbg Sha256Hash 32#usize :=
  drbg_spec (sha256_hashSpec h)
    (fun k hk /- armv7: hk32 -/ => hmac_key_fallback_spec (sha256_hashSpec h) k hk /- armv7: hk32 -/ rfl)
    (by decide)
    ⟨⟨.SHA256, Array.repeat 64#usize 0#u8⟩, by
      simp [high.hash.Sha256.Insts.RindHighHashHashSha256ContextSha256State.ALGORITHM,
        high.digest.SHA256, high.digest.Digest.zeroed]⟩ _ (by decide)

/-- `Digest::zeroed` for SHA-384. -/
private theorem sha384_zeroed :
    ∃ d, high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.zeroed_output = ok d :=
  ⟨⟨.SHA384, Array.repeat 64#usize 0#u8⟩, by
    simp [high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.ALGORITHM,
      high.digest.SHA384, high.digest.Digest.zeroed]⟩

/-- P-384's nonce generator, over SHA-384. -/
-- BEGIN x86_64
theorem drbg_sha384 (h : RunsHmac512) :
    Drbg high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State 48#usize :=
  drbg_spec (sha384_hashSpec h.sha512) (key_sha384_spec h) (by decide) sha384_zeroed _ (by decide)
-- END x86_64
-- armv7: theorem drbg_sha384 (h : RunsSha512) :
-- armv7:     Drbg high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State 48#usize :=
-- armv7:   drbg_spec (sha384_hashSpec h)
-- armv7:     (fun k hk hk32 => hmac_key_fallback_spec (sha384_hashSpec h) k hk hk32 (by
-- armv7:       simp [high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.hmac_states,
-- armv7:         mid.sha2.Sha512State.hmac_sha384, low.generic.hmac_vg.sha384, h.2.1, core.option.Option.map]))
-- armv7:     (by decide) sha384_zeroed _ (by decide)

end rind.x86_64
