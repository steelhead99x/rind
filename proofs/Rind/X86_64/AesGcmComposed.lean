module
public import Rind.X86_64.AesModesLow
public import Rind.X86_64.AesGcmClmul
import Rind.AesKw
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# Composed x86_64 AES-GCM

`composed` hashes AAD separately, then groups 128-byte chunks for CTR
and GHASH. Only the final remainder may require padding. The hash reads
ciphertext in both directions, before decryption or after encryption.
-/

namespace rind.x86_64
open rind.x86_64.aes
local notation "P" => Polynomial (ZMod 2)

namespace composed

/-- The initial GCTR block, in GHASH byte order. -/
def counter (n : Std.Array U8 12#usize) (c : U32) : Quad32 :=
  reverseBytesQuad32 (leBytesToQuad32 (bvs n.val ++ be32 c.val))

private theorem advance (n : Std.Array U8 12#usize) (c step : U32) :
    counter n (core.num.U32.wrapping_add c step) = inc32 (counter n c) step.val := by
  apply (Function.Involutive.injective reverseBytesQuad32_involutive)
  rw [← low.x86_64.aes_nohw.counter_rev, counter, counter, reverseBytesQuad32_involutive,
    reverseBytesQuad32_involutive, aesCtr32Block_bytes _ (by simp) _ _ c.hBounds,
    core.num.U32.wrapping_add_val_eq]
  simp only [UScalar.size, UScalarTy.numBits]

/-- The byte-level contract needed from each call to `aes_ctr::apply`. -/
def Counts (alg : Algorithm) (kw : List (BitVec 32)) (k : low.x86_64.aes.AesKey) : Prop :=
  ∀ n c (input : Slice U8), input.length < 2 ^ 63 → low.x86_64.aes_ctr.apply k n c input ⦃ out =>
    bvs out.val = gctrEncrypt (counter n c) (bvs input.val) alg kw ⦄

/-- The two schedule/table pairs used by the composed implementation. -/
inductive Backend (alg : Algorithm) (kw : List (BitVec 32)) :
    low.x86_64.aes.AesKey → low.x86_64.ghash.GhashTable → Prop where
  | sse2 {k t} (hk : low.x86_64.aes_nohw.KeyIs alg kw k) : Backend alg kw (.Nohw k) (.Nohw t)
  | ssse3 {k t} (hk : vpaes.KeyIs alg kw k) : Backend alg kw (.Vpaes k) (.Ssse3 t)

private theorem counts_of_ctr {alg : Algorithm} {kw : List (BitVec 32)} {k : low.x86_64.aes.AesKey}
    {T : Type} (inst : low.generic.ctr.Ctr32 T) (key : T)
    (run : low.x86_64.aes_ctr.apply k = low.generic.ctr.blocks inst key)
    (dispatch : Ctr32Is inst key alg (seqNat32ToSeqNat8LE kw)) : Counts alg kw k := by
  intro n c input hobj
  rw [run]
  apply WP.spec_mono (ctr_blocks_spec dispatch n c input hobj)
  rintro out ⟨hl, h⟩
  have hl' : out.val.length = input.val.length := hl
  apply eq_gctr _ _ _ _ _ (by simp [hl'])
  intro j hj
  have hj' : j < input.val.length := by simpa using hj
  rw [getElem!_bvs _ (by omega), getElem!_bvs _ hj', h j hj',
    seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE, leQuad32ToBytes_getElem! _ (by omega),
    ← aesCtr32Block_bytes _ (by simp) _ _ c.hBounds, ksByte, ← low.x86_64.aes_nohw.counter_rev,
    counter, reverseBytesQuad32_involutive]

variable {alg : Algorithm} {kw : List (BitVec 32)} {k : low.x86_64.aes.AesKey} {H : P}
  {t : low.x86_64.ghash.GhashTable}

theorem Backend.counts (b : Backend alg kw k t) : Counts alg kw k := by
  cases b with
  | sse2 hk =>
    apply counts_of_ctr low.x86_64.aes_nohw.NohwKey.Insts.RindLowGenericCtrCtr32 _ rfl
    intro iv bs _ _
    rw [seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE]
    exact hk.ctr32 iv bs
  | ssse3 hk =>
    apply counts_of_ctr low.x86_64.vpaes_x86_64.VpaesKey.Insts.RindLowGenericCtrCtr32 _ rfl
    intro iv bs _ hb
    rw [seqNat8ToSeqNat32LE_seqNat32ToSeqNat8LE]
    exact hk.ctr32 iv bs hb

theorem Backend.encrypt (b : Backend alg kw k t) (y : Std.Array U8 16#usize) :
    low.x86_64.aes.AesKey.encrypt_block k y ⦃ r => r = storeBytes (aesEncrypt alg kw (loadBytes y.val)) ⦄ := by
  cases b with
  | sse2 hk => exact hk.encrypt y
  | ssse3 hk => exact hk.encrypt y

theorem Backend.no_clmul (b : Backend alg kw k t) : t.clmul = ok none := by cases b <;> rfl

private def Update (enc : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (H : P) (J : Quad32)
    (g : low.x86_64.ghash.Ghash) (input : List U8) (r : low.x86_64.ghash.Ghash × List U8) : Prop :=
  r.1.table = g.table ∧ bvs r.2 = gctrEncrypt J (bvs input) alg kw ∧
    toPoly r.1.current = ghashPoly H (toPoly g.current) ((padBlocks (if enc then r.2 else input)).map toPoly)

private theorem run_spec (enc : Bool) (hk : Counts alg kw k) (n : Std.Array U8 12#usize) (c : U32)
    (g : low.x86_64.ghash.Ghash) (hg : GhashOnSlices H g.table) (input : List U8)
    (hi : input.length ≤ Usize.max) (hobj : input.length < 2 ^ 63) :
    low.x86_64.aes_gcm.composed_run enc k n c g input ⦃ r => Update enc alg kw H (counter n c) g input r ⦄ := by
  cases enc <;> simp only [low.x86_64.aes_gcm.composed_run, dite_eq_left hi, Bool.false_eq_true,
    ite_false, ite_true, bind_ok, Update]
  · have hhash := hg g.current (Slice.from input hi) (by simpa only [Slice.length, Slice.from_val] using hobj)
    simp only [low.x86_64.ghash.Ghash.add, Slice.from_val] at hhash
    apply WP.spec_bind hhash
    rintro g' ⟨ht, hh⟩
    apply WP.spec_bind (hk n c (Slice.from input hi) (by simpa only [Slice.length, Slice.from_val] using hobj))
    intro out ho
    rw [Slice.from_val] at ho
    exact (WP.spec_ok _).mpr ⟨ht, ho, hh⟩
  · apply WP.spec_bind (hk n c (Slice.from input hi) (by simpa only [Slice.length, Slice.from_val] using hobj))
    intro out ho
    have hlen : out.val.length = input.length := by
      simpa [length_gctrEncrypt, Slice.from_val] using congrArg List.length ho
    apply WP.spec_bind (hg g.current out (by rw [Slice.length, hlen]; exact hobj))
    rintro g' ⟨ht, hh⟩
    rw [Slice.from_val] at ho
    exact (WP.spec_ok _).mpr ⟨ht, ho, hh⟩

private theorem join {enc : Bool} {g g' g'' : low.x86_64.ghash.Ghash} {J : Quad32}
    {a b x y : List U8} (ha : a.length % 16 = 0)
    (hx : Update enc alg kw H J g a (g', x))
    (hy : Update enc alg kw H (inc32 J (a.length / 16)) g' b (g'', y)) :
    Update enc alg kw H J g (a ++ b) (g'', x ++ y) := by
  obtain ⟨ht, he, hh⟩ := hx
  obtain ⟨ht', he', hh'⟩ := hy
  simp only at ht he hh ht' he' hh'
  have hl : x.length = a.length := by simpa [length_gctrEncrypt] using congrArg List.length he
  refine ⟨ht'.trans ht, ?_, ?_⟩
  · simp only [bvs, List.map_append, gctr_at_block_boundary J alg kw (bvs a) (bvs b) (by simp [ha]), List.length_map]
    exact congrArg₂ (· ++ ·) he he'
  · simp only [hh', hh]
    cases enc <;> simp only [Bool.false_eq_true, ite_false, ite_true, padBlocks_append _ _ ha,
      padBlocks_append x _ (by omega), List.map_append, ghashPoly_append]

private theorem groups_spec (enc : Bool) (hk : Counts alg kw k) (n : Std.Array U8 12#usize)
    (rest : List U8) (groups : List (List (List U8))) (c : U32)
    (g : low.x86_64.ghash.Ghash) (hg : GhashOnSlices H g.table)
    (hs : ∀ group ∈ groups, group.length ≤ 24 ∧ group.flatten.length = 128 * group.length)
    (hi : (groups.flatten.flatten ++ rest).length ≤ Usize.max)
    (hobj : (groups.flatten.flatten ++ rest).length < 2 ^ 63) :
    low.x86_64.aes_gcm.composed_groups enc k n rest groups c g ⦃ r =>
      Update enc alg kw H (counter n c) g (groups.flatten.flatten ++ rest) r ⦄ := by
  induction groups generalizing c g with
  | nil =>
    simpa only [low.x86_64.aes_gcm.composed_groups, List.flatten_nil, List.nil_append] using
      run_spec enc hk n c g hg rest (by simpa using hi) (by simpa using hobj)
  | cons a tail ih =>
    obtain ⟨hsz, ha⟩ := hs a List.mem_cons_self
    simp only [List.flatten_cons, List.flatten_append, List.append_assoc, List.length_append] at hi hobj ⊢
    rw [low.x86_64.aes_gcm.composed_groups]
    apply WP.spec_bind (run_spec enc hk n c g hg a.flatten (by omega) (by omega))
    rintro ⟨g', x⟩ hx
    simp only [uncurry_apply_pair]
    have hn : (@UScalar.mk .U32 (BitVec.ofNat 32 a.length)).val = a.length := by
      change (BitVec.ofNat 32 a.length).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    step with U32.mul_spec (x := 8#u32) (y := @UScalar.mk .U32 (BitVec.ofNat 32 a.length))
      (by rw [hn, U32.max_eq, show (8#u32).val = 8 from rfl]; omega) as ⟨s, hstep⟩
    have he : s.val = a.flatten.length / 16 := by rw [hstep, hn, ha]; omega
    apply WP.spec_bind (ih (core.num.U32.wrapping_add c s) g' (by rw [hx.1]; exact hg)
      (fun b hb => hs b (List.mem_cons_of_mem _ hb)) (by rw [List.length_append]; omega)
      (by rw [List.length_append]; omega))
    rintro ⟨g'', y⟩ hy
    rw [advance, he] at hy
    exact (WP.spec_ok _).mpr (join (by omega) hx hy)

private theorem groups_size (input : List U8) :
    ∀ a ∈ chunksUpTo 24 (chunksOf 128 input), a.length ≤ 24 ∧ a.flatten.length = 128 * a.length := by
  intro a ha
  have hall : ∀ b ∈ a, b.length = 128 := by
    intro b hb
    apply chunksOf_length_mem (l := input)
    rw [← flatten_chunksUpTo 24 (by decide) (chunksOf 128 input)]
    exact List.mem_flatten.mpr ⟨a, ha, hb⟩
  constructor
  · rw [chunksUpTo, List.mem_append] at ha
    rcases ha with ha | ha
    · exact (chunksOf_length_mem ha).le
    · split at ha
      · simp at ha
      · have he : a = chunksRest 24 (chunksOf 128 input) := by simpa using ha
        rw [he, chunksRest_length]; omega
  · clear ha
    induction a with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatten_cons, List.length_append, hall b List.mem_cons_self,
        ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)), List.length_cons]
      omega

private theorem split_counter (y : Std.Array U8 16#usize) (J : Quad32) (hy : loadBytes y.val = reverseBytesQuad32 J) :
    counter (Std.Array.from (y.val.take 12) (by simp))
      (core.num.U32.from_be_bytes (Std.Array.from (y.val.drop 12) (by simp))) = J := by
  have hword : ∀ w : Std.Array U8 4#usize, (core.num.U32.from_be_bytes w).val = ofBe (bvs w.val) := by
    intro w
    unfold core.num.U32.from_be_bytes
    simp only [UScalar.val, BitVec.toNat_cast]
    exact rind.vale.toNat_fromBEBytes _
  rw [counter, hword, Std.Array.from_val, Std.Array.from_val, be32_ofBe _ (by simp),
    bvs, bvs, ← List.map_append, List.take_append_drop]
  change reverseBytesQuad32 (loadBytes y.val) = J
  rw [hy, reverseBytesQuad32_involutive]

/-- The last call handles the sub-128-byte remainder, even when empty.
Every earlier call consumes whole blocks, so padding is applied once. -/
theorem spec (enc : Bool) (hk : Counts alg kw k) (g : low.x86_64.ghash.Ghash)
    (hg : GhashOnSlices H g.table) (J : Quad32) (y : Std.Array U8 16#usize)
    (hy : loadBytes y.val = reverseBytesQuad32 J) (aad input : Slice U8)
    (ha : aad.length < 2 ^ 63) (hi : input.length < 2 ^ 63) :
    low.x86_64.aes_gcm.composed enc k g y aad input ⦃ r =>
      r.1.table = g.table ∧ r.2.length = input.length ∧
      bvs r.2.val = gctrEncrypt (inc32 J 1) (bvs input.val) alg kw ∧
      toPoly r.1.current = ghashPoly H (toPoly g.current)
        ((padBlocks aad.val ++ padBlocks (if enc then r.2.val else input.val)).map toPoly) ⦄ := by
  unfold low.x86_64.aes_gcm.composed
  apply WP.spec_bind (hg g.current aad ha)
  rintro g' ⟨ht, hh⟩
  have he : (chunksUpTo 24 (chunksOf 128 input.val)).flatten.flatten ++ chunksRest 128 input.val = input.val := by
    rw [flatten_chunksUpTo _ (by decide), flatten_chunksOf_rest _ (by decide)]
  apply WP.spec_bind (groups_spec enc hk _ _ _ _ g' (by rw [ht]; exact hg) (groups_size input.val)
    (by rw [he]; exact input.property) (by rw [he]; exact hi))
  rintro ⟨g'', out⟩ ⟨ht', ho, hh'⟩
  simp only [advance, split_counter y J hy, UScalar.ofNatCore_val_eq, he] at ho hh' ht'
  have hl : out.length = input.val.length := by simpa [length_gctrEncrypt] using congrArg List.length ho
  simp only [uncurry_apply_pair, dite_eq_left (show out.length ≤ Usize.max by rw [hl]; exact input.property),
    WP.spec_ok, Slice.from_val, Slice.length]
  exact ⟨ht'.trans ht, hl, ho, by rw [hh', hh, List.map_append, ghashPoly_append]⟩

end composed

/-- Both software tiers implement GCTR and the SP 800-38D tag from any J₀. -/
theorem composed_tagged_from (enc : Bool) {alg : Algorithm} {kw : List (BitVec 32)}
    {k : low.x86_64.aes.AesKey} {t : low.x86_64.ghash.GhashTable}
    (b : composed.Backend alg kw k t)
    (hg : GhashOnSlices (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (J : Quad32) (y : Std.Array U8 16#usize) (hy : loadBytes y.val = reverseBytesQuad32 J)
    (aad input : Slice U8) (ha : aad.length < 2 ^ 61) (hin : input.length < 2 ^ 61) :
    low.x86_64.aes_gcm.tagged_from enc k t y aad input ⦃ r =>
      r.2.length = input.length ∧
      bvs r.2.val = gctrEncrypt (inc32 J 1) (bvs input.val) alg kw ∧
      bvs r.1.val = gctrEncrypt J (leQuad32ToBytes (gcmHash (aesEncrypt alg kw (mkfour 0 0 0 0)) (bvs aad.val)
        (bvs (if enc then r.2.val else input.val)))) alg kw ⦄ := by
  set hLE := aesEncrypt alg kw (mkfour 0 0 0 0)
  have hl : LengthsOf (polyLE hLE) t := .inr ⟨b.no_clmul, hg⟩
  have hc := composed.spec enc b.counts ⟨t, 0⟩ hg J y hy aad input (by omega) (by omega)
  have hm := b.encrypt y
  unfold low.x86_64.aes_gcm.tagged_from
  cases b <;> simp only [low.x86_64.ghash.GhashTable.clmul, bind_ok, core.num.Usize.div_ceil,
    show ¬ (16#usize : Usize).val = 0 by decide, _root_.dite_false] <;> split
  all_goals try step as ⟨total, htotal⟩
  all_goals
    simp only [low.x86_64.ghash.Ghash.new, low.x86_64.ghash.zero, core.core_arch.x86.sse2._mm_setzero_si128,
      bind_ok, low.x86_64.aes_gcm.cipher]
    apply WP.spec_bind hc
    rintro ⟨g, out⟩ ⟨hgt, hlen, hout, hgh⟩
    simp only [uncurry_apply_pair] at hgt hlen hout hgh ⊢
    apply WP.spec_bind (add_lengths_spec g (polyLE hLE) (small_toPoly _)
      (by rw [hgt]; exact hl) _ _ (by rw [Slice.len_val, hlen]; exact hin))
    rintro g' ⟨-, hg'⟩
    apply WP.spec_bind hm
    intro mask hm
    simp only [hm, low.x86_64.ghash.Ghash.tag, byte_reverse_eq, bind_ok,
      core.core_arch.x86.sse2._mm_xor_si128, load_store, WP.spec_ok]
    refine ⟨hlen, hout, ?_⟩
    have hc : (if enc then out.val else input.val).length = out.length := by
      cases enc
      · exact hlen.symm
      · rfl
    rw [store_bytes, gctr_block, ← hy, gcmHash_eq hLE aad.val _ g'.current ?_]
    rw [hg', hgh, toPoly_zero, Slice.len_val, Slice.len_val, hc]

end rind.x86_64
