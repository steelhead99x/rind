module
public import Rind.X86_64.Funs
public import Rind.Poly1305Limbs
public import Rind.VgCurve25519
public import Rind.Iter
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# `low::generic::poly1305` on x86_64

Graviola's scalar Poly1305, which the separate ChaCha20 and Poly1305 passes
run on x86_64 CPUs without SSE4.1, computes RFC 8439's tag. The accumulator is
three 64-bit limbs below `5 · 2^128` between blocks, which each block's
`add` and `mul` keep, a step of `padBlocks` modulo `p`
(`Rind.Poly1305Limbs`'s `reduce_block`); `Streaming` splits the bytes added
so far into the whole blocks hashed and the ones the buffer holds, as
`Rind.Mcu.Poly1305Stream` does for the 26-bit Poly1305. `mac_spec` is the
six updates and `finish` of `ChaCha20Poly1305Separate`'s glue, whose message
fills whole blocks, so `finish` runs with its buffer empty and never pads a
short block.
-/

namespace rind.x86_64.poly_scalar
open rind.spec.poly1305 (and_not3 and3 or_shift or_toNat leNum clamp padBlocks)
open low.generic.poly1305 (Poly1305)
open low.generic.blockwise (Blockwise)

/-- The accumulator's three 64-bit limbs as a number. -/
def hv (h : Std.Array U64 3#usize) : Nat := h.val[0]!.val + 2 ^ 64 * h.val[1]!.val + 2 ^ 128 * h.val[2]!.val

/-- Two 64-bit limbs, of `r` or `s`, as a number. -/
def wv (r : Std.Array U64 2#usize) : Nat := r.val[0]!.val + 2 ^ 64 * r.val[1]!.val

theorem u64_size : U64.size = 2 ^ 64 := by
  rw [U64.size_def, U64.numBits_def]; rfl

theorem u64_max : U64.max = 2 ^ 64 - 1 := by
  rw [U64.max_def, U64.numBits_def]; rfl

theorem add_spec (h x : Std.Array U64 3#usize) (hb : hv h + hv x < 2 ^ 192) :
    low.generic.poly1305.add h x ⦃ h' => hv h' = hv h + hv x ⦄ := by
  unfold low.generic.poly1305.add
  step*
  simp only [h'_post, h4_post, h3_post, h2_post, h1_post, Std.Array.set_val_eq] at *
  simp [hv, i14_post, i12_post, i11_post, i9_post, i6_post, u64_size, u64_max] at *
  subst i_post i1_post i3_post i7_post i13_post
  have := ((↑h : List U64)[0]).hBounds; have := ((↑h : List U64)[1]).hBounds
  have := ((↑h : List U64)[2]).hBounds
  have := ((↑x : List U64)[0]).hBounds; have := ((↑x : List U64)[1]).hBounds
  have := ((↑x : List U64)[2]).hBounds
  have := i2.hBounds; have := i5.hBounds; have := i8.hBounds
  simp only [UScalarTy.numBits] at *
  split_ifs at i2_post i5_post i8_post <;> obtain ⟨e2, rfl⟩ := i2_post <;> obtain ⟨e5, rfl⟩ := i5_post <;>
    obtain ⟨e8, rfl⟩ := i8_post <;>
    simp only [Bool.toNat_true, Bool.toNat_false, Bool.or_true, Bool.or_false] at * <;>
    rw [Nat.mod_eq_of_lt (by omega)] <;> omega

/-- An `overflowing_add` as a sum word and a carry. -/
theorem ovf {x y z : U64} {c : Bool}
    (h : if x.val + y.val > UScalar.max UScalarTy.U64 then z.val + U64.size = x.val + y.val ∧ c = true
      else z.val = x.val + y.val ∧ c = false) :
    z.val + 2 ^ 64 * c.toNat = x.val + y.val ∧ z.val < 2 ^ 64 := by
  have := z.hBounds
  simp only [UScalar.max, UScalarTy.numBits, u64_size] at h this
  split_ifs at h <;> obtain ⟨h, rfl⟩ := h <;> simp <;> omega

theorem wadd {x y z : U64} (h : z = core.num.U64.wrapping_add x y) : z.val = (x.val + y.val) % 2 ^ 64 := by
  subst h; simp [u64_size]

theorem wmul {x y z : U64} (h : z = core.num.U64.wrapping_mul x y) : z.val = (x.val * y.val) % 2 ^ 64 := by
  subst h; simp [u64_size]

@[step]
theorem mul64_spec (a b : U64) :
    low.generic.poly1305.mul.mul64 a b ⦃ lo hi =>
      lo.val + 2 ^ 64 * hi.val = a.val * b.val ∧ lo.val < 2 ^ 64 ⦄ := by
  unfold low.generic.poly1305.mul.mul64
  step*

/-- `mul` reduces the product of the accumulator, below `7 · 2^128` once a
block is added, and a clamped `r` partly, to `reduce` of it, its debug checks
passing. -/
theorem mul_spec (h : Std.Array U64 3#usize) (r : Std.Array U64 2#usize) (hh : hv h < 7 * 2 ^ 128)
    (hr0 : r.val[0]!.val < 2 ^ 60) (hr1 : r.val[1]!.val < 2 ^ 60) :
    low.generic.poly1305.mul h r ⦃ h' => hv h' = rind.spec.poly1305.reduce (hv h * wv r) ⦄ := by
  unfold low.generic.poly1305.mul low.ct.into_public
  have hl : (↑h : List U64).length = 3 := h.property
  have hrl : (↑r : List U64).length = 2 := r.property
  have g0 : (↑h : List U64)[0]! = (↑h : List U64)[0]'(by omega) := getElem!_pos _ _ _
  have g1 : (↑h : List U64)[1]! = (↑h : List U64)[1]'(by omega) := getElem!_pos _ _ _
  have g2 : (↑h : List U64)[2]! = (↑h : List U64)[2]'(by omega) := getElem!_pos _ _ _
  have q0 : (↑r : List U64)[0]! = (↑r : List U64)[0]'(by omega) := getElem!_pos _ _ _
  have q1 : (↑r : List U64)[1]! = (↑r : List U64)[1]'(by omega) := getElem!_pos _ _ _
  unfold hv at hh
  unfold hv wv
  rw [g0, g1, g2] at hh
  rw [g0, g1, g2, q0, q1]
  rw [q0] at hr0
  rw [q1] at hr1
  step*
  all_goals subst i_post i3_post i6_post i8_post i9_post
  all_goals
    have b0 := ((↑h : List U64)[0]'(by omega)).hBounds
    have b1 := ((↑h : List U64)[1]'(by omega)).hBounds
    obtain ⟨he1, he1'⟩ := ovf e1_post
    obtain ⟨he4, he4'⟩ := ovf e4_post
    obtain ⟨hf1, hf1'⟩ := ovf f1_post
    obtain ⟨hf2, hf2'⟩ := ovf f2_post
    obtain ⟨hf21, hf21'⟩ := ovf f21_post
    rw [i14_post] at hf2
    obtain ⟨ho, -, ho2, -, -⟩ := or_toNat carry11 carry21
    have hm := rind.spec.poly1305.mul_limbs (e2 := e2.val) (e5 := e5.val) (f3 := f3.val) b0 b1 hh hr0 hr1 d0_post d0_post1 d2_post d2_post1 (wmul d4_post)
      he1 he1' (by rw [wadd e2_post, i11_post, wadd i10_post]) d01_post d01_post1 d21_post d21_post1
      (wmul d41_post) he4 he4' (by rw [wadd e5_post, i13_post, wadd i12_post]) hf1 hf1' hf2 hf2' hf21 hf21'
      ho ho2 (by rw [wadd f3_post, i15_post])
  · have h17 : i17.val = 2 ^ 63 := by rw [i17_post, u64_size]; decide
    show f3.val < i17.val
    rw [h17]; exact hm.2
  · have e0 : (↑h' : List U64)[0]! = i25 := by
      rw [h'_post, h3_post, h2_post]; simp [Std.Array.set_val_eq]
    have e1 : (↑h' : List U64)[1]! = i32 := by
      rw [h'_post, h3_post]; simp [Std.Array.set_val_eq]
    have e2 : (↑h' : List U64)[2]! = i35 := by
      rw [h'_post]; simp [Std.Array.set_val_eq]
    have e21 : i21 = i20 := by
      rw [i21_post, h1_post]; simp [Std.Array.set_val_eq]
    rw [e0, e1, e2]
    subst e21
    obtain ⟨h20, h20'⟩ := ovf i20_post
    obtain ⟨h25, h25'⟩ := ovf i25_post
    obtain ⟨h32, h32'⟩ := ovf i32_post
    have h19 : i19.val = f21.val - f21.val % 4 := by
      have := congrArg BitVec.toNat i19_post1
      rw [i18_post] at this
      exact this.trans (and_not3 _)
    have h24 : i24.val = f3.val % 4 * 2 ^ 62 + f21.val / 4 := by
      have := congrArg BitVec.toNat i24_post1
      rw [i22_post1, i23_post1] at this
      exact this.trans (or_shift _ _)
    have h33 : i33.val = f21.val % 4 := by
      have := congrArg BitVec.toNat i33_post1
      exact this.trans (and3 _)
    exact rind.spec.poly1305.reduce_carries (i27 := i27.val) (i29 := i29.val) (i31 := i31.val)
      (i35 := i35.val) hm.1.symm hm.2 d0_post1 hf1' hf21' h19 h20 h20' h24 h25 h25'
      (by rw [wadd i27_post, i26_post, Nat.shiftRight_eq_div_pow]) (by rw [wadd i29_post, i28_post])
      (by rw [wadd i31_post, i30_post]) h32 h32' h33 (by rw [wadd i35_post, i34_post])
@[step]
theorem read64_spec (s : Slice U8) (h : s.length = 8) :
    low.generic.poly1305.read64 s ⦃ w => w.val = poly1305.leNum (bvs s.val) ⦄ := by
  unfold low.generic.poly1305.read64
  step*
  rcases r with a | e
  · obtain ⟨ha, -⟩ := r_post
    simp only [core.result.Result.expect, bind_ok, WP.spec_ok]
    change (BitVec.fromLEBytes (List.map U8.bv a.val)).toNat = _
    rw [toNat_fromLEBytes, ha]
    simp [poly1305.leNum, bvs, List.map_map, Function.comp_def]
  · exact absurd h r_post

/-! ## Blocks -/

/-- `r` as `new` clamps it, each limb below `2^60`. -/
def Clamped (r : Std.Array U64 2#usize) : Prop := r.val[0]!.val < 2 ^ 60 ∧ r.val[1]!.val < 2 ^ 60

/-- The accumulator `h` is below `5 · 2^128` and, modulo `p`, RFC 8439's
accumulator under `r` over the whole blocks `x`. -/
def Acc (r : Nat) (h : Std.Array U64 3#usize) (x : List (BitVec 8)) : Prop :=
  hv h < 5 * 2 ^ 128 ∧ hv h % poly1305.p = padBlocks r 0 x

theorem padBlocks_lt' (r : Nat) (x : List (BitVec 8)) : padBlocks r 0 x < poly1305.p :=
  rind.spec.poly1305.padBlocks_lt r x.length 0 x le_rfl (by unfold poly1305.p; norm_num)

/-- A block `m` and the one bit above it, `x`, added and multiplied by `r`. -/
theorem process_block_spec (p : Poly1305) (x : Std.Array U64 3#usize) (m a : Nat) (hm : m < 2 ^ 128)
    (hx : hv x = m + 2 ^ 128) (hr : Clamped p.r) (hh : hv p.h < 5 * 2 ^ 128)
    (ha : hv p.h % poly1305.p = a % poly1305.p) :
    p.process_block x ⦃ q => q.r = p.r ∧ q.s = p.s ∧ q.bw = p.bw ∧ hv q.h < 5 * 2 ^ 128 ∧
      hv q.h % poly1305.p = (a + m + 2 ^ 128) * wv p.r % poly1305.p ⦄ := by
  unfold low.generic.poly1305.Poly1305.process_block
  have hrv : wv p.r < 2 ^ 124 := by unfold wv; have := hr.1; have := hr.2; omega
  have := rind.spec.poly1305.reduce_block (hv p.h) a m (wv p.r) hh hm hrv ha
  step with add_spec p.h x (by omega) as ⟨a1, ha1⟩
  step with mul_spec a1 p.r (by omega) hr.1 hr.2 as ⟨a2, ha2⟩
  rw [ha2, ha1, hx, ← Nat.add_assoc]
  exact this

/-- Sixteen bytes from `a` as two 64-bit words, the slices `read64` reads. -/
theorem leNum_bvs_halves (l : List U8) (a : Nat) (hl : a + 16 ≤ l.length) :
    leNum (bvs ((l.drop a).take 16)) =
      leNum (bvs (List.slice a (a + 8) l)) + 2 ^ 64 * leNum (bvs (List.slice (a + 8) (a + 16) l)) := by
  have h1 : List.slice a (a + 8) l = (l.drop a).take 8 := by simp [List.slice]
  have h2 : List.slice (a + 8) (a + 16) l = (l.drop (a + 8)).take 8 := by
    simp only [List.slice, show a + 16 - (a + 8) = 8 by omega]
  have e : (l.drop a).take 16 = (l.drop a).take 8 ++ (l.drop (a + 8)).take 8 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
  rw [e, h1, h2, bvs, List.map_append, rind.spec.poly1305.leNum_append, List.length_map, List.length_take,
    List.length_drop, show min 8 (l.length - a) = 8 by omega]
  rfl

/-- A whole block, with the one bit above it. -/
theorem process_whole_block_spec (p : Poly1305) (inp : Std.Array U8 16#usize) (x : List (BitVec 8))
    (hx : x.length % 16 = 0) (hr : Clamped p.r) (hacc : Acc (wv p.r) p.h x) :
    p.process_whole_block inp ⦃ q => q.r = p.r ∧ q.s = p.s ∧ q.bw = p.bw ∧
      Acc (wv p.r) q.h (x ++ bvs inp.val) ⦄ := by
  unfold low.generic.poly1305.Poly1305.process_whole_block
  step*
  have hl : inp.val.length = 16 := inp.property
  have hm : leNum (bvs inp.val) < 2 ^ 128 := by
    have := rind.spec.poly1305.leNum_lt (bvs inp.val)
    rw [length_bvs, hl] at this
    norm_num at this ⊢; omega
  have ha : hv p.h % poly1305.p = padBlocks (wv p.r) 0 x % poly1305.p := by
    rw [hacc.2, Nat.mod_eq_of_lt (padBlocks_lt' _ _)]
  have hx3 : hv (Std.Array.make 3#usize [i, i1, 1#u64]) = leNum (bvs inp.val) + 2 ^ 128 := by
    have e : leNum (bvs inp.val) = i.val + 2 ^ 64 * i1.val := by
      rw [i_post, i1_post, s_post, s1_post, Array.val_to_slice]
      have := leNum_bvs_halves inp.val 0 (by omega)
      rwa [List.drop_zero, List.take_of_length_le (by omega)] at this
    rw [e]
    simp [hv, Std.Array.make]
  apply WP.spec_mono (process_block_spec p _ (leNum (bvs inp.val)) _ hm hx3 hr hacc.1 ha)
  rintro q ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h5, rind.spec.poly1305.padBlocks_append _ (x.length / 16) _ _ _ (by omega),
    rind.spec.poly1305.padBlocks_block (x := bvs inp.val) _ _
      (List.ne_nil_of_length_pos (by rw [length_bvs, hl]; norm_num)) (by rw [length_bvs, hl])]

/-- The whole blocks of `blocks` from the iterator's position, in order. -/
theorem loop_spec (blocks : Slice (Std.Array U8 16#usize)) (pre : List (BitVec 8)) (p : Poly1305)
    (it : core.slice.iter.Iter (Std.Array U8 16#usize)) (hit : it.slice = blocks)
    (hi : it.i ≤ blocks.val.length) (hpre : pre.length % 16 = 0) (hr : Clamped p.r)
    (hacc : Acc (wv p.r) p.h (pre ++ bvs ((blocks.val.take it.i).flatMap (·.val)))) :
    low.generic.poly1305.Poly1305.add_bytes_loop it p ⦃ q => q.r = p.r ∧ q.s = p.s ∧ q.bw = p.bw ∧
      Acc (wv p.r) q.h (pre ++ bvs (blocks.val.flatMap (·.val))) ⦄ := by
  have flat (l : List (Std.Array U8 16#usize)) : (l.flatMap (·.val)).length = 16 * l.length := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, a.property]; ring
  unfold low.generic.poly1305.Poly1305.add_bytes_loop
  apply loop.spec_decr_nat (fun x => blocks.val.length - x.1.i)
    (fun x => x.1.slice = blocks ∧ x.1.i ≤ blocks.val.length ∧ x.2.r = p.r ∧ x.2.s = p.s ∧ x.2.bw = p.bw ∧
      Acc (wv p.r) x.2.h (pre ++ bvs ((blocks.val.take x.1.i).flatMap (·.val))))
  · rintro ⟨it, q⟩ ⟨hsl, hi, hqr, hqs, hqb, hq⟩
    simp only at hsl hi hqr hqs hqb hq ⊢
    unfold low.generic.poly1305.Poly1305.add_bytes_loop.body
    by_cases hlt : it.i < blocks.val.length
    · simp only [slice_next_some it (by rw [hsl]; exact hlt), bind_ok, uncurry_apply_pair]
      have hlen : (pre ++ bvs ((blocks.val.take it.i).flatMap (·.val))).length % 16 = 0 := by
        rw [List.length_append, length_bvs, flat, List.length_take]; omega
      apply WP.spec_bind (process_whole_block_spec q _ _ hlen (hqr ▸ hr) (hqr ▸ hq))
      rintro q' ⟨h1, h2, h3, h4⟩
      simp only [WP.spec_ok]
      refine ⟨⟨hsl, by omega, h1.trans hqr, h2.trans hqs, h3.trans hqb, ?_⟩, by omega⟩
      rw [hqr] at h4
      subst hsl
      have e : bvs (((it.slice.val).take (it.i + 1)).flatMap (·.val)) =
          bvs (((it.slice.val).take it.i).flatMap (·.val)) ++ bvs (it.slice.val[it.i]).val := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, bvs, bvs, bvs, List.map_append]
      rw [e, ← List.append_assoc]
      exact h4
    · simp only [slice_next_none it (by rw [hsl]; omega), bind_ok, uncurry_apply_pair, WP.spec_ok]
      refine ⟨hqr, hqs, hqb, ?_⟩
      rwa [List.take_of_length_le (by omega)] at hq
  · exact ⟨hit, hi, rfl, rfl, rfl, hacc⟩

/-! ## The buffer -/

abbrev Buffer := Blockwise 16#usize

/-- The bytes the buffer holds. -/
def pending (b : Buffer) : List U8 := b.buffer.val.take b.used.val

/-- Only the first copy can extend an existing partial block. -/
theorem leading_spec (b : Buffer) (s : Slice U8) (hu : b.used.val < 16) :
    b.add_leading s ⦃ rest b' =>
      b'.used.val ≤ 16 ∧ (b'.used.val = 0 ∨ b'.used.val = 16 ∨ rest.length = 0) ∧
      pending b' ++ rest.val = pending b ++ s.val ⦄ := by
  unfold Blockwise.add_leading
  split
  · rename_i hz
    simp [hz]
  · step as ⟨space, hspace⟩
    have min_spec (a b : Usize) : core.cmp.min core.cmp.OrdUsize a b ⦃ t =>
        t.val = min a.val b.val ⦄ := by
      simp
    step with min_spec s.len space as ⟨n, hn⟩
    rw [Slice.len_val] at hn
    step with core.slice.Slice.split_at.spec s n (by scalar_tac) as ⟨t,r,ht,hr,h1,h2⟩
    step*
    all_goals try (simp only [s_post1, i1_post, ht]; omega)
    refine ⟨by scalar_tac,by scalar_tac,?_⟩
    have hlen : t.val.length = n.val := ht
    simp only [pending, s_post2, s1_post, i1_post]
    rw [← hlen, take_setSlice! _ _ _ (by simp; scalar_tac), h1, h2, List.append_assoc,
      List.take_append_drop]

/-- The tail of fewer than 16 bytes goes into the buffer. -/
theorem trailing_spec (b : Buffer) (tail : Slice U8) (hu : b.used.val < 16)
    (hs : tail.length < 16) (hz : b.used.val = 0 ∨ tail.length = 0) :
    b.add_trailing tail ⦃ b' => b'.used.val < 16 ∧ pending b' = pending b ++ tail.val ⦄ := by
  unfold Blockwise.add_trailing
  step*
  refine ⟨by scalar_tac,?_⟩
  simp only [pending,s_post2,s1_post,i2_post,Slice.len_val]
  rcases hz with hb | hb
  · simp only [hb,List.take_zero,List.nil_append]
    simpa [Slice.length] using take_setSlice! b.buffer.val tail.val 0 (by simp [Slice.length] at hs ⊢; omega)
  · have he : tail.val = [] := List.eq_nil_of_length_eq_zero hb
    simp [he,List.setSlice!]

/-! ## Updates -/

/-- `p` holds `key`'s clamped `r` and its `s`, and has taken `msg`: whole
blocks `committed`, which the accumulator holds, then what the buffer holds. -/
def Streaming (key msg : List (BitVec 8)) (p : Poly1305) : Prop :=
  Clamped p.r ∧ wv p.r = clamp (leNum (key.take 16)) ∧ wv p.s = leNum (key.drop 16) ∧
    ∃ committed : List (BitVec 8), committed.length % 16 = 0 ∧ Acc (wv p.r) p.h committed ∧
      p.bw.used.val < 16 ∧ msg = committed ++ bvs (pending p.bw)

/-- `new` clamps `r`, keeps `s`, and has taken nothing. -/
theorem new_spec (key : Std.Array U8 32#usize) :
    low.generic.poly1305.Poly1305.new key ⦃ p => Streaming (bvs key.val) [] p ⦄ := by
  unfold low.generic.poly1305.Poly1305.new low.generic.blockwise.Blockwise.new
  step*
  have hl : key.val.length = 32 := key.property
  have mask (x m : U64) (hm : m.val < 2 ^ 60) : (x &&& m).val < 2 ^ 60 := by
    rw [UScalar.val_and]; exact lt_of_le_of_lt Nat.and_le_right hm
  have hr0 : (Std.Array.make 2#usize [i1, i3]).val[0]!.val < 2 ^ 60 := by
    show i1.val < _; rw [i1_post]; exact mask _ _ (by decide)
  have hr1 : (Std.Array.make 2#usize [i1, i3]).val[1]!.val < 2 ^ 60 := by
    show i3.val < _; rw [i3_post]; exact mask _ _ (by decide)
  refine ⟨⟨hr0, hr1⟩, ?_, ?_, [], by simp, ⟨by simp [hv, Array.repeat_val], by simp [hv, Array.repeat_val]⟩,
    by simp, by simp [pending, bvs]⟩
  · have := leNum_bvs_halves key.val 0 (by omega)
    simp only [List.drop_zero, Nat.zero_add] at this
    show i1.val + 2 ^ 64 * i3.val = clamp (leNum ((bvs key.val).take 16))
    rw [i1_post, i3_post, rind.spec.poly1305.clamp_words, i_post, i2_post, s_post, s1_post,
      Array.val_to_slice, ← this, bvs, bvs, List.map_take]
  · have := leNum_bvs_halves key.val 16 (by omega)
    simp only [show (16 : Nat) + 8 = 24 from rfl, show (16 : Nat) + 16 = 32 from rfl,
      List.take_of_length_le (show (key.val.drop 16).length ≤ 16 by simp)] at this
    show i4.val + 2 ^ 64 * i5.val = leNum ((bvs key.val).drop 16)
    rw [i4_post, i5_post, s2_post, s3_post, Array.val_to_slice, ← this, bvs, bvs, List.map_drop]

/-- `add_bytes` takes any slice, completing the buffered block first. -/
theorem update_spec (p : Poly1305) (key msg : List (BitVec 8)) (s : Slice U8)
    (hs : Streaming key msg p) :
    p.add_bytes s ⦃ out => Streaming key (msg ++ bvs s.val) out ⦄ := by
  obtain ⟨hr, hrk, hsk, pre, hl, hacc, hu, rfl⟩ := hs
  unfold Poly1305.add_bytes
  apply WP.spec_bind (leading_spec _ _ hu)
  rintro ⟨rest, b⟩ ⟨hb, hz, hinput⟩
  simp only [uncurry_apply_pair, Blockwise.take]
  have hmsg : pre ++ bvs (pending p.bw) ++ bvs s.val = pre ++ bvs (pending b) ++ bvs rest.val := by
    simp only [bvs, List.append_assoc, ← List.map_append, hinput]
  let flush : Result Poly1305 := do
    let (o, b1) ← b.take
    match o with
    | none => ok {p with bw := b1}
    | some block => Poly1305.process_whole_block {p with bw := b1} block
  have hf : flush ⦃ q => ∃ head : List (BitVec 8), head.length % 16 = 0 ∧ Acc (wv p.r) q.h head ∧
      q.r = p.r ∧ q.s = p.s ∧ q.bw.used.val < 16 ∧ (q.bw.used.val = 0 ∨ rest.length = 0) ∧
      pre ++ bvs (pending p.bw) ++ bvs s.val = head ++ bvs (pending q.bw) ++ bvs rest.val ⦄ := by
    unfold flush Blockwise.take
    split
    · rename_i hfull
      simp only [bind_ok, uncurry_apply_pair]
      apply WP.spec_mono (process_whole_block_spec { p with bw := { b with used := 0#usize } } b.buffer pre hl hr hacc)
      rintro q ⟨hqr, hqs, hqb, hqh⟩
      refine ⟨pre ++ bvs b.buffer.val, ?_, hqh, hqr, hqs, ?_, Or.inl ?_, ?_⟩
      · simp only [List.length_append, length_bvs, Std.Array.property, show (16#usize).val = 16 from rfl]
        omega
      · rw [hqb]; exact show (0#usize).val < 16 by decide
      · rw [hqb]; rfl
      · rw [hqb, hmsg]
        simp [pending, hfull, bvs]
    · rename_i hpartial
      have hne : b.used.val ≠ 16 := fun he => hpartial (UScalar.eq_of_val_eq he)
      simp only [bind_ok, uncurry_apply_pair]
      apply (WP.spec_ok _).2
      exact ⟨pre, hl, hacc, rfl, rfl, show b.used.val < 16 by omega,
        show b.used.val = 0 ∨ rest.length = 0 by omega, hmsg⟩
  let finishUpdate (q : Poly1305) : Result Poly1305 := do
    let (full_blocks, remainder) ← core.slice.Slice.as_chunks 16#usize rest
    let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter full_blocks
    let self2 ← Poly1305.add_bytes_loop iter q
    let b2 ← Blockwise.add_trailing self2.bw remainder
    ok {self2 with bw := b2}
  suffices (Aeneas.Std.bind flush finishUpdate) ⦃ out =>
      Streaming key (pre ++ bvs (pending p.bw) ++ bvs s.val) out ⦄ by
    unfold flush Blockwise.take finishUpdate at this
    split <;> rename_i hcase <;>
      simp only [hcase, ↓reduceIte, bind_ok, uncurry_apply_pair] at this ⊢ <;> exact this
  apply WP.spec_bind hf
  rintro q ⟨head, h16, hq, hqr, hqs, hqu, hz', hm⟩
  unfold finishUpdate
  apply WP.spec_bind (as_chunks_spec 16#usize (by decide) rest)
  rintro ⟨blocks, tail⟩ ⟨heq, htail⟩
  have ht : tail.length = rest.length % 16 := htail
  simp only [uncurry_apply_pair, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok]
  apply WP.spec_bind (loop_spec blocks head q ⟨blocks, 0⟩ rfl (Nat.zero_le _) h16 (hqr ▸ hr)
    (by rw [hqr]; simpa [bvs] using hq))
  rintro q' ⟨hqr', hqs', hqb', hh'⟩
  apply WP.spec_bind (trailing_spec _ tail (by rw [hqb']; exact hqu) (by omega) (by rw [hqb']; omega))
  rintro bw ⟨hbw, hbwv⟩
  apply (WP.spec_ok _).2
  have er : q'.r = p.r := hqr'.trans hqr
  have es : q'.s = p.s := hqs'.trans hqs
  let chunk := bvs (blocks.val.flatMap (·.val))
  have hchunk : chunk.length % 16 = 0 := by
    have hlen := congrArg List.length heq
    simp only [List.length_append] at hlen
    rw [show chunk.length = (blocks.val.flatMap (·.val)).length from length_bvs _]
    unfold Slice.length at ht
    omega
  refine ⟨by simp only [er]; exact hr, by simp only [er]; exact hrk, by simp only [es]; exact hsk,
    head ++ chunk, ?_, ?_, hbw, ?_⟩
  · rw [List.length_append]; omega
  · show Acc (wv q'.r) q'.h (head ++ chunk)
    rw [er, ← hqr]; exact hh'
  · show _ = head ++ chunk ++ bvs (pending bw)
    rw [hm, hbwv, hqb', ← heq]
    rcases hz' with hz | hz
    · simp [chunk, bvs, pending, hz]
    · have hnil : rest.val = [] := List.eq_nil_of_length_eq_zero hz
      rw [hnil, List.append_eq_nil_iff] at heq
      simp [chunk, bvs, heq.1, heq.2]

/-- `ct::opaque` is the identity. -/
theorem opaque64 (x : U64) : low.ct.opaque U64.Insts.RindLowCtOpaque x = ok x := by
  simp only [low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]

/-- `x - y - b` and its borrow out. -/
@[step]
theorem sub_borrow_spec (x y b : U64) (hb : b.val ≤ 1) :
    low.generic.poly1305.sub_borrow x y b ⦃ d b' =>
      d.val + y.val + b.val = x.val + 2 ^ 64 * b'.val ∧ b'.val ≤ 1 ∧ d.val < 2 ^ 64 ⦄ := by
  unfold low.generic.poly1305.sub_borrow
  step*
  have hbit : i7.val = if x.val < y.val + b.val then 1 else 0 := by
    rw [← UScalar.bv_toNat, i7_post1]
    simp only [i6_post1, i5_post1, i4_post, UScalar.bv_not, i3_post1, diff_post,
      core.num.U64.wrapping_sub_bv_eq, i_post, i2_post1, i1_post]
    rw [rind.spec.poly1305.top_borrow _ _ _ (by rw [UScalar.bv_toNat]; exact hb)]
    simp only [UScalar.bv_toNat]
  have hd : diff.val = (2 ^ 64 - b.val + (2 ^ 64 - y.val + x.val) % 2 ^ 64) % 2 ^ 64 := by
    rw [← UScalar.bv_toNat]
    simp only [diff_post, i_post, core.num.U64.wrapping_sub_bv_eq,
      BitVec.toNat_sub, UScalar.bv_toNat, UScalarTy.U64_numBits_eq]
  have hx := x.hBounds
  have hy := y.hBounds
  simp only [UScalarTy.U64_numBits_eq] at hx hy
  simp only [opaque64, bind_ok, WP.spec_ok]
  refine ⟨?_, by split at hbit <;> omega, by rw [hd]; omega⟩
  rw [hd, hbit]
  split <;> omega

/-- `x + y + c` and its carry out. -/
@[step]
theorem add_carry_spec (x y c : U64) (hc : c.val ≤ 1) :
    low.generic.poly1305.add_carry x y c ⦃ s c' =>
      s.val + 2 ^ 64 * c'.val = x.val + y.val + c.val ∧ c'.val ≤ 1 ⦄ := by
  unfold low.generic.poly1305.add_carry
  step*
  have hbit : i6.val = (x.val + y.val + c.val) / 2 ^ 64 := by
    rw [← UScalar.bv_toNat, i6_post1]
    simp only [i5_post1, i4_post1, i1_post1, i2_post1, i3_post, UScalar.bv_not,
      sum_post, core.num.U64.wrapping_add_bv_eq, i_post]
    rw [rind.spec.poly1305.top_carry _ _ _ (by rw [UScalar.bv_toNat]; exact hc)]
    simp only [UScalar.bv_toNat]
  have hs : sum.val = (x.val + y.val + c.val) % 2 ^ 64 := by
    rw [← UScalar.bv_toNat]
    simp only [sum_post, i_post, core.num.U64.wrapping_add_bv_eq,
      BitVec.toNat_add, UScalar.bv_toNat, UScalarTy.U64_numBits_eq]
    omega
  have hx := x.hBounds
  have hy := y.hBounds
  simp only [UScalarTy.U64_numBits_eq] at hx hy
  simp only [opaque64, bind_ok, WP.spec_ok]
  exact ⟨by rw [hs, hbit]; omega, by rw [hbit]; omega⟩

/-- `full_reduce` leaves `h mod p`'s low 128 bits in the low two limbs. -/
@[step]
theorem full_reduce_spec (h : Std.Array U64 3#usize) (hh : hv h < 5 * 2 ^ 128) :
    low.generic.poly1305.full_reduce h ⦃ h' =>
      h'.val[0]!.val + 2 ^ 64 * h'.val[1]!.val = hv h % poly1305.p % 2 ^ 128 ⦄ := by
  unfold low.generic.poly1305.full_reduce
  have hl : (↑h : List U64).length = 3 := h.property
  have g0 : (↑h : List U64)[0]! = (↑h : List U64)[0]'(by omega) := getElem!_pos _ _ _
  have g1 : (↑h : List U64)[1]! = (↑h : List U64)[1]'(by omega) := getElem!_pos _ _ _
  have g2 : (↑h : List U64)[2]! = (↑h : List U64)[2]'(by omega) := getElem!_pos _ _ _
  unfold hv at hh ⊢
  rw [g0, g1, g2] at hh ⊢
  step*
  simp only [opaque64, bind_ok]
  step*
  have e0 : (↑h' : List U64)[0]! = i7 := by
    rw [h'_post, h1_post]; simp [Std.Array.set_val_eq]
  have e1 : (↑h' : List U64)[1]! = i11 := by
    rw [h'_post]; simp [Std.Array.set_val_eq]
  have e8 : i8 = i2 := by
    rw [i8_post, i2_post, h1_post]; simp [Std.Array.set_val_eq]
  have hi1 : i1.val = 2 ^ 64 - 5 := by rw [i1_post]; rfl
  have hmax : U64.rMax = 2 ^ 64 - 1 := rfl
  have hm : i4.bv = negative.bv - 1#64 := by rw [i4_post]; simp
  have v7 : i7.val = if negative.val = 1 then i.val else g0.val := by
    rw [← UScalar.bv_toNat, i7_post1, i5_post1, i6_post1, negative_mask_post, UScalar.bv_not]
    simp only [hm]
    exact rind.spec.poly1305.mask_select negative i g0 __post1
  have v11 : i11.val = if negative.val = 1 then i2.val else g1.val := by
    rw [← UScalar.bv_toNat, i11_post1, i9_post1, i10_post1, negative_mask_post, UScalar.bv_not]
    simp only [hm, e8]
    exact rind.spec.poly1305.mask_select negative i2 g1 __post1
  rw [e0, e1, v7, v11, ← i_post, ← i2_post, ← i3_post]
  rw [← i_post, ← i2_post, ← i3_post] at hh
  have b0 := i.hBounds
  have b1 := i2.hBounds
  have c0 := g0.hBounds
  have c1 := g1.hBounds
  simp only [UScalarTy.U64_numBits_eq] at b0 b1 c0 c1
  have := rind.spec.poly1305.full_reduce_limbs i.val i2.val i3.val g0.val g1.val borrow.val borrow1.val negative.val b0 b1 c0 c1
    __post1 (by rw [← hi1]; exact g0_post) (by rw [← hmax]; exact g1_post) (by omega) (by omega) hh
  by_cases hn : negative.val = 1 <;> simp only [hn, ite_true, ite_false] at this ⊢ <;> exact this

/-- `finish` is RFC 8439's tag of a message of whole blocks, which leaves
the buffer empty, so `process_last_block` never runs. -/
theorem finish_spec (p : Poly1305) (key msg : List (BitVec 8)) (hs : Streaming key msg p)
    (hl : msg.length % 16 = 0) :
    p.finish ⦃ t => bvs t.val = poly1305.mac key msg ⦄ := by
  obtain ⟨hr, hrk, hsk, pre, hpl, ⟨hlt, hmod⟩, hu, rfl⟩ := hs
  have hbl : p.bw.buffer.val.length = 16 := p.bw.buffer.property
  have hpen : (pending p.bw).length = p.bw.used.val := by simp [pending, hbl]; omega
  have hu0 : p.bw.used.val = 0 := by
    simp only [List.length_append, length_bvs, hpen] at hl; omega
  have hnil : pending p.bw = [] := by simp [pending, hu0]
  rw [hnil] at ⊢
  unfold Poly1305.finish low.generic.blockwise.Blockwise.Insts.CoreCloneClone.clone
    low.generic.blockwise.Blockwise.peek_remaining
  have hn : ¬ p.bw.used > 0#usize := by scalar_tac
  simp only [hn, ↓reduceIte, bind_ok]
  step*
  have ha3 : (↑a3 : List U8).length = 8 := a3.property
  have ha4 : (↑a4 : List U8).length = 8 := a4.property
  have ht : (↑(index_mut_back1 s5) : List U8) = ↑a3 ++ ↑a4 := by
    rw [s3_post2, s_post2, s5_post, s4_post, s2_post, s1_post]
    simp [List.setSlice!, Std.Array.repeat_val, Array.val_to_slice, ha3, ha4]
    rw [List.take_of_length_le (le_of_eq ha3), List.take_of_length_le (le_of_eq ha4)]
  have hb3 : bvs a3.val = i6.bv.toLEBytes := by rw [a3_post]; simp [bvs, List.map_map, Function.comp_def]
  have hb4 : bvs a4.val = i7.bv.toLEBytes := by rw [a4_post]; simp [bvs, List.map_map, Function.comp_def]
  have hnum (x : U64) : leNum x.bv.toLEBytes = x.val := by
    show Nat.ofDigits 256 (x.bv.toLEBytes.map BitVec.toNat) = _
    rw [rind.spec.ofDigits_toLEBytes, UScalar.bv_toNat]
  rw [show bvs ([] : List U8) = [] from rfl, List.append_nil,
    rind.spec.poly1305.mac_whole key pre hpl, ← hrk, ← hsk, ← hmod]
  apply rind.spec.poly1305.leNum_inj
  · rw [ht, bvs, List.map_append, List.length_append, List.length_map, List.length_map, ha3, ha4]
    simp
  have hl8 (x : U64) : x.bv.toLEBytes.length = 8 := by simp
  rw [ht, bvs, List.map_append, ← bvs, ← bvs, hb3, hb4,
    rind.spec.poly1305.leNum_append, hnum, hnum, hl8,
    show ∀ v : BitVec 128, leNum v.toLEBytes = v.toNat from fun v => rind.spec.ofDigits_toLEBytes v,
    BitVec.toNat_ofNat]
  have hal : (↑a : List U64).length = 3 := a.property
  have hsl : (↑p.s : List U64).length = 2 := p.s.property
  have e6 : i6 = h0 := by rw [i6_post, a2_post, a1_post]; simp [Std.Array.set_val_eq]
  have e7 : i7 = i5 := by rw [i7_post, a2_post]; simp [Std.Array.set_val_eq]
  have e2 : i2 = (↑a : List U64)[1]! := by
    rw [i2_post, a1_post]; simp [Std.Array.set_val_eq]
  have e0 : i = (↑a : List U64)[0]! := by rw [i_post]; exact (getElem!_pos _ _ _).symm
  have e1 : i1 = (↑p.s : List U64)[0]! := by rw [i1_post]; exact (getElem!_pos _ _ _).symm
  have e3 : i3 = (↑p.s : List U64)[1]! := by rw [i3_post]; exact (getElem!_pos _ _ _).symm
  have v5 : i5.val = (i2.val + i3.val + carry.val) % 2 ^ 64 := by
    rw [← UScalar.bv_toNat]
    simp only [i5_post, i4_post, core.num.U64.wrapping_add_bv_eq, BitVec.toNat_add, UScalar.bv_toNat,
      UScalarTy.U64_numBits_eq]
    omega
  unfold wv
  rw [e6, e7, v5, ← e1, ← e3]
  rw [← e0, ← e2] at a_post
  have b0 := h0.hBounds
  have b1 := i.hBounds
  have b2 := i2.hBounds
  have b3 := i1.hBounds
  simp only [UScalarTy.U64_numBits_eq] at b0 b1 b2 b3
  generalize hv p.h % poly1305.p = X at a_post ⊢
  norm_num
  omega

end rind.x86_64.poly_scalar
