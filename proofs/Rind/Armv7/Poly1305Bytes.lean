import Rind.Armv7.Poly1305Loops
import Rind.Bytes

open Aeneas Aeneas.Std Result

namespace rind.armv7.poly1305
open low.arm.poly1305_arm
open core.iter.range

/-- The possibly unaligned 32-bit load in the key and message decoders
reads the first four bytes of its slice in little-endian order. -/
@[step] theorem load32_spec (s : Slice U8) (h : 4 ≤ s.val.length) :
    load32 s ⦃ x => x.val = rind.spec.poly1305.leNum ((s.val.take 4).map U8.bv) ⦄ := by
  obtain ⟨a,b,c,d,tail,hs⟩ : ∃ a b c d tail, s.val = a :: b :: c :: d :: tail := by
    generalize s.val = xs at h ⊢
    rcases xs with _ | ⟨a,xs⟩ <;> simp_all
    rcases xs with _ | ⟨b,xs⟩ <;> simp_all
    rcases xs with _ | ⟨c,xs⟩ <;> simp_all
    rcases xs with _ | ⟨d,xs⟩ <;> simp_all
  unfold load32
  step with Slice.index_usize_spec s 0#usize (by simp; omega) as ⟨v0, hv0⟩
  step with Slice.index_usize_spec s 1#usize (by simp; omega) as ⟨v1, hv1⟩
  step with Slice.index_usize_spec s 2#usize (by simp; omega) as ⟨v2, hv2⟩
  step with Slice.index_usize_spec s 3#usize (by simp; omega) as ⟨v3, hv3⟩
  simp only [core.num.U32.from_le_bytes, UScalar.val, BitVec.toNat_cast,
    rind.spec.toNat_fromLEBytes, rind.spec.poly1305.leNum]
  congr 1
  simp_all [Std.Array.make, Std.Array.from_val]

abbrev Words := U32 × U32 × U32 × U32 × U32

/-- A round of the carry chain, including the reduction of 2^130 to 5. -/
private def carryWords : Words → Words
  | (a, b, c, d, e) =>
    let b' := b.bv + (a.bv >>> 26)
    let c' := c.bv + (b' >>> 26)
    let d' := d.bv + (c' >>> 26)
    let e' := e.bv + (d' >>> 26)
    (⟨(a.bv &&& (0x3ffffff : BitVec 32)) + (5 : BitVec 32)*(e' >>> 26)⟩, ⟨b' &&& (0x3ffffff : BitVec 32)⟩,
     ⟨c' &&& (0x3ffffff : BitVec 32)⟩, ⟨d' &&& (0x3ffffff : BitVec 32)⟩, ⟨e' &&& (0x3ffffff : BitVec 32)⟩)

private def carryFrom (i : I32) : Words → Result Words
  | (a, b, c, d, e) => freeze_loop { start := i, «end» := 3#i32 } a b c d e

private theorem carries (x : Words) :
    carryFrom 0#i32 x = ok (carryWords (carryWords (carryWords x))) := by
  have next (i j : I32) (x : Words)
      (h : core.iter.range.IteratorRange.next core.iter.range.StepI32
        { start := i, «end» := 3#i32 } =
        ok (some i, { start := j, «end» := 3#i32 })) :
      carryFrom i x = carryFrom j (carryWords x) := by
    obtain ⟨a,b,c,d,e⟩ := x
    have hb : freeze_loop.body { start := i, «end» := 3#i32 } a b c d e =
        ok (ControlFlow.cont ({ start := j, «end» := 3#i32 }, carryWords (a,b,c,d,e))) := by
      have shift (v : U32) : (v >>> 26#i32) = ok (⟨v.bv >>> (26 : Nat)⟩ : U32) := by rfl
      simp only [freeze_loop.body, h, shift, lift, bind_ok]
      rfl
    unfold carryFrom freeze_loop
    conv_lhs => unfold loop
    simp only [hb, bind_ok]
  have one : (1#usize).val = 1 := by simp
  rw [next 0#i32 1#i32 _, next 1#i32 2#i32 _, next 2#i32 3#i32 _]
  all_goals try (simp [core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
    liftFun2, liftFun1, core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
    core.iter.range.IScalarStep.forward_checked, I32.max_eq, one])
  · generalize carryWords (carryWords (carryWords x)) = y
    obtain ⟨a,b,c,d,e⟩ := y
    unfold carryFrom freeze_loop
    conv_lhs => unfold loop
    simp [freeze_loop.body, core.iter.range.IteratorRange.next, core.iter.range.StepI32, core.iter.range.IScalarStep,
      liftFun2, liftFun1, core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
      core.iter.range.IScalarStep.forward_checked, I32.max_eq, one]

def digits : Words → Limbs
  | (a,b,c,d,e) => ⟨a.val, b.val, c.val, d.val, e.val⟩

private def loose (x : Limbs) : Prop :=
  x.a < 2^28 ∧ x.b < 2^28 ∧ x.c < 2^28 ∧ x.d < 2^28 ∧ x.e < 2^28

private theorem mask_val (a : BitVec 32) : (a &&& (0x3ffffff : BitVec 32)).toNat = a.toNat % 2^26 := by
  have h : a &&& (0x3ffffff : BitVec 32) = (a.setWidth 26).setWidth 32 := by bv_decide
  rw [h]
  simp [BitVec.toNat_setWidth]
  omega

private theorem carryWords_digits (x : Words) (h : loose (digits x)) :
    digits (carryWords x) = (digits x).carry := by
  obtain ⟨a,b,c,d,e⟩ := x
  rcases h with ⟨ha,hb,hc,hd,he⟩
  change a.bv.toNat < 2^28 at ha
  change b.bv.toNat < 2^28 at hb
  change c.bv.toNat < 2^28 at hc
  change d.bv.toNat < 2^28 at hd
  change e.bv.toNat < 2^28 at he
  simp only [digits, carryWords, Limbs.carry, UScalar.val, mask_val, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Limbs.mk.injEq]
  norm_num at ha hb hc hd he ⊢
  have fits (x : Nat) (hx : x < 4294967296) : x % 4294967296 = x := Nat.mod_eq_of_lt hx
  simp only [Nat.mod_eq_of_lt (by omega : b.val + a.val / 67108864 < 4294967296)]
  repeat rw [fits _ (by omega)]
  simp only [and_self, eq_self]

private theorem carry_loose {x : Limbs} (h : loose x) : loose x.carry := by
  rcases h with ⟨ha,hb,hc,hd,he⟩
  simp only [loose, Limbs.carry]
  omega

/-- All additions in the translated three-pass carry loop fit in u32. -/
theorem freeze_carries (a b c d e : U32)
    (h : loose ⟨a.val, b.val, c.val, d.val, e.val⟩) :
    freeze_loop { start := 0#i32, «end» := 3#i32 } a b c d e ⦃ w =>
      digits w = (Limbs.mk a.val b.val c.val d.val e.val).carry.carry.carry ⦄ := by
  change carryFrom 0#i32 (a,b,c,d,e) ⦃ w => _ ⦄
  rw [carries]
  simp only [WP.spec_ok]
  have h1 := carryWords_digits (a,b,c,d,e) h
  have h2 := carryWords_digits (carryWords (a,b,c,d,e)) (by rw [h1]; exact carry_loose h)
  rw [carryWords_digits _ (by rw [h2,h1]; exact carry_loose (carry_loose h)), h2,h1]
  rfl

private def selectWords : Words → Words
  | (a,b,c,d,e) =>
    let mask : BitVec 32 := 0x3ffffff
    let y₀ := a.bv + 5
    let y₁ := b.bv + (y₀ >>> 26)
    let y₂ := c.bv + (y₁ >>> 26)
    let y₃ := d.bv + (y₂ >>> 26)
    let y₄ := e.bv + (y₃ >>> 26)
    let swap := -(y₄ >>> 26)
    let sel (x y : BitVec 32) := (((y &&& mask) ^^^ x) &&& swap) ^^^ x
    (⟨sel a.bv y₀⟩, ⟨sel b.bv y₁⟩, ⟨sel c.bv y₂⟩, ⟨sel d.bv y₃⟩, ⟨sel e.bv y₄⟩)

def evenWords (r : Fe1305x2) : Words :=
  have len : r.v.val.length = 12 := r.v.property
  (r.v.val[0]'(by omega), r.v.val[2]'(by omega), r.v.val[4]'(by omega),
   r.v.val[6]'(by omega), r.v.val[8]'(by omega))

theorem even_set (v : Std.Array U32 12#usize) (a b c d e : U32) :
    evenWords ⟨((((v.set 0#usize a).set 2#usize b).set 4#usize c).set 6#usize d).set 8#usize e⟩ =
      (a,b,c,d,e) := by
  have len : v.val.length = 12 := v.property
  simp [evenWords, Std.Array.set_val_eq, len]

/-- The translated final subtraction selects the reduced lane with a mask. -/
theorem freeze_words (r : Fe1305x2) : freeze r ⦃ out =>
    evenWords out =
      selectWords (carryWords (carryWords (carryWords (evenWords r)))) ⦄ := by
  have len : r.v.val.length = 12 := r.v.property
  unfold freeze
  step with Array.index_usize_spec r.v 0#usize (by simp [len]) as ⟨w₀, ha⟩
  step with Array.index_usize_spec r.v 2#usize (by simp [len]) as ⟨b, hb⟩
  step with Array.index_usize_spec r.v 4#usize (by simp [len]) as ⟨c, hc⟩
  step with Array.index_usize_spec r.v 6#usize (by simp [len]) as ⟨d, hd⟩
  step with Array.index_usize_spec r.v 8#usize (by simp [len]) as ⟨e, he⟩
  have hstart : evenWords r = (w₀,b,c,d,e) := by
    simp only [evenWords, ha, hb, hc, hd, he]
  have loop_eq := carries (w₀,b,c,d,e)
  change freeze_loop _ w₀ b c d e = _ at loop_eq
  simp only [loop_eq, bind_ok]
  generalize hg : carryWords (carryWords (carryWords (w₀,b,c,d,e))) = ys
  obtain ⟨a',b',c',d',e'⟩ := ys
  have shift (v : U32) : (v >>> 26#i32) = ok (⟨v.bv >>> (26 : Nat)⟩ : U32) := by rfl
  simp only [shift, lift, bind_ok]
  step*
  rw [hstart, hg]
  rw [a4_post, a3_post, a2_post, a1_post, a_post, even_set]
  simp only [selectWords, core.num.U32.wrapping_sub, UScalar.wrapping_sub]
  rfl

def packWide : Words → BitVec 160
  | (a,b,c,d,e) => a.bv.setWidth 160 + 0x4000000*b.bv.setWidth 160 +
      0x10000000000000*c.bv.setWidth 160 + 0x40000000000000000000*d.bv.setWidth 160 + 0x100000000000000000000000000*e.bv.setWidth 160

theorem packWide_val (x : Words) : (packWide x).toNat = (digits x).value := by
  obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩,⟨e⟩⟩ := x
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  have := e.isLt
  simp only [packWide, digits, Limbs.value, UScalar.val, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_setWidth]
  norm_num [UScalarTy.numBits] at *
  omega

set_option maxRecDepth 8192 in
private theorem select_packed (a b c d e : BitVec 32) (ha : a < 67108864) (hb : b < 67108864)
    (hc : c < 67108864) (hd : d < 67108864) (he : e < 67108864) :
    let x : Words := (⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩, ⟨e⟩)
    packWide (selectWords x) = if packWide x < (0x3fffffffffffffffffffffffffffffffb : BitVec 160)
      then packWide x else packWide x - 0x3fffffffffffffffffffffffffffffffb := by
  dsimp only [packWide, selectWords, UScalarTy.numBits]
  bv_decide

private theorem select_value (x : Words)
    (hn : (digits x).a < 2^26 ∧ (digits x).b < 2^26 ∧ (digits x).c < 2^26 ∧
      (digits x).d < 2^26 ∧ (digits x).e < 2^26) :
    (digits (selectWords x)).value = (digits x).value % rind.spec.poly1305.p := by
  have hp : (packWide (selectWords x)) =
      if packWide x < (0x3fffffffffffffffffffffffffffffffb : BitVec 160) then packWide x else packWide x - 0x3fffffffffffffffffffffffffffffffb := by
    obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩,⟨e⟩⟩ := x
    exact select_packed a b c d e hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
  have hx : (digits x).value < 2^130 := by
    rcases hn with ⟨ha,hb,hc,hd,he⟩
    unfold Limbs.value
    omega
  rw [← packWide_val, hp]
  have prime : (0x3fffffffffffffffffffffffffffffffb : BitVec 160).toNat = rind.spec.poly1305.p := by decide
  split <;> rename_i h
  · rw [BitVec.lt_def, prime, packWide_val] at h
    rw [packWide_val, Nat.mod_eq_of_lt h]
  · rw [BitVec.toNat_sub_of_le (show (0x3fffffffffffffffffffffffffffffffb : BitVec 160) ≤ packWide x from Nat.le_of_not_gt h), prime, packWide_val]
    rw [BitVec.lt_def, prime, packWide_val] at h
    rw [Nat.mod_eq_sub_mod (by omega : rind.spec.poly1305.p ≤ (digits x).value),
      Nat.mod_eq_of_lt]
    unfold rind.spec.poly1305.p at *
    omega

private theorem select_bound (x : Words) (h : (digits x).Bounded 26) :
    (digits (selectWords x)).Bounded 26 := by
  obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩,⟨e⟩⟩ := x
  have ha : a < 67108864 := h.1
  have hb : b < 67108864 := h.2.1
  have hc : c < 67108864 := h.2.2.1
  have hd : d < 67108864 := h.2.2.2.1
  have he : e < 67108864 := h.2.2.2.2
  have sel (x y mask : BitVec 32) (hx : x < 67108864) :
      ((((y &&& 0x3ffffff) ^^^ x) &&& mask) ^^^ x) < 67108864 := by bv_decide
  dsimp only [selectWords, digits, Limbs.Bounded, UScalar.val]
  exact ⟨sel _ _ _ ha,sel _ _ _ hb,sel _ _ _ hc,sel _ _ _ hd,sel _ _ _ he⟩

/-- Freezing the sum of two 27-bit lanes returns the canonical residue. -/
theorem freeze_spec (r : Fe1305x2) (h : loose (digits (evenWords r))) :
    freeze r ⦃ out => (digits (evenWords out)).Bounded 26 ∧ (digits (evenWords out)).value =
      (digits (evenWords r)).value % rind.spec.poly1305.p ⦄ := by
  step with freeze_words r as ⟨out, hout⟩
  let x := digits (evenWords r)
  have h1 := carryWords_digits (evenWords r) h
  have h2 := carryWords_digits (carryWords (evenWords r)) (by rw [h1]; exact carry_loose h)
  have h3 := carryWords_digits (carryWords (carryWords (evenWords r)))
    (by rw [h2,h1]; exact carry_loose (carry_loose h))
  rw [h2,h1] at h3
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  rw [hout]
  have norm : (digits (carryWords (carryWords (carryWords (evenWords r))))).Bounded 26 := by
    rw [h3]
    exact x.carry_three ha hb hc hd he
  refine ⟨select_bound _ norm, ?_⟩
  rw [select_value _ norm, h3]
  exact (x.carry.carry.carry_mod.trans (x.carry.carry_mod.trans x.carry_mod))

private def outputWords : Words → U32 × U32 × U32 × U32
  | (a,b,c,d,e) =>
    let b' := b.bv + (a.bv >>> 26)
    let c' := c.bv + (b' >>> 26)
    let d' := d.bv + (c' >>> 26)
    let e' := e.bv + (d' >>> 26)
    let mask : BitVec 32 := 0x3ffffff
    (⟨(a.bv &&& mask) + ((b' &&& mask) <<< 26)⟩,
     ⟨((b' &&& mask) >>> 6) + ((c' &&& mask) <<< 20)⟩,
     ⟨((c' &&& mask) >>> 12) + ((d' &&& mask) <<< 14)⟩,
     ⟨((d' &&& mask) >>> 18) + (e' <<< 8)⟩)

private def outputBytes (x : Words) : List U8 :=
  let (a,b,c,d) := outputWords x
  (core.num.U32.to_le_bytes a).val ++ (core.num.U32.to_le_bytes b).val ++
    (core.num.U32.to_le_bytes c).val ++ (core.num.U32.to_le_bytes d).val

private theorem store4 (r : Std.Array U8 16#usize) (lo hi : Nat) (w : U32)
    (h : hi = lo+4) (hf : hi ≤ 16) :
    r.val.setSlice! lo (core.num.U32.to_le_bytes w).val =
    r.val.take lo ++ (core.num.U32.to_le_bytes w).val ++ r.val.drop hi := by
  have len : (core.num.U32.to_le_bytes w).val.length = 4 := (core.num.U32.to_le_bytes w).property
  have hmin : min 4 (16 - lo) = 4 := by omega
  simp [List.setSlice!, len, h, hmin, List.take_of_length_le len.le]

/-- The actual four writes of the armv7 encoder serialize the even lane. -/
theorem tag_words (r : Std.Array U8 16#usize) (x : Fe1305x2) :
    fe1305x2_tobytearray r x ⦃ out => out.val = outputBytes (evenWords x) ⦄ := by
  have len : x.v.val.length = 12 := x.v.property
  unfold fe1305x2_tobytearray
  step with Array.index_usize_spec x.v 0#usize (by simp [len]) as ⟨a, ha⟩
  step with Array.index_usize_spec x.v 2#usize (by simp [len]) as ⟨b, hb⟩
  step with Array.index_usize_spec x.v 4#usize (by simp [len]) as ⟨c, hc⟩
  step with Array.index_usize_spec x.v 6#usize (by simp [len]) as ⟨d, hd⟩
  step with Array.index_usize_spec x.v 8#usize (by simp [len]) as ⟨e, he⟩
  have hstart : evenWords x = (a,b,c,d,e) := by simp only [evenWords, ha, hb, hc, hd, he]
  rw [hstart]
  let ws := outputWords (a,b,c,d,e)
  have shr26 (x : U32) : (x >>> 26#i32) = ok (⟨x.bv >>> (26 : Nat)⟩ : U32) := rfl
  have shr6 (x : U32) : (x >>> 6#i32) = ok (⟨x.bv >>> (6 : Nat)⟩ : U32) := rfl
  have shr12 (x : U32) : (x >>> 12#i32) = ok (⟨x.bv >>> (12 : Nat)⟩ : U32) := rfl
  have shr18 (x : U32) : (x >>> 18#i32) = ok (⟨x.bv >>> (18 : Nat)⟩ : U32) := rfl
  have shl26 (x : U32) : (x <<< 26#i32) = ok (⟨x.bv <<< (26 : Nat)⟩ : U32) := rfl
  have shl20 (x : U32) : (x <<< 20#i32) = ok (⟨x.bv <<< (20 : Nat)⟩ : U32) := rfl
  have shl14 (x : U32) : (x <<< 14#i32) = ok (⟨x.bv <<< (14 : Nat)⟩ : U32) := rfl
  have shl8 (x : U32) : (x <<< 8#i32) = ok (⟨x.bv <<< (8 : Nat)⟩ : U32) := rfl
  simp only [shr26, shr6, shr12, shr18, shl26, shl20, shl14, shl8, lift, bind_ok]
  step with Array.index_mut_SliceIndexRangeUsizeSlice.step r
    { start := 0#usize, «end» := 4#usize } (by decide) (by decide) as ⟨s0,back0,_,hl0,hb0⟩
  step as ⟨v0,hv0⟩
  change v0 = (core.num.U32.to_le_bytes ws.1).to_slice at hv0
  have out0 := hb0 v0
  conv_rhs at out0 => rw [hv0]; simp [Std.Array.to_slice]
  rw [store4 r 0 4 ws.1 (by decide) (by decide)] at out0
  step with Array.index_mut_SliceIndexRangeUsizeSlice.step (back0 v0)
    { start := 4#usize, «end» := 8#usize } (by decide) (by decide) as ⟨s1,back1,_,hl1,hb1⟩
  step as ⟨v1,hv1⟩
  change v1 = (core.num.U32.to_le_bytes ws.2.1).to_slice at hv1
  have out1 := hb1 v1
  conv_rhs at out1 => rw [hv1]; simp [Std.Array.to_slice]
  rw [store4 (back0 v0) 4 8 ws.2.1 (by decide) (by decide)] at out1
  step with Array.index_mut_SliceIndexRangeUsizeSlice.step (back1 v1)
    { start := 8#usize, «end» := 12#usize } (by decide) (by decide) as ⟨s2,back2,_,hl2,hb2⟩
  step as ⟨v2,hv2⟩
  change v2 = (core.num.U32.to_le_bytes ws.2.2.1).to_slice at hv2
  have out2 := hb2 v2
  conv_rhs at out2 => rw [hv2]; simp [Std.Array.to_slice]
  rw [store4 (back1 v1) 8 12 ws.2.2.1 (by decide) (by decide)] at out2
  step with Array.index_mut_SliceIndexRangeUsizeSlice.step (back2 v2)
    { start := 12#usize, «end» := 16#usize } (by decide) (by decide) as ⟨s3,back3,_,hl3,hb3⟩
  step as ⟨v3,hv3⟩
  case h => rw [hl3]; simp [Std.Array.to_slice, Slice.length]
  change v3 = (core.num.U32.to_le_bytes ws.2.2.2).to_slice at hv3
  have out3 := hb3 v3
  conv_rhs at out3 => rw [hv3]; simp [Std.Array.to_slice]
  rw [store4 (back2 v2) 12 16 ws.2.2.2 (by decide) (by decide)] at out3
  have len4 (w : U32) : (core.num.U32.to_le_bytes w).val.length = 4 := (core.num.U32.to_le_bytes w).property
  change (back3 v3).val = _
  rw [out3, out2, out1, out0]
  change _ = (core.num.U32.to_le_bytes ws.1).val ++ (core.num.U32.to_le_bytes ws.2.1).val ++
    (core.num.U32.to_le_bytes ws.2.2.1).val ++ (core.num.U32.to_le_bytes ws.2.2.2).val
  simp [List.take_append, List.drop_append, len4, List.take_of_length_le]

private theorem wordBytes_join (a b c d : BitVec 32) :
    a.toLEBytes ++ b.toLEBytes ++ c.toLEBytes ++ d.toLEBytes =
      (((d ++ c) ++ b) ++ a).toLEBytes := by
  simp [BitVec.toLEBytes]
  bv_decide

set_option maxRecDepth 8192 in
private theorem outputWords_join (a b c d e : BitVec 32)
    (ha : a < 268435456) (hb : b < 268435456) (hc : c < 268435456) (hd : d < 268435456) (he : e < 268435456) :
    let x : Words := (⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩,⟨e⟩)
    let w := outputWords x
    (((w.2.2.2.bv ++ w.2.2.1.bv) ++ w.2.1.bv) ++ w.1.bv) = (packWide x).setWidth 128 := by
  dsimp only [outputWords, packWide, UScalarTy.numBits]
  bv_decide

/-- Tag encoding emits the low 128 bits after adding the pad. -/
theorem tag_bytes (r : Std.Array U8 16#usize) (x : Fe1305x2) (hx : loose (digits (evenWords x))) :
    fe1305x2_tobytearray r x ⦃ out =>
      out.val.map U8.bv = (BitVec.ofNat 128 (digits (evenWords x)).value).toLEBytes ⦄ := by
  step with tag_words r x as ⟨out,ho⟩
  rw [ho]
  generalize hw : evenWords x = w at hx ⊢
  obtain ⟨⟨a⟩,⟨b⟩,⟨c⟩,⟨d⟩,⟨e⟩⟩ := w
  have pack := outputWords_join a b c d e hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
  have bytes (z : U32) : (core.num.U32.to_le_bytes z).val.map U8.bv = z.bv.toLEBytes := by
    simp [core.num.U32.to_le_bytes, Function.comp_def]
  simp only [outputBytes, List.map_append, bytes, wordBytes_join]
  rw [pack, ← packWide_val]
  rfl

private def paddedBytes (b : List U8) :=
  (b ++ [1#u8]) ++ List.replicate (16-b.length) 0#u8

open rind.spec.poly1305 in
theorem le_window (l : List (BitVec 8)) (i n : Nat) (h : i+n ≤ l.length) :
    rind.spec.poly1305.leNum ((l.drop i).take n) =
      rind.spec.poly1305.leNum l / 256^i % 256^n := by
  have splitAt (k : Nat) (xs : List (BitVec 8)) (hk : k ≤ xs.length) :
      leNum (xs.take k) = leNum xs % 256^k ∧ leNum (xs.drop k) = leNum xs / 256^k := by
    have len : (xs.take k).length = k := by simp [hk]
    have lt := leNum_lt (xs.take k)
    rw [len] at lt
    have eq := leNum_append (xs.take k) (xs.drop k)
    rw [List.take_append_drop, len] at eq
    rw [eq, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt,
      Nat.mod_eq_of_lt lt, Nat.zero_add]
    exact ⟨rfl,rfl⟩
  rw [(splitAt n (l.drop i) (by simp; omega)).1, (splitAt i l (by omega)).2]

def wordAt (t : List U8) (i : Nat) : U32 :=
  ⟨BitVec.ofNat 32 (rind.spec.poly1305.leNum (((t.drop i).take 4).map U8.bv))⟩

theorem loaded_word (s : Slice U8) (t : List U8) (i : Nat)
    (hs : s.val = t.drop i) (hl : i+4 ≤ t.length) :
    load32 s ⦃ w => w = wordAt t i ⦄ := by
  step with load32_spec s (by rw [hs, List.length_drop]; omega) as ⟨w, hw⟩
  apply UScalar.eq_of_val_eq
  change w.val = _ % 2^32
  rw [hw, hs]
  have h := rind.spec.poly1305.leNum_lt (((t.drop i).take 4).map U8.bv)
  have len : (((t.drop i).take 4).map U8.bv).length = 4 := by simp; omega
  rw [len] at h
  exact (Nat.mod_eq_of_lt h).symm

private def decodeWords (t : List U8) : Words :=
  let digit (i shift : Nat) : U32 := ⟨(0x3ffffff : BitVec 32) &&& ((wordAt t i).bv >>> shift)⟩
  (digit 0 0, digit 3 2, digit 6 4, digit 9 6, wordAt t 13)

def setLane (v : List U32) (n : Nat) (ws : Words) : List U32 :=
  let (a,b,c,d,e) := ws
  ((((v.set n a).set (n+2) b).set (n+4) c).set (n+6) d).set (n+8) e

/-- The translated decoder appends the high one byte and writes exactly five interleaved limbs. -/
theorem load_lane_words (r : Fe1305x2) (lane : Usize) (b : Slice U8)
    (hlane : lane.val ≤ 1) (hb : b.val.length ≤ 16) :
    load_lane r lane b ⦃ out => out.v.val = setLane r.v.val lane.val (decodeWords (paddedBytes b.val)) ⦄ := by
  have len : r.v.val.length = 12 := r.v.property
  unfold load_lane
  step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 17#usize 0#u8)
    { «end» := b.len } (by scalar_tac) as ⟨s,bk,_,hsl,hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s b (by rw [hsl]; simp) as ⟨sb,hsb⟩
  rw [hsb]
  have hbk : (bk b).val = b.val ++ List.replicate (17-b.val.length) 0#u8 := by
    rw [hback]
    change (List.replicate 17 0#u8).setSlice! 0 b.val = _
    rw [rind.spec.setSlice!_zero _ _ (by simp; omega), List.drop_replicate]
  step as ⟨t,ht⟩
  have hp : t.val = paddedBytes b.val := by
    have heq : 17-b.val.length = (16-b.val.length)+1 := by omega
    rw [ht, Std.Array.set_val_eq, hbk]
    simp [paddedBytes, heq, List.replicate_succ]
  simp only [lift, bind_ok]
  have shift2 (w : U32) : (w >>> 2#i32) = ok (⟨w.bv >>> (2 : Nat)⟩ : U32) := rfl
  have shift4 (w : U32) : (w >>> 4#i32) = ok (⟨w.bv >>> (4 : Nat)⟩ : U32) := rfl
  have shift6 (w : U32) : (w >>> 6#i32) = ok (⟨w.bv >>> (6 : Nat)⟩ : U32) := rfl
  have hplen : (paddedBytes b.val).length = 17 := by simp [paddedBytes]; omega
  simp only [shift2, shift4, shift6, bind_ok]
  step as ⟨s0, hs0, _⟩
  step with loaded_word s0 (paddedBytes b.val) 0 (by simpa [Std.Array.to_slice, hp] using hs0)
    (by omega) as ⟨w0,hw0⟩
  step as ⟨a0,ha0⟩
  step as ⟨s3, hs3, _⟩
  step with loaded_word s3 (paddedBytes b.val) 3 (by simpa [Std.Array.to_slice, hp] using hs3)
    (by omega) as ⟨w3,hw3⟩
  step
  step as ⟨a3,ha3⟩
  step as ⟨s6, hs6, _⟩
  step with loaded_word s6 (paddedBytes b.val) 6 (by simpa [Std.Array.to_slice, hp] using hs6)
    (by omega) as ⟨w6,hw6⟩
  step
  step as ⟨a6,ha6⟩
  step as ⟨s9, hs9, _⟩
  step with loaded_word s9 (paddedBytes b.val) 9 (by simpa [Std.Array.to_slice, hp] using hs9)
    (by omega) as ⟨w9,hw9⟩
  step
  step as ⟨a9,ha9⟩
  step as ⟨s13, hs13, _⟩
  step with loaded_word s13 (paddedBytes b.val) 13 (by simpa [Std.Array.to_slice, hp] using hs13)
    (by omega) as ⟨w13,hw13⟩
  step
  step as ⟨a13,ha13⟩
  simp_all [setLane, decodeWords, Std.Array.set_val_eq]
  rfl

open rind.spec.poly1305 in
theorem atBits (t : List U8) (width i : Nat) (ht : 256^t.length = 2^width) (hi : i+4 ≤ t.length) :
    (wordAt t i).bv = (BitVec.ofNat width (leNum (t.map U8.bv))).extractLsb' (8*i) 32 := by
  apply BitVec.eq_of_toNat_eq
  have h := le_window (t.map U8.bv) i 4 (by simpa using hi)
  have hv := leNum_lt (t.map U8.bv)
  rw [List.length_map, ht] at hv
  change (BitVec.ofNat 32 _).toNat = _
  simp only [List.map_take, List.map_drop, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  rw [h, Nat.mod_eq_of_lt hv]
  rw [show 256^i = 2^(8*i) by rw [Nat.pow_mul]]
  omega

open rind.spec.poly1305 in
/-- The five decoded limbs represent the message followed by its high one bit. -/
theorem decode_value (b : List U8) (hb : b.length ≤ 16) :
    (digits (decodeWords (paddedBytes b))).value = leNum (b.map U8.bv) + 2^(8*b.length) := by
  let t := paddedBytes b
  have ht : t.length = 17 := by simp [t,paddedBytes]; omega
  let packed := BitVec.ofNat 136 (leNum (t.map U8.bv))
  have hp := padded_block (b.map U8.bv) (by simpa using hb)
  have hpad : leNum (t.map U8.bv) = leNum (b.map U8.bv) + 2^(8*b.length) := by
    simpa [t,paddedBytes,List.map_append] using hp.2.1
  have heq : packed.toNat = leNum (t.map U8.bv) :=
    Nat.mod_eq_of_lt (by simpa [ht] using leNum_lt (t.map U8.bv))
  rw [← hpad, ← heq]
  have rep : packWide (decodeWords t) = packed.setWidth 160 := by
    dsimp only [packWide,decodeWords]
    have atWord (i : Nat) (hi : i+4 ≤ 17) := atBits t 136 i (by rw [ht]; decide) (by omega)
    rw [atWord 0 (by decide), atWord 3 (by decide), atWord 6 (by decide),
      atWord 9 (by decide), atWord 13 (by decide)]
    change _ = (BitVec.ofNat 136 (leNum (t.map U8.bv))).setWidth 160
    generalize BitVec.ofNat 136 (leNum (t.map U8.bv)) = x
    bv_decide
  change (digits (decodeWords t)).value = _
  rw [← packWide_val, rep, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le packed.isLt (by decide)

private theorem decode_bound (xs : List U8) (h : xs.length ≤ 16) :
    (digits (decodeWords (paddedBytes xs))).Bounded 26 := by
  have bound := (padded_block (xs.map U8.bv) (by simpa using h)).2
  have value := decode_value xs h
  rw [List.length_map] at bound
  have high : (digits (decodeWords (paddedBytes xs))).e < 2^26 := by
    unfold Limbs.value at value
    omega
  refine ⟨?_, ?_, ?_, ?_, high⟩ <;>
    simp only [decodeWords, digits, UScalar.val, BitVec.and_comm (0x3ffffff : BitVec 32), mask_val] <;> apply Nat.mod_lt <;> decide

theorem even_digits (h : Fe1305x2) : digits (evenWords h) = lane h 0 := by
  have len : h.v.val.length = 12 := h.v.property
  simp [digits,evenWords,lane,len]

private theorem set_lane (r out : Fe1305x2) (i : Fin 2) (w : Words)
    (h : out.v.val = setLane r.v.val i.val w) (j : Fin 2) :
    lane out j = if j = i then digits w else lane r j := by
  obtain ⟨a,b,c,d,e⟩ := w
  have len : r.v.val.length = 12 := r.v.property
  fin_cases i <;> fin_cases j <;> simp [lane, digits, h, setLane, len]

/-- Decoding one lane preserves the other lane and bounds the five new digits. -/
theorem load_lane_spec (r : Fe1305x2) (i : Fin 2) (n : Usize) (hn : n.val = i.val)
    (b : Slice U8) (hlen : b.val.length ≤ 16) :
    load_lane r n b ⦃ out =>
      (lane out i).Bounded 26 ∧
      (lane out i).value = rind.spec.poly1305.leNum (b.val.map U8.bv) + 2^(8*b.val.length) ∧
      ∀ j, j ≠ i → lane out j = lane r j ⦄ := by
  step with load_lane_words r n b (by omega) hlen as ⟨out,ho⟩
  rw [hn] at ho
  have hw := set_lane r out i _ ho
  rw [hw i, ite_eq_left rfl]
  exact ⟨decode_bound _ hlen, decode_value _ hlen, fun j hj => by rw [hw j, ite_eq_right hj]⟩

/-- Up to 32 bytes become two RFC blocks. When the second block is absent
the odd lane contains zero. -/
theorem decode_slice (r : Fe1305x2) (x : Slice U8) (h : x.val.length ≤ 32) :
    fe1305x2_frombytearray r x ⦃ out =>
      (∀ i, (lane out i).Bounded 26) ∧
      (lane out 0).value = block (x.val.map U8.bv) 0 ∧
      (lane out 1).value = if x.val.length ≤ 16 then 0 else block (x.val.map U8.bv) 1 ⦄ := by
  unfold fe1305x2_frombytearray
  step as ⟨n,hn⟩
  step as ⟨f,s,lf,ls,hf,hs⟩
  have cut : n.val = min x.val.length 16 := by scalar_tac
  have first : f.val = x.val.take 16 := by rw [hf,cut]; simp [Nat.min_comm]
  have second : s.val = x.val.drop 16 := by rw [hs,cut]; simp [Nat.min_comm]
  have flen : f.val.length ≤ 16 := by simp [first]
  have slen : s.val.length ≤ 16 := by simp [second]; omega
  step with load_lane_spec r 0 0#usize rfl f flen as ⟨r1,b0,v0,_⟩
  have firstBlock : (lane r1 0).value = block (x.val.map U8.bv) 0 := by
    simpa [block, first, List.map_take] using v0
  step as ⟨empty,hempty⟩
  split
  · step with clear_odd r1 as ⟨out,he,ho⟩
    have short : x.val.length ≤ 16 := by simp_all [Slice.length]; omega
    refine ⟨?_, by rw [he]; exact firstBlock, by simp [ho,short,Limbs.value]⟩
    intro i
    fin_cases i
    · simpa [he] using b0
    · change (lane out 1).Bounded 26
      rw [ho]; simp [Limbs.Bounded]
  · step with load_lane_spec r1 1 1#usize rfl s slen as ⟨out,b1,v1,keep⟩
    have more : ¬ x.val.length ≤ 16 := by simp_all [Slice.length]; omega
    have he := keep 0 (by decide)
    refine ⟨?_, by rw [he]; exact firstBlock, ?_⟩
    · intro i
      fin_cases i
      · simpa [he] using b0
      · exact b1
    · rw [ite_eq_right more, v1, block]
      simp [second, List.map_drop, List.take_of_length_le (show (x.val.map U8.bv |>.drop 16).length ≤ 16 by simp; omega)]

/-- Finalization decodes the 16-byte pad as a block, then clears its
implicit bit 128 by toggling bit 24 of limb four. -/
theorem remove_pad_bit (c : Fe1305x2) (pad : Nat) (hpad : pad < 2^128)
    (h : (lane c 0).Bounded 26) (hv : (lane c 0).value = pad + 2^128) :
    let v := c.v.val[8]!
    let out : Fe1305x2 := ⟨c.v.set 8#usize (v ^^^ 16777216#u32)⟩
    (lane out 0).Bounded 26 ∧ (lane out 0).value = pad := by
  let x := lane c 0
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  change x.a < _ at ha
  change x.b < _ at hb
  change x.c < _ at hc
  change x.d < _ at hd
  change x.value = _ at hv
  unfold Limbs.value at hv
  have lo : 2^24 ≤ x.e := by omega
  have hi : x.e < 2^25 := by omega
  let w := c.v.val[8]!
  have shift (v : BitVec 32) (hl : 16777216 ≤ v) (hh : v < 33554432) :
      v ^^^ 16777216 = v - 16777216 := by bv_decide
  have val : (w ^^^ 16777216#u32).val = x.e-2^24 := by
    change (w.bv ^^^ 16777216).toNat = _
    rw [shift w.bv lo hi, BitVec.toNat_sub_of_le lo]
    rfl
  let out : Fe1305x2 := ⟨c.v.set 8#usize (w ^^^ 16777216#u32)⟩
  have len : c.v.val.length = 12 := c.v.property
  have digits_eq : lane out 0 = { x with e := x.e - 2^24 } := by
    simp [out,x,lane,Std.Array.set_val_eq,len]
    simpa [x,lane,len] using val
  change (lane out 0).Bounded 26 ∧ (lane out 0).value = pad
  rw [digits_eq]
  exact ⟨⟨ha,hb,hc,hd,by dsimp; omega⟩, by dsimp [Limbs.value]; omega⟩

end rind.armv7.poly1305
