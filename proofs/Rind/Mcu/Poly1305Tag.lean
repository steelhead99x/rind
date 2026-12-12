module
public import Rind.Mcu.Poly1305Block
public import Rind.Bytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.mcu.poly
open low.generic.poly1305_32
open rind.armv7.poly1305 (Limbs)

/-- One word of the pad addition, with both halves computed in 32 bits. -/
def sumWord (w s c : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := (w &&& 0xffff) + (s &&& 0xffff) + c
  let hi := (w >>> 16) + (s >>> 16) + (lo >>> 16)
  ((lo &&& (0xffff : BitVec 32)) ||| (hi <<< 16), hi >>> 16)

theorem sumWord_val (w s c : BitVec 32) (hc : c ≤ 1) :
    let (out, next) := sumWord w s c
    next ≤ 1 ∧ next.toNat * 2^32 + out.toNat = w.toNat + s.toNat + c.toNat := by
  obtain ⟨bound,eq⟩ := add_halves w s c hc
  refine ⟨bound,?_⟩
  have h := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.toNat_add, BitVec.toNat_setWidth] at h
  have := w.isLt
  have := s.isLt
  have := c.isLt
  omega

def sumWords (a b c d w x y z : BitVec 32) : BitVec 128 :=
  let (e,c₀) := sumWord a w 0
  let (f,c₁) := sumWord b x c₀
  let (g,c₂) := sumWord c y c₁
  let (h,_) := sumWord d z c₂
  h ++ g ++ f ++ e

theorem sumWords_eq (a b c d w x y z : BitVec 32) :
    sumWords a b c d w x y z = (d ++ c ++ b ++ a) + (z ++ y ++ x ++ w) := by
  unfold sumWords
  have h₀ := sumWord_val a w 0 (by decide)
  generalize sumWord a w 0 = p₀ at h₀ ⊢
  obtain ⟨e,c₀⟩ := p₀
  dsimp only
  have h₁ := sumWord_val b x c₀ h₀.1
  generalize sumWord b x c₀ = p₁ at h₁ ⊢
  obtain ⟨f,c₁⟩ := p₁
  dsimp only
  have h₂ := sumWord_val c y c₁ h₁.1
  generalize sumWord c y c₁ = p₂ at h₂ ⊢
  obtain ⟨g,c₂⟩ := p₂
  dsimp only
  have h₃ := sumWord_val d z c₂ h₂.1
  generalize sumWord d z c₂ = p₃ at h₃ ⊢
  obtain ⟨h,c₃⟩ := p₃
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.toNat_add]
  have := e.isLt
  have := f.isLt
  have := g.isLt
  have := h.isLt
  simp only [show (0 : BitVec 32).toNat = 0 from rfl, Nat.add_zero] at h₀
  omega

theorem wordBytes_join (a b c d : BitVec 32) :
    a.toLEBytes ++ b.toLEBytes ++ c.toLEBytes ++ d.toLEBytes =
      (((d ++ c) ++ b) ++ a).toLEBytes := by
  simp [BitVec.toLEBytes]
  bv_decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
/-- The four unrolled calls to `add` return the sum modulo 2^128. -/
theorem add_s_spec (a b c d w x y z : U32) :
    add_s (four a b c d) (four w x y z) ⦃ tag =>
      tag.val.map (·.bv) = ((d.bv ++ c.bv ++ b.bv ++ a.bv) + (z.bv ++ y.bv ++ x.bv ++ w.bv)).toLEBytes ⦄ := by
  rw [← sumWords_eq]
  let p₀ := sumWord a.bv w.bv 0
  let p₁ := sumWord b.bv x.bv p₀.2
  let p₂ := sumWord c.bv y.bv p₁.2
  let p₃ := sumWord d.bv z.bv p₂.2
  let bytes := p₀.1.toLEBytes ++ p₁.1.toLEBytes ++ p₂.1.toLEBytes ++ p₃.1.toLEBytes
  have len : (bytes.map (@UScalar.mk .U8)).length = (16#usize).val := by
    simp [bytes, BitVec.toLEBytes_length]
  have heq : add_s (four a b c d) (four w x y z) =
      ok (Std.Array.from (bytes.map (@UScalar.mk .U8)) len) := by
    have shr16 (u : U32) : (u >>> 16#i32) = ok (⟨u.bv >>> (16 : Nat)⟩ : U32) := rfl
    have shl16 (u : U32) : (u <<< 16#i32) = ok (⟨u.bv <<< (16 : Nat)⟩ : U32) := rfl
    have word (u v c : U32) : low.generic.poly1305_32.add u v c =
        ok (core.num.U32.to_le_bytes ⟨(sumWord u.bv v.bv c.bv).1⟩, ⟨(sumWord u.bv v.bv c.bv).2⟩) := by
      simp only [low.generic.poly1305_32.add, shr16, shl16, lift, bind_ok]
      rfl
    have index (u : U32) (i : Usize) (hi : i.val < 4) :
        (core.num.U32.to_le_bytes u).index_usize i = ok (core.num.U32.to_le_bytes u).val[i.val]! := by
      simp only [Array.index_usize, Array.getElem?_Usize_eq]
      rw [List.getElem?_eq_getElem (by simp; omega), getElem!_pos]
    have ix0 (u : U32) : (core.num.U32.to_le_bytes u).index_usize 0#usize =
        ok (core.num.U32.to_le_bytes u).val[0]! := index u 0#usize (by decide)
    have ix1 (u : U32) : (core.num.U32.to_le_bytes u).index_usize 1#usize =
        ok (core.num.U32.to_le_bytes u).val[1]! := index u 1#usize (by decide)
    have ix2 (u : U32) : (core.num.U32.to_le_bytes u).index_usize 2#usize =
        ok (core.num.U32.to_le_bytes u).val[2]! := index u 2#usize (by decide)
    have ix3 (u : U32) : (core.num.U32.to_le_bytes u).index_usize 3#usize =
        ok (core.num.U32.to_le_bytes u).val[3]! := index u 3#usize (by decide)
    simp only [add_s, add_s_split, four_0, four_1, four_2, four_3, word, ix0, ix1, ix2, ix3, bind_ok, uncurry_apply_pair]
    congr 1
    apply Std.Array.ext
    simp [Std.Array.make, Std.Array.from_val, core.num.U32.to_le_bytes, bytes, p₀, p₁, p₂, p₃, BitVec.toLEBytes]
  rw [heq, WP.spec_ok, Std.Array.from_val, List.map_map]
  change bytes.map id = _
  rw [List.map_id]
  exact wordBytes_join _ _ _ _

/-- Normalization needs one pass even when every carry propagates. -/
def normalized (a b c d e : U32) : U32 × U32 × U32 × U32 × U32 :=
  let c' := c.bv + (b.bv >>> 26)
  let d' := d.bv + (c' >>> 26)
  let e' := e.bv + (d' >>> 26)
  let a' := a.bv + (e' >>> 26) * 5
  (⟨a' &&& (0x3ffffff : BitVec 32)⟩, ⟨(b.bv &&& (0x3ffffff : BitVec 32)) + (a' >>> 26)⟩, ⟨c' &&& (0x3ffffff : BitVec 32)⟩,
    ⟨d' &&& (0x3ffffff : BitVec 32)⟩, ⟨e' &&& (0x3ffffff : BitVec 32)⟩)

theorem normalized_val (a b c d e : U32) (hh : Acc (nums a b c d e)) :
    let (v,w,x,y,z) := normalized a b c d e
    Tight (nums v w x y z) ∧ (nums v w x y z).value ≡ (nums a b c d e).value [MOD poly1305.p] := by
  have hn := normalize _ hh
  have mask (x : BitVec 32) : (x &&& (0x3ffffff : BitVec 32)).toNat = x.toNat % 2^26 := by
    rw [BitVec.toNat_and, show (0x3ffffff : BitVec 32).toNat = 2^26 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  simp only [Tight, normalized, Acc, nums, UScalar.val, UScalarTy.numBits, mask, BitVec.toNat_add,
    BitVec.toNat_mul, show (5 : BitVec 32).toNat = 5 by rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, radix] at hh hn ⊢
  have bounds (a b c d e : Nat)
      (h : a < 2^26 ∧ b < 2^26 + 64 ∧ c < 2^26 ∧ d < 2^26 ∧ e < 2^26) :
      let x := c + b / 2^26
      let y := d + x / 2^26
      let z := e + y / 2^26
      let v := a + 5 * (z / 2^26)
      x < 2^32 ∧ y < 2^32 ∧ z < 2^32 ∧ 5 * (z / 2^26) < 2^32 ∧ v < 2^32 ∧
        b % 2^26 + v / 2^26 < 2^32 := by
    dsimp only
    omega
  obtain ⟨hx,hy,hz,hm,hv,hw⟩ := bounds _ _ _ _ _ hh
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz, Nat.mul_comm _ 5,
    Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw]
  exact ⟨⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2.1⟩,hn.2.2.2.2.2⟩

theorem select_val (a b c d e : U32) (ht : Tight (nums a b c d e)) :
    let (u,v,w,x) := packed a.bv b.bv c.bv d.bv e.bv
    (x ++ w ++ v ++ u).toNat = (nums a b c d e).value % poly1305.p % 2^128 := by
  let h := e.bv.setWidth 26 ++ d.bv.setWidth 26 ++ c.bv.setWidth 26 ++ b.bv.setWidth 26 ++ a.bv.setWidth 26
  let p : BitVec 130 := 0x3fffffffffffffffffffffffffffffffb
  have hp : p.toNat = poly1305.p := by decide
  have hv : h.toNat = (nums a b c d e).value := by
    simp only [Tight, h, nums, Limbs.value, BitVec.toNat_append_eq_mul_add, BitVec.toNat_setWidth,
      UScalar.bv_toNat, radix] at ht ⊢
    omega
  have heq := select_pack a.bv b.bv c.bv d.bv e.bv ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
  generalize packed a.bv b.bv c.bv d.bv e.bv = words at heq ⊢
  obtain ⟨u,v,w,x⟩ := words
  change x ++ w ++ v ++ u = (if h < p then h else h - p).setWidth 128 at heq
  change (x ++ w ++ v ++ u).toNat = _
  rw [heq, BitVec.toNat_setWidth, ← hv]
  split <;> rename_i hh
  · rw [BitVec.lt_def, hp] at hh
    rw [Nat.mod_eq_of_lt hh]
  · rw [BitVec.toNat_sub_of_le (Nat.le_of_not_gt hh), hp]
    rw [BitVec.lt_def, hp] at hh
    have hl : h.toNat < 2^130 := h.isLt
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hh), Nat.mod_eq_of_lt (by unfold poly1305.p; omega :
      h.toNat - poly1305.p < poly1305.p)]

def finishWords (a b c d e : U32) (s : Std.Array U32 4#usize) : Result (Std.Array U8 16#usize) := do
  massert (a ||| b ||| c ||| d ||| e < 67108864#u32)
  let (u,v,w,x) := packed a.bv b.bv c.bv d.bv e.bv
  add_s (four ⟨u⟩ ⟨v⟩ ⟨w⟩ ⟨x⟩) s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem tag_eq (a b c d e : U32) (s : Std.Array U32 4#usize) :
    tag (five a b c d e) s =
      let (u,v,w,x,y) := normalized a b c d e
      finishWords u v w x y s := by
  have shr26 (u : U32) : (u >>> 26#i32) = ok (⟨u.bv >>> (26 : Nat)⟩ : U32) := rfl
  have shr31 (u : U32) : (u >>> 31#i32) = ok (⟨u.bv >>> (31 : Nat)⟩ : U32) := rfl
  have shr6 (u : U32) : (u >>> 6#i32) = ok (⟨u.bv >>> (6 : Nat)⟩ : U32) := rfl
  have shr12 (u : U32) : (u >>> 12#i32) = ok (⟨u.bv >>> (12 : Nat)⟩ : U32) := rfl
  have shr18 (u : U32) : (u >>> 18#i32) = ok (⟨u.bv >>> (18 : Nat)⟩ : U32) := rfl
  have shl26 (u : U32) : (u <<< 26#i32) = ok (⟨u.bv <<< (26 : Nat)⟩ : U32) := rfl
  have shl20 (u : U32) : (u <<< 20#i32) = ok (⟨u.bv <<< (20 : Nat)⟩ : U32) := rfl
  have shl14 (u : U32) : (u <<< 14#i32) = ok (⟨u.bv <<< (14 : Nat)⟩ : U32) := rfl
  have shl8 (u : U32) : (u <<< 8#i32) = ok (⟨u.bv <<< (8 : Nat)⟩ : U32) := rfl
  simp only [tag, times5, five_0, five_1, five_2, five_3, five_4, low.ct.into_public, low.generic.hide.hide, rind.hide,
    shr26, shr31, shr6, shr12, shr18, shl26, shl20, shl14, shl8, lift, bind_ok, MASK]
  rfl

theorem tag_spec (a b c d e w x y z : U32) (hh : Acc (nums a b c d e)) :
    tag (five a b c d e) (four w x y z) ⦃ t =>
      t.val.map (·.bv) = (BitVec.ofNat 128 ((nums a b c d e).value % poly1305.p +
        (z.bv ++ y.bv ++ x.bv ++ w.bv).toNat)).toLEBytes ⦄ := by
  have hn := normalized_val a b c d e hh
  rw [tag_eq]
  generalize normalized a b c d e = ds at hn ⊢
  obtain ⟨i,j,k,l,m⟩ := ds
  obtain ⟨ht,hm⟩ := hn
  have check (a b c d e : BitVec 32) (ha : a < 67108864) (hb : b < 67108864) (hc : c < 67108864)
      (hd : d < 67108864) (he : e < 67108864) : a ||| b ||| c ||| d ||| e < 67108864 := by bv_decide
  have ok' : i ||| j ||| k ||| l ||| m < 67108864#u32 :=
    check i.bv j.bv k.bv l.bv m.bv ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2
  have hp := select_val i j k l m ht
  simp only [finishWords, (massert_ok _).2 ok', bind_ok]
  generalize packed i.bv j.bv k.bv l.bv m.bv = ws at hp ⊢
  obtain ⟨p,q,r,s⟩ := ws
  apply WP.spec_mono (add_s_spec _ _ _ _ _ _ _ _)
  intro t ht'
  rw [ht']
  apply congrArg BitVec.toLEBytes
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (s ++ r ++ q ++ p).toNat = _ at hp
  rw [hp, show (nums i j k l m).value % poly1305.p = (nums a b c d e).value % poly1305.p from hm,
    Nat.mod_add_mod]

end rind.mcu.poly
