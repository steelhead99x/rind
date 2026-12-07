module
public import Rind.X86_64.Ed25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64.Radix16

/-- The integer evaluated by the translated signed-window multiplication. -/
def value : List I8 → Int
  | [] => 0
  | d :: rest => d.val + 16 * value rest

private theorem update_value (ds : List I8) (i : Nat) (b : I8) (hi : i < ds.length) :
    value (ds.set i b) = value ds + 16^i * (b.val - ds[i].val) := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero => simp [value]; ring
    | succ i =>
      have hi' : i < ds.length := by simpa using hi
      simp only [List.set_cons_succ, List.getElem_cons_succ, value, ih _ hi', pow_succ]
      ring

private def lo (b : U8) : I8 := ⟨b.bv &&& 15#8⟩
private def hi (b : U8) : I8 := ⟨b.bv >>> 4⟩

private theorem split_byte (b : U8) :
    (lo b).val + 16 * (hi b).val = b.val ∧
      0 ≤ (lo b).val ∧ (lo b).val ≤ 15 ∧ 0 ≤ (hi b).val ∧ (hi b).val ≤ 15 := by
  exact (show ∀ x : BitVec 8, (lo ⟨x⟩).val + 16 * (hi ⟨x⟩).val = x.toNat ∧
      0 ≤ (lo ⟨x⟩).val ∧ (lo ⟨x⟩).val ≤ 15 ∧ 0 ≤ (hi ⟨x⟩).val ∧ (hi ⟨x⟩).val ≤ 15 by decide) b.bv

private def nibbles (bytes : List U8) := bytes.flatMap fun b => [lo b, hi b]

private theorem nibbles_value (bytes : List U8) : value (nibbles bytes) = leNat bytes := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    change (lo b).val + 16 * ((hi b).val + 16 * value (nibbles bs)) = ↑(b.val + 256 * leNat bs)
    rw [ih]
    push_cast
    linarith [(split_byte b).1]

/-- Balancing the current nibble and carrying to the next preserves the
radix-16 integer. Both intermediate additions fit a signed byte. -/
private theorem balance (a b : I8) (ha : 0 ≤ a.val ∧ a.val ≤ 16)
    (hb : 0 ≤ b.val ∧ b.val ≤ 15) :
    let c : I8 := ⟨(a.bv + 8#8).sshiftRight 4⟩
    let d : I8 := ⟨a.bv - (c.bv <<< 4)⟩
    let e : I8 := ⟨b.bv + c.bv⟩
    (-8 : Int) ≤ d.val ∧ d.val ≤ 7 ∧ 0 ≤ e.val ∧ e.val ≤ b.val + 1 ∧
      d.val + 16 * e.val = a.val + 16 * b.val := by
  let c : I8 := ⟨(a.bv + 8#8).sshiftRight 4⟩
  let d : I8 := ⟨a.bv - (c.bv <<< 4)⟩
  have facts : ∀ x : BitVec 8, 0 ≤ x.toInt → x.toInt ≤ 16 →
      let c := (x + 8#8).sshiftRight 4
      let d := x - (c <<< 4)
      (c = 0#8 ∨ c = 1#8) ∧ -8 ≤ d.toInt ∧ d.toInt ≤ 7 ∧
        d.toInt + 16 * c.toInt = x.toInt := by decide
  obtain ⟨hc,hd,hu,eq⟩ := facts a.bv ha.1 ha.2
  have inc : ∀ x : BitVec 8, 0 ≤ x.toInt → x.toInt ≤ 15 →
      (x + 1#8).toInt = x.toInt + 1 := by decide
  dsimp only
  change -8 ≤ d.val ∧ d.val ≤ 7 ∧ 0 ≤ (b.bv + c.bv).toInt ∧
    (b.bv + c.bv).toInt ≤ b.val + 1 ∧ d.val + 16 * (b.bv + c.bv).toInt = _
  change c.bv = 0#8 ∨ c.bv = 1#8 at hc
  change d.val + 16 * c.val = a.val at eq
  refine ⟨hd, hu, ?_⟩
  rcases hc with zero | one
  · have hcv : c.val = 0 := by change c.bv.toInt = 0; rw [zero]; decide
    rw [zero, BitVec.add_zero, show b.bv.toInt = b.val from rfl]
    omega
  · have hcv : c.val = 1 := by change c.bv.toInt = 1; rw [one]; decide
    rw [one, inc _ hb.1 hb.2, show b.bv.toInt = b.val from rfl]
    omega

private theorem write_pair {α : Type} (ds : List α) (a b : α) (i : Nat) (hi : i+1 < ds.length) :
    (((ds.set i a).set (i+1) b).take (i+2)) = ds.take i ++ [a,b] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hi)]
  simp only [List.getElem_set_self, List.take_set_of_le (by omega : i+1 ≤ i+1)]
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_set_self,
    List.take_set_of_le (Nat.le_refl _)]
  simp

private theorem split_loop (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U8))
    (ds : Std.Array I8 64#usize) (bytes : List U8) (hlen : bytes.length = 32)
    (hv : it.iter.slice.val = bytes) (hi : it.iter.i = it.count.val) (hk : it.count.val ≤ 32)
    (written : ds.val.take (2*it.count.val) = nibbles (bytes.take it.count.val)) :
    mid.edwards25519.Scalar.signed_radix_16_loop0 it ds ⦃ r => r.val = nibbles bytes ⦄ := by
  unfold mid.edwards25519.Scalar.signed_radix_16_loop0
  apply loop.spec_decr_nat (fun x => 32 - x.1.count.val)
    (fun x => x.1.iter.slice.val = bytes ∧ x.1.iter.i = x.1.count.val ∧ x.1.count.val ≤ 32 ∧
      x.2.val.take (2*x.1.count.val) = nibbles (bytes.take x.1.count.val))
  · rintro ⟨it, ds⟩ ⟨hv,hi,hk,written⟩
    simp only at hv hi hk written ⊢
    unfold mid.edwards25519.Scalar.signed_radix_16_loop0.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, core.slice.iter.IteratorSliceIter.next]
    have hl : it.iter.slice.len.val = 32 := by simp [Slice.len, hv, hlen]
    split
    · rename_i lt
      have h : it.count.val < 32 := by omega
      simp only [Shared0U8.Insts.CoreOpsBitBitAndU8U8.bitand,
        Shared0U8.Insts.CoreOpsBitShrI32U8.shr, lift, bind_ok]
      step*
      have sz : ds.val.length = 64 := ds.property
      refine ⟨hv, by omega, by omega, ?_, by omega⟩
      rw [x_post, a_post, digits1_post, Std.Array.set_val_eq, Std.Array.set_val_eq,
        i5_post, i2_post, Nat.mul_add, Nat.mul_one, write_pair _ _ _ _ (by omega), written,
        List.take_add_one, List.getElem?_eq_getElem (by omega : it.count.val < bytes.length)]
      have get : it.iter.slice[it.iter.i] = bytes[it.count.val] := by
        change it.iter.slice.val[it.iter.i] = _
        simp only [hv, hi]
      have ls : UScalar.hcast .I8 (it.iter.slice[it.iter.i] &&& 15#u8) = lo bytes[it.count.val] := by
        rw [get]; rfl
      have hs : UScalar.hcast .I8 i4 = Radix16.hi bytes[it.count.val] := by
        apply congrArg IScalar.mk
        change i4.bv = _
        exact i4_post1.trans (congrArg (fun b : U8 => b.bv >>> (4 : Nat)) get)
      rw [ls, hs]
      simp only [nibbles, List.flatMap_append]
      rfl
    · have endCount : it.count.val = 32 := by omega
      rw [endCount] at written
      simpa [List.take_of_length_le, hlen] using written
  · exact ⟨hv,hi,hk,written⟩

private def Bounds (ds : List I8) (i : Nat) : Prop :=
  ∀ j < ds.length, let v := ds[j]!.val
    if j < i then -8 ≤ v ∧ v ≤ 7 else 0 ≤ v ∧ v ≤ (if j = i then 16 else 15)

private theorem nibble_bounds (bs : List U8) : ∀ d ∈ nibbles bs, 0 ≤ d.val ∧ d.val ≤ 15 := by
  intro d hd
  obtain ⟨b, _, h⟩ := List.mem_flatMap.mp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨(split_byte b).2.1, (split_byte b).2.2.1⟩
  · exact (split_byte b).2.2.2

private theorem carry_pair (ds : List I8) (i : Nat) (len : i+1 < ds.length) (bounds : Bounds ds i) :
    let a := ds[i]!
    let b := ds[i+1]!
    let c : I8 := ⟨(a.bv + 8#8).sshiftRight 4⟩
    let d : I8 := ⟨a.bv - (c.bv <<< 4)⟩
    let e : I8 := ⟨b.bv + c.bv⟩
    let out := (ds.set i d).set (i+1) e
    value out = value ds ∧ Bounds out (i+1) := by
  dsimp only
  let a := ds[i]!
  let b := ds[i+1]!
  let c : I8 := ⟨(a.bv + 8#8).sshiftRight 4⟩
  let d : I8 := ⟨a.bv - (c.bv <<< 4)⟩
  let e : I8 := ⟨b.bv + c.bv⟩
  have ha : 0 ≤ a.val ∧ a.val ≤ 16 := by simpa [a] using bounds i (by omega)
  have hb : 0 ≤ b.val ∧ b.val ≤ 15 := by simpa [b] using bounds (i+1) len
  obtain ⟨hd, hd', he, he', eq⟩ := balance a b ha hb
  change d.val + 16 * e.val = a.val + 16 * b.val at eq
  change value ((ds.set i d).set (i+1) e) = value ds ∧ Bounds _ (i+1)
  constructor
  · rw [update_value _ _ _ (by simpa), List.getElem_set_ne (by omega), update_value _ _ _ (by omega), pow_succ]
    change _ + 16^i * (d.val - ds[i].val) + 16^i * 16 * (e.val - ds[i+1].val) = _
    have aa : ds[i] = a := (getElem!_pos ds i (by omega)).symm
    have bb : ds[i+1] = b := (getElem!_pos ds (i+1) len).symm
    rw [aa, bb]
    linear_combination 16^i * eq
  · intro j hj
    have hj' : j < ds.length := by simpa using hj
    have entry : ((ds.set i d).set (i+1) e)[j]! =
        (if j = i+1 then e else if j = i then d else ds[j]!) := by
      rw [getElem!_pos ((ds.set i d).set (i+1) e) j hj, getElem!_pos ds j hj']
      simp only [List.getElem_set, eq_comm]
    dsimp only
    rw [entry]
    by_cases hji : j = i
    · subst j
      simpa only [Nat.lt_succ_self, ite_true, Nat.ne_of_lt (Nat.lt_succ_self i), ite_false] using
        (show -8 ≤ d.val ∧ d.val ≤ 7 from ⟨hd, hd'⟩)
    by_cases hjk : j = i+1
    · subst j
      simp only [ite_true, lt_self_iff_false, ite_false]
      exact ⟨he, by change e.val ≤ b.val + 1 at he'; omega⟩
    · have prev := bounds j hj'
      dsimp only at prev
      simp only [ite_eq_right hjk, ite_eq_right hji] at prev ⊢
      split_ifs at prev ⊢ <;> omega

private theorem carry_loop (it : core.ops.range.Range Usize) (ds : Std.Array I8 64#usize)
    (hi : it.start.val ≤ 63) (end' : it.end.val = 63) (bounds : Bounds ds.val it.start.val) :
    mid.edwards25519.Scalar.signed_radix_16_loop1 it ds ⦃ r =>
      value r.val = value ds.val ∧ Bounds r.val 63 ⦄ := by
  unfold mid.edwards25519.Scalar.signed_radix_16_loop1
  apply loop.spec_decr_nat (fun x => 63 - x.1.start.val)
    (fun x => x.1.start.val ≤ 63 ∧ x.1.end.val = 63 ∧
      value x.2.val = value ds.val ∧ Bounds x.2.val x.1.start.val)
  · rintro ⟨it, r⟩ ⟨hi,he,eq,bounds⟩
    simp only at hi he eq bounds ⊢
    unfold mid.edwards25519.Scalar.signed_radix_16_loop1.body
    step as ⟨o,next,ho,hn⟩
    split_ifs at ho with h
    · obtain ⟨rfl, inc⟩ := ho
      simp only
      step*
      have len : it.start.val + 1 < r.val.length := by simp; omega
      have pair := carry_pair r.val it.start.val len bounds
      dsimp only at pair
      rw [getElem!_pos r.val _ (by omega : it.start.val < r.val.length),
        getElem!_pos r.val _ len] at pair
      have ic : carry.bv = (i1.bv + 8#8).sshiftRight 4 :=
        carry_post1.trans (congrArg (fun w : I8 => w.bv.sshiftRight 4) i2_post)
      have id : i4 = ⟨i1.bv - (carry.bv <<< 4)⟩ := by
        rw [i4_post]
        exact congrArg IScalar.mk (congrArg (fun bv : BitVec 8 => i1.bv - bv) i3_post1)
      have second : i6 = r.val[it.start.val+1] := by
        have read : i6 = digits1.val[i5.val]! := i6_post.trans (getElem!_pos digits1.val i5.val (by simp; omega)).symm
        rw [read, digits1_post, Std.Array.set_val_eq, i5_post,
          getElem!_pos (r.val.set it.start.val i4) _ (by simp; omega), List.getElem_set_ne (by omega)]
      have final := pair
      rw [← i1_post, ← ic, ← second] at final
      have out : a.val = ((r.val.set it.start.val i4).set (it.start.val+1) i7) := by
        rw [a_post, digits1_post, Std.Array.set_val_eq, Std.Array.set_val_eq, i5_post]
      rw [i7_post, id] at out
      rw [inc, out]
      exact ⟨by omega, hn ▸ he, final.1.trans eq, final.2, by omega⟩
    · obtain ⟨rfl,_⟩ := ho
      simpa [show it.start.val = 63 by omega] using And.intro eq bounds
  · exact ⟨hi,end',rfl,bounds⟩

theorem value_append (a b : List I8) :
    value (a ++ b) = value a + 16^a.length * value b := by
  induction a with
  | nil => simp [value]
  | cons d ds ih => simp [value, ih, pow_succ]; ring

private theorem lower (ds : List I8) (bounds : ∀ d ∈ ds, -8 ≤ d.val) :
    1 - (16 : Int)^ds.length ≤ value ds := by
  induction ds with
  | nil => simp [value]
  | cons d ds ih =>
    have hd := bounds d (by simp)
    have ht := ih fun a ha => bounds a (by simp [ha])
    simp only [List.length_cons, pow_succ, value]
    linarith

/-- The translated signed radix-16 recoding has the original scalar value
and every digit is in the range of the nine-row lookup table. -/
theorem recode (s : mid.edwards25519.Scalar) (reduced : wordsNat s.val < n25519) :
    mid.edwards25519.Scalar.signed_radix_16 s ⦃ ds =>
      value ds.val = wordsNat s.val ∧ ∀ j < 64, -8 ≤ ds.val[j]!.val ∧ ds.val[j]!.val ≤ 8 ⦄ := by
  unfold mid.edwards25519.Scalar.signed_radix_16 mid.edwards25519.Scalar.to_bytes
  step with u64x4_to_le_spec s as ⟨bytes, hb⟩
  simp only [lift, bind_ok, core.slice.Slice.iter]
  step as ⟨it, hc, hi⟩
  step with split_loop it _ bytes.val bytes.property (by simp_all) (by simp_all) (by simp_all)
    (by simp_all [nibbles]) as ⟨ds, hd⟩
  have ini : Bounds ds.val 0 := by
    intro j hj
    have b := nibble_bounds bytes.val ds.val[j]! (by rw [← hd]; rw [getElem!_pos ds.val j hj]; exact List.getElem_mem hj)
    dsimp only
    split_ifs <;> omega
  step with carry_loop ⟨0#usize,63#usize⟩ ds (by decide) (by decide) ini as ⟨out, eq, bounds⟩
  rw [hd, nibbles_value, hb] at eq
  refine ⟨eq, ?_⟩
  intro j hj
  have len : out.val.length = 64 := out.property
  have bound := bounds j (by omega)
  by_cases small : j < 63
  · simp only [small, ite_true] at bound
    omega
  · have idx : j = 63 := by omega
    subst j
    simp only [lt_self_iff_false, ite_false, ite_true] at bound
    have layout : out.val = out.val.take 63 ++ [out.val[63]!] := by
      calc
        out.val = out.val.take (63+1) := (List.take_of_length_le (by omega)).symm
        _ = _ := by rw [List.take_succ_eq_append_getElem (by omega), getElem!_pos out.val 63 (by omega)]
    have low := lower (out.val.take 63) (by
      intro d hd
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hd
      have hi' : i < 63 := by simp at hi; omega
      have bi := bounds i (by omega)
      have b : -8 ≤ out.val[i]!.val ∧ out.val[i]!.val ≤ 7 := by simpa [hi'] using bi
      simpa [getElem!_pos out.val i (by omega)] using b.1)
    have total := congrArg value layout
    simp only [value_append, value, mul_zero, add_zero, List.length_take, len, Nat.min_def,
      show 63 ≤ 64 by decide, ite_true] at total low
    have cap : (wordsNat s.val : Int) < 2 * 16^63 := by
      exact_mod_cast reduced.trans (by decide +kernel : n25519 < 2*16^63)
    omega

end rind.x86_64.Radix16
