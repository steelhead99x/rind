module
public import Rind.X86_64.Aes.Funs
public import Rind.AesRoundtrip
public import Rind.AesSbox
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale
set_option linter.dupNamespace false

/-!
# The bitsliced AES's round steps on one lane

A lane is two blocks as eight 32-bit planes: bit `8 * r + 2 * c + i` of plane
`j` is bit `j` of the byte in row `r` and column `c` of block `i`. The S-box
circuits treat every bit position alike, so one check of one position covers
them all, and ShiftRows and MixColumns only move between positions.
-/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.aes.low.x86_64.aes_nohw

abbrev Lane := Std.Array U32 8#usize

/-- The byte the planes hold at bit `p`. -/
def planeByte (a : Lane) (p : Nat) : BitVec 8 :=
  bsByte a.val[0]!.bv a.val[1]!.bv a.val[2]!.bv a.val[3]!.bv a.val[4]!.bv a.val[5]!.bv a.val[6]!.bv a.val[7]!.bv p

theorem planeByte_bit (a : Lane) (p : Nat) {j : Nat} (hj : j < 8) :
    (planeByte a p).getLsbD j = a.val[j]!.bv.getLsbD p := by
  simp only [planeByte, bsByte, BitVec.getLsbD_append, BitVec.getLsbD_ofBool]
  interval_cases j <;> simp only [Nat.reduceLT, Nat.reduceSub, decide_true, decide_false, Bool.true_and, ite_true,
    ite_false, Nat.reduceEqDiff]

/-- An in-bounds read of an array of any length. -/
theorem index_array {α : Type} [Inhabited α] {n : Usize} (a : Std.Array α n) (k : Usize) (hk : k.val < n.val) :
    a.index_usize k = ok a.val[k.val]! := by
  have h := Array.index_usize_spec a k (by simpa using hk)
  rw [getElem!_pos a.val k.val (by simpa using hk)]
  revert h; cases a.index_usize k <;> simp_all

/-- Runs a step's reads and pure operations. -/
local macro "run_step" : tactic => `(tactic|
  simp (disch := simp) only [index_array, UScalar.ofNatCore_val_eq, bind_ok, lift, Array.make_val,
    List.getElem!_cons_succ, List.getElem!_cons_zero, WP.spec_ok])

/-- A step's result is the same at every position, so prove it at each alone. -/
theorem spec_all {α : Type} {f : Result α} {Q : Nat → α → Prop} {n : Nat} (hn : 0 < n)
    (h : ∀ p < n, f ⦃ r => Q p r ⦄) : f ⦃ r => ∀ p < n, Q p r ⦄ := by
  have ok : ∃ r, f = ok r := by
    have := h 0 hn
    cases f with
    | ret r => exact ⟨r, rfl⟩
    | vis e k => simp at this
    | div => simp at this
  obtain ⟨r, rfl⟩ := ok
  simpa only [WP.spec_ok] using h

/- Name the input's bits before running a step, and replace them after it
with `simp`: `generalize` ignores shared subterms, without which a circuit is
exponentially large. -/
local macro "name_bits " a:ident " at " p:term:max " as " x:ident h:ident : tactic => `(tactic|
  obtain ⟨$x, $h⟩ : ∃ x : BitVec 8, ∀ j < 8, ($a).val[j]!.bv.getLsbD $p = x.getLsbD j :=
    ⟨planeByte $a $p, fun j hj => (planeByte_bit $a $p hj).symm⟩)

local macro "plane_bits" : tactic => `(tactic|
  simp only [planeByte, bsByte, Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero, UScalar.bv_and,
    UScalar.bv_xor, UScalar.bv_not, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, ‹_ < 32›,
    decide_true, Bool.true_and])

/-! ## The S-box circuits -/

set_option maxRecDepth 100000 in
/-- The forward circuit is FIPS 197's S-box at every position. -/
theorem sub_bytes_spec (a : Lane) : sub_bytes a ⦃ r => ∀ p < 32, planeByte r p = sbox (planeByte a p) ⦄ := by
  refine spec_all (by decide) fun p hp => ?_
  name_bits a at p as x hx
  unfold sub_bytes sbox_middle
  run_step
  simp only [sbox_eq_tree]
  plane_bits
  simp (disch := decide) only [hx]
  unfold sboxTree
  bv_decide

set_option maxRecDepth 100000 in
/-- The inverse circuit, with the inverse affine maps merged into it, is
FIPS 197's inverse S-box at every position. -/
theorem inv_sub_bytes_spec (a : Lane) :
    inv_sub_bytes a ⦃ r => ∀ p < 32, planeByte r p = invSbox (planeByte a p) ⦄ := by
  refine spec_all (by decide) fun p hp => ?_
  name_bits a at p as x hx
  unfold inv_sub_bytes sbox_middle
  run_step
  simp only [invSbox_eq_invAffine, sbox_eq_tree]
  plane_bits
  simp (disch := decide) only [hx]
  unfold sboxTree invAffine
  bv_decide

/-! ## The linear steps, by position -/

theorem add_round_key_spec (a k : Lane) :
    add_round_key a k ⦃ r => ∀ p < 32, planeByte r p = planeByte a p ^^^ planeByte k p ⦄ := by
  unfold add_round_key
  run_step
  intro p hp
  plane_bits
  simp only [← BitVec.ofBool_xor_ofBool, ← BitVec.xor_append]

private theorem rotate_bit (a : U32) (n : U32) {p : Nat} (hp : p < 32) (hn : n.val < 32) :
    (core.num.U32.rotate_right a n).bv.getLsbD p = a.bv.getLsbD ((p + n.val) % 32) := by
  simp only [core.num.U32.rotate_right, UScalar.rotate_right]
  by_cases h : p < 32 - n.val
  · rw [BitVec.getLsbD_rotateRight_of_lt hn, ite_eq_left h, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  · rw [BitVec.getLsbD_rotateRight_of_lt hn, ite_eq_right h, show (p + n.val) % 32 = p - (32 - n.val) by omega]
    simp [hp]

/-- MixColumns: the rows below are eight positions apart. -/
theorem mix_columns_spec (a : Lane) :
    mix_columns a ⦃ r => ∀ p < 32, planeByte r p = xtime (planeByte a p) ^^^ xtime (planeByte a ((p + 8) % 32)) ^^^
      planeByte a ((p + 8) % 32) ^^^ planeByte a ((p + 16) % 32) ^^^ planeByte a ((p + 24) % 32) ⦄ := by
  refine spec_all (by decide) fun p hp => ?_
  name_bits a at p as x hx
  name_bits a at ((p + 8) % 32) as y hy
  name_bits a at ((p + 16) % 32) as z hz
  name_bits a at ((p + 24) % 32) as w hw
  unfold mix_columns
  run_step
  have hp16 : (p + 16) % 32 < 32 := by omega
  simp only [planeByte, bsByte, Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero, UScalar.bv_xor,
    BitVec.getLsbD_xor, rotate_bit _ 8#u32 hp (by decide), rotate_bit _ 16#u32 hp (by decide),
    rotate_bit _ 8#u32 hp16 (by decide), UScalar.ofNatCore_val_eq, show ((p + 16) % 32 + 8) % 32 = (p + 24) % 32 by omega]
  simp (disch := decide) only [hx, hy, hz, hw]
  unfold xtime
  bv_decide

/-- What InvMixColumns adds to a byte before MixColumns: 04 times its
difference with the byte two rows below. -/
def preMixByte (a : Lane) (p : Nat) : BitVec 8 :=
  planeByte a p ^^^ xtime (xtime (planeByte a p ^^^ planeByte a ((p + 16) % 32)))

private theorem mix_preMixed (a m : Lane) (h : ∀ p < 32, planeByte m p = preMixByte a p) :
    mix_columns m ⦃ r => ∀ p < 32, planeByte r p =
      xtime (preMixByte a p) ^^^ xtime (preMixByte a ((p + 8) % 32)) ^^^ preMixByte a ((p + 8) % 32) ^^^
        preMixByte a ((p + 16) % 32) ^^^ preMixByte a ((p + 24) % 32) ⦄ := by
  apply WP.spec_mono (mix_columns_spec m)
  intro r hr p hp
  rw [hr p hp, h p hp, h _ (by omega), h _ (by omega), h _ (by omega)]

theorem inv_mix_columns_spec (a : Lane) :
    inv_mix_columns a ⦃ r => ∀ p < 32, planeByte r p =
      xtime (preMixByte a p) ^^^ xtime (preMixByte a ((p + 8) % 32)) ^^^ preMixByte a ((p + 8) % 32) ^^^
        preMixByte a ((p + 16) % 32) ^^^ preMixByte a ((p + 24) % 32) ⦄ := by
  unfold inv_mix_columns
  run_step
  apply mix_preMixed
  intro p hp
  name_bits a at p as x hx
  name_bits a at ((p + 16) % 32) as z hz
  simp only [preMixByte, planeByte, bsByte, Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero,
    UScalar.bv_xor, BitVec.getLsbD_xor, rotate_bit _ 16#u32 hp (by decide), UScalar.ofNatCore_val_eq]
  simp (disch := decide) only [hx, hz]
  unfold xtime
  bv_decide

/-! ## ShiftRows -/

/-- Where a plane keeps byte `k` of block `i`: byte `k % 4` is the row's. -/
def pos (k i : Nat) : Nat := 8 * (k % 4) + 2 * (k / 4) + i

theorem pos_lt {k i : Nat} (hk : k < 16) (hi : i < 2) : pos k i < 32 := by unfold pos; omega

/-- The first swap's rows 2 and 3, by two columns, of either direction. -/
private def rowsByTwo (w : BitVec 32) : BitVec 32 :=
  let swap := ((w >>> 4) ^^^ w) &&& 0x0f0f0000#32
  w ^^^ swap ^^^ swap <<< 4

private theorem xor_cancel (x y : Bool) : (x ^^ (y ^^ x)) = y := by cases x <;> cases y <;> rfl

private theorem shift_rows_word_eq (w : U32) :
    shift_rows_word w ⦃ r => r.bv = rowsByTwo w.bv &&& 0x00ff00ff#32 ||| rowsByTwo w.bv >>> 2 &&& 0x3f003f00#32 |||
      rowsByTwo w.bv <<< 6 &&& 0xc000c000#32 ⦄ := by
  unfold shift_rows_word
  step*
  simp only [rowsByTwo]
  bv_tac 32

private theorem inv_shift_rows_word_eq (w : U32) :
    inv_shift_rows_word w ⦃ r => r.bv = rowsByTwo w.bv &&& 0x00ff00ff#32 ||| rowsByTwo w.bv <<< 2 &&& 0xfc00fc00#32 |||
      rowsByTwo w.bv >>> 6 &&& 0x03000300#32 ⦄ := by
  unfold inv_shift_rows_word
  step*
  simp only [rowsByTwo]
  bv_tac 32

private theorem shift_rows_word_spec (w : U32) :
    shift_rows_word w ⦃ r => ∀ k < 16, ∀ i < 2,
      r.bv.getLsbD (pos k i) = w.bv.getLsbD (pos (k % 4 + 4 * ((k / 4 + k % 4) % 4)) i) ⦄ := by
  apply WP.spec_mono (shift_rows_word_eq w)
  intro r hr k hk i hi
  rw [hr]
  interval_cases k <;> interval_cases i <;> simp [pos, rowsByTwo, xor_cancel]

private theorem inv_shift_rows_word_spec (w : U32) :
    inv_shift_rows_word w ⦃ r => ∀ k < 16, ∀ i < 2,
      r.bv.getLsbD (pos k i) = w.bv.getLsbD (pos (k % 4 + 4 * ((k / 4 + 4 - k % 4) % 4)) i) ⦄ := by
  apply WP.spec_mono (inv_shift_rows_word_eq w)
  intro r hr k hk i hi
  rw [hr]
  interval_cases k <;> interval_cases i <;> simp [pos, rowsByTwo, xor_cancel]

local macro "each_plane " spec:ident : tactic => `(tactic| (
  run_step
  step with $spec as ⟨r0, h0⟩
  step with $spec as ⟨r1, h1⟩
  step with $spec as ⟨r2, h2⟩
  step with $spec as ⟨r3, h3⟩
  step with $spec as ⟨r4, h4⟩
  step with $spec as ⟨r5, h5⟩
  step with $spec as ⟨r6, h6⟩
  step with $spec as ⟨r7, h7⟩
  intro k hk i hi
  simp only [planeByte, bsByte, Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero,
    h0 k hk i hi, h1 k hk i hi, h2 k hk i hi, h3 k hk i hi, h4 k hk i hi, h5 k hk i hi, h6 k hk i hi, h7 k hk i hi]))

theorem shift_rows_spec (a : Lane) :
    shift_rows a ⦃ r => ∀ k < 16, ∀ i < 2,
      planeByte r (pos k i) = planeByte a (pos (k % 4 + 4 * ((k / 4 + k % 4) % 4)) i) ⦄ := by
  unfold shift_rows
  each_plane shift_rows_word_spec

theorem inv_shift_rows_spec (a : Lane) :
    inv_shift_rows a ⦃ r => ∀ k < 16, ∀ i < 2,
      planeByte r (pos k i) = planeByte a (pos (k % 4 + 4 * ((k / 4 + 4 - k % 4) % 4)) i) ⦄ := by
  unfold inv_shift_rows
  each_plane inv_shift_rows_word_spec

/-! ## Between words and planes -/

private theorem swap_bits_spec (n a b m : U32) (hn : n.val < 32) :
    swap_bits n a b m ⦃ x y => x.bv = a.bv ^^^ (((a.bv >>> n.val) ^^^ b.bv) &&& m.bv) <<< n.val ∧
      y.bv = b.bv ^^^ (((a.bv >>> n.val) ^^^ b.bv) &&& m.bv) ⦄ := by
  unfold swap_bits
  step*
  simp_all

private theorem transpose_words (a : Lane) :
    transpose a ⦃ r => ∀ s < 8, planeByte r (24 + s) ++ planeByte r (16 + s) ++ planeByte r (8 + s) ++
      planeByte r s = a.val[s]!.bv ⦄ := by
  unfold transpose
  simp (disch := simp) only [index_array, UScalar.ofNatCore_val_eq, bind_ok]
  obtain ⟨a0, h0⟩ : ∃ x, a.val[0]! = x := ⟨_, rfl⟩
  obtain ⟨a1, h1⟩ : ∃ x, a.val[1]! = x := ⟨_, rfl⟩
  obtain ⟨a2, h2⟩ : ∃ x, a.val[2]! = x := ⟨_, rfl⟩
  obtain ⟨a3, h3⟩ : ∃ x, a.val[3]! = x := ⟨_, rfl⟩
  obtain ⟨a4, h4⟩ : ∃ x, a.val[4]! = x := ⟨_, rfl⟩
  obtain ⟨a5, h5⟩ : ∃ x, a.val[5]! = x := ⟨_, rfl⟩
  obtain ⟨a6, h6⟩ : ∃ x, a.val[6]! = x := ⟨_, rfl⟩
  obtain ⟨a7, h7⟩ : ∃ x, a.val[7]! = x := ⟨_, rfl⟩
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  step with swap_bits_spec as ⟨b0, b1, hb0, hb1⟩
  step with swap_bits_spec as ⟨b2, b3, hb2, hb3⟩
  step with swap_bits_spec as ⟨b4, b5, hb4, hb5⟩
  step with swap_bits_spec as ⟨b6, b7, hb6, hb7⟩
  step with swap_bits_spec as ⟨c0, c2, hc0, hc2⟩
  step with swap_bits_spec as ⟨c1, c3, hc1, hc3⟩
  step with swap_bits_spec as ⟨c4, c6, hc4, hc6⟩
  step with swap_bits_spec as ⟨c5, c7, hc5, hc7⟩
  step with swap_bits_spec as ⟨d0, d4, hd0, hd4⟩
  step with swap_bits_spec as ⟨d1, d5, hd1, hd5⟩
  step with swap_bits_spec as ⟨d2, d6, hd2, hd6⟩
  step with swap_bits_spec as ⟨d3, d7, hd3, hd7⟩
  simp only [show (1431655765#u32).bv = 0x55555555#32 from rfl,
    show (858993459#u32).bv = 0x33333333#32 from rfl, show (252645135#u32).bv = 0x0f0f0f0f#32 from rfl] at *
  intro s hs
  simp only [planeByte, bsByte, Array.make_val, List.getElem!_cons_succ, List.getElem!_cons_zero]
  interval_cases s <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7] <;> clear h0 h1 h2 h3 h4 h5 h6 h7 <;> bv_decide

/-- `transpose` turns the words into planes: position `8 * q + s` holds byte `q` of word `s`. -/
theorem transpose_spec (a : Lane) :
    transpose a ⦃ r => (∀ s < 8, ∀ q < 4, planeByte r (8 * q + s) = wbyte a.val[s]!.bv q) ∧
      ∀ s < 8, ∀ q < 4, wbyte r.val[s]!.bv q = planeByte a (8 * q + s) ⦄ := by
  apply WP.spec_mono (transpose_words a)
  intro r hr
  have h : ∀ s < 8, ∀ q < 4, planeByte r (8 * q + s) = wbyte a.val[s]!.bv q := by
    intro s hs q hq
    rw [← hr s hs]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [wbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
    interval_cases q
    · rw [ite_eq_left (by omega)]; simp only [Nat.mul_zero, Nat.zero_add]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
  refine ⟨h, fun s hs q hq => ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have := congrArg (·.getLsbD s) (h j hj q hq)
  simp only [planeByte_bit _ _ hs, wbyte, BitVec.getLsbD_extractLsb', hs, decide_true, Bool.true_and] at this
  simp only [planeByte_bit _ _ hj, wbyte, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, this]

end rind.x86_64.low.x86_64.aes_nohw
