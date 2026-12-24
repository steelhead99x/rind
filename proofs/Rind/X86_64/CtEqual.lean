module
public import Rind.X86_64.Funs
public import Rind.Slice
import Rind.Ed25519
import Rind.CallDescProof
import Rind.X86_64.Abi
import Rind.X86_64.Generated.CompareBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# The constant-time compares on x86_64

The calling rule binds `ct_compare_16`, and a generated contract
`ct_compare_bytes`, to rind's Lean proofs of their inline assembly. The byte
loop's trace depends only on the public addresses and length, and every load
stays within its prefix. `admin/prove` copies the proofs from `bv_flag` onward
for AArch64, which has its own bindings.
Armv7 proves the same results over its own generated contracts.
-/

namespace rind.x86_64

/-- The halves of two blocks, read as Rust's `u128`s, agree when their bytes do. -/
private theorem halves {xs ys : List (BitVec 8)} (hx : xs.length = 16) (hy : ys.length = 16) :
    ((BitVec.fromLEBytes xs).setWidth 64 = (BitVec.fromLEBytes ys).setWidth 64 ∧
      (BitVec.fromLEBytes xs >>> 64).setWidth 64 = (BitVec.fromLEBytes ys >>> 64).setWidth 64) ↔ xs = ys := by
  refine ⟨fun ⟨lo, hi⟩ => List.ext_getElem (hx.trans hy.symm) fun i h1 h2 => BitVec.eq_of_getElem_eq fun j hj => ?_,
    fun h => h ▸ ⟨rfl, rfl⟩⟩
  have byte {zs : List (BitVec 8)} (h : i < zs.length) : zs[i][j] = (BitVec.fromLEBytes zs).getLsbD (8 * i + j) := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.fromLEBytes_getElem]
    simp [show (8 * i + j) / 8 = i by omega, Nat.mod_eq_of_lt hj, BitVec.getElem_eq_testBit_toNat]
  rw [byte h1, byte h2]
  by_cases h : i < 8
  · simpa [show 8 * i + j < 64 by omega] using congrArg (·.getLsbD (8 * i + j)) lo
  · simpa [show 8 * i + j - 64 < 64 by omega, show 64 + (8 * i + j - 64) = 8 * i + j by omega]
      using congrArg (·.getLsbD (8 * i + j - 64)) hi

/-- The result is zero exactly when the two blocks' halves agree. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.x86_64.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  refine sysv_x86_64_call.compare (.compare16 a b) _ fun s ⟨⟨regs, _, _⟩, _, _, _⟩ => ?_
  simp only [List.forall_mem_cons, abi.Arg.At] at regs
  obtain ⟨a₀, a₁, b₀, b₁, -⟩ := regs
  obtain ⟨t, u, run, p⟩ := compare.ct_compare_16_correct.1 s ⟨⟩
  have rest := p.frame.others
  simp only [asm.others, Prod.mk.injEq] at rest
  obtain ⟨y, z, yh, zh, mx, -⟩ := rest
  refine ⟨t, u, run, ⟨p.frame.gpr, fun _ => by rw [p.frame.xmm, y, z], fun _ => by rw [yh, zh], fun _ => p.frame.k, mx,
    fun x _ => congrFun p.frame.mem x⟩, fun r out => ?_⟩
  rw [show r.val = 0 ↔ _ from out.trans (compare.nat_zero _).symm, p.equal, ← BitVec.toNat_eq, ← BitVec.toNat_eq,
    a₀, a₁, b₀, b₁, halves (by simp) (by simp)]
  have view (x : Std.Array U8 16#usize) : abi.bytes x = abi.le (w := 8 * 1) (x.val.map (·.bv)) := abi.flatMap_le UScalar.bv x.val
  rw [view, view]
  exact ⟨fun h => List.map_injective_iff.mpr (fun x y h => (UScalar.eq_equiv_bv_eq x y).mpr h)
    (abi.le_inj (k := 1) (by decide) h), fun h => by rw [h]⟩

/-- Bit-vector equality of the two prefixes is equality of the Rust bytes. -/
@[step]
theorem ct_compare_bytes_spec (a b : Slice U8) :
    low.x86_64.cpu.ct_compare_bytes a b ⦃ r =>
      (r.val = 0 ↔ a.val.take (min a.length b.length) = b.val.take (min a.length b.length)) ⦄ := by
  apply WP.spec_mono (ct_compare_bytes_generated a b)
  intro r hr
  rw [hr]
  exact (show Function.Injective (List.map (fun x : U8 => x.bv)) from
    List.map_injective_iff.mpr fun x y h => (UScalar.eq_equiv_bv_eq x y).mpr h).eq_iff

/-- The flag `low::ct::is_zero` folds a word to: its top bit, after an OR
with its negation, is set exactly when the word is nonzero. -/
theorem bv_flag {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec w) :
    ((x ||| -x) >>> (w - 1) ^^^ 1#w) &&& 1#w = 1#w ↔ x = 0#w := by
  have hmsb : ((x ||| -x) >>> (w - 1)).getLsbD 0 = (x ||| -x).msb := by
    rw [BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]; simp
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_xor, hmsb, BitVec.msb_or, BitVec.msb_neg]
  by_cases h0 : x = 0#w
  · subst h0; rcases hw with rfl | rfl <;> decide
  · by_cases hm : x = BitVec.intMin w
    · subst hm; rcases hw with rfl | rfl <;> simp [h0, BitVec.msb_intMin]
    · have h0' : (x != 0#w) = true := bne_iff_ne.mpr h0
      have hm' : (x != BitVec.intMin w) = true := bne_iff_ne.mpr hm
      simp only [h0', hm', Bool.true_and, Bool.true_xor, Bool.or_not_self, iff_false_intro h0]
      rcases hw with rfl | rfl <;> decide

/-- `low::ct::is_zero`'s result, 1 for zero and 0 otherwise. -/
theorem is_zero_bv (x : BitVec 64) :
    ((x ||| -x) >>> 63) ^^^ 1#64 = if x = 0#64 then 1#64 else 0#64 := by
  have hlt : ((x ||| -x) >>> 63).toNat < 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (x ||| -x).isLt; omega
  have hf := bv_flag (w := 64) (Or.inr rfl) x
  have hs : (x ||| -x) >>> 63 = 0#64 ∨ (x ||| -x) >>> 63 = 1#64 := by
    rcases (by omega : ((x ||| -x) >>> 63).toNat = 0 ∨ ((x ||| -x) >>> 63).toNat = 1) with h | h
    · left; exact BitVec.eq_of_toNat_eq (by simp [h])
    · right; exact BitVec.eq_of_toNat_eq (by simp [h])
  rcases hs with h | h <;> rw [h] at hf ⊢ <;> split <;> simp_all

/-- `low::ct::is_zero` returns 1 for zero and 0 otherwise, through barriers
that are the values they pass on. -/
@[step]
theorem is_zero_spec (x : U64) :
    low.ct.is_zero x ⦃ r => r.val = if x.val = 0 then 1 else 0 ⦄ := by
  simp only [low.ct.is_zero, core.num.U64.wrapping_neg, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque,
    low.ct.opaque_u64, lift, bind_ok]
  step as ⟨i3, _, hi3⟩
  have h : (i3 ^^^ 1#u64).bv = if x.bv = 0#64 then 1#64 else 0#64 := by
    simp only [UScalar.bv_xor, hi3]
    simpa using is_zero_bv x.bv
  have hx : x.val = 0 ↔ x.bv = 0#64 := by
    rw [UScalar.val, BitVec.toNat_eq, BitVec.toNat_zero]
  rw [UScalar.val, h]
  by_cases h0 : x.bv = 0#64 <;> simp [h0, hx]
/-- `ct_equal_word`'s fold of its difference word `d` returns 1 exactly when
`d` is zero. -/
theorem ct_equal_diff (d : Usize) (p : Prop) [Decidable p] (hd : d.val = 0 ↔ p) :
    (do
      let i2 ← lift (UScalar.cast .U64 d)
      low.ct.is_zero i2 : Result U64) ⦃ r => r.val = if p then 1 else 0 ⦄ := by
  simp only [lift, bind_ok]
  step as ⟨r, hr⟩
  have hc : (UScalar.cast .U64 d).val = d.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq _ d (by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
  rw [hr, hc]
  by_cases hp : p <;> simp [hp, hd]

/-- `ct_equal_word` returns 1 if its slices are equal, else 0. -/
theorem ct_equal_word_spec (h : low.entry.Entry.assert_held = ok ()) (x y : Slice U8) :
    low.generic.ct_equal.ct_equal_word x y ⦃ r => r.val = if x.val = y.val then 1 else 0 ⦄ := by
  unfold low.generic.ct_equal.ct_equal_word
  rw [h, bind_ok]
  have hx : (Slice.len x).val = x.length := Slice.len_val x
  have hy : (Slice.len y).val = y.length := Slice.len_val y
  by_cases hl : x.length = y.length
  · have hne : (Slice.len x != Slice.len y) = false := by
      simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [hx, hy, hl])
    simp only [hne, Bool.false_eq_true, ite_false]
    have hbytes : ∀ r : U8, (r.val = 0 ↔ x.val.take (min x.length y.length) =
        y.val.take (min x.length y.length)) → (r.val = 0 ↔ x.val = y.val) := by
      intro r hr
      rw [hr, ← hl, Nat.min_self, List.take_of_length_le (by simp [Slice.length]),
        List.take_of_length_le (by simp [Slice.length, hl])]
    step with rind.spec.try_from_shared_spec 16#usize x as ⟨r⟩
    step with rind.spec.try_from_shared_spec 16#usize y as ⟨r1⟩
    split
    · rename_i a1 ha1
      split
      · rename_i b1 hb1
        step as ⟨d, hd⟩
        obtain ⟨ha, -⟩ := ha1
        obtain ⟨hb, -⟩ := hb1
        apply ct_equal_diff
        rw [hd, ha, hb]
      · step as ⟨c, hc⟩
        apply ct_equal_diff
        rw [← hbytes c hc]
        rw [core.convert.num.FromUsizeU8.from_val_eq]
    · step as ⟨c, hc⟩
      apply ct_equal_diff
      rw [← hbytes c hc]
      rw [core.convert.num.FromUsizeU8.from_val_eq]
  · have hne : (Slice.len x != Slice.len y) = true := by
      simp only [bne_iff_ne, ne_eq]; intro he; apply hl; rw [← hx, ← hy, he]
    simp only [hne, ite_true, bind_ok]
    apply ct_equal_diff
    constructor
    · intro h1; simp at h1
    · intro he; exact absurd (by simp [Slice.length, he]) hl

/-- `ct_equal` returns whether its slices are equal. -/
theorem ct_equal_spec (h : low.entry.Entry.assert_held = ok ()) (x y : Slice U8) :
    low.generic.ct_equal.ct_equal x y ⦃ b => b = decide (x.val = y.val) ⦄ := by
  unfold low.generic.ct_equal.ct_equal
  step with ct_equal_word_spec h x y as ⟨w, hw⟩
  simp only [low.ct.into_public, bind_ok, WP.spec_ok]
  by_cases he : x.val = y.val
  · simp only [he, ite_true] at hw; simp only [he, decide_true, decide_eq_true_eq]; scalar_tac
  · simp only [he, ite_false] at hw; simp only [he, decide_false, decide_eq_false_iff_not]; scalar_tac

end rind.x86_64
