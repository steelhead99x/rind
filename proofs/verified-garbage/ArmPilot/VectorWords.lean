module
public import ArmPilot.Encode
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1800000

abbrev sizeV (a : VArr) := BitVec.ofNat 2 (Enc.vsize a)

def permFields (op : VPermOp) (a : VArr) (d n m : VReg) : Fields :=
  match op with
  | .zip1 => .zip1 (vec d) (vec n) 0 (vec m) (sizeV a) 1
  | .zip2 => .zip2 (vec d) (vec n) 1 (vec m) (sizeV a) 1
  | .trn1 => .trn1 (vec d) (vec n) 0 (vec m) (sizeV a) 1
  | .trn2 => .trn2 (vec d) (vec n) 1 (vec m) (sizeV a) 1
  | .uzp1 => .uzp1 (vec d) (vec n) 0 (vec m) (sizeV a) 1
  | .uzp2 => .uzp2 (vec d) (vec n) 1 (vec m) (sizeV a) 1

def revFields (op : VRevOp) (d n : VReg) : Fields :=
  match op with
  | .rev32b => .rev32V (vec d) (vec n) 0 0 1 1
  | .rev32h => .rev32V (vec d) (vec n) 0 1 1 1
  | .rev64b => .rev64V (vec d) (vec n) 0 0 0 1
  | .rev64s => .rev64V (vec d) (vec n) 0 2 0 1

def cmpFields (op : VCmpOp) (a : VArr) (d n m : VReg) : Fields :=
  match op with
  | .hi => .hi (vec d) (vec n) 0 (vec m) (sizeV a) 1 1
  | .hs => .hs (vec d) (vec n) 1 (vec m) (sizeV a) 1 1

def longFields (op : Rind.AArch64.SMulLong) (hi : Bool) (d n m : VReg) : Fields :=
  match op with
  | .smull => .smull (vec d) (vec n) (vec m) 2 0 (BitVec.ofBool hi)
  | .smlal => .smlal (vec d) (vec n) 0 (vec m) 2 0 (BitVec.ofBool hi)
  | .smlsl => .smlsl (vec d) (vec n) 1 (vec m) 2 0 (BitVec.ofBool hi)

def halfFields (op : VMulHOp) (d n m : VReg) : Fields :=
  match op with
  | .mul => .vmul (vec d) (vec n) (vec m) 1 0 1
  | .mla => .vmla (vec d) (vec n) (vec m) 1 0 1
  | .mls => .vmls (vec d) (vec n) (vec m) 1 1 1
  | .sqdmulh => .sqdm (vec d) (vec n) (vec m) 1 0 1
  | .sqrdmulh => .sqrdm (vec d) (vec n) (vec m) 1 1 1

private theorem size_lt (a : VArr) : Enc.vsize a < 4 := by cases a <;> decide

theorem perm_word (op : VPermOp) (a : VArr) (d n m : VReg) :
    Decodes (.vop (.perm op a d n m)) (permFields op a d n m) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  have ha := size_lt a
  cases op
  all_goals
    simp [Decodes, Instr.encode, VOp.encode, Enc.v3,
      Enc.rdnm]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen (k := 2) ha]
      simp [dispatch, ite_eq_iff, vec, sizeV, permFields]
      bv_decide

theorem rev_word (op : VRevOp) (d n : VReg) :
    Decodes (.vop (.rev op d n)) (revFields op d n) := by
  have := vec_lt d
  have := vec_lt n
  cases op
  all_goals
    simp [Decodes, Instr.encode, VOp.encode,
      Enc.v2]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      simp [dispatch, ite_eq_iff, vec, revFields]
      bv_decide

theorem cmp_words (a : VArr) (d n m : VReg) :
    Decodes (.vop (.cmeq a d n m)) (.cmeq (vec d) (vec n) (vec m) (sizeV a) 1 1) ∧
    ∀ op, Decodes (.vop (.cmp op a d n m)) (cmpFields op a d n m) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  have ha := size_lt a
  refine ⟨?_, ?_⟩
  all_goals try intro op; cases op
  all_goals
    simp [Decodes, Instr.encode, VOp.encode, Enc.v3,
      Enc.rdnm]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen (k := 2) ha]
      simp [dispatch, ite_eq_iff, vec, sizeV, cmpFields]
      bv_decide

theorem reduce_words (a : VArr) (d n : VReg) (h : a ≠ .d2) :
    Decodes (.vop (.addv a d n)) (.addv (vec d) (vec n) (sizeV a) 1) ∧
    Decodes (.vop (.uaddlv a d n)) (.uaddlv (vec d) (vec n) (sizeV a) 1 1) := by
  have := vec_lt d
  have := vec_lt n
  have ha := size_lt a
  refine ⟨?_, ?_⟩
  all_goals have ne : (a == .d2) = false := by cases a <;> simp_all
  all_goals
    simp [Decodes, Instr.encode, VOp.encode,
      Enc.v2, ne]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen (k := 2) ha]
      simp [dispatch, ite_eq_iff, vec, sizeV]
      bv_decide

theorem widen_product_words (hi : Bool) (d n m : VReg) :
    Decodes (.vop (.pmull hi d n m)) (.pmull (vec d) (vec n) (vec m) 3 (BitVec.ofBool hi)) ∧
    Decodes (.vop (.pmull8 hi d n m)) (.pmull (vec d) (vec n) (vec m) 0 (BitVec.ofBool hi)) ∧
    Decodes (.vop (.umlalH hi d n m)) (.umlal (vec d) (vec n) 0 (vec m) 1 1 (BitVec.ofBool hi)) ∧
    ∀ op, RindDecodes (.smulLong op hi d n m) (longFields op hi d n m) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try intro op; cases op
  all_goals cases hi
  all_goals
    simp [Decodes, RindDecodes, Rind.AArch64.Instr.encode, Instr.encode, VOp.encode, Enc.v3,
      Enc.rdnm, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      simp [dispatch, ite_eq_iff, vec, longFields]
      bv_decide

/-- The unsigned long products of 32-bit lanes. -/
theorem unsigned_long_words (hi : Bool) (d n m : VReg) :
    Decodes (.vop (.umull hi d n m)) (.umull (vec d) (vec n) (vec m) 2 1 (BitVec.ofBool hi)) ∧
    Decodes (.vop (.umlal hi d n m)) (.umlal (vec d) (vec n) 0 (vec m) 2 1 (BitVec.ofBool hi)) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  refine ⟨?_, ?_⟩
  all_goals cases hi
  all_goals
    simp [Decodes, Instr.encode, VOp.encode, Enc.v3, Enc.rdnm]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      simp [dispatch, ite_eq_iff, vec]
      bv_decide

theorem misc_words (d n m : VReg) :
    Decodes (.vop (.aesmc d n)) (.aesmc (vec d) (vec n) 0) ∧
    Decodes (.vop (.umin d n m)) (.umin (vec d) (vec n) 1 (vec m) 2 1 1) ∧
    Decodes (.vop (.sqdmulh d n m)) (.sqdm (vec d) (vec n) (vec m) 2 0 1) ∧
    RindDecodes (.sqrdmulhS d n m) (.sqrdm (vec d) (vec n) (vec m) 2 1 1) ∧
    ∀ op, Decodes (.vop (.mulH op d n m)) (halfFields op d n m) := by
  have := vec_lt d
  have := vec_lt n
  have := vec_lt m
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try intro op; cases op
  all_goals
    simp [Decodes, RindDecodes, Rind.AArch64.Instr.encode, Instr.encode, VOp.encode, Enc.v3,
      Enc.v2, Enc.rdnm]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd]
      simp [dispatch, ite_eq_iff, vec, halfFields]
      bv_decide

end ArmPilot
