module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import RindIsa.X86_64.KeccakPermute
public import Rind.X86_64.KeccakPermuteLayout
public import Mathlib.Tactic.IntervalCases
public import VerifiedGarbage.Proof.Framework.X86_64.Sse
@[expose] public section

/-!
# The four-way Keccak rounds' vector operations, one state at a time

Every operation `sha3_keccak4x_avx2::permute` applies to a YMM register acts
on its four 64-bit elements alike, so each register is a term `T` over one
state's lanes, evaluated in each of the four states. This file gives the
terms and what each operation does to the 128-bit halves VG's state keeps.
-/

open VG VG.X86_64

namespace rind.x86_64.keccakPermute

theorem pack_lo (f : Nat → BitVec 64) : (pack f).extractLsb' 0 128 = f 1 ++ f 0 :=
  BitVec.extractLsb'_append_eq_right

theorem pack_hi (f : Nat → BitVec 64) : (pack f).extractLsb' 128 128 = f 3 ++ f 2 :=
  BitVec.extractLsb'_append_eq_left

theorem pack_congr {f g : Nat → BitVec 64} (h : ∀ i < 4, f i = g i) : pack f = pack g := by
  simp only [pack, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-! ## Each operation on a pair of elements -/

theorem hi_append (a₁ a₀ : BitVec 64) : (a₁ ++ a₀).extractLsb' 64 64 = a₁ :=
  BitVec.extractLsb'_append_eq_left

theorem lo_append (a₁ a₀ : BitVec 64) : (a₁ ++ a₀).extractLsb' 0 64 = a₀ :=
  BitVec.extractLsb'_append_eq_right

theorem pxor_pair (a₁ a₀ b₁ b₀ : BitVec 64) :
    XBinOp.eval .pxor (a₁ ++ a₀) (b₁ ++ b₀) = (a₁ ^^^ b₁) ++ (a₀ ^^^ b₀) := by
  exact BitVec.xor_append

theorem por_pair (a₁ a₀ b₁ b₀ : BitVec 64) :
    XBinOp.eval .por (a₁ ++ a₀) (b₁ ++ b₀) = (a₁ ||| b₁) ++ (a₀ ||| b₀) := by
  exact BitVec.or_append

theorem pandn_pair (a₁ a₀ b₁ b₀ : BitVec 64) :
    XBinOp.eval .pandn (a₁ ++ a₀) (b₁ ++ b₀) = (~~~a₁ &&& b₁) ++ (~~~a₀ &&& b₀) := by
  show ~~~(a₁ ++ a₀) &&& (b₁ ++ b₀) = _
  rw [BitVec.not_append]
  exact BitVec.and_append

theorem paddq_pair (a₁ a₀ b₁ b₀ : BitVec 64) :
    XBinOp.eval .paddq (a₁ ++ a₀) (b₁ ++ b₀) = (a₁ + b₁) ++ (a₀ + b₀) := by
  simp only [XBinOp.eval, qword, Nat.mul_one, Nat.mul_zero]
  rw [hi_append, hi_append, lo_append, lo_append]

theorem psllq_pair (a₁ a₀ : BitVec 64) (n : BitVec 8) (h : n.toNat < 64) :
    XShiftOp.eval .psllq (a₁ ++ a₀) n = (a₁ <<< n.toNat) ++ (a₀ <<< n.toNat) := by
  simp only [XShiftOp.eval, qword, show ¬ 63 < n.toNat by omega, ↓reduceIte, Nat.mul_one, Nat.mul_zero]
  rw [hi_append, lo_append]

theorem psrlq_pair (a₁ a₀ : BitVec 64) (n : BitVec 8) (h : n.toNat < 64) :
    XShiftOp.eval .psrlq (a₁ ++ a₀) n = (a₁ >>> n.toNat) ++ (a₀ >>> n.toNat) := by
  simp only [XShiftOp.eval, qword, show ¬ 63 < n.toNat by omega, ↓reduceIte, Nat.mul_one, Nat.mul_zero]
  rw [hi_append, lo_append]

/-- The low and high lanes of the byte shuffle that rotates each element by 8. -/
def rho8Lo : BitVec 128 := 0x0E0D0C0B0A09080F_0605040302010007
def rho8Hi : BitVec 128 := 0x1E1D1C1B1A19181F_1615141312111017
/-- Those that rotate by 56. -/
def rho56Lo : BitVec 128 := 0x080F0E0D0C0B0A09_0007060504030201
def rho56Hi : BitVec 128 := 0x181F1E1D1C1B1A19_1017161514131211

theorem pshufb8_lo (a₁ a₀ : BitVec 64) :
    XBinOp.eval .pshufb (a₁ ++ a₀) rho8Lo = a₁.rotateLeft 8 ++ a₀.rotateLeft 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show k = 8 * (k / 8) + k % 8 by omega, XBinOp.eval, getLsbD_ofBytes _ (by omega) (by omega)]
  interval_cases k <;> simp +decide [byte, rho8Lo, BitVec.getElem_append (x := a₁) (y := a₀),
    BitVec.getElem_append (x := a₁.rotateLeft 8) (y := a₀.rotateLeft 8), BitVec.getElem_rotateLeft]

theorem pshufb8_hi (a₁ a₀ : BitVec 64) :
    XBinOp.eval .pshufb (a₁ ++ a₀) rho8Hi = a₁.rotateLeft 8 ++ a₀.rotateLeft 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show k = 8 * (k / 8) + k % 8 by omega, XBinOp.eval, getLsbD_ofBytes _ (by omega) (by omega)]
  interval_cases k <;> simp +decide [byte, rho8Hi, BitVec.getElem_append (x := a₁) (y := a₀),
    BitVec.getElem_append (x := a₁.rotateLeft 8) (y := a₀.rotateLeft 8), BitVec.getElem_rotateLeft]

theorem pshufb56_lo (a₁ a₀ : BitVec 64) :
    XBinOp.eval .pshufb (a₁ ++ a₀) rho56Lo = a₁.rotateLeft 56 ++ a₀.rotateLeft 56 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show k = 8 * (k / 8) + k % 8 by omega, XBinOp.eval, getLsbD_ofBytes _ (by omega) (by omega)]
  interval_cases k <;> simp +decide [byte, rho56Lo, BitVec.getElem_append (x := a₁) (y := a₀),
    BitVec.getElem_append (x := a₁.rotateLeft 56) (y := a₀.rotateLeft 56), BitVec.getElem_rotateLeft]

theorem pshufb56_hi (a₁ a₀ : BitVec 64) :
    XBinOp.eval .pshufb (a₁ ++ a₀) rho56Hi = a₁.rotateLeft 56 ++ a₀.rotateLeft 56 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [show k = 8 * (k / 8) + k % 8 by omega, XBinOp.eval, getLsbD_ofBytes _ (by omega) (by omega)]
  interval_cases k <;> simp +decide [byte, rho56Hi, BitVec.getElem_append (x := a₁) (y := a₀),
    BitVec.getElem_append (x := a₁.rotateLeft 56) (y := a₀.rotateLeft 56), BitVec.getElem_rotateLeft]

/-! ## Terms over one state's lanes -/

/-- A 64-bit value the rounds compute from one state's lanes and the round
constant. -/
inductive T where
  | lane (k : Nat)
  | rc
  | xor (a b : T)
  | andn (a b : T)
  | or (a b : T)
  | add (a b : T)
  | shl (a : T) (n : Nat)
  | shr (a : T) (n : Nat)
  | rotl (a : T) (n : Nat)
  deriving DecidableEq

/-- Its value given lanes `L` and round constant `c`. -/
def T.eval (L : Nat → BitVec 64) (c : BitVec 64) : T → BitVec 64
  | .lane k => L k
  | .rc => c
  | .xor a b => a.eval L c ^^^ b.eval L c
  | .andn a b => ~~~a.eval L c &&& b.eval L c
  | .or a b => a.eval L c ||| b.eval L c
  | .add a b => a.eval L c + b.eval L c
  | .shl a n => a.eval L c <<< n
  | .shr a n => a.eval L c >>> n
  | .rotl a n => (a.eval L c).rotateLeft n

/-- `vpor`, which completes a rotation when its operands are a value shifted
left and right by complementary counts, or doubled and shifted right by 63. -/
def T.or' (a b : T) : T :=
  match a, b with
  | .shl x n, .shr y m => if x = y ∧ n + m = 64 ∧ 0 < n ∧ n < 64 then .rotl x n else .or a b
  | .add x y, .shr z m => if x = y ∧ y = z ∧ m = 63 then .rotl x 1 else .or a b
  | _, _ => .or a b

theorem rotl_shifts (v : BitVec 64) (n : Nat) (h : 0 < n ∧ n < 64) :
    v <<< n ||| v >>> (64 - n) = v.rotateLeft n := by
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h.2]

theorem rotl_double (v : BitVec 64) : (v + v) ||| v >>> 63 = v.rotateLeft 1 := by
  have : v + v = v <<< 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  rw [this, rotl_shifts v 1 (by decide)]

theorem T.eval_or' (L : Nat → BitVec 64) (c : BitVec 64) (a b : T) :
    (T.or' a b).eval L c = (T.or a b).eval L c := by
  unfold T.or'
  split
  · rename_i x n y m
    split
    · rename_i h
      obtain ⟨rfl, hm, hn⟩ := h
      simp only [T.eval]
      rw [show m = 64 - n by omega, rotl_shifts _ _ hn]
    · rfl
  · rename_i x y z m
    split
    · rename_i h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [T.eval]
      rw [rotl_double]
    · rfl
  · rfl

end rind.x86_64.keccakPermute
