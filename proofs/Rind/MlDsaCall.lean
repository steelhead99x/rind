module
public import Rind.Abi
public import Rind.CallDescProof
public import Rind.S2nMlDsa
@[expose] public section

/-! What both targets' proofs of the ML-DSA products say of the coefficients Rust passes. -/

open Aeneas.Std VG rind.abi

namespace rind.spec.s2n.mldsa

/-- Only reads inside the two borrowed row arrays contribute to the sum.
The machine's total memory need not agree with Lean's out-of-bounds default. -/
theorem accSum_congr {n i : Nat} {a b x y : Nat → Int} (hi : i < 256)
    (ha : ∀ k < 256 * n, x k = a k) (hb : ∀ k < 256 * n, y k = b k) :
    accSum x y i n = accSum a b i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accSum, accSum, ih (fun k hk => ha k (by omega)) (fun k hk => hb k (by omega)),
      ha _ (by omega), hb _ (by omega)]

end rind.spec.s2n.mldsa

namespace rind.mldsaCall

abbrev Coeffs := Aeneas.Std.Array I32 256#usize
abbrev Rows (n : Usize) := Aeneas.Std.Array Coeffs n

def word {n : Usize} (p : Rows n) (i : Nat) := ((p.val[i / 256]!).val[i % 256]!).val

/-- `bs` are the bytes of `n` integers, each given by `x`. -/
def Ints (bs : List (BitVec 8)) (n : Nat) (x : Nat → Int) : Prop :=
  ∃ ws : List (BitVec 32), bs = le ws ∧ ws.map (·.toInt) = (List.range n).map x

theorem Ints.length {bs : List (BitVec 8)} {n : Nat} {x : Nat → Int} : Ints bs n x → bs.length = 4 * n
  | ⟨ws, e, hx⟩ => by rw [e, le_length (k := 4), show ws.length = n by simpa using congrArg List.length hx]

/-- Coefficients whose bytes memory holds. -/
theorem coeffs {m : Mem} {p : Addr} {n k : Nat} {bs : List (BitVec 8)} {x : Nat → Int}
    (h : memoryBytes m p k = bs) (hx : Ints bs n x) : ∀ i < n, (m.read (p + BitVec.ofNat 64 (4*i)) 4).toInt = x i := fun i hi => by
  obtain ⟨ws, rfl, hx⟩ := hx
  have len : ws.length = n := by simpa using congrArg List.length hx
  have e := List.getElem_of_eq hx (i := i) (by simp [len, hi])
  simp only [List.getElem_map, List.getElem_range] at e
  exact (congrArg BitVec.toInt (read_le (k := 4) (by decide) h i (by omega))).trans e

private theorem cells' (p : Coeffs) :
    (p.val.map (·.bv)).map (·.toInt) = (List.range 256).map fun i => (p.val[i]!).val := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp at h1
  simp [h1]

theorem cells (p : Coeffs) : Ints (bytes p) 256 fun i => (p.val[i]!).val :=
  ⟨_, flatMap_le IScalar.bv p.val, cells' p⟩

/-- Row `i / 256` of consecutive rows holds coefficient `i`. -/
theorem flat {n : Usize} (p : Rows n) : Ints (bytes p) (256*n.val) (word p) := by
  refine ⟨p.val.flatMap (·.val.map (·.bv)), ?_, ?_⟩
  · rw [le, List.flatMap_assoc]
    exact List.flatMap_congr fun row _ => flatMap_le IScalar.bv row.val
  unfold word
  rw [← p.property]
  induction p.val with
  | nil => rfl
  | cons row rest ih =>
    rw [List.flatMap_cons, List.map_append, ih, cells', List.length_cons, Nat.mul_succ 256 rest.length,
      Nat.add_comm (256 * rest.length), List.range_add, List.map_append, List.map_map]
    refine congrArg₂ _ (List.map_congr_left fun i hi => ?_) (List.map_congr_left fun i _ => ?_)
    · have := List.mem_range.mp hi
      simp [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
    · simp [Nat.add_div_left]

end rind.mldsaCall
