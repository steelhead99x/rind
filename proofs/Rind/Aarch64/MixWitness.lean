module
public import Rind.Aarch64.Generated.AssemblyLinked
public import Rind.Aarch64.SailLink
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open Aeneas Aeneas.Std VG ArmPilot ArmPilot.Routine Rind.AArch64.MixAdd
open Rind.AArch64 (State isa)

namespace rind.aarch64.mix

/-- The Jacobian input's limbs from 256, the affine input's from 512, and zero elsewhere. -/
def limbAt (jac aff : List U64) (i : Nat) : Addr :=
  if i < 32 then 0 else if i < 64 then (jac.getD (i - 32) 0#u64).bv else (aff.getD (i - 64) 0#u64).bv

def witnessMem (jac aff : List U64) : Mem := fun p =>
  (limbAt jac aff (p.toNat / 8)).extractLsb' (8 * (p.toNat % 8)) 8

theorem witnessMem_limb (jac aff : List U64) {i : Nat} (hi : i < 512) :
    (witnessMem jac aff).read (BitVec.ofNat 64 (8 * i)) 8 = limbAt jac aff i := by
  apply Mem.read_eq_of_bytes
  intro j hj
  have at' : (BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat = 8 * i + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp only [witnessMem, at', show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

theorem pairs_eq : ∀ (l : List U64) (n : Nat), l.length = 2 * n →
    pairs l = (List.range n).map fun j => ((l.getD (2 * j) 0#u64).bv, (l.getD (2 * j + 1) 0#u64).bv)
  | [], 0, _ => rfl
  | [], n + 1, h => by simp at h
  | [_], n, h => by simp at h
  | x :: y :: l, 0, h => by simp at h
  | x :: y :: l, n + 1, h => by
    rw [pairs, pairs_eq l n (by simp at h; omega), List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

theorem observe_limbs (jac aff : List U64) {b n : Nat} (hb : 2 * b + 2 * n ≤ 512) :
    observe (witnessMem jac aff) (BitVec.ofNat 64 (16 * b)) 0 n =
      (List.range n).map fun j => (limbAt jac aff (2 * b + 2 * j), limbAt jac aff (2 * b + (2 * j + 1))) := by
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  have lo : shift (BitVec.ofNat 64 (16 * b)) (0 + j) = BitVec.ofNat 64 (8 * (2 * b + 2 * j)) := by
    rw [shift, ← BitVec.ofNat_add]; congr 1; omega
  have hi : shift (BitVec.ofNat 64 (16 * b)) (0 + j) + 8 = BitVec.ofNat 64 (8 * (2 * b + (2 * j + 1))) := by
    rw [lo, show (8 : Addr) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1
  rw [get, hi, lo, witnessMem_limb _ _ (by omega), witnessMem_limb _ _ (by omega)]

/-- The output at 0, the inputs above it and the block's stack below 4096. -/
def entryState (c : Curve) (jac aff : List U64) : State where
  vg := {
    gpr := fun
      | .x1 => 256
      | .x2 => 512
      | _ => 0
    sp := 4096
    mem := witnessMem jac aff
    syms := tables
    rd := [⟨256, 16 * count c .jac⟩, ⟨512, 16 * count c .aff⟩]
    wr := [⟨0, 16 * count c .out⟩, ⟨4096 - BitVec.ofNat 64 (size c), size c⟩] }
  x29 := 0

theorem entryState_jac (c : Curve) {jac aff : List U64} (h : jac.length = 2 * (3 * c.width)) :
    observe (entryState c jac aff).vg.mem 256 0 (3 * c.width) = pairs jac := by
  rw [pairs_eq _ _ h]
  refine (observe_limbs jac aff (b := 16) (by cases c <;> decide)).trans (List.map_congr_left fun j hj => ?_)
  have hj := List.mem_range.mp hj
  have small : 3 * c.width ≤ 9 := by cases c <;> decide
  simp only [limbAt, show ¬ 2 * 16 + 2 * j < 32 by omega, show 2 * 16 + 2 * j < 64 by omega,
    show ¬ 2 * 16 + (2 * j + 1) < 32 by omega, show 2 * 16 + (2 * j + 1) < 64 by omega, ite_true, ite_false,
    show 2 * 16 + 2 * j - 32 = 2 * j by omega, show 2 * 16 + (2 * j + 1) - 32 = 2 * j + 1 by omega]

theorem entryState_aff (c : Curve) {jac aff : List U64} (h : aff.length = 2 * (2 * c.width)) :
    observe (entryState c jac aff).vg.mem 512 0 c.width = pairs (aff.take (2 * c.width)) := by
  rw [pairs_eq _ c.width (by simp [h]; omega)]
  refine (observe_limbs jac aff (b := 32) (by cases c <;> decide)).trans (List.map_congr_left fun j hj => ?_)
  have hj := List.mem_range.mp hj
  simp only [limbAt, show ¬ 2 * 32 + 2 * j < 32 by omega, show ¬ 2 * 32 + 2 * j < 64 by omega,
    show ¬ 2 * 32 + (2 * j + 1) < 32 by omega, show ¬ 2 * 32 + (2 * j + 1) < 64 by omega, ite_false,
    show 2 * 32 + 2 * j - 64 = 2 * j by omega, show 2 * 32 + (2 * j + 1) - 64 = 2 * j + 1 by omega,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show 2 * j < 2 * c.width by omega),
    List.getElem?_take_of_lt (show 2 * j + 1 < 2 * c.width by omega)]

/-- The stack is apart from the operands, which it lies above. -/
theorem entryState_apart (c : Curve) (jac aff : List U64) (k : Space) (hk : k ≠ .tmp) :
    (region c (args c (entryState c jac aff)) k).Disjoint ⟨4096 - BitVec.ofNat 64 (size c), size c⟩ := by
  rw [show args c (entryState c jac aff) = ⟨0, 256, 512, 4096 - BitVec.ofNat 64 (size c)⟩ from rfl]
  cases c <;> cases k <;> first | exact absurd rfl hk | exact (ordered (by decide) (by decide)).1

/-- A Rust point whose last coordinate is the limbs `z`. -/
def pointOf {n : Usize} (xy : Nat) (z : List Addr) (h : xy + z.length = n.val) : Std.Array U64 n :=
  Std.Array.make n (List.replicate xy 0#u64 ++ z.map fun w => ⟨w⟩) (by simpa using h)

theorem pointOf_limbs {n : Usize} {xy k : Nat} {z : List Addr} (h : xy + z.length = n.val) (hk : z.length = k) :
    z = (((pointOf (n := n) xy z h).val.drop xy).take k).map (·.bv) := by
  simp [pointOf, List.drop_left' (List.length_replicate ..), ← hk, Function.comp_def]

theorem sp_aligned : (4096 : Addr).toNat % 16 = 0 := by decide

theorem limbs_length (m : Mem) (a : Addr) (i n : Nat) : (limbs m a i n).length = 2 * n := by
  simp [limbs, observe, List.length_flatMap, Function.comp_def, Nat.mul_comm]

theorem program_fits (c : Curve) : fits [("", inlineObject (program c))] :=
  plain_fits (by cases c <;> decide +kernel)

variable {α : Type} {c : abi.Invocation isa α (Prog isa) SailBlock}

/-- `aapcs64_call.mixadd` covers no call without an entry state that a machine
at the loaded block represents. -/
theorem linked_entry (h : MixAddLinked c) :
    ∃ s, c.entry s ∧ ∃ im a, LoadedCode im (inlineObject c.code) a.pc ∧ RindRelated s a ∧ s.vg.syms = im.symbols := by
  cases h with
  | p256 d a b =>
    exact ⟨entryState .p256 a.val b.val, ⟨rfl, rfl, entryState_apart _ _ _, sp_aligned,
      entryState_jac .p256 a.property, entryState_aff .p256 b.property⟩, linked_alone (program_fits _) _ rfl⟩
  | p384 d a b =>
    exact ⟨entryState .p384 a.val b.val, ⟨rfl, rfl, entryState_apart _ _ _, sp_aligned,
      entryState_jac .p384 a.property, entryState_aff .p384 b.property⟩, linked_alone (program_fits _) _ rfl⟩

/-- Every exit state reads back as some Rust result. -/
theorem linked_output (h : MixAddLinked c) (s u : State) : ∃ r, c.output s u r := by
  cases h with
  | p256 d a b => exact ⟨pointOf 8 _ (by rw [limbs_length]; rfl), pointOf_limbs _ (limbs_length ..)⟩
  | p384 d a b => exact ⟨pointOf 12 _ (by rw [limbs_length]; rfl), pointOf_limbs _ (limbs_length ..)⟩

end rind.aarch64.mix
