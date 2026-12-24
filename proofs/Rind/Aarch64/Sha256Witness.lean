module
public import Rind.Aarch64.SailLink
public import Rind.Aarch64.Sha256HwBinding
public import Rind.Aarch64.Sha256Sail
public import Rind.Aarch64.Sha256ScalarBinding
public import Rind.Aarch64.Sha256x4Binding
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# Entry states of the SHA-256 calls

Each generated SHA-256 axiom transfers a postcondition shown of every Sail run
to its Rust call. A call that no loaded machine can enter, or whose exit state
reads back as no Rust value, would transfer any postcondition. `call_entry`
shows that every call the axiom admits has both. It reads the
premises, entry conditions and observations off the binding the axiom is
generated from, so loosening a premise there breaks the proof here. The state
is at 0, K256 at 1024 and the blocks from 4096, with the stack frame below them.
-/

open Aeneas Aeneas.Std Rind.AssemblyAxiom VG ArmPilot ArmPilot.Routine
open Rind.AArch64 (State)
open rind.spec (words)
open Rind.AArch64.Sha256Scalar (table)

namespace rind.aarch64.sha256hw

/-! ## Memory -/

/-- The entry conditions hold and every machine observation is its Rust value. -/
def Represents (b : Binding) : Prop := b.entry.Forall id ∧ b.reads.Forall fun x => x.machine = x.wrapper

/-- The state's words, K256 and its terminator at 1024, and the input from 4096. -/
def witnessMem (state : Nat → BitVec 32) (input : Nat → BitVec 8) : Mem := fun p =>
  let word i := if i < 256 then state i else table[i - 256]!
  if p.toNat < 4096 then (word (p.toNat / 4)).extractLsb' (8 * (p.toNat % 4)) 8 else input (p.toNat - 4096)

variable (state : Nat → BitVec 32) (input : Nat → BitVec 8)

theorem witnessMem_word {i : Nat} (hi : i < 1024) : (witnessMem state input).read (BitVec.ofNat 64 (4 * i)) 4 =
    if i < 256 then state i else table[i - 256]! := by
  apply Mem.read_eq_of_bytes
  intro j hj
  have at' : (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j).toNat = 4 * i + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  simp only [witnessMem, at', show 4 * i + j < 4096 by omega, ite_true, show (4 * i + j) / 4 = i by omega,
    show (4 * i + j) % 4 = j by omega]

theorem witnessMem_table {j : Nat} (hj : j ≤ 64) :
    (witnessMem state input).read ((1024 : Addr) + BitVec.ofNat 64 (4 * j)) 4 = table[j]! := by
  rw [show (1024 : Addr) + BitVec.ofNat 64 (4 * j) = BitVec.ofNat 64 (4 * (256 + j)) by
      rw [Nat.mul_add, BitVec.ofNat_add]; rfl, witnessMem_word _ _ (by omega), ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

theorem witnessMem_constants : TableAt (witnessMem state input) 1024 := fun j hj =>
  (witnessMem_table state input hj.le).trans (sha256Scalar.table_eq j hj)

theorem witnessMem_words8 {b : Nat} (hb : b ≤ 24) :
    words8 (witnessMem state input) (BitVec.ofNat 64 (4 * b)) = (List.range 8).map fun j => state (b + j) := by
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  rw [← BitVec.ofNat_add, ← Nat.mul_add, witnessMem_word _ _ (by omega), ite_eq_left (by omega)]

/-- Block `i` of the bytes `l`, which the input holds from `o`. -/
theorem witnessMem_block {l : List (BitVec 8)} {o i : Nat} (fit : 4096 + o + l.length ≤ 2 ^ 64)
    (bytes : ∀ k < l.length, input (o + k) = l[k]!) (hi : 64 * i + 64 ≤ l.length) :
    msgOf (witnessMem state input) (BitVec.ofNat 64 (4096 + o) + BitVec.ofNat 64 (64 * i)) =
      words ((l.drop (64 * i)).take 64) := by
  have len : ((l.drop (64 * i)).take 64).length = 64 := by simp; omega
  rw [msgOf, words, len]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  have byte {c : Nat} (hc : c < 4) : witnessMem state input
      (BitVec.ofNat 64 (4096 + o) + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (4 * j) + BitVec.ofNat 64 c) =
      ((l.drop (64 * i)).take 64)[4 * j + c]! := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have at' : (BitVec.ofNat 64 (4096 + o + 64 * i + 4 * j + c)).toNat = 4096 + o + 64 * i + 4 * j + c := by
      rw [BitVec.toNat_ofNat]; omega
    simp only [witnessMem, at', show ¬ 4096 + o + 64 * i + 4 * j + c < 4096 by omega, ite_false]
    rw [show 4096 + o + 64 * i + 4 * j + c - 4096 = o + (64 * i + (4 * j + c)) by omega, bytes _ (by omega),
      getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), List.getElem_take, List.getElem_drop]
  have b0 := byte (c := 0) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at b0
  exact congr (congr (congr (congrArg rind.spec.be32 b0) (byte (c := 1) (by decide))) (byte (c := 2) (by decide)))
    (byte (c := 3) (by decide))

/-- A range at or above 4096 is apart from one below. -/
theorem above {a n : Nat} (ha : 4096 ≤ a) (fit : a + n ≤ 2 ^ 64) {r : Region} (h : r.base.toNat + r.len ≤ 4096) :
    Region.Disjoint ⟨BitVec.ofNat 64 a, n⟩ r := by
  by_cases hn : n = 0
  · intro x hx
    simp only [Region.Contains, hn] at hx
    omega
  · have at' : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
    exact (ordered (r₂ := ⟨BitVec.ofNat 64 a, n⟩) (by change _ ≤ (BitVec.ofNat 64 a).toNat; omega)
      (by change (BitVec.ofNat 64 a).toNat + n ≤ _; omega)).2

/-- The Rust state whose words are at `a`. -/
def stateOf (m : Mem) (a : Addr) : Std.Array U32 8#usize :=
  Std.Array.make 8#usize ((words8 m a).map fun w => ⟨w⟩) (by simp [words8])

theorem stateOf_words (m : Mem) (a : Addr) : words8 m a = (stateOf m a).val.map (·.bv) := by
  simp [stateOf, Function.comp_def]

theorem array_words (a : Std.Array U32 8#usize) : (List.range 8).map (fun j => (a.val[j]!).bv) = a.val.map (·.bv) := by
  have len : a.val.length = 8 := a.property
  refine List.ext_getElem (by simp [len]) fun i hi _ => ?_
  have hi : i < a.val.length := by simpa [len] using hi
  simp only [List.getElem_map, List.getElem_range, getElem!_pos a.val i hi]

/-! ## One state -/

variable (state : Std.Array U32 8#usize) (blocks : Slice U8)

/-- The state, the blocks and a `frame`-byte stack frame, with `table` bytes of K256 readable. -/
def entryState (table frame : Nat) : State where
  vg := {
    gpr := fun
      | .x1 => 4096
      | .x2 => BitVec.ofNat 64 (blocks.length / 64)
      | _ => 0
    sp := 4096
    mem := witnessMem (fun i => (state.val[i]!).bv) (fun i => (blocks.val[i]!).bv)
    syms := tables
    rd := [⟨4096, 64 * (BitVec.ofNat 64 (blocks.length / 64)).toNat⟩, ⟨1024, table⟩]
    wr := [⟨0, 32⟩, ⟨4096 - BitVec.ofNat 64 frame, frame⟩] }
  x29 := 0

theorem kName_at : tables Rind.AArch64.Sha256Hw.kName = 1024 := by decide +kernel

variable {blocks}

theorem count_eq (hs : blocks.length < 2 ^ 63) :
    (BitVec.ofNat 64 (blocks.length / 64)).toNat = blocks.length / 64 := by
  rw [BitVec.toNat_ofNat]; omega

theorem entryState_mem (table frame : Nat) : (entryState state blocks table frame).vg.mem =
    witnessMem (fun i => (state.val[i]!).bv) (fun i => (blocks.val[i]!).bv) := rfl

theorem entryState_state (table frame : Nat) :
    words8 (entryState state blocks table frame).vg.mem 0 = state.val.map (·.bv) := by
  rw [entryState_mem, show (0 : Addr) = BitVec.ofNat 64 (4 * 0) from rfl, witnessMem_words8 _ _ (by decide)]
  simp only [Nat.zero_add, array_words]

theorem entryState_blocks (hs : blocks.length < 2 ^ 63) (table frame : Nat) :
    inputBlocks (entryState state blocks table frame) = fun i => if i < blocks.length / 64 then
      words (((blocks.val.map (·.bv)).drop (64 * i)).take 64) else [] := by
  have len : (blocks.val.map (·.bv)).length = blocks.length := List.length_map _
  funext i
  change (if i < (BitVec.ofNat 64 (blocks.length / 64)).toNat then
    msgOf (entryState state blocks table frame).vg.mem (BitVec.ofNat 64 (4096 + 0) + BitVec.ofNat 64 (64 * i))
      else []) = _
  rw [count_eq hs, entryState_mem]
  split
  · refine witnessMem_block _ _ (by omega) (fun k hk => ?_) (by omega)
    have hk' : k < blocks.val.length := by simpa using hk
    simp only [Nat.zero_add, getElem!_pos (blocks.val.map (·.bv)) k hk, List.getElem_map, getElem!_pos blocks.val k hk']
  · rfl

/-- The blocks are apart from everything below them. -/
theorem data_above (hs : blocks.length < 2 ^ 63) {r : Region} (h : r.base.toNat + r.len ≤ 4096) :
    Region.Disjoint ⟨4096, 64 * (BitVec.ofNat 64 (blocks.length / 64)).toNat⟩ r :=
  above (a := 4096) (by decide) (by rw [count_eq hs]; omega) h

/-! ## The hardware routine -/

theorem entryState_pre (hs : blocks.length < 2 ^ 63) (hn : blocks.length / 64 ≠ 0) :
    Pre (entryState state blocks 256 16) where
  n h := hn ((count_eq hs).symm.trans (congrArg BitVec.toNat h))
  sp := by change (4096#64).toNat % 16 = 0; decide
  rd := congrArg (fun k => [_, Region.mk k 256]) kName_at.symm
  wr := rfl
  disjoint := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨(ordered (r₁ := ⟨0, 32⟩) (r₂ := ⟨4096 - 16, 16⟩) (by decide) (by decide)).1,
      data_above hs (r := ⟨4096 - 16, 16⟩) (by decide), ?_⟩
    change Region.Disjoint ⟨tables _, 256⟩ ⟨4096 - 16, 16⟩
    rw [kName_at]
    exact (ordered (by decide) (by decide)).1
  table := by change TableAt _ (tables _); rw [kName_at, entryState_mem]; exact witnessMem_constants _ _

/-- Every call within the binding's premises has an entry state that meets the
routine's precondition and that a machine at the loaded routine represents,
and every exit state reads back as some Rust result. -/
theorem call_entry (c state) {blocks : Slice U8} {s u r}
    (h : (binding .x0 .x1 .x2 64 c state blocks s u r).premises.Forall id) (hn : blocks.length / 64 ≠ 0) :
    ∃ s, Pre s ∧ (∃ im a, LoadedCode im Rind.AArch64.Sha256Hw.prog a.pc ∧ RindRelated s a ∧ s.vg.syms = im.symbols) ∧
      ∀ u, ∃ r, Represents (binding .x0 .x1 .x2 64 c state blocks s u r) :=
  have hs := h.2
  have pre := entryState_pre state hs hn
  ⟨_, pre, linked_alone (by decide +kernel) _ rfl, fun u => ⟨stateOf u.vg.mem 0,
    ⟨pre.sp, pre.rd, pre.wr, pre.disjoint, pre.table⟩, propext ⟨fun _ => hn, fun _ => pre.n⟩, count_eq hs,
    entryState_state state 256 16, stateOf_words _ _, entryState_blocks state hs 256 16⟩⟩

end rind.aarch64.sha256hw

namespace rind.aarch64.sha256Scalar
open rind.aarch64.sha256hw (Represents entryState entryState_mem entryState_state entryState_blocks count_eq data_above kName_at)

variable (state : Std.Array U32 8#usize) {blocks : Slice U8}

theorem entryState_pre (hs : blocks.length < 2 ^ 63) (hn : blocks.length / 64 ≠ 0) :
    Pre (entryState state blocks 260 144) := by
  have count : sha256Scalar.blocks (entryState state blocks 260 144) = blocks.length / 64 := count_eq hs
  have k : base (entryState state blocks 260 144) = 1024 := kName_at
  constructor
  · rw [count]; omega
  · rw [count]; omega
  · change (4096#64).toNat % 16 = 0; decide
  · exact ⟨⟨0, 32⟩, .head _, show Region.Contains ⟨0, 32⟩ 0 32 by decide⟩
  · exact ⟨⟨4096 - 144, 144⟩, .tail _ (.head _), show Region.Contains ⟨4096 - 144, 144⟩ (4096 - 128 - 16) 144 by decide⟩
  · refine ⟨_, .head _, ?_⟩
    change (4096#64 - 4096#64).toNat + _ ≤ _
    rw [BitVec.sub_self]
    exact (Nat.zero_add _).le
  · rw [k]; exact ⟨⟨1024, 260⟩, .tail _ (.head _), by decide⟩
  · exact (ordered (r₁ := ⟨0, 32⟩) (r₂ := ⟨4096 - 128 - 16, 144⟩) (by decide) (by decide)).1
  · exact data_above hs (r := ⟨4096 - 128 - 16, 144⟩) (by decide)
  · rw [k]; exact (ordered (r₁ := ⟨1024, 260⟩) (r₂ := ⟨4096 - 128 - 16, 144⟩) (by decide) (by decide)).1
  · exact data_above hs (r := ⟨0, 32⟩) (by decide)
  · rw [k]; exact (ordered (r₁ := ⟨0, 32⟩) (r₂ := ⟨1024, 260⟩) (by decide) (by decide)).2
  · rw [k, entryState_mem]; exact fun j hj => sha256hw.witnessMem_table _ _ hj

/-- As `sha256hw.call_entry`, for the scalar routine. -/
theorem call_entry (state) {blocks : Slice U8} {s u r}
    (h : (binding .x0 .x1 .x2 64 state blocks s u r).premises.Forall id) (hn : 0 < blocks.length / 64) :
    ∃ s, Pre s ∧ (∃ im a, LoadedCode im Rind.AArch64.Sha256Scalar.prog a.pc ∧ RindRelated s a ∧ s.vg.syms = im.symbols) ∧
      ∀ u, ∃ r, Represents (binding .x0 .x1 .x2 64 state blocks s u r) :=
  have hs := h.2
  have pre := entryState_pre state hs hn.ne'
  ⟨_, pre, linked_alone (by decide +kernel) _ rfl, fun u => ⟨sha256hw.stateOf u.vg.mem 0,
    ⟨pre.align, pre.out, pre.frame, pre.input, pre.constants, pre.stateFrame, pre.dataFrame, pre.tableFrame,
      pre.dataState, pre.tableState, pre.k⟩,
    count_eq hs, entryState_state state 260 144, sha256hw.stateOf_words _ _, entryState_blocks state hs 260 144⟩⟩

end rind.aarch64.sha256Scalar

namespace rind.aarch64.sha256x4
open rind.aarch64.sha256hw (Represents witnessMem witnessMem_words8 witnessMem_block witnessMem_constants above array_words
  stateOf stateOf_words TableAt)

variable (states : States) (b0 b1 b2 b3 : Slice U8)

/-- Where lane `l`'s blocks start: the four inputs are adjacent. -/
def laneAt (l : Nat) : Addr := BitVec.ofNat 64 (4096 + l * b0.length)

/-- The bytes the lanes read. -/
def size : Nat := 64 * (BitVec.ofNat 64 (b0.length / 64)).toNat

/-- The four states and the four inputs, with the 64-byte stack frame between them. -/
def entryState : State where
  vg := {
    gpr := fun
      | .x1 => laneAt b0 0
      | .x2 => laneAt b0 1
      | .x3 => laneAt b0 2
      | .x4 => laneAt b0 3
      | .x5 => BitVec.ofNat 64 (b0.length / 64)
      | _ => 0
    sp := 4096
    mem := witnessMem (fun i => ((states.val[i / 8]!).val[i % 8]!).bv)
      (fun i => (([b0.val, b1.val, b2.val, b3.val][i / b0.length]!)[i % b0.length]!).bv)
    syms := tables
    rd := [⟨laneAt b0 0, size b0⟩, ⟨laneAt b0 1, size b0⟩, ⟨laneAt b0 2, size b0⟩, ⟨laneAt b0 3, size b0⟩, ⟨1024, 256⟩]
    wr := [⟨0, 128⟩, ⟨4096 - 64, 64⟩] }
  x29 := 0

variable {b0}

theorem count_eq (hs : b0.length < 2 ^ 61) : (BitVec.ofNat 64 (b0.length / 64)).toNat = b0.length / 64 := by
  rw [BitVec.toNat_ofNat]; omega

/-- Every lane is apart from everything below the inputs. -/
theorem lane_above (hs : b0.length < 2 ^ 61) {l : Nat} (hl : l < 4) {r : Region} (h : r.base.toNat + r.len ≤ 4096) :
    Region.Disjoint ⟨laneAt b0 l, size b0⟩ r :=
  above (by omega) (by
    rw [size, count_eq hs]
    have := Nat.mul_le_mul_right b0.length (show l ≤ 3 by omega)
    omega) h

theorem kName_at : tables Rind.AArch64.Sha256x4.kName = 1024 := by decide +kernel

theorem entryState_mem : (entryState states b0 b1 b2 b3).vg.mem =
    witnessMem (fun i => ((states.val[i / 8]!).val[i % 8]!).bv)
      (fun i => (([b0.val, b1.val, b2.val, b3.val][i / b0.length]!)[i % b0.length]!).bv) := rfl

theorem entryState_key : key (entryState states b0 b1 b2 b3) = 1024 := kName_at

theorem entryState_rd : (entryState states b0 b1 b2 b3).vg.rd = inputs (entryState states b0 b1 b2 b3) := by
  rw [inputs, tableR, entryState_key]
  rfl

theorem entryState_pre (hs : b0.length < 2 ^ 61) (hn : b0.length / 64 ≠ 0) : Pre (entryState states b0 b1 b2 b3) where
  n h := hn ((count_eq hs).symm.trans (congrArg BitVec.toNat h))
  sp := by change (4096#64).toNat % 16 = 0; decide
  rd := entryState_rd states b1 b2 b3
  wr := rfl
  stack := by
    rw [← entryState_rd]
    change ∀ r ∈ [⟨0, 128⟩, ⟨laneAt b0 0, size b0⟩, ⟨laneAt b0 1, size b0⟩, ⟨laneAt b0 2, size b0⟩,
      ⟨laneAt b0 3, size b0⟩, ⟨1024, 256⟩], Region.Disjoint r ⟨4096 - 64, 64⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨(ordered (by decide) (by decide)).1, lane_above hs (by decide) (by decide),
      lane_above hs (by decide) (by decide), lane_above hs (by decide) (by decide),
      lane_above hs (by decide) (by decide), (ordered (by decide) (by decide)).1⟩
  state := by
    rw [← entryState_rd]
    change ∀ r ∈ [⟨laneAt b0 0, size b0⟩, ⟨laneAt b0 1, size b0⟩, ⟨laneAt b0 2, size b0⟩, ⟨laneAt b0 3, size b0⟩,
      ⟨1024, 256⟩], Region.Disjoint r ⟨0, 128⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨lane_above hs (by decide) (by decide), lane_above hs (by decide) (by decide),
      lane_above hs (by decide) (by decide), lane_above hs (by decide) (by decide),
      (ordered (by decide) (by decide)).2⟩
  table := by rw [entryState_key, entryState_mem]; exact witnessMem_constants _ _

theorem entryState_states : statesAt 0 (entryState states b0 b1 b2 b3).vg.mem =
    fun l => (states.val[l.val]!).val.map (·.bv) := by
  funext l
  have at' : base 0 l = BitVec.ofNat 64 (4 * (8 * l.val)) := by fin_cases l <;> rfl
  rw [statesAt, at', entryState_mem, witnessMem_words8 _ _ (by omega), ← array_words]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.mp hj
  rw [show (8 * l.val + j) / 8 = l.val by omega, show (8 * l.val + j) % 8 = j by omega]

theorem entryState_blocks (h1 : b1.length = b0.length) (h2 : b2.length = b0.length) (h3 : b3.length = b0.length)
    (hs : b0.length < 2 ^ 61) : inputBlocks (entryState states b0 b1 b2 b3) = fun l i => if i < b0.length / 64 then
      words ((([b0, b1, b2, b3].get l).val.map (·.bv)).drop (64 * i) |>.take 64) else [] := by
  funext l i
  have get : ([b0, b1, b2, b3].get l).val = [b0.val, b1.val, b2.val, b3.val][l.val]! := by fin_cases l <;> rfl
  have lane : ([b0.val, b1.val, b2.val, b3.val][l.val]!).length = b0.length := by
    fin_cases l <;> first | rfl | assumption
  have mapped : (([b0.val, b1.val, b2.val, b3.val][l.val]!).map (·.bv)).length = b0.length :=
    (List.length_map _).trans lane
  have reach := Nat.mul_le_mul_right b0.length (show l.val ≤ 3 by omega)
  have at' : (entryState states b0 b1 b2 b3).vg.gpr (ptr l) = BitVec.ofNat 64 (4096 + l.val * b0.length) := by
    fin_cases l <;> rfl
  rw [inputBlocks, atBlock, at', get]
  change (if i < (BitVec.ofNat 64 (b0.length / 64)).toNat then _ else _) = _
  rw [count_eq hs, entryState_mem]
  split
  · refine witnessMem_block _ _ (by omega) (fun k hk => ?_) (by omega)
    have hk' : k < b0.length := Nat.lt_of_lt_of_eq hk mapped
    have div : (l.val * b0.length + k) / b0.length = l.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk', Nat.add_zero]
    have mod : (l.val * b0.length + k) % b0.length = k := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk']
    simp only [div, mod]
    rw [getElem!_pos (List.map _ _) k hk, List.getElem_map,
      getElem!_pos ([b0.val, b1.val, b2.val, b3.val][l.val]!) k (Nat.lt_of_lt_of_eq hk' lane.symm)]
  · rfl

/-- As `sha256hw.call_entry`, for four lanes. The bound leaves room for four
inputs that share no byte. -/
theorem call_entry (c states) {b0 b1 b2 b3 : Slice U8} {s u r}
    (h : (binding .x0 .x1 .x2 .x3 .x4 .x5 64 c states b0 b1 b2 b3 s u r).premises.Forall id)
    (hn : b0.length / 64 ≠ 0) :
    ∃ s, Pre s ∧ (∃ im a, LoadedCode im Rind.AArch64.Sha256x4.prog a.pc ∧ RindRelated s a ∧ s.vg.syms = im.symbols) ∧
      ∀ u, ∃ r, Represents (binding .x0 .x1 .x2 .x3 .x4 .x5 64 c states b0 b1 b2 b3 s u r) :=
  have ⟨_, h1, h2, h3, hs⟩ := h
  have pre := entryState_pre states b1 b2 b3 hs hn
  ⟨_, pre, linked_alone (by decide +kernel) _ rfl, fun u =>
    ⟨Std.Array.make 4#usize ((List.finRange 4).map fun l => stateOf u.vg.mem (base 0 l)) (by simp),
      ⟨pre.sp, pre.rd, pre.wr, pre.stack, pre.state, pre.table⟩, propext ⟨fun _ => hn, fun _ => pre.n⟩, count_eq hs,
      entryState_states states b1 b2 b3, by
        funext l
        refine (stateOf_words _ _).trans ?_
        fin_cases l <;> rfl, entryState_blocks states b1 b2 b3 h1 h2 h3 hs⟩⟩

end rind.aarch64.sha256x4
