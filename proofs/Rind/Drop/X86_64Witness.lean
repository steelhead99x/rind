module
public import Rind.Drop.X86_64Code
public import Rind.Drop.HeapWitness
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# A program and a machine the x86_64 drop theorems are about

`drops` holds vacuously of a program that holds no release code, an allocator
that breaks its contract or a machine no caller leaves. `program` holds every
proven function, both wipes, a `detect_once` that finds no feature, a
`__rust_dealloc` that only returns, and a GOT. `machine` has just called into it
with a value that owns every block its drop may free.
-/

namespace Rind.Drop.X86_64.Witness
open VG
open Rind.X86_64.Ground (Bytes Backed Extends)

/-- The functions reached through the GOT, in its order. -/
def gots : List String := (code.flatMap fun f => f.body.filterMap Op.symbol).eraseDups

/-- `detect_once` on a CPU with no feature the drops look for. -/
def detectNone : Program := [.label detect, (Op.imm .rax 0).directive detect, .instr (.regular .W64 .W64 .ret)]

/-- `__rust_dealloc` for an allocator that never reuses a block. Landing pads,
which no drop reaches, load the address of `panic_in_cleanup`. -/
def deallocRet : Program :=
  [.label "_RNvNtC4core9panicking16panic_in_cleanup", .label dealloc, .instr (.regular .W64 .W64 .ret)]

/-- `FEATURES` and the GOT: each one's label and what its quadword holds. -/
def quads : List (String × ConstExpr) := (features, .int64 0) :: gots.map fun name => (got name, .label name)

/-- The functions, each after its symbol. -/
def functions : Program := code.flatMap fun f => .label f.name :: f.program

def text : Program := functions ++ (leaf false ++ (leaf true ++ (detectNone ++ deallocRet)))

def program : Program := text ++ quads.flatMap fun (name, value) => [.label name, .word 8 value]

/-! ## The layout -/

/-- A label's bytes as one number, which the kernel compares faster than strings. -/
def key (label : String) : Nat := label.toByteArray.data.toList.foldl (fun n b => 256 * n + b.toNat) 0

/-- All that is computed of the program, at once for the kernel to share the work. -/
theorem computed : ((Kraken.Program.labels program).map key).Nodup ∧ quads.length = 51 ∧ program.length < 8000 ∧
    program.all (fun | .byteArray _ => false | .word n _ => n == 8 | _ => true) = true ∧
    gots.all (fun name => text.any fun | .label l => key l == key name && l == name | _ => false) = true := by decide +kernel

theorem labels_unique : (Kraken.Program.labels program).Nodup :=
  List.Pairwise.of_map key (fun _ _ ne eq => ne (congrArg key eq)) computed.1

/-- Every instruction gets eight bytes, as every quadword does. -/
@[instance_reducible] def layout : Kraken.Layout program where
  start := 0x1000
  instrSize _ := 8
  instrSize_pos _ := by decide

theorem quads_length : quads.length = 51 := computed.2.1

theorem program_ok : program.length < 8000 ∧
    program.all (fun | .byteArray _ => false | .word n _ => n == 8 | _ => true) = true :=
  ⟨computed.2.2.1, computed.2.2.2.1⟩

theorem size_le (i : Nat) : layout.size i ≤ 8 := by
  simp only [Kraken.Layout.size]
  split
  · exact Nat.le_refl 8
  · omega
  · next h => simpa using List.all_eq_true.mp program_ok.2 _ (List.mem_of_getElem? h)
  · next h => simpa using Nat.le_of_eq (beq_iff_eq.mp (List.all_eq_true.mp program_ok.2 _ (List.mem_of_getElem? h)))
  · omega

theorem sum_le {xs : List Nat} (h : ∀ x ∈ xs, x ≤ 8) : xs.sum ≤ 8 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := h x (.head _)
    have := ih fun y hy => h y (.tail _ hy)
    simp only [List.sum_cons, List.length_cons]
    omega

instance : Kraken.WellFormedLayout program where
  toLayout := layout
  no_overflow := by
    have := program_ok.1
    refine Nat.lt_of_le_of_lt (m := 8 * program.length) ?_ (by omega)
    have := sum_le (xs := program.mapIdx fun i _ => layout.size i) fun x hx => by
      obtain ⟨i, _, rfl⟩ := List.mem_mapIdx.mp hx
      exact size_le i
    rwa [List.length_mapIdx] at this
  unique_labels := labels_unique

theorem sized {k : Nat} {d : Directive} (h : program[k]? = some d) :
    program.toExecutable.program[k]? = some {directive := d, size := layout.size k} := by
  simp only [Kraken.Layout.apply_getElem?, h, Option.map_some]

theorem before_lt (k : Nat) : program.toExecutable.sizeBefore k < 64000 := by
  have := program_ok.1
  have := sum_le (xs := (program.toExecutable.program.take k).map (·.size)) fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem (List.mem_of_mem_take hc)
    rw [Kraken.Layout.apply_getElem?] at hi
    obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.mp hi
    exact size_le i
  have len : program.toExecutable.program.length = program.length := by simp [Kraken.Layout.apply]
  simp only [List.length_map, List.length_take, len] at this
  simp only [Kraken.Executable.sizeBefore]
  omega

/-! ## The code -/

theorem within (before part after : Program) : Within (before ++ (part ++ after)) part :=
  ⟨before.length, fun i d h => by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]⟩

theorem get_set (x : Reg64s) (d r : Reg64) (v : BitVec 64) :
    (x.set64 d v).get64 r = if r = d then v else x.get64 r := by
  cases d <;> cases r <;> rfl

theorem honest_zero (env : Env) : env.Honest 0 := fun h => absurd h (by decide)

theorem detects {p : Program} [Kraken.WellFormedLayout p] {k : Nat} (env : Env)
    (h : ∀ (i : Nat) d, detectNone[i]? = some d → p[k + i]? = some d) : Detects p env (addr p (k + 1)) := by
  intro s ra m called _ _ _ static
  refine eventually_trans _ _ _ _ (run_imm (post := (· = _)) (h 1 _ rfl) rfl) ?_
  rintro _ rfl
  refine run_ret (m := m) (pc := ra) (h 2 _ rfl) called.bytes ?_ ?_ ?_
  · simpa [gpr, get_set] using called.top
  · simpa [gpr, get_set] using called.ra
  · refine ⟨⟨rfl, ?_, fun r hr => ?_, rfl⟩, fun _ h => h, ?_, m, called.bytes, static, fun _ _ _ => rfl⟩
    · simp [gpr, get_set]
    · have : r ≠ .rsp ∧ r ≠ .rax := by revert hr; cases r <;> decide
      simp [gpr, get_set, this.1, this.2]
    · rw [show BitVec.setWidth 32 _ = (0 : BitVec 32) from by simp [gpr, get_set]]
      exact honest_zero env

theorem frees {p : Program} [Kraken.WellFormedLayout p] {k : Nat} {env : Env} (never : env.heap = leaky)
    (h : ∀ (i : Nat) d, deallocRet[i]? = some d → p[k + i]? = some d) : Frees p env (addr p (k + 1 + 1)) := by
  intro s ra m L c called _ _ _ _ _ _ _ _ _ _ _ _
  refine run_ret (m := m) (pc := ra) (h 2 _ rfl) called.bytes called.top called.ra ?_
  refine ⟨⟨rfl, ?_, fun r hr => ?_, rfl⟩, fun _ h => h, m, called.bytes, never ▸ trivial, fun _ _ _ => rfl⟩
  · simp [gpr, get_set]
  · have : r ≠ .rsp := by revert hr; cases r <;> decide
    simp [gpr, get_set, this]

theorem holds {env : Env} (never : env.heap = leaky) : Holds program env where
  glue f hf := by
    obtain ⟨before, after, eq⟩ := List.append_of_mem hf
    obtain ⟨k, at'⟩ : Within program (.label f.name :: f.program) := by
      have := within (before.flatMap fun f => .label f.name :: f.program) (.label f.name :: f.program)
        ((after.flatMap fun f => .label f.name :: f.program) ++ (leaf false ++ (leaf true ++ (detectNone ++ (deallocRet ++
          quads.flatMap fun (name, value) => [.label name, .word 8 value])))))
      simpa only [program, text, functions, eq, List.flatMap_append, List.flatMap_cons, List.append_assoc] using this
    exact ⟨k + 1, label_at (at' 0 _ rfl), fun i d h => by rw [Nat.add_right_comm]; exact at' (i + 1) d h⟩
  wipes avx := by
    cases avx
    · have := within functions (leaf false) (leaf true ++ (detectNone ++ (deallocRet ++
        quads.flatMap fun (name, value) => [.label name, .word 8 value])))
      simpa only [program, text, List.append_assoc] using this
    · have := within (functions ++ leaf false) (leaf true) (detectNone ++ (deallocRet ++
        quads.flatMap fun (name, value) => [.label name, .word 8 value]))
      simpa only [program, text, List.append_assoc] using this
  detect := by
    have := within (functions ++ (leaf false ++ leaf true)) detectNone (deallocRet ++
        quads.flatMap fun (name, value) => [.label name, .word 8 value])
    obtain ⟨k, at'⟩ : Within program detectNone := by simpa only [program, text, List.append_assoc] using this
    exact ⟨_, label_at (at' 0 _ rfl), detects env at'⟩
  dealloc := by
    have := within (functions ++ (leaf false ++ (leaf true ++ detectNone))) deallocRet
        (quads.flatMap fun (name, value) => [.label name, .word 8 value])
    obtain ⟨k, at'⟩ : Within program deallocRet := by simpa only [program, text, List.append_assoc] using this
    exact ⟨_, label_at (at' 1 _ rfl), frees never at'⟩

/-! ## `FEATURES` and the GOT -/

-- Nothing below computes the program.
attribute [local irreducible] text quads

/-- Where `FEATURES` and the GOT start, and the `j`th quadword. -/
def table : Addr := (addr program text.length).toBitVec
def slotOf (j : Nat) : Addr := table + BitVec.ofNat 64 (8 * j)

theorem addrOf_lt {e : _root_.Executable} {k : Nat} (start : e.startAddr = 0x1000) (small : e.sizeBefore k < 64000) :
    (e.addrOf k).toBitVec.toNat < 0x11000 := by
  rw [Kraken.Executable.addrOf, start]
  generalize e.sizeBefore k = n at small
  rw [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.toNat_add, BitVec.toNat_ofNat]
  change (0x1000 + _) % _ < _
  omega

theorem table_lt : table.toNat < 0x11000 := addrOf_lt (e := program.toExecutable) rfl (before_lt _)

theorem quads_flat {j : Nat} {name : String} {value : ConstExpr} : ∀ {xs : List (String × ConstExpr)}, xs[j]? = some (name, value) →
    (xs.flatMap fun (name, value) => [(.label name : Directive), .word 8 value])[2 * j]? = some (.label name) ∧
    (xs.flatMap fun (name, value) => [(.label name : Directive), .word 8 value])[2 * j + 1]? = some (.word 8 value) := by
  induction j with
  | zero => intro xs h; cases xs <;> simp_all
  | succ j ih =>
    intro xs h
    cases xs with
    | nil => simp at h
    | cons x xs => simpa [Nat.mul_succ, Nat.add_right_comm] using ih (xs := xs) (by simpa using h)

theorem append_at (xs : Program) {ys : Program} {i : Nat} {d : Directive} (h : ys[i]? = some d) :
    (xs ++ ys)[xs.length + i]? = some d := by
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, h]

theorem quad_at {j : Nat} {name : String} {value : ConstExpr} (h : quads[j]? = some (name, value)) :
    program[text.length + 2 * j]? = some (.label name) ∧ program[text.length + (2 * j + 1)]? = some (.word 8 value) := by
  have := quads_flat h
  unfold program
  exact ⟨append_at _ this.1, append_at _ this.2⟩

theorem label_addr {k : Nat} {l : String} (h : program[k]? = some (.label l)) : addr program (k + 1) = addr program k := by
  have : layout.size k = 0 := by simp only [Kraken.Layout.size, h]
  rw [addr, program.toExecutable.addrOf_succ (sized h), this]
  simp

theorem slot_addr {j : Nat} (h : j ≤ quads.length) : (addr program (text.length + 2 * j)).toBitVec = slotOf j := by
  induction j with
  | zero => simp [slotOf, table]
  | succ j ih =>
    have at' := quad_at (j := j) (name := quads[j].1) (value := quads[j].2) (List.getElem?_eq_getElem h)
    have size : layout.size (text.length + (2 * j + 1)) = 8 := by simp only [Kraken.Layout.size, at'.2]
    rw [show text.length + 2 * (j + 1) = text.length + (2 * j + 1) + 1 by omega, addr,
      program.toExecutable.addrOf_succ (sized at'.2), size]
    change (addr program (text.length + 2 * j + 1) + 8).toBitVec = _
    rw [label_addr at'.1, Int64.toBitVec_add, ih (Nat.le_of_succ_le h)]
    simp only [slotOf, Nat.mul_succ, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl

theorem slot_at {j : Nat} {name : String} {value : ConstExpr} (h : quads[j]? = some (name, value)) :
    ∃ q, At program name q ∧ q.toBitVec = slotOf j :=
  ⟨_, label_at (quad_at h).1, by
    rw [label_addr (quad_at h).1, slot_addr (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h).1)]⟩

/-- What the loader leaves in the `j`th quadword: zero, or the address its label names. -/
def quad (j : Nat) : BitVec 64 :=
  match quads[j]? with
  | some (_, .label name) => ((program.toExecutable.labels.label? name).getD 0).toBitVec
  | _ => 0

/-! ## The machine -/

/-- A value that owns `blocks`, and the loaded quadwords, which are below it. -/
def memory (blocks : List Block) : VG.Mem := fun x =>
  if x.toNat < 0x100000 then (quad ((x - table).toNat / 8)).extractLsb' (8 * ((x - table).toNat % 8)) 8 else owned blocks x

theorem slot_sub {j i : Nat} (h : j < 51) (hi : i < 8) : (slotOf j + BitVec.ofNat 64 i - table).toNat = 8 * j + i := by
  rw [slotOf]
  generalize table = t
  bv_omega

theorem slot_low {n : Nat} (h : n < 408) : (table + BitVec.ofNat 64 n).toNat < 0x20000 := by
  have low := table_lt
  generalize table = t at low ⊢
  bv_omega

theorem memory_quad {blocks : List Block} {j : Nat} (h : j < 51) : (memory blocks).readW (slotOf j) 64 = quad j := by
  refine Eq.trans (VG.Mem.readW_congr (m' := VG.Mem.writeW (fun _ => 0) (slotOf j) (quad j)) fun i hi => ?_)
    (VG.Mem.readW_writeW_self64 _ _ _)
  replace hi : i < 8 := hi
  have a := slot_sub h hi
  have b : (slotOf j + BitVec.ofNat 64 i - slotOf j).toNat = i := by
    generalize slotOf j = t
    bv_omega
  have low : (slotOf j + BitVec.ofNat 64 i).toNat < 0x100000 := by
    rw [slotOf, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Nat.lt_trans (slot_low (by omega)) (by decide)
  simp only [memory, VG.Mem.writeW, VG.Mem.write, ite_eq_left low, a, b]
  rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega, ite_eq_left hi]
  rfl

theorem features_zero {blocks : List Block} : (memory blocks).readW table 32 = 0 := by
  have none : quad 0 = 0 := by
    have : quads[0]? = some (features, .int64 0) := by unfold quads; rfl
    simp only [quad, this]
  refine Eq.trans (VG.Mem.readW_congr (m' := VG.Mem.writeW (fun _ => 0) table (0#32)) fun i hi => ?_)
    (VG.Mem.readW_writeW_self32 _ _ _)
  replace hi : i < 4 := hi
  have a : (table + BitVec.ofNat 64 i - table).toNat = i := by
    generalize table = t
    bv_omega
  have low : (table + BitVec.ofNat 64 i).toNat < 0x100000 := Nat.lt_trans (slot_low (by omega)) (by decide)
  simp only [memory, VG.Mem.writeW, VG.Mem.write, ite_eq_left low, a, show i / 8 = 0 by omega, none]
  simp

def region (a : Addr) (n : Nat) : List Addr := (List.range n).map fun i => a + BitVec.ofNat 64 i

def load (m : VG.Mem) : List Addr → DataMem
  | [] => ∅
  | x :: xs => (load m xs).insert x (.ofBitVec (m x))

theorem load_get {m : VG.Mem} {a : Addr} {b : UInt8} : ∀ {xs : List Addr}, (load m xs)[a]? = some b → b.toBitVec = m a
  | [], h => by simp [load] at h
  | x :: xs, h => by
    simp only [load, Std.ExtHashMap.getElem?_insert] at h
    split at h
    · next e =>
      cases h
      rw [← beq_iff_eq.mp e]
    · exact load_get h

theorem load_mem {m : VG.Mem} {a : Addr} : ∀ {xs : List Addr}, a ∈ xs → a ∈ load m xs
  | x :: xs, h => by
    simp only [load, Std.ExtHashMap.mem_insert, beq_iff_eq]
    cases h with
    | head => exact .inl rfl
    | tail _ h => exact .inr (load_mem h)

/-- The stack pointer, a megabyte from the program, the value and its blocks. -/
def top : Addr := 0x200008

/-- `detect_once` and `__rust_dealloc` may need no stack but their return
address, and `FEATURES` is the cache `detect_once` may write. Whether the CPU
has AVX2 is left open. -/
def env (hasAvx2 : Prop) : Env := ⟨hasAvx2, 0, fun x => (x - table).toNat < 4, leaky⟩

def mapped : List Addr := region table 408 ++ (region valueAt 16384 ++ (region (top - 128) 136 ++
  (region (blockAt 0) 0x10000 ++ (region (blockAt 1) 0x10000 ++ region (blockAt 2) 0x10000))))

def machine (blocks : List Block) : MachineData where
  regs := (({} : Reg64s).set64 .rsp top).set64 .rdi valueAt
  dmem := load (memory blocks) mapped

-- Nor does anything below load these.
attribute [local irreducible] region mapped

variable {blocks : List Block}

theorem size_eq : UInt64.size = 2 ^ 64 := rfl
theorem rsp : gpr (machine blocks) .rsp = top := rfl
theorem rdi : gpr (machine blocks) .rdi = valueAt := rfl

theorem region_mem {a : Addr} {n i : Nat} (h : i < n) : a + BitVec.ofNat 64 i ∈ region a n := by
  unfold region
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩

theorem mapped_table {i : Nat} (h : i < 408) : table + BitVec.ofNat 64 i ∈ (machine blocks).dmem := by
  refine load_mem ?_
  unfold mapped
  exact List.mem_append_left _ (region_mem h)
theorem mapped_value {i : Nat} (h : i < 16384) : valueAt + BitVec.ofNat 64 i ∈ (machine blocks).dmem := by
  refine load_mem ?_
  unfold mapped
  exact List.mem_append_right _ (List.mem_append_left _ (region_mem h))
theorem mapped_stack {i : Nat} (h : i < 136) : top - 128 + BitVec.ofNat 64 i ∈ (machine blocks).dmem := by
  refine load_mem ?_
  unfold mapped
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (region_mem h)))
theorem mapped_block {k i : Nat} (hk : k < 3) (h : i < 0x10000) : blockAt k + BitVec.ofNat 64 i ∈ (machine blocks).dmem := by
  refine load_mem ?_
  unfold mapped
  refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ ?_))
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact List.mem_append_left _ (region_mem h)
  · exact List.mem_append_right _ (List.mem_append_left _ (region_mem h))
  · exact List.mem_append_right _ (List.mem_append_right _ (region_mem h))

/-- Each function called through the GOT has an entry that names it. -/
theorem got_entry {name : String} (mem : name ∈ gots) :
    ∃ j, j + 1 < 51 ∧ quads[j + 1]? = some (got name, .label name) := by
  obtain ⟨j, at'⟩ := List.getElem?_of_mem mem
  have at' : quads[j + 1]? = some (got name, .label name) := by
    unfold quads
    rw [List.getElem?_cons_succ, List.getElem?_map, at']
    rfl
  exact ⟨j, quads_length ▸ (List.getElem?_eq_some_iff.mp at').1, at'⟩

theorem got_target {name : String} (h : name ∈ gots) : ∃ pc, At program name pc := by
  have ok := List.all_eq_true.mp computed.2.2.2.2 name h
  simp only [List.any_eq_true] at ok
  obtain ⟨d, hd, eq⟩ := ok
  split at eq
  case h_2 => cases eq
  next l =>
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  have hd : .label l ∈ program := by
    unfold program
    exact List.mem_append_left _ hd
  obtain ⟨k, at'⟩ := List.getElem?_of_mem hd
  exact ⟨_, eq.2 ▸ label_at at'⟩

theorem scratch_low {hasAvx2 : Prop} {x : Addr} (h : (env hasAvx2).Scratch (machine blocks) x) :
    x.toNat < 0x400000 ∧ ¬ (x - valueAt).toNat < 16384 := by
  have low := table_lt
  rcases h with h | h
  · replace h : (x - (top - 128)).toNat < 128 := h
    unfold top at h
    unfold valueAt
    bv_omega
  · replace h : (x - table).toNat < 4 := h
    generalize table = t at low h
    unfold valueAt
    bv_omega

/-- A drop of a value that owns the blocks of any shape with room for them may start here. -/
theorem ready {hasAvx2 : Prop} {sh : Shape} (ok : sh.placed = true) :
    let a := machine sh.blocks
    let m := memory sh.blocks
    Ready program (env hasAvx2) code a (.ofBitVec (m.readW top 64)) m sh (fun _ => False) ∧
      ∀ b ∈ sh.blocks, sh.Has m valueAt b := by
  have low := table_lt
  have own := Shape.owned_ready (m' := memory sh.blocks) (scratch := (env hasAvx2).Scratch (machine sh.blocks))
    (fun x hx => ite_eq_right (Nat.not_lt.mpr hx)) ok rfl fun _ => scratch_low
  have size := Shape.placed_size ok
  have other {x : Addr} (lo : x.toNat < 0x400000) (value : ¬ (x - valueAt).toNat < 16384)
      (out : ¬ (env hasAvx2).Scratch (machine sh.blocks) x) :
      (env hasAvx2).Other (machine sh.blocks) (memory sh.blocks) sh (fun _ => False) x :=
    ⟨out, nofun, fun b hb => by
      unfold Shape.In at hb
      split at hb
      · exact value (Nat.lt_of_lt_of_le hb size)
      · obtain ⟨c, has, _, hx⟩ := hb
        obtain ⟨_, k, _, is, le⟩ := own.2 c has.mem
        change (x - Cell.start _).toNat < _ at hx
        rw [rdi, is] at hx
        replace hx := Nat.lt_of_lt_of_le hx le
        unfold blockAt at hx
        bv_omega⟩
  refine ⟨⟨⟨fun _ _ h => load_get h, ⟨rsp ▸ by decide, fun i hi => ?_⟩, (Int64.toBitVec_ofBitVec _).symm⟩, rsp ▸ by decide,
    ⟨(by decide : (top - 128).toNat + 136 ≤ UInt64.size), fun _ => mapped_stack⟩, own.1,
    ⟨?_, fun i hi => mapped_value (Nat.lt_of_lt_of_le hi size)⟩, ?_, nofun, ?_, ?_, ?_, ?_, ?_⟩,
    fun b hb => (own.2 b hb).1⟩
  · change top + BitVec.ofNat 64 i ∈ _
    rw [show top + BitVec.ofNat 64 i = top - 128 + BitVec.ofNat 64 (128 + i) by unfold top; bv_omega]
    exact mapped_stack (by omega)
  · exact Nat.le_trans (Nat.add_le_add_left size _) (by decide : valueAt.toNat + 16384 ≤ UInt64.size)
  · intro b hb
    obtain ⟨_, k, hk, is, le⟩ := own.2 b hb.mem
    change Backed _ (Cell.start (b.cell (memory sh.blocks) valueAt)) (Cell.size (b.cell (memory sh.blocks) valueAt))
    rw [is]
    refine ⟨Nat.le_trans (Nat.add_le_add_left le _) ?_, fun i hi => mapped_block hk (Nat.lt_of_lt_of_le hi le)⟩
    unfold blockAt
    simp only [BitVec.toNat_ofNat, size_eq]
    omega
  · intro i hi
    change (env hasAvx2).Other _ _ _ _ (top + BitVec.ofNat 64 i)
    refine other ?_ ?_ ?_
    · unfold top; bv_omega
    · unfold top valueAt; bv_omega
    · rintro (h | h)
      · replace h : (top + BitVec.ofNat 64 i - (top - 128)).toNat < 128 := h
        unfold top at h
        bv_omega
      · replace h : (top + BitVec.ofNat 64 i - table).toNat < 4 := h
        generalize table = t at low h
        unfold top at h
        bv_omega
  · intro x hx
    have := mapped_table (blocks := sh.blocks) (i := (x - table).toNat) (Nat.lt_of_lt_of_le hx (by decide))
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · intro x hx
    change ¬ (x - (top - 128)).toNat < 136
    replace hx : (x - table).toNat < 4 := hx
    generalize table = t at low hx
    unfold top
    bv_omega
  · obtain ⟨q, at', e⟩ := slot_at (j := 0) (show quads[0]? = some (features, .int64 0) by unfold quads; rfl)
    have e : q.toBitVec = table := by simpa [slotOf] using e
    refine ⟨q, at', ?_, ?_, ?_⟩
    · rw [e]
      exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt low) _) (by decide), fun i hi => mapped_table (by omega)⟩
    · intro i hi
      rw [e]
      change (table + BitVec.ofNat 64 i - table).toNat < 4
      generalize table = t
      bv_omega
    · rw [e, features_zero]
      exact honest_zero _
  · intro f hf op ho name h
    have mem : name ∈ gots := by
      rw [gots, List.mem_eraseDups, List.mem_flatMap]
      exact ⟨f, hf, List.mem_filterMap.mpr ⟨_, ho, h⟩⟩
    obtain ⟨j, hj, entry⟩ := got_entry mem
    obtain ⟨q, at', e⟩ := slot_at entry
    obtain ⟨pc, to⟩ := got_target mem
    have at_ (i : Nat) (hi : i < 8) : slotOf (j + 1) + BitVec.ofNat 64 i = table + BitVec.ofNat 64 (8 * (j + 1) + i) := by
      rw [slotOf, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨q, pc, at', to, ?_, fun i hi => ?_, ?_⟩
    · rw [e]
      refine ⟨?_, fun i hi => at_ i hi ▸ mapped_table (by omega)⟩
      have := slot_low (n := 8 * (j + 1)) (by omega)
      rw [slotOf, size_eq]
      omega
    · have lo := slot_low (n := 8 * (j + 1) + i) (by omega)
      rw [e, at_ i hi]
      refine other (Nat.lt_trans lo (by decide)) ?_ ?_
      · unfold valueAt
        bv_omega
      · rintro (h | h)
        · replace h : (table + BitVec.ofNat 64 (8 * (j + 1) + i) - (top - 128)).toNat < 128 := h
          unfold top at h
          bv_omega
        · replace h : (table + BitVec.ofNat 64 (8 * (j + 1) + i) - table).toNat < 4 := h
          rw [← at_ i hi, slot_sub hj hi] at h
          omega
    · rw [e, memory_quad hj, quad, entry]
      simp only [show program.toExecutable.labels.label? name = some pc from to, Option.getD_some]

/-- Each entry's blocks can all be there. -/
theorem fits : entries.all (fun e => Rind.Drop.x86_64.all fun g =>
    g.name != e.glue || (shape e.glue g.size).placed) = true := by decide +kernel

/-- Each entry drops a value that owns every block the entry may free. -/
theorem dropped (hasAvx2 : Prop) {e : Entry} (he : e ∈ entries) : ∃ g ∈ Rind.Drop.x86_64, g.name = e.glue ∧
    let sh := shape e.glue g.size
    let a := machine sh.blocks
    let m := memory sh.blocks
    let ra := .ofBitVec (m.readW top 64)
    (∀ b ∈ sh.blocks, sh.Has m valueAt b) ∧ ∃ pc, At program e.symbol pc ∧
      Eventually (step1 program.toExecutable) (Dropped (env hasAvx2) a ra m sh (fun _ => False) g) ⟨a, pc⟩ := by
  have holds := holds (env := env hasAvx2) rfl
  obtain ⟨g, hg, name, drop⟩ := drops holds he
  have ok := List.all_eq_true.mp fits e he
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at ok
  have ready := ready (hasAvx2 := hasAvx2) ((ok g hg).resolve_left (· name))
  have ⟨pc, at'⟩ : ∃ pc, At program e.symbol pc := by
    obtain ⟨⟨f, _⟩, h, _⟩ := Option.any_eq_true _ _ |>.mp (List.all_eq_true.mp agrees e he)
    simp only [certified, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq, Option.pure_def] at h
    obtain ⟨f', hf, _⟩ := h
    obtain ⟨k, at'⟩ := holds.glue f' (List.mem_of_find?_eq_some hf)
    have name := List.find?_some hf
    simp only [beq_iff_eq] at name
    exact ⟨_, name ▸ at'.symbol⟩
  exact ⟨g, hg, name, ready.2, pc, at', drop _ _ _ _ _ ready.1 at'⟩

end Rind.Drop.X86_64.Witness
