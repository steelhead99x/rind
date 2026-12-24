module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi
public import Rind.X86_64.Sha256x8Proof
public import Rind.X86_64.SysVProof
@[expose] public section

/-! The generic call rule gives the eight-way compression's proof its entry
state and turns its chaining values into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.sysv
namespace rind.x86_64.sha256x8

abbrev States := Std.Array (Std.Array U32 8#usize) 8#usize
abbrev Blocks := Std.Array (Std.Array U8 64#usize) 8#usize

variable {m : Mem} {p : Addr} {n : Nat}

theorem states_held {a : States} (h : memoryBytes m p n = bytes a) :
    states m p = a.val.map fun row => row.val.map (·.bv) := by
  refine List.ext_getElem (by simp [states]) fun j h1 h2 => ?_
  have hj : j < a.val.length := by simpa using h2
  have row := words_held (part_held (k := 32) (fun x => by simp) h hj)
  rw [getElem!_pos a.val j hj] at row
  simp only [states, List.getElem_map, List.getElem_range, ← row, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

theorem blocks_held {a : Blocks} (h : memoryBytes m p n = bytes a) :
    blocksAt m p = a.val.map fun row => row.val.map (·.bv) := by
  refine List.ext_getElem (by simp [blocksAt]) fun j h1 h2 => ?_
  have hj : j < a.val.length := by simpa using h2
  have row := part_held (k := 64) (fun x => by simp) h hj
  rw [getElem!_pos a.val j hj] at row
  have e : bytes a.val[j] = a.val[j].val.map (·.bv) := flatMap_u8 _
  simp only [blocksAt, List.getElem_map, List.getElem_range, ← e, ← row, memoryBytes, BitVec.add_assoc,
    ← BitVec.ofNat_add]

/-- Each chaining value becomes the compression of its block into it. -/
theorem compress_spec (c : States) (b : Blocks) (k : Std.Array U32 520#usize) (hk : k.val.map (·.bv) = table) :
    low.x86_64.sha256x8.compress c b k ⦃ r => r.val.map (fun row => row.val.map (·.bv)) = (List.range 8).map fun j =>
      rind.spec.sha256.compress (c.val.map fun row => row.val.map (·.bv))[j]!
        (b.val.map fun row => row.val.map (·.bv))[j]! ⦄ := by
  refine sysv_x86_64_call.sha256x8 (.sha256x8 c b k) _ fun s ⟨⟨regs, apart, shared⟩, room, rd, wr⟩ => ?_
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨st, -⟩, ⟨blk, -⟩, ⟨tab, -⟩, -⟩ := regs
  simp only [Operands.owned, refs, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u8,
    size_u32, List.pairwise_cons, List.forall_mem_cons, List.mem_singleton, forall_eq] at rd wr apart shared
  obtain ⟨t, u, run, p⟩ := compress_correct.1 s ⟨rd, wr, room, apart.1, shared.1.1.symm, shared.2.1.symm, shared.1.2,
    shared.2.2, (words_held tab).trans hk⟩
  have rest := p.other
  simp only [other, Prod.mk.injEq] at rest
  refine ⟨t, u, run, ⟨fun r hr => p.gpr r ?_, nofun, fun _ => Prod.ext rest.1 rest.2.1,
    fun _ => rest.2.2.2.2.2, rest.2.2.1, ?_⟩, fun r out => ?_⟩
  · change r ∉ [Reg.r9, .r11, .rax, .rcx] at hr
    revert hr; cases r <;> decide
  · simp only [Operands.owned, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u32]
    exact p.mem
  change bytes r = memoryBytes _ _ _ ++ [] at out
  rw [List.append_nil] at out
  rw [← states_held out.symm, ← states_held st, ← blocks_held blk]
  exact p.out

end rind.x86_64.sha256x8
