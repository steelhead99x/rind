module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Abi
public import Rind.X86_64.Sha1Proof
public import Rind.X86_64.SysVProof
@[expose] public section

/-! The generic call rule gives the integer routine's proof its entry state and
turns the words it leaves into Rust's. -/

open Aeneas Aeneas.Std Result VG VG.X86_64 rind.abi rind.x86_64.sysv
namespace rind.x86_64.sha1

/-- The state's words become FIPS 180-4's compression of every block. -/
theorem compress_nohw_spec (h : Std.Array U32 5#usize) (b : Slice U8) (whole : b.length % 64 = 0)
    (some : 64 ≤ b.length) (size : b.length < 2 ^ 63) :
    low.x86_64.sha1.compress_nohw h b ⦃ h' => h'.val.map (·.bv) =
      (rind.spec.blocks 64 (b.val.map (·.bv))).foldl rind.spec.sha1.compress (h.val.map (·.bv)) ⦄ := by
  refine sysv_x86_64_call.sha1 (.sha1Nohw h b (by omega) some) _ fun s ⟨⟨regs, apart, shared⟩, room, rd, wr⟩ => ?_
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨⟨st, -⟩, ⟨blk, -⟩, blocks, -⟩ := regs
  simp only [Operands.owned, refs, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array,
    size_u32, List.pairwise_cons, List.forall_mem_cons, List.mem_singleton, forall_eq] at rd wr apart shared
  have n : 64 * count s = b.length := by
    rw [count, blocks, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have len : (bytes b).length = 64 * count s := by simpa using n.symm
  rw [len] at rd shared blk
  obtain ⟨t, u, run, p⟩ := correct.1 s ⟨by omega, room, wr, ⟨_, by rw [rd]; exact List.mem_singleton_self _, by simp [Region.Contains]⟩,
    apart.1.symm, shared.1, shared.2⟩
  have rest := p.other
  simp only [Prod.mk.injEq] at rest
  refine ⟨t, u, run, ⟨fun r hr => p.abi r hr, nofun, nofun, nofun, ?_, ?_⟩, fun r out => ?_⟩
  · have := rest.2.2.1
    simp only [vectors, Prod.mk.injEq] at this
    exact this.2.2.2.2.2
  · simp only [Operands.owned, refMuts, List.filterMap_cons, List.filterMap_nil, bytes_length, size_array, size_u32]
    refine fun x hx => p.mem x fun r hr => ?_
    rcases List.mem_pair.mp hr with rfl | rfl
    · exact hx _ (.tail _ (.head _))
    · exact hx _ (.head _)
  change bytes r = memoryBytes _ _ _ ++ [] at out
  rw [List.append_nil] at out
  rw [← words_held out.symm, ← words_held st, ← (blk.trans (flatMap_u8 b.val) : _ = b.val.map (·.bv))]
  exact p.state

end rind.x86_64.sha1
