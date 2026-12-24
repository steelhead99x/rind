module
public import Rind.X86_64.Abi
public import Rind.X86_64.CopyRow
public import Rind.X86_64.SysVProof
import Rind.X86_64.Mxcsr
@[expose] public section

open Aeneas Aeneas.Std Result VG Rind.X86_64.CopyRow

namespace rind.x86_64
open abi sysv

/-- RDI and RSI point at the borrowed slices. The private frame lies
immediately below the incoming stack pointer. -/
def copyRow.args (z : Slice U64) (height : U64) (s : S) : Public :=
  ⟨s.vg.gpr .rdi, s.vg.gpr .rsi, s.vg.gpr .rsp - 16, z.length, height.val⟩

def copyRow.words (m : Mem) (addr : Addr) (xs : List U64) : Prop :=
  ∀ i (hi : i < xs.length), m.readW (addr + bv (8*i)) 64 = xs[i].bv

open copyRow

/-- The generic rule gives the entry state that the assembly proof assumes. -/
theorem copyRow.bridge {z table : Slice U64} {height index : U64} {token hz ht} {s : S}
    (size : table.length = height.val * z.length) (h : (copyRowCall z table height index token hz ht).entry s) :
    Rind.X86_64.CopyRow.Entry (args z height s) s ∧ s.vg.gpr .r8 = index.bv ∧
      words s.vg.mem (s.vg.gpr .rsi) table.val := by
  obtain ⟨⟨regs, apart, shared⟩, stack, rd, wr⟩ := h
  simp only [List.forall_mem_cons, Arg.At] at regs
  obtain ⟨-, ⟨src, -⟩, rdx, rcx, r8, -⟩ := regs
  have total : height.val * (8 * z.length) = 8 * table.length := by rw [size]; ring
  have from' : (args z height s).src = ⟨s.vg.gpr .rsi, 8 * table.val.length⟩ := congrArg (Region.mk _) total
  simp only [Operands.owned, refs, refMuts, List.filterMap_cons, List.filterMap_nil, slice_length, size_u64,
    List.pairwise_cons, List.forall_mem_cons, List.mem_singleton, forall_eq] at rd wr apart shared
  have sp : s.vg.gpr .rsp = s.vg.gpr .rsp - 16 + 16#64 := (BitVec.sub_add_cancel ..).symm
  change _ + 16 ≤ _ at stack
  have low : (s.vg.gpr .rsp - 16).toNat + 16 = (s.vg.gpr .rsp).toNat := by bv_omega
  exact ⟨{
    width := by change 8 * z.length < _; omega
    height := height.bv.isLt
    bytes := by change height.val * (8 * z.length) < _; omega
    space := by change (s.vg.gpr .rsp - 16).toNat + 16 < _; omega
    disj := apart.1
    sep := by rw [from']; exact List.forall_mem_cons.mpr ⟨shared.1, List.forall_mem_singleton.mpr shared.2⟩
    lo := by change _ ≤ (s.vg.gpr .rsp - 16).toNat; omega
    sp := sp
    z := rfl
    table := rfl
    h := by rw [rdx]; change height.bv = BitVec.ofNat 64 height.bv.toNat; simp
    w := rcx
    rd := by rw [rd, from']
    wr := by rw [wr]; exact congrArg (fun a : Addr => [⟨a, 0⟩, (args z height s).dest]) sp }, r8, read_words src⟩

/-- Reassemble an output limb from the eight copied bytes. -/
theorem copyRow.read {p : Public} {s u : S} (h : Rind.X86_64.CopyRow.Result p s u)
    {i : Nat} (hi : i < p.w) :
    u.vg.mem.readW (p.dst (8*i)) 64 =
      if idx s < p.h then s.vg.mem.readW (p.ptr (idx s) (8*i)) 64 else 0 := by
  change u.vg.mem.read (p.dst (8*i)) 8 =
    if idx s < p.h then s.vg.mem.read (p.ptr (idx s) (8*i)) 8 else 0
  apply Mem.read_eq_of_bytes
  intro j hj
  have e := h.bytes (8*i+j) (by omega)
  rw [ptr_add, show p.dst (8*i+j) = p.dst (8*i) + bv j by
    simp [Public.dst, bv, BitVec.ofNat_add, BitVec.add_assoc]] at e
  rw [e]
  split
  · exact (Mem.extractLsb'_read _ _ hj).symm
  · simp

/-- The zero-based gather includes empty tables and invalid selectors. -/
theorem copy_row_spec (z table : Slice U64) (height index : U64) (token : low.x86_64.cpu.HaveAvx2)
    (avx : low.x86_64.cpu.HaveAvx2.check = ok (some token))
    (size : table.length = height.val * z.length) (out : 8*z.length < 2^63)
    (input : 8*table.length < 2^63) :
    low.x86_64.bignum_copy_row_from_table_avx2.copy_row z table height index token ⦃ r =>
      r.length = z.length ∧ r.val = if index.val < height.val then
        (table.val.drop (index.val*z.length)).take z.length else List.replicate z.length 0#u64 ⦄ := by
  refine sysv_x86_64_call.copyrow (.copyRow z table height index token out input avx size) _ fun s h => ?_
  obtain ⟨entry, sel, src⟩ := bridge size h
  obtain ⟨tr, u, e, post⟩ := correct entry
  refine ⟨tr, u, e, ⟨fun r hr => ?_, nofun, nofun, nofun, mxcsr.kept (by decide +kernel) (by decide +kernel) e, ?_⟩, ?_⟩
  · have keep := post.keep
    simp only [saved, Prod.mk.injEq] at keep
    change r ∉ volatile at hr
    cases r <;> first | exact absurd (by decide) hr | exact post.sp | tauto
  · simp only [Operands.owned, refMuts, List.filterMap_cons, List.filterMap_nil, slice_length, size_u64]
    exact post.frame
  intro r hr
  change bytes r = memoryBytes _ _ _ ++ [] at hr
  rw [List.append_nil] at hr
  have dst := read_words hr.symm
  have len := congrArg List.length hr
  simp only [slice_length, size_u64, memoryBytes, List.length_map, List.length_range] at len
  replace len : r.length = z.length := by change r.val.length = z.val.length; omega
  refine ⟨len, ?_⟩
  have ie : idx s = index.val := by rw [idx, sel]; rfl
  change table.val.length = height.val * z.length at size
  change r.val.length = z.length at len
  split
  · rename_i hi
    have enough := Nat.mul_le_mul_right z.length hi
    rw [Nat.succ_mul] at enough
    apply List.ext_getElem
    · rw [len, List.length_take, List.length_drop, size]; omega
    intro i h1 h2
    have read := copyRow.read post (i := i) (by change i < z.length; omega)
    rw [ie, ite_eq_left (show index.val < (args z height s).h from hi)] at read
    rw [List.getElem_take, List.getElem_drop]
    have addr : (args z height s).ptr index.val (8*i) =
        s.vg.gpr .rsi + bv (8*(index.val*z.length+i)) := by
      simp [Public.ptr, args, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]
    rw [addr, src _ (by omega)] at read
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat ((dst i h1).symm.trans read))
  · rename_i hi
    apply List.ext_getElem
    · rw [len, List.length_replicate]
    intro i h1 h2
    have read := copyRow.read post (i := i) (by change i < z.length; omega)
    rw [ie, ite_eq_right (show ¬index.val < (args z height s).h from hi)] at read
    rw [List.getElem_replicate]
    exact UScalar.eq_of_val_eq (congrArg BitVec.toNat ((dst i h1).symm.trans read))

end rind.x86_64
