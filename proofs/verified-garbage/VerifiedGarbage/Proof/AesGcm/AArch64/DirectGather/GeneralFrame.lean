module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Gather.Fn
public import VerifiedGarbage.Proof.Framework.AArch64.VecPreserved
public import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
public import VerifiedGarbage.Impl.AesGcm.AArch64.DirectGather
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Callee
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset

/-! The ordinary gather arguments passed into the general out-of-place path.
Only the pointers in the calling convention are copied into the local frame. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather

open VG VG.AArch64 VG.Proof.AesGcm.AArch64.Gather
open VG.Impl.StackScratch.AArch64

abbrev genBase (s : State) (wn : Nat) := s.sp - BitVec.ofNat 64 (wn+32)
abbrev genStack (s : State) (wn : Nat) : Region := ⟨genBase s wn,wn+32⟩
abbrev genWork (s : State) (wn : Nat) := genBase s wn + 32

/-- The three stack arguments and working-space pointer after the common frame setup. -/
structure RecordEntry (o s : State) (wn : Nat) : Prop where
  bound : wn ≤ 2560
  frame : Frame [⟨genBase o wn,32⟩] o.mem s.mem
  regs : ∀ r, r ≠ .x16 → r ≠ .x17 → s.gpr r = o.gpr r
  sp : s.sp = genBase o wn
  rd : s.rd = o.rd
  wr : s.wr = genStack o wn :: o.wr
  args : ∀ i < 3, s.mem.readW (s.sp+BitVec.ofNat 64 (8*i)) 64 = stackArg o i
  work : s.mem.readW (s.sp+24) 64 = genWork o wn

theorem genStack_sub (o : State) {wn : Nat} (hb : wn ≤ 2560) : (genStack o wn).Sub (stkR o) :=
  Offset.sub_below _ (by omega) (by omega)

theorem genArgAddr (o : State) (wn i : Nat) :
    genBase o wn + BitVec.ofNat 64 ((wn+32)+8*i) = stackArgAddr o i := by
  unfold genBase stackArgAddr
  rw [← Offset.add_add,BitVec.sub_add_cancel]

theorem recordEntry_run (o : State) {wn : Nat} (hb : wn ≤ 2560)
    (read : ∀ i < 3, InRegions (o.rd ++ (allocated (wn+32) o).wr) (stackArgAddr o i) 8)
    (align : wn % 16 = 0) :
    let a := allocated (wn+32) o
    execBlock isa (setArgs (wn+32) 3) a =
      some (setArgsState (wn+32) 3 a,setArgsTrace (wn+32) a.sp 3) ∧
      RecordEntry o (setArgsState (wn+32) 3 a) wn := by
  let a := allocated (wn+32) o
  have hr (i : Nat) (hi : i < 3) : InRegions (a.rd ++ a.wr) (a.sp+BitVec.ofNat 64 ((wn+32)+8*i)) 8 := by
    change InRegions (o.rd ++ a.wr) (genBase o wn + BitVec.ofNat 64 ((wn+32)+8*i)) 8
    rw [genArgAddr]; exact read i hi
  have hw (i : Nat) (hi : i ≤ 3) : InRegions a.wr (a.sp+BitVec.ofNat 64 (8*i)) 8 :=
    ⟨_,List.mem_cons_self ..,Offset.contains_base _ (by change 8*i+8 ≤ wn+32; omega) (by omega)⟩
  obtain ⟨run,frame,args,work⟩ := setArgs_run (bytes := wn+32) (m := 3) (u := a)
    (by omega) (by omega) (by change 32 ≤ wn+32; omega) hr hw
  refine ⟨run,hb,frame,fun r h j => setArgsState_gpr _ _ _ h j,setArgsState_sp ..,
    setArgsState_rd ..,setArgsState_wr ..,?_,?_⟩
  · intro i hi
    rw [setArgsState_sp,args i hi]
    change o.mem.readW (genBase o wn + BitVec.ofNat 64 ((wn+32)+8*i)) 64 = _
    rw [genArgAddr]; rfl
  · rw [setArgsState_sp]; exact work

end VG.Proof.AesGcm.AArch64.DirectGather
