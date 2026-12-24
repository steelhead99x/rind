module
public import Rind.X86_64.Sha2Entry
public import VerifiedGarbage.TCB.X86_64.Target
import VerifiedGarbage.Proof.Framework.X86_64.Frame
@[expose] public section

/-! # Reloading the System V registers and releasing the stack -/

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm rind.x86_64.asm.stack

namespace rind.x86_64.sha2asm

def exitLeaks (p : Path) (sp fp : Addr) :=
  [Leak.addr (metadata p fp 24), .addr (sp-48), .addr (sp-40), .addr (sp-32), .addr (sp-24),
   .addr (sp-16), .addr (sp-8)]

structure Returned (s u : S) (fp : Addr) (mem : Mem) (rest : List Region) : Prop where
  saved : ∀ r ∈ calleeSaved, u.vg.gpr r = s.vg.gpr r
  frame : VG.Frame [scratch (s.vg.gpr .rsp) fp] mem u.vg.mem
  wr : u.vg.wr = ⟨s.vg.gpr .rsp, 8⟩ :: rest
  rd : u.vg.rd = s.vg.rd

private theorem neg_disp (a : Addr) (k : Nat) :
    a + BitVec.ofInt 64 (- (k : Int)) = a - BitVec.ofNat 64 k := by
  rw [BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]

set_option linter.unusedSimpArgs false

theorem exit_run {p : Path} {s u : S} {fp : Addr} {rest : List Region}
    (env : fixed u = entryEnv s fp rest) (hs : Space p s.lo (s.vg.gpr .rsp) fp)
    (h : Saved p s fp u.vg.mem) :
    ∃ v, execBlock I (epilogue p) u = some (v, exitLeaks p (s.vg.gpr .rsp) fp) ∧
      Returned s v fp u.vg.mem rest := by
  simp only [fixed, entryEnv, Prod.mk.injEq] at env
  obtain ⟨sp, rd, wr, _⟩ := env
  have read {b : Addr} (hb : (scratch (s.vg.gpr .rsp) fp).Contains b 8) :
      InRegions (u.vg.rd ++ u.vg.wr) b 8 := by
    rw [wr]
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, writable hb⟩
  have top := read (hs.meta (show 24 ≤ 24 from le_rfl))
  have regs (k : Nat) (hk : SpillOffset k) := read (hs.spill hk)
  have ht := h.top
  have hr := h.regs
  have size := hs.size
  simp only [metadata] at top ht
  cases p <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      simp -implicitDefEqProofs (disch := no_recover first | assumption | (unfold SpillOffset; decide) |
        ((try simp only [rd_setReg, wr_setReg]); first | exact top | (apply regs; unfold SpillOffset; decide))) only
        [epilogue, ↓reduceIte, List.cons_append, List.nil_append, execAcc_cons, execAcc_nil,
         Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, VOp.exec, readSrc,
         State.ea, m, srcAddrs, sp, ht, hr, gpr_setReg, mem_setReg, load64_of, Option.bind_some,
         Option.map_some, BitVec.ofInt_natCast, show BitVec.ofInt 64 0 = 0 from rfl, ofNat_zero, add_zero',
         show ∀ a, a + BitVec.ofInt 64 (-48) = a - BitVec.ofNat 64 48 from fun a => neg_disp a 48,
         show ∀ a, a + BitVec.ofInt 64 (-40) = a - BitVec.ofNat 64 40 from fun a => neg_disp a 40,
         show ∀ a, a + BitVec.ofInt 64 (-32) = a - BitVec.ofNat 64 32 from fun a => neg_disp a 32,
         show ∀ a, a + BitVec.ofInt 64 (-24) = a - BitVec.ofNat 64 24 from fun a => neg_disp a 24,
         show ∀ a, a + BitVec.ofInt 64 (-16) = a - BitVec.ofNat 64 16 from fun a => neg_disp a 16,
         show ∀ a, a + BitVec.ofInt 64 (-8) = a - BitVec.ofNat 64 8 from fun a => neg_disp a 8,
         reduceCtorEq, List.map_cons, List.map_nil, List.cons_append, List.append_nil]
      rw [moveSp_up _ (s.vg.gpr .rsp) fp (k := 8) (rest := rest)]
      · rfl
      · exact wr
      · exact sp
      · omega
    · rfl
    · refine ⟨?_, lose_frame _ _ _ _, rfl, rd⟩
      intro r hr
      simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

end rind.x86_64.sha2asm
