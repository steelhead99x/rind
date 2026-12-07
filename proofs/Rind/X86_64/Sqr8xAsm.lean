module
public import RindIsa.X86_64.Sqr8x
public import Rind.X86_64.Sqrx8xAsm
@[expose] public section

/-! # bn_sqr8x_internal's blocks, run

The tactics that run a block of `bn_sqr8x_internal` symbolically: `Sqrx8xAsm`'s, with `mul`, `imul`, `neg`, and
the 32-bit `dec` this routine runs where that one runs `mulx`, `adcx`, and `adox`. It reaches the same memory as
`bn_sqrx8x_internal`, `Sqrx8xAsm`'s `Arr`: `a`'s and `n`'s `k` words, and the frame's `2k + 9` words. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.sqrx8x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.sqr8x

/-- The lemmas that run a block of this routine, folding its sums and products into `acct`'s terms. -/
syntax "sqr_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| sqr_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 4000000 }) (disch := sqrx_disch) only [$xs,*, execAcc_cons, execAcc_nil,
      load64_of, store64_of, ↓exec_dec, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs,
      VG.X86_64.exec, execAlu, execAlu32, readSrc, readSrc32, Option.map_some,
      Option.bind_some, State.ea, Rind.X86_64.Mul4x.m, Rind.X86_64.Mul4x.mx, ofInt_lit, Int.reduceNeg, Int.reduceMod,
      Int.reduceToNat, Int.reducePow, ea_pos, ea_neg, disp_pos, ea_comb, ofNat_add_pos, ofNat_sub_ofNat,
      BitVec.add_sub_cancel, BitVec.reduceSub, BitVec.xor_self,
      VG.X86_64.State.setReg32, setWidth_zero32, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reducePow,
      Nat.add_zero, ofNat_zero, BitVec.add_zero, add_zero', zero_add', signExtend_zero, signExtend_zero',
      readW_writeW_eq, readW_writeW_sep, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, cf_setReg, of_setReg,
      gpr_arithFlags, mem_arithFlags, rd_arithFlags, wr_arithFlags, cf_arithFlags, of_arithFlags, gpr_setFlags,
      mem_setFlags, rd_setFlags, wr_setFlags, cf_setFlags, of_setFlags, gpr_setMem, mem_setMem, rd_setMem, wr_setMem,
      cf_setMem, of_setMem, zf_setReg, zf_setFlags, zf_arithFlags, zf_setMem, sf_setReg,
      sf_setFlags, sf_arithFlags, sf_setMem, gpr_execMul, mem_execMul, rd_execMul, wr_execMul, cf_execMul,
      gpr_execImul, mem_execImul, rd_execImul, wr_execImul, fold_adcS, fold_adcC, fold_adcC', fold_addC,
      fold_addC', fold_mulLo, fold_mulHi, fold_mulHi', reduceCtorEq, ↓reduceIte, List.map_nil, List.map_cons,
      List.append_nil, List.nil_append, List.cons_append])

/-- Proves a block's lemma: runs it, matches the trace, reads the registers, flags, and memory it leaves, and
proves its sums by `acct`. -/
syntax "sqr_block " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| sqr_block [$xs,*]) => `(tactic| (
    apply ex_of_eq
    · rw [execBlock_acc]
      sqr_run [$xs,*]
      rfl
    · rfl
    · repeat' apply And.intro
      all_goals try refine Frame.mk (fun r hr => ?_) ?_ ?_ ?_ rfl
      all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      all_goals try simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
        mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
        others_setMem, gpr_execMul, mem_execMul, wr_execMul, xmm_execMul, others_execMul, gpr_execImul,
        mem_execImul, wr_execImul, xmm_execImul, others_execImul, cf_arithFlags, cf_setReg, cf_setFlags, cf_setMem,
        cf_execMul, of_setReg, of_setFlags, of_arithFlags, of_setMem, zf_setReg, zf_setFlags, zf_arithFlags,
        zf_setMem, reduceCtorEq, ↓reduceIte, *]
      all_goals first
        | rfl
        | (simp only [hsum]; acct_name; linarith)
        | skip))

def redEndTrace (fp : Addr) : List Leak := [.addr (wa fp 2), .addr (wa fp 1)]

/-- The tactics' check: `redEnd` steps `np` on eight words, clears `rax`, loads `t`'s end, and compares `np` with
its end. -/
theorem redEnd_ok (s : S) (k : Nat) (ap np fp : Addr) (ar : Arr s k ap np fp) (hrsp : s.vg.gpr .rsp = fp) :
    ∃ s', execBlock I Rind.X86_64.Sqr8x.redEnd s = some (s', redEndTrace fp) ∧
      s'.vg.gpr .rbp = s.vg.gpr .rbp + 64 ∧ s'.vg.gpr .rax = 0 ∧
      s'.vg.gpr .rdx = s.vg.mem.readW (wa fp 2) 64 ∧
      s'.vg.cf = some (decide ((s.vg.gpr .rbp + 64).toNat < (s.vg.mem.readW (wa fp 1) 64).toNat)) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.rax, .rdx, .rbp] := by
  obtain ⟨hk, hap, hnp, hfp, sepA, sepN, rA, rN, LF, hLF, rF⟩ := ar
  sqr_block [Rind.X86_64.Sqr8x.redEnd, hrsp]

end rind.x86_64.sqr8x
