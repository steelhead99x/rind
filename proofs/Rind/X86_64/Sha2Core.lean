module
public import Rind.X86_64.Sha2Window
@[expose] public section

/-!
# The scalar SHA-2 round on the x86_64 machine

The two schedules and both initial loads meet the same round in each
width. It starts with W in r12, e in r13, a in r14 and b xor c in a
scratch register. The previous h and d become the next a (less Σ₀) and
e. The next round uses the other scratch register for b xor c.
-/

namespace rind.x86_64.sha2asm

open VG VG.X86_64 Rind.X86_64.Sha2 rind.x86_64.asm

/-- The low word of a register. -/
def word (n : Nat) (s : S) (d : Reg) := (s.vg.gpr d).setWidth n

def working (n : Nat) (s : S) (i : Nat) :=
  [word n s (r i 0), word n s (r i 1), word n s (r i 2), word n s (r i 3),
   word n s (r i 4), word n s (r i 5), word n s (r i 6), word n s (r i 7)]

def ready (n : Nat) (s : S) (i : Nat) : Prop :=
  word n s .r13 = word n s (r i 4) ∧ word n s .r14 = word n s (r i 0) ∧
  word n s (tmp i) = word n s (r i 1) ^^^ word n s (r i 2)

/-- The sum read by the schedule expansion or by the feed-forward. -/
def pending (n : Nat) (s : S) (i : Nat) :=
  [word n s (r i 7) + word n s .r14, word n s (r i 0), word n s (r i 1), word n s (r i 2),
   word n s (r i 3), word n s (r i 4), word n s (r i 5), word n s (r i 6)]

def slot (s : S) (bytes i : Nat) := s.vg.gpr .rsp + BitVec.ofInt 64 ↑(bytes*i)

section
variable (g : State)
theorem syms_reg (d : Reg) (w : BitVec 64) : (g.setReg d w).syms = g.syms := rfl
theorem syms_flags (a b c d : Option Bool) : (g.setFlags a b c d).syms = g.syms := rfl
theorem syms_arith {n} (w : BitVec n) (c o : Bool) : (arithFlags g w c o).syms = g.syms := rfl
theorem syms_mem (mem : Mem) : (setMem g mem).syms = g.syms := rfl
end

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

syntax "sha_core " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| sha_core $i:ident [$xs,*]) => `(tactic| (
    apply ex_of_eq
    · rw [execBlock_acc]
      simp (disch := no_recover first
        | assumption
        | decide
        | (clear * - $i; revert $i; decide +kernel)
        | (simp only [rd_setReg, rd_arithFlags, rd_setFlags, rd_setMem, wr_setReg, wr_arithFlags,
            wr_setFlags, wr_setMem]; assumption)) only
        [scalarCore, vectorRound, expand, Path.bytes, mov, alu, shift, store, m, execAcc_cons, execAcc_nil,
         Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, execAlu, execAlu32,
         readSrc, readSrc32, srcAddrs, execShift, execShift32, State.ea, State.setReg32, load32_of,
         store32_of, load64_of, store64_of, Option.map_some, Option.bind_some, low_extend,
         written, different, gpr_setFlags, gpr_arithFlags, gpr_setMem, mem_setReg, mem_arithFlags,
         mem_setFlags, mem_setMem, rd_setReg, rd_arithFlags, rd_setFlags, rd_setMem, wr_setReg,
         wr_arithFlags, wr_setFlags, wr_setMem, List.map_cons, List.map_nil, List.append_nil,
         List.nil_append, List.cons_append, Nat.reduceLeDiff, and_self, reduceCtorEq, ↓reduceIte,
         Nat.cast_zero, show BitVec.ofInt 64 0 = 0 from rfl, add_zero', Nat.reduceEqDiff]
      rfl
    · rfl
    · simp (disch := no_recover first | decide | (clear * - $i; revert $i; decide +kernel)) only
        [$xs,*, pending, working, word, written, different, gpr_setFlags, gpr_arithFlags, gpr_setMem,
         mem_setReg, mem_setMem, mem_arithFlags, mem_setFlags, wr_setReg, wr_arithFlags,
         wr_setFlags, wr_setMem, rd_setReg, rd_arithFlags, rd_setFlags, rd_setMem,
         syms_reg, syms_flags, syms_arith, syms_mem, xmm_setReg, xmm_setFlags, xmm_arithFlags,
         low_extend, BitVec.setWidth_eq, eq_self_iff_true, and_true, true_and, Nat.reduceAdd, Nat.reduceDiv]
      try rfl))

theorem next_regs : ∀ i : Fin 16,
    r (i.val+1) 1 = r i 0 ∧ r (i.val+1) 2 = r i 1 ∧ r (i.val+1) 3 = r i 2 ∧
    r (i.val+1) 4 = r i 3 ∧ r (i.val+1) 5 = r i 4 ∧ r (i.val+1) 6 = r i 5 ∧
    r (i.val+1) 7 = r i 6 := by decide +kernel

theorem core256 (s : S) (i : Fin 16) (t : Nat) (W : List (BitVec 32))
    (ht : t < 64) (h : ready 32 s i) (hw : word 32 s .r12 = W[t]!)
    (hs : InRegions s.vg.wr (slot s 4 i) 4)
    (hk : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rbp) 4)
    (hc : (s.vg.mem.writeW (slot s 4 i) W[t]!).readW (s.vg.gpr .rbp) 32 = k256 t) :
    ∃ u, execBlock I (scalarCore .scalar256 i) s =
        some (u, [.addr (slot s 4 i), .addr (s.vg.gpr .rbp)]) ∧
      pending 32 u i = sha256_rounds.sha256Round W (working 32 s i) t ∧
      word 32 u (tmp (i.val+1)) = word 32 u (r (i.val+1) 1) ^^^ word 32 u (r (i.val+1) 2) ∧
      u.vg.mem = s.vg.mem.writeW (slot s 4 i) W[t]! ∧
      u.vg.gpr .rsp = s.vg.gpr .rsp ∧ u.vg.gpr .rsi = s.vg.gpr .rsi ∧
      u.vg.gpr .rbp = s.vg.gpr .rbp + BitVec.ofInt 64 (if (i.val+1) % 4 = 0 then 20 else 4 : Nat) ∧
      u.vg.rd = s.vg.rd ∧ u.vg.wr = s.vg.wr ∧
      u.vg.syms = s.vg.syms ∧ u.lo = s.lo := by
  obtain ⟨he, ha, hx⟩ := h
  have hr := scalar256_round (word 32 s (r i 0)) (word 32 s (r i 1)) (word 32 s (r i 2))
    (word 32 s (r i 3)) (word 32 s (r i 4)) (word 32 s (r i 5)) (word 32 s (r i 6)) (word 32 s (r i 7)) W t ht
  simp only [word, slot, BitVec.setWidth_eq] at he ha hx hw hc hs
  simp only [word, BitVec.setWidth_eq, big, choose, majority] at hr
  sha_core i [slot, next_regs i, he, ha, hx, hw, hc, ← hr, big, choose, majority]

theorem core512 (s : S) (i : Fin 16) (t : Nat) (W : List (BitVec 64))
    (ht : t < 80) (h : ready 64 s i) (hw : word 64 s .r12 = W[t]!)
    (hs : InRegions s.vg.wr (slot s 8 i) 8)
    (hk : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rbp) 8)
    (hc : (s.vg.mem.writeW (slot s 8 i) W[t]!).readW (s.vg.gpr .rbp) 64 = k512 t) :
    ∃ u, execBlock I (scalarCore .scalar512 i) s =
        some (u, [.addr (slot s 8 i), .addr (s.vg.gpr .rbp)]) ∧
      pending 64 u i = sha512_rounds.sha512Round W (working 64 s i) t ∧
      word 64 u (tmp (i.val+1)) = word 64 u (r (i.val+1) 1) ^^^ word 64 u (r (i.val+1) 2) ∧
      u.vg.mem = s.vg.mem.writeW (slot s 8 i) W[t]! ∧
      u.vg.gpr .rsp = s.vg.gpr .rsp ∧ u.vg.gpr .rsi = s.vg.gpr .rsi ∧
      u.vg.gpr .rbp = s.vg.gpr .rbp + BitVec.ofInt 64 (if (i.val+1) % 2 = 0 then 24 else 8 : Nat) ∧
      u.vg.rd = s.vg.rd ∧ u.vg.wr = s.vg.wr ∧
      u.vg.syms = s.vg.syms ∧ u.lo = s.lo := by
  obtain ⟨he, ha, hx⟩ := h
  have hr := scalar512_round (word 64 s (r i 0)) (word 64 s (r i 1)) (word 64 s (r i 2))
    (word 64 s (r i 3)) (word 64 s (r i 4)) (word 64 s (r i 5)) (word 64 s (r i 6)) (word 64 s (r i 7)) W t ht
  simp only [word, slot, BitVec.setWidth_eq] at he ha hx hw hc hs
  simp only [word, BitVec.setWidth_eq, big, choose, majority] at hr
  sha_core i [slot, next_regs i, he, ha, hx, hw, hc, ← hr, big, choose, majority]

/-- While consuming the stack's W + K, the current a is in r14. -/
def vectorWorking (s : S) (i : Nat) :=
  [word 32 s .r14, word 32 s (r i 1), word 32 s (r i 2), word 32 s (r i 3),
   word 32 s (r i 4), word 32 s (r i 5), word 32 s (r i 6), word 32 s (r i 7)]

/-- Both rotate encodings implement the same round. The final sixteen
rounds run these instructions alone. -/
theorem coreVector (p : Path) (hp : p = .avx ∨ p = .ssse3) (s : S) (i : Fin 16) (t : Nat)
    (W : List (BitVec 32)) (ht : t < 64) (he : word 32 s .r13 = word 32 s (r i 4))
    (hx : word 32 s (tmp i) = word 32 s (r i 1) ^^^ word 32 s (r i 2))
    (hs : InRegions (s.vg.rd ++ s.vg.wr) (slot s 4 i) 4)
    (hw : s.vg.mem.readW (slot s 4 i) 32 = W[t]! + k256 t) :
    ∃ u, execBlock I (vectorRound p i) s = some (u, [.addr (slot s 4 i)]) ∧
      vectorWorking u (i.val+1) = sha256_rounds.sha256Round W (vectorWorking s i) t ∧
      word 32 u .r13 = word 32 u (r (i.val+1) 4) ∧
      word 32 u (tmp (i.val+1)) = word 32 u (r (i.val+1) 1) ^^^ word 32 u (r (i.val+1) 2) ∧
      u.vg.mem = s.vg.mem ∧ u.vg.gpr .rsp = s.vg.gpr .rsp ∧ u.vg.gpr .rsi = s.vg.gpr .rsi ∧
      u.vg.gpr .rbp = s.vg.gpr .rbp ∧ u.vg.rd = s.vg.rd ∧ u.vg.wr = s.vg.wr ∧
      u.vg.syms = s.vg.syms ∧ u.lo = s.lo ∧ u.vg.xmm = s.vg.xmm := by
  have hr := vector_round (word 32 s .r14) (word 32 s (r i 1)) (word 32 s (r i 2))
    (word 32 s (r i 3)) (word 32 s (r i 4)) (word 32 s (r i 5)) (word 32 s (r i 6)) (word 32 s (r i 7)) W t ht
  simp only [word, slot] at he hx hw hs
  simp only [word, big, choose, majority] at hr
  -- The vector paths XOR b into the masked result, the scalar paths
  -- XOR the masked result into b.
  rw [BitVec.xor_comm ((s.vg.gpr (r i 1)).setWidth 32) (_ &&& _)] at hr
  have hn := next_regs i
  rcases hp with rfl | rfl <;> sha_core i [vectorWorking, hn, he, hx, hw, ← hr]

/-- At the next iteration the delayed Σ₀ is still in r14. -/
def entering (n : Nat) (s : S) (i : Nat) :=
  [word n s (r i 0) + word n s .r14, word n s (r i 1), word n s (r i 2), word n s (r i 3),
   word n s (r i 4), word n s (r i 5), word n s (r i 6), word n s (r i 7)]

theorem entering_next (n : Nat) (s : S) (i : Fin 16) :
    entering n s (i.val+1) = pending n s i := by
  have rot : ∀ j : Fin 16, r (j.val+1) 0 = r j 7 := by decide +kernel
  simp only [entering, pending, next_regs i, rot i]

def ringSlot (s : S) (n i d : Nat) := slot s (n / 8) ((i+d)%16)

theorem expand256_run (s : S) (i : Fin 16) (t : Nat) (M : List (BitVec 32))
    (ht : t + i.val < 48) (hm : M.length = 16)
    (h : Window (rind.spec.sha256.schedule M) t i (s.vg.gpr .rsp) s.vg.mem)
    (hx : word 32 s (tmp i) = word 32 s (r i 1) ^^^ word 32 s (r i 2))
    (hs : ∀ d, InRegions (s.vg.rd ++ s.vg.wr) (ringSlot s 32 i d) 4) :
    ∃ u, execBlock I (expand .scalar256 i) s =
        some (u, [.addr (ringSlot s 32 i 1), .addr (ringSlot s 32 i 14),
          .addr (ringSlot s 32 i 9), .addr (ringSlot s 32 i 0)]) ∧
      ready 32 u i ∧ working 32 u i = entering 32 s i ∧
      word 32 u .r12 = (rind.spec.sha256.schedule M)[t+i.val+16]! ∧
      u.vg.mem = s.vg.mem ∧ u.vg.gpr .rsp = s.vg.gpr .rsp ∧ u.vg.gpr .rsi = s.vg.gpr .rsi ∧
      u.vg.gpr .rbp = s.vg.gpr .rbp ∧ u.vg.rd = s.vg.rd ∧ u.vg.wr = s.vg.wr ∧
      u.vg.syms = s.vg.syms ∧ u.lo = s.lo := by
  have h0 := hs 0
  have h1 := hs 1
  have h9 := hs 9
  have h14 := hs 14
  simp only [ringSlot, slot, Nat.reduceDiv] at h0 h1 h9 h14
  have hw := h.expand256 hm i.isLt ht
  simp only [word, BitVec.setWidth_eq] at hx
  sha_core i [ready, entering, hx, ← hw, expand256, atWord, BitVec.ofInt_natCast]

theorem expand512_run (s : S) (i : Fin 16) (t : Nat) (M : List (BitVec 64))
    (ht : t + i.val < 64) (hm : M.length = 16)
    (h : Window (rind.spec.fips512.schedule M) t i (s.vg.gpr .rsp) s.vg.mem)
    (hx : word 64 s (tmp i) = word 64 s (r i 1) ^^^ word 64 s (r i 2))
    (hs : ∀ d, InRegions (s.vg.rd ++ s.vg.wr) (ringSlot s 64 i d) 8) :
    ∃ u, execBlock I (expand .scalar512 i) s =
        some (u, [.addr (ringSlot s 64 i 1), .addr (ringSlot s 64 i 14),
          .addr (ringSlot s 64 i 9), .addr (ringSlot s 64 i 0)]) ∧
      ready 64 u i ∧ working 64 u i = entering 64 s i ∧
      word 64 u .r12 = (rind.spec.fips512.schedule M)[t+i.val+16]! ∧
      u.vg.mem = s.vg.mem ∧ u.vg.gpr .rsp = s.vg.gpr .rsp ∧ u.vg.gpr .rsi = s.vg.gpr .rsi ∧
      u.vg.gpr .rbp = s.vg.gpr .rbp ∧ u.vg.rd = s.vg.rd ∧ u.vg.wr = s.vg.wr ∧
      u.vg.syms = s.vg.syms ∧ u.lo = s.lo := by
  have h0 := hs 0
  have h1 := hs 1
  have h9 := hs 9
  have h14 := hs 14
  simp only [ringSlot, slot, Nat.reduceDiv] at h0 h1 h9 h14
  have hw := h.expand512 hm i.isLt ht
  simp only [word, BitVec.setWidth_eq] at hx
  sha_core i [ready, entering, hx, ← hw, expand512, atWord, BitVec.ofInt_natCast]

end rind.x86_64.sha2asm
