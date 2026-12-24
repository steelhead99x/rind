module
public import Rind.HolSha1
public import Rind.X86_64.Asm
public import RindIsa.X86_64.Sha1
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-!
# One round of aws-lc's integer SHA-1 on the x86_64 machine

The round assignments repeat every fifteen rounds, so each of the five
instruction sequences is run once for all of its rounds. A round adds W[i] to
the state and computes W[i+1] from the message or from the stack's last
sixteen words.
-/

namespace rind.x86_64.sha1

open VG VG.X86_64 Rind.X86_64.Sha1 rind.x86_64.asm rind.spec.holSha1

/-- The low word of a register. -/
def word (s : S) (d : Reg) : BitVec 32 := (s.vg.gpr d).setWidth 32

def at4 (a : Addr) (i : Nat) : Addr := a + BitVec.ofNat 64 (4 * i)

/-- a to e before round `i`. -/
def working (s : S) (i : Nat) : List (BitVec 32) :=
  [word s (v i 0), word s (v i 1), word s (v i 2), word s (v i 3), word s (v i 4)]

/-- The vector registers and their control register, which the routine never touches. -/
def vectors (g : State) := (g.xmm, g.ymmHi, g.zmmHi, g.ymmH, g.zmmHiH, g.mxcsr)

section
variable (g : State)
theorem vectors_setReg (d : Reg) (a : BitVec 64) : vectors (g.setReg d a) = vectors g := rfl
theorem vectors_setFlags (a b c d : Option Bool) : vectors (g.setFlags a b c d) = vectors g := rfl
theorem vectors_arithFlags {n} (a : BitVec n) (c o : Bool) : vectors (arithFlags g a c o) = vectors g := rfl
theorem vectors_setMem (a : Mem) : vectors (setMem g a) = vectors g := rfl
end

/-- What a round keeps. -/
def fixed (s : S) := (s.vg.gpr .rsp, s.vg.gpr .r8, s.vg.gpr .r9, s.vg.gpr .r10, s.vg.rd, s.vg.wr, s.lo,
  s.vg.gpr .r15, vectors s.vg, s.k)

/-- W[i] is on the stack while a later word needs it. -/
def saved (s : S) (i : Nat) : Mem :=
  if i < 72 then s.vg.mem.writeW (at4 (s.vg.gpr .rsp) (i % 16)) (word s (x i 0)) else s.vg.mem

/-- The word that round `i` computes from the stack, in terms of the W[i-2] in its register. -/
def expanded (s : S) (i : Nat) : BitVec 32 :=
  let ring := fun j => at4 (s.vg.gpr .rsp) (j % 16)
  (word s (x i 1) ^^^ s.vg.mem.readW (ring (i + 1)) 32 ^^^ (saved s i).readW (ring (i + 3)) 32 ^^^
    (saved s i).readW (ring (i + 9)) 32).rotateLeft 1

structure Round (s u : S) (i : Nat) (next : BitVec 32) : Prop where
  work : working u (i + 1) = workingStep (f i) (rind.spec.holSha1.k i + word s (x i 0)) (working s i)
  this : word u (x i 0) = word s (x i 0)
  prev : word u (x i 2) = word s (x i 2)
  next : word u (x i 1) = next
  mem : u.vg.mem = saved s i
  fixed : fixed u = fixed s

/-! ## The registers and words of a round -/

theorem v_ne (i j : Nat) : (v i j = .rsp) = False := by
  simp only [v, eq_iff_iff, iff_false]
  have : (j + 5 - i % 5) % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize (j + 5 - i % 5) % 5 = n at this
  interval_cases n <;> simp

theorem x_ne (i j : Nat) : (x i j = .rsp) = False := by
  simp only [x, eq_iff_iff, iff_false]
  have : (i + j) % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize (i + j) % 3 = n at this
  interval_cases n <;> simp

theorem lea_low (a b : BitVec 64) (n : Int) :
    (a + b * BitVec.ofNat 64 1 + BitVec.ofInt 64 n).setWidth 32 =
      a.setWidth 32 + b.setWidth 32 + BitVec.ofInt 32 n := by
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide),
    show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.mul_one]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem key_word (i : Nat) : BitVec.ofInt 32 (Rind.X86_64.Sha1.k i) = rind.spec.holSha1.k i := by
  unfold Rind.X86_64.Sha1.k rind.spec.holSha1.k
  split_ifs <;> rfl

theorem choose_eq (b c d : BitVec 32) : ((d ^^^ c) &&& b) ^^^ d = rind.spec.s2n.choose b c d := by
  unfold rind.spec.s2n.choose; ext i hi; simp; cases b[i] <;> cases c[i] <;> cases d[i] <;> rfl

theorem parity_eq (b c d : BitVec 32) : (b ^^^ d) ^^^ c = b ^^^ (c ^^^ d) := by ac_rfl

/-- The two halves of Maj that the routine adds share no bit. -/
theorem majority_eq (b c d : BitVec 32) :
    (d &&& c) + ((d ^^^ c) &&& b) = rind.spec.s2n.maj b c d := by
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · unfold rind.spec.s2n.maj; ext i hi; simp; cases b[i] <;> cases c[i] <;> cases d[i] <;> rfl
  · ext i hi; simp; cases b[i] <;> cases c[i] <;> cases d[i] <;> simp

/-- The five registers after a round of each kind, as the instructions add them up. -/
theorem choose_work {t : Nat} (h : t < 20) (a b c d e w : BitVec 32) :
    [w + e + rind.spec.holSha1.k t + a.rotateLeft 5 + (((d ^^^ c) &&& b) ^^^ d), a, b.rotateLeft 30, c, d] =
      workingStep (f t) (rind.spec.holSha1.k t + w) [a, b, c, d, e] := by
  simp only [workingStep, f, h, ↓reduceIte, choose_eq, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.cons.injEq, and_true]
  ac_rfl

theorem parity_work {t : Nat} (h : 20 ≤ t) (h' : ¬ (40 ≤ t ∧ t < 60)) (a b c d e w : BitVec 32) :
    [w + e + rind.spec.holSha1.k t + a.rotateLeft 5 + ((b ^^^ d) ^^^ c), a, b.rotateLeft 30, c, d] =
      workingStep (f t) (rind.spec.holSha1.k t + w) [a, b, c, d, e] := by
  simp only [workingStep, f, show ¬ t < 20 by omega, h', ↓reduceIte, parity_eq, List.getElem!_cons_zero,
    List.getElem!_cons_succ, List.cons.injEq, and_true]
  ac_rfl

theorem majority_work {t : Nat} (h : 40 ≤ t ∧ t < 60) (a b c d e w : BitVec 32) :
    [w + e + rind.spec.holSha1.k t + (d &&& c) + a.rotateLeft 5 + ((d ^^^ c) &&& b), a, b.rotateLeft 30, c, d] =
      workingStep (f t) (rind.spec.holSha1.k t + w) [a, b, c, d, e] := by
  simp only [workingStep, f, show ¬ t < 20 by omega, h, and_self, ↓reduceIte, ← majority_eq,
    List.getElem!_cons_zero, List.getElem!_cons_succ, List.cons.injEq, and_true]
  ac_rfl

/-! ## The five instruction sequences -/

/-- The registers of consecutive rounds, and those no round writes. -/
theorem next_regs : ∀ i : Fin 80,
    v (i.val + 1) 0 = v i 4 ∧ v (i.val + 1) 1 = v i 0 ∧ v (i.val + 1) 2 = v i 1 ∧
    v (i.val + 1) 3 = v i 2 ∧ v (i.val + 1) 4 = v i 3 := by decide +kernel

section
variable (g : State)
theorem sf_setReg (d : Reg) (a : BitVec 64) : (g.setReg d a).sf = g.sf := rfl
theorem sf_setMem (a : Mem) : (setMem g a).sf = g.sf := rfl
theorem sf_setFlags (a b c d : Option Bool) : (g.setFlags a b c d).sf = d := rfl
theorem sf_arithFlags {n} (a : BitVec n) (c o : Bool) : (arithFlags g a c o).sf = some a.msb := rfl
end

/-- What a round reads and writes. -/
structure Access (s : S) (i : Nat) : Prop where
  ring : ∀ j < 16, InRegions s.vg.wr (at4 (s.vg.gpr .rsp) j) 4
  input : i < 15 → InRegions (s.vg.rd ++ s.vg.wr) (at4 (s.vg.gpr .r9) (i + 1)) 4

theorem Access.slot {s : S} {i : Nat} (h : Access s i) (j : Nat) :
    InRegions s.vg.wr (at4 (s.vg.gpr .rsp) (j % 16)) 4 := h.ring _ (Nat.mod_lt _ (by decide))

theorem readable {g : State} {a : Addr} {n : Nat} (h : InRegions g.wr a n) : InRegions (g.rd ++ g.wr) a n :=
  let ⟨r, hr, hc⟩ := h
  ⟨r, List.mem_append_right _ hr, hc⟩

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

syntax "sha_round " ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| sha_round $i:ident [$xs,*]) => `(tactic| (
    apply runs_of_eq
    · rw [execBlock_acc]
      simp (disch := no_recover first
        | assumption
        | decide
        | (clear * - $i; revert $i; decide +kernel)
        | (simp only [rd_setReg, rd_arithFlags, rd_setFlags, rd_setMem, wr_setReg, wr_arithFlags,
            wr_setFlags, wr_setMem]; assumption)) only
        [load, choose, parity, majority, last, slot, mov, alu, store, m, execAcc_cons, execAcc_nil,
         List.cons_append, List.nil_append, addKey, word, lea_low, key_word, v_ne, x_ne,
         Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, execAlu32, readSrc32, srcAddrs,
         State.ea, State.setReg32, load32_of, store32_of, Option.map_some, Option.bind_some, low_extend,
         written, different, gpr_setFlags, gpr_arithFlags, gpr_setMem, mem_setReg, mem_arithFlags,
         mem_setFlags, mem_setMem, rd_setReg, rd_arithFlags, rd_setFlags, rd_setMem, wr_setReg,
         wr_arithFlags, wr_setFlags, wr_setMem, BitVec.ofInt_natCast, zf_setReg, zf_setFlags, zf_arithFlags, zf_setMem, sf_setReg, sf_setFlags,
         sf_arithFlags, sf_setMem, reduceCtorEq, ne_eq, not_false_eq_true, and_self, Nat.reduceLeDiff,
         Nat.reduceEqDiff, ↓reduceIte]
      rfl
    · constructor <;> simp (disch := no_recover first | decide | (clear * - $i; revert $i; decide +kernel)) only
        [$xs,*, working, word, written, different, gpr_setFlags, gpr_arithFlags, gpr_setMem, mem_setReg,
         mem_setMem, mem_arithFlags, mem_setFlags, wr_setReg, wr_arithFlags, wr_setFlags, wr_setMem,
         rd_setReg, rd_arithFlags, rd_setFlags, rd_setMem, vectors_setReg, vectors_setFlags,
         vectors_arithFlags, vectors_setMem, low_extend, fixed]))

theorem load_run (s : S) (i : Fin 80) (hi : i.val < 15) (h : Access s i) :
    ∃ u, Runs (load i) s u ∧ Round s u i (bswap32 (s.vg.mem.readW (at4 (s.vg.gpr .r9) (i.val + 1)) 32)) := by
  have h0 := h.slot i
  have h1 := h.input hi
  have hw := choose_work (show i.val < 20 by omega) (word s (v i 0)) (word s (v i 1)) (word s (v i 2))
    (word s (v i 3)) (word s (v i 4)) (word s (x i 0))
  simp only [word] at hw
  simp only [at4] at h0 h1
  sha_round i [next_regs i, ← hw, saved, at4, ite_eq_left (show i.val < 72 by omega)]

theorem choose_run (s : S) (i : Fin 80) (hi : i.val < 20) (h : Access s i) :
    ∃ u, Runs (choose i) s u ∧ Round s u i (expanded s i) := by
  have hw := choose_work hi (word s (v i 0)) (word s (v i 1)) (word s (v i 2)) (word s (v i 3))
    (word s (v i 4)) (word s (x i 0))
  simp only [word] at hw
  have h0 := h.slot i
  have h1 := readable (h.slot (i.val + 1))
  have h3 := readable (h.slot (i.val + 3))
  have h9 := readable (h.slot (i.val + 9))
  simp only [at4] at h0 h1 h3 h9
  sha_round i [next_regs i, ← hw, saved, expanded, at4, ite_eq_left (show i.val < 72 by omega)]

theorem majority_run (s : S) (i : Fin 80) (hi : 40 ≤ i.val ∧ i.val < 60) (h : Access s i) :
    ∃ u, Runs (majority i) s u ∧ Round s u i (expanded s i) := by
  have hw := majority_work hi (word s (v i 0)) (word s (v i 1)) (word s (v i 2)) (word s (v i 3))
    (word s (v i 4)) (word s (x i 0))
  simp only [word] at hw
  have h0 := h.slot i
  have h1 := readable (h.slot (i.val + 1))
  have h3 := readable (h.slot (i.val + 3))
  have h9 := readable (h.slot (i.val + 9))
  simp only [at4] at h0 h1 h3 h9
  sha_round i [next_regs i, ← hw, saved, expanded, at4, ite_eq_left (show i.val < 72 by omega)]

theorem parity_run (s : S) (i : Fin 80) (lo : 20 ≤ i.val) (hi : ¬ (40 ≤ i.val ∧ i.val < 60)) (h : Access s i) :
    ∃ u, Runs (parity i) s u ∧ Round s u i (expanded s i) := by
  have hw := parity_work lo hi (word s (v i 0)) (word s (v i 1)) (word s (v i 2)) (word s (v i 3))
    (word s (v i 4)) (word s (x i 0))
  simp only [word] at hw
  have h0 := h.slot i
  have h1 := readable (h.slot (i.val + 1))
  have h3 := readable (h.slot (i.val + 3))
  have h9 := readable (h.slot (i.val + 9))
  simp only [at4] at h0 h1 h3 h9
  unfold parity
  by_cases c : i.val < 72
  · rw [ite_eq_left c]
    sha_round i [next_regs i, ← hw, saved, expanded, at4, ite_eq_left c]
  · rw [ite_eq_right c]
    sha_round i [next_regs i, ← hw, saved, expanded, at4, ite_eq_right c]

theorem last_run (s : S) (i : Fin 80) (hi : i.val = 79) :
    ∃ u, Runs (last i) s u ∧ Round s u i (word s (x i 1)) := by
  have hw := parity_work (show 20 ≤ i.val by omega) (by omega) (word s (v i 0)) (word s (v i 1)) (word s (v i 2))
    (word s (v i 3)) (word s (v i 4)) (word s (x i 0))
  simp only [word] at hw
  sha_round i [next_regs i, ← hw, saved, ite_eq_right (show ¬ i.val < 72 by omega)]

end rind.x86_64.sha1
