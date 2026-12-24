module
public import Rind.X86_64.Sha1Block
import VerifiedGarbage.Proof.Framework.AddrArith
@[expose] public section

/-! # Any positive number of blocks -/

namespace rind.x86_64.sha1

open VG VG.X86_64 Rind.X86_64.Sha1 rind.x86_64.asm rind.spec.holSha1
open rind.spec (words blocks)

variable {H : List (BitVec 32)} {s u w : S}

/-- What the whole loop keeps. -/
def frame (s : S) := (s.vg.gpr .rsp, s.vg.gpr .r8, s.vg.rd, s.vg.wr, s.lo, s.vg.gpr .r15, vectors s.vg, s.k)

theorem head_run (b : Buffers s) :
    ∃ u, Runs head s u ∧ At (words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)) (working s 0) s u 0 := by
  obtain ⟨r, hr, hc⟩ := b.input
  have h0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r9 + BitVec.ofNat 64 0) 4 :=
    ⟨r, List.mem_append_left _ hr, within (n := 16) hc (i := 0) (by decide)⟩
  apply runs_of_eq
  · rw [execBlock_acc]
    simp only [head, mov, m, execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec, readSrc32, State.ea,
      State.setReg32, BitVec.ofInt_natCast, load32_of _ h0, Option.map_some, written, low_extend]
    rfl
  · refine ⟨?_, fun _ => ?_, by omega, by omega, fun j _ h => by omega, .refl _ _, rfl⟩
    · simp (disch := decide) only [working, word, different, compressRounds]
    · simp only [word, written, low_extend]
      have h := message_word s.vg.mem (s.vg.gpr .r9) (show 0 < 16 by decide)
      simp only [at4, Nat.mul_zero] at h
      rw [h]

/-! ## The feed-forward -/

def stored (m : Mem) (a : Addr) (ws : List (BitVec 32)) : Nat → Mem
  | 0 => m
  | i + 1 => (stored m a ws i).writeW (at4 a i) ws[i]!

theorem stored_ok (m : Mem) (a : Addr) (ws : List (BitVec 32)) : ∀ n ≤ 5,
    VG.Frame [stateAt a] m (stored m a ws n) ∧ ∀ i < n, (stored m a ws n).readW (at4 a i) 32 = ws[i]!
  | 0, _ => ⟨.refl _ _, by simp⟩
  | n + 1, hn => by
    obtain ⟨f, h⟩ := stored_ok m a ws n (by omega)
    refine ⟨f.writeW (List.mem_singleton_self _) _ (at4_in (n := 5) hn), fun i hi => ?_⟩
    rw [stored]
    by_cases e : i = n
    · subst e; exact Mem.readW_writeW_self32 ..
    · rw [readW_writeW_disj _ _ _ _ _ (at4_apart (by omega) (by omega) (Ne.symm e)), h i (by omega)]

structure Fed (u w : S) : Prop where
  work : working w 0 = List.zipWith (· + ·) (working u 0) (digest u.vg.mem (u.vg.gpr .r8))
  mem : w.vg.mem = stored u.vg.mem (u.vg.gpr .r8) (working w 0) 5
  next : w.vg.gpr .r9 = u.vg.gpr .r9 + BitVec.ofNat 64 64
  count : w.vg.gpr .r10 = u.vg.gpr .r10 - 1
  test : I.eval (.vg .ne) w = some (!(u.vg.gpr .r10 - 1 == 0))
  frame : frame w = frame u

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem feed_run (h : ∃ r ∈ u.vg.wr, r.Contains (u.vg.gpr .r8) 20) : ∃ w, Runs feedForward u w ∧ Fed u w := by
  obtain ⟨r, hr, hc⟩ := h
  have write : ∀ j < 5, InRegions u.vg.wr (u.vg.gpr .r8 + BitVec.ofNat 64 (4 * j)) 4 := fun j hj =>
    ⟨r, hr, within (n := 5) hc hj⟩
  have read : ∀ j < 5, InRegions (u.vg.rd ++ u.vg.wr) (u.vg.gpr .r8 + BitVec.ofNat 64 (4 * j)) 4 :=
    fun j hj => readable (write j hj)
  have five : List.range 5 = [0, 1, 2, 3, 4] := rfl
  apply runs_of_eq
  · rw [execBlock_acc]
    simp only [feedForward, five, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    simp (disch := no_recover first
      | decide
      | ((try simp only [rd_setReg, rd_arithFlags, rd_setMem, wr_setReg, wr_arithFlags, wr_setMem]);
         first | (apply read; decide) | (apply write; decide))) only
      [alu, store, m, execAcc_cons, execAcc_nil, Rind.X86_64.exec, VG.X86_64.exec, execAlu, execAlu32, readSrc,
       readSrc32, State.ea, State.setReg32, load32_of, store32_of, Option.map_some, Option.bind_some, low_extend,
       written, different, gpr_arithFlags, gpr_setMem, mem_setReg, mem_arithFlags, mem_setMem,
       BitVec.ofInt_natCast, reduceCtorEq, ↓reduceIte]
    rfl
  · constructor
    · simp (disch := decide) only [working, word, digest, five, List.map_cons, List.map_nil, at4,
        List.zipWith_cons_cons, List.zipWith_nil_left, written, different, gpr_arithFlags, gpr_setMem, low_extend]
    · simp (disch := decide) only [stored, working, word, at4, written, different, gpr_arithFlags, gpr_setMem,
        mem_setReg, mem_arithFlags, mem_setMem, low_extend, List.getElem!_cons_zero, List.getElem!_cons_succ]
    all_goals rfl

/-! ## One block -/

/-- A block compresses the message at `r9` into the state at `r8`. -/
theorem block_run (b : Buffers s) (h : working s 0 = digest s.vg.mem (s.vg.gpr .r8)) :
    ∃ w, Runs Rind.X86_64.Sha1.block s w ∧
      working w 0 = rind.spec.sha1.compress (digest s.vg.mem (s.vg.gpr .r8)) (memoryBytes s.vg.mem (s.vg.gpr .r9) 64) ∧
      digest w.vg.mem (s.vg.gpr .r8) = working w 0 ∧
      VG.Frame [stateAt (s.vg.gpr .r8), slots (s.vg.gpr .rsp)] s.vg.mem w.vg.mem ∧
      w.vg.gpr .r9 = s.vg.gpr .r9 + BitVec.ofNat 64 64 ∧ w.vg.gpr .r10 = s.vg.gpr .r10 - 1 ∧
      I.eval (.vg .ne) w = some (!(s.vg.gpr .r10 - 1 == 0)) ∧ frame w = frame s := by
  obtain ⟨x, run₀, h₀⟩ := head_run b
  obtain ⟨u, run₁, h₁⟩ := rounds_run h₀ b 80 (by decide)
  have fix := h₁.fixed
  simp only [fixed, Prod.mk.injEq] at fix
  obtain ⟨sp, r8, r9, r10, rd, wr, lo⟩ := fix
  obtain ⟨w, run₂, f⟩ := feed_run (u := u) (by rw [wr, r8]; exact b.state)
  have dig : digest u.vg.mem (s.vg.gpr .r8) = digest s.vg.mem (s.vg.gpr .r8) :=
    digest_keep h₁.mem (by simpa using b.apart)
  obtain ⟨sf, sr⟩ := stored_ok u.vg.mem (s.vg.gpr .r8) (working w 0) 5 (by decide)
  have mem := f.mem
  have work := f.work
  have fr := f.frame
  have next := f.next
  have count := f.count
  have test := f.test
  rw [r8] at mem work
  rw [← mem] at sf sr
  rw [r9] at next
  rw [r10] at count test
  refine ⟨w, (run₀.append run₁).append run₂, ?_, ?_, ?_, next, count, test, ?_⟩
  · rw [← block_words _ _ (by simp [digest]) (by simp [memoryBytes]), work, dig,
      show working u 0 = working u 80 from rfl, h₁.work, h]
    have len := length_compressRounds (words (memoryBytes s.vg.mem (s.vg.gpr .r9) 64))
      (digest s.vg.mem (s.vg.gpr .r8)) (by simp [digest]) 80
    rw [rind.spec.holSha1.block]
    generalize compressRounds _ _ 80 = R at *
    match R, len with
    | [a, b, c, d, e], _ => rfl
  · exact List.map_congr_left fun i hi => sr i (List.mem_range.mp hi)
  · exact (h₁.mem.mono (by simp)).trans (sf.mono (by simp))
  · rw [fr, frame, sp, r8, rd, wr, lo.1, lo.2.1, lo.2.2.1, lo.2.2.2]; rfl

/-! ## The loop -/

theorem blocks_step (a b : List (BitVec 8)) (h : a.length = 64) : blocks 64 (a ++ b) = a :: blocks 64 b := by
  rw [rind.spec.blocks.eq_def, ite_eq_left (by simp [h]), List.take_left' h, List.drop_left' h]

/-- `n` blocks at `r9` are left to compress. -/
structure Ready (s : S) (n : Nat) : Prop where
  count : s.vg.gpr .r10 = BitVec.ofNat 64 n
  small : n < 2 ^ 64
  work : working s 0 = digest s.vg.mem (s.vg.gpr .r8)
  stack : ∃ r ∈ s.vg.wr, r.Contains (s.vg.gpr .rsp) 64
  state : ∃ r ∈ s.vg.wr, r.Contains (s.vg.gpr .r8) 20
  input : ∃ r ∈ s.vg.rd, r.Contains (s.vg.gpr .r9) (64 * n)
  apart : (stateAt (s.vg.gpr .r8)).Disjoint (slots (s.vg.gpr .rsp))
  inputStack : (⟨s.vg.gpr .r9, 64 * n⟩ : Region).Disjoint (slots (s.vg.gpr .rsp))
  inputState : (⟨s.vg.gpr .r9, 64 * n⟩ : Region).Disjoint (stateAt (s.vg.gpr .r8))

structure Done (s u : S) (n : Nat) : Prop where
  state : digest u.vg.mem (s.vg.gpr .r8) =
    (blocks 64 (memoryBytes s.vg.mem (s.vg.gpr .r9) (64 * n))).foldl rind.spec.sha1.compress
      (digest s.vg.mem (s.vg.gpr .r8))
  mem : VG.Frame [stateAt (s.vg.gpr .r8), slots (s.vg.gpr .rsp)] s.vg.mem u.vg.mem
  frame : frame u = frame s

theorem loop_run : ∀ (n : Nat) (s : S), Ready s (n + 1) →
    ∃ t u, Exec I (.loop (.block Rind.X86_64.Sha1.block) (.vg .ne)) s t u ∧ Done s u (n + 1)
  | n, s, h => by
    have first : Region.Sub ⟨s.vg.gpr .r9, 64⟩ ⟨s.vg.gpr .r9, 64 * (n + 1)⟩ := Region.sub_prefix (by omega)
    have rest : Region.Sub ⟨s.vg.gpr .r9 + BitVec.ofNat 64 64, 64 * n⟩ ⟨s.vg.gpr .r9, 64 * (n + 1)⟩ := by
      intro x hx
      simp only [Region.Contains] at hx ⊢
      bv_omega
    have b : Buffers s := ⟨h.stack, h.state, h.input.imp fun r hr => ⟨hr.1, by
      have := hr.2; simp only [Region.Contains] at this ⊢; omega⟩, h.apart, h.inputStack.sub_left first⟩
    obtain ⟨w, ⟨t, run⟩, work, dig, mem, next, count, test, fr⟩ := block_run b h.work
    have fr' := fr
    simp only [frame, Prod.mk.injEq] at fr'
    obtain ⟨sp, r8, rd, wr, -⟩ := fr'
    have split := memoryBytes_add s.vg.mem (s.vg.gpr .r9) 64 (64 * n)
    have fold := blocks_step (memoryBytes s.vg.mem (s.vg.gpr .r9) 64)
      (memoryBytes s.vg.mem (s.vg.gpr .r9 + BitVec.ofNat 64 64) (64 * n)) (by simp [memoryBytes])
    rw [← split, show 64 + 64 * n = 64 * (n + 1) by omega] at fold
    have small := h.small
    have left : s.vg.gpr .r10 - 1 = BitVec.ofNat 64 n := by rw [h.count]; bv_omega
    rw [left] at count test
    cases n with
    | zero =>
      refine ⟨_, w, .loopExit (.block run) (by simpa using test), ?_, mem, fr⟩
      rw [fold, dig, work]
      simp [memoryBytes, blocks]
    | succ n =>
      have ne : ¬ BitVec.ofNat 64 (n + 1) = 0 := by bv_omega
      have ready : Ready w (n + 1) := by
        refine ⟨count, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [sp, r8, rd, wr, next]
        · exact dig.symm
        · exact h.stack
        · exact h.state
        · obtain ⟨r, hr, hc⟩ := h.input
          refine ⟨r, hr, ?_⟩
          simp only [Region.Contains] at hc ⊢
          rw [show s.vg.gpr .r9 + BitVec.ofNat 64 64 - r.base = s.vg.gpr .r9 - r.base + BitVec.ofNat 64 64 by bv_omega,
            BitVec.toNat_add, BitVec.toNat_ofNat]
          have := Nat.mod_le ((s.vg.gpr .r9 - r.base).toNat + 64 % 2 ^ 64) (2 ^ 64)
          omega
        · exact h.apart
        · exact h.inputStack.sub_left rest
        · exact h.inputState.sub_left rest
      obtain ⟨t', u, run', done⟩ := loop_run n w ready
      have state := done.state
      have mem' := done.mem
      have msg : memoryBytes w.vg.mem (s.vg.gpr .r9 + BitVec.ofNat 64 64) (64 * (n + 1)) =
          memoryBytes s.vg.mem (s.vg.gpr .r9 + BitVec.ofNat 64 64) (64 * (n + 1)) :=
        memoryBytes_keep mem (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨h.inputState.sub_left rest, h.inputStack.sub_left rest⟩)
      rw [r8, next, msg, dig, work] at state
      rw [r8, sp] at mem'
      refine ⟨_, u, .loopNext (.block run) (by rw [test, beq_eq_false_iff_ne.mpr ne]; rfl) run', ?_, mem.trans mem', done.frame.trans fr⟩
      rw [state, fold, List.foldl_cons]

end rind.x86_64.sha1
