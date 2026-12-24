module
public import Rind.Aarch64.VpaesKeyEntry
@[expose] public section

/-! The key setup epilogue restores the outer frame and returns zero.
The resulting AES_KEY supplies exactly the schedule used by the cores. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale
open Rind.AArch64 (dreg)

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {d : Bool} {a : Algorithm} {kw : Words} {s u v : S}

structure KeyPost (d : Bool) (a : Algorithm) (kw : Words) (s v : S) : Prop where
  rounds : v.vg.mem.read (baseKey s + 240) 4 = BitVec.ofNat 32 (nr a - 1)
  key : ∀ i ≤ nr a, v.vg.mem.read (rowAddr (baseKey s) i) 16 = expanded d a (keyToRoundKeys a kw) i
  other : ∀ i, ¬(i - stackKey s).toNat < 48 → ¬(i - baseKey s).toNat < 244 → v.vg.mem i = s.vg.mem i
  zero : v.vg.gpr .x0 = 0
  abi : abiPreserved s.vg v.vg
  fp : v.x29 = s.x29

theorem KeyPost.schedule {r : S} (h : KeyPost d a kw s v) (mem : r.vg.mem = v.vg.mem)
    (dest : r.vg.gpr .x2 = baseKey s) (read : InRegions (r.vg.rd ++ r.vg.wr) (baseKey s) 244) :
    Schedule r (nr a-1) (expanded d a (keyToRoundKeys a kw)) := by
  have := nr_bounds a
  refine ⟨by cases a <;> simp [sizeOk,nr], dest ▸ read, ?_, ?_⟩
  · rw [mem,dest,h.rounds]
  · intro i hi
    rw [mem,dest]; exact h.key i (by omega)

theorem counted_read (a : Algorithm) (s : S) :
    (counted a s).read (baseKey s + 240) 4 = BitVec.ofNat 32 (nr a - 1) := by
  apply Mem.read_eq_of_bytes
  intro i hi
  simp only [counted, Mem.write, Mem.sub_ofNat_toNat _ (show i < 2^64 by omega), hi, ↓reduceIte]

theorem rounds_kept (h : KeyPre a kw s) (p : EnteredKey d a s u) (q : Done (setupKey d a kw s u) v) :
    v.vg.mem.read (baseKey s + 240) 4 = BitVec.ofNat 32 (nr a - 1) := by
  have sep : Mem.Sep (baseKey s + 240) 4 (baseKey s) 240 := by intro x hx; bv_omega
  have st : Mem.Sep (baseKey s + 240) 4 (frame (jump u)) 16 := by
    rw [p.coreSp]
    exact fun x hx hy => h.keySafe x (by bv_omega) (by omega)
  rw [q.mem, Setup.read (le_refl _) (by decide) sep]
  change (save (jump u)).read _ _ = _
  rw [save_read st (by decide)]
  change u.vg.mem.read _ _ = _
  rw [p.mem]
  exact counted_read a (saveKey s)

theorem pair_kept (h : KeyPre a kw s) (p : EnteredKey d a s u) (q : Done (setupKey d a kw s u) v) :
    hasPair v.vg.mem (s.vg.sp-32) (dreg s.vg .v8) (dreg s.vg .v9) ∧
    hasPair v.vg.mem (frame s) s.x29 (s.vg.gpr .x30) := by
  have same (i : Addr) (hi : (i-(s.vg.sp-32)).toNat < 32) : v.vg.mem i = (saveKey s).vg.mem i := by
    have hk : ¬(i - baseKey s).toNat < 244 := fun e => h.keySafe i e (by unfold stackKey; bv_omega)
    rw [q.mem, Setup.other (le_refl _) i (by change ¬(i-baseKey s).toNat < 240; omega)]
    change save (jump u) i = _
    rw [save_other _ _ (by rw [p.coreSp, stackKey]; bv_omega)]
    change u.vg.mem i = _
    rw [p.mem, counted, show baseKey (saveKey s) = baseKey s from rfl, Mem.write_apply (by bv_omega)]
  have addr : s.vg.sp - 16 - 16 = s.vg.sp - 32 := by bv_omega
  have stack : (saveKey s).vg.mem = putPair (save s) (s.vg.sp - 32) (dreg s.vg .v8) (dreg s.vg .v9) := by
    rw [← addr]; rfl
  constructor
  · exact (getPair (save s) _ _ _).keep fun i hi => (same i (by omega)).trans (congrFun stack i)
  · refine (getFrame s).keep ?_
    intro i hi
    unfold frame at hi
    rw [same i (by bv_omega), stack, putPair_other _ _ _ _ _ (by bv_omega)]

def finishCode (d : Bool) : List Ins :=
  (if d then [] else [.vg (.logic .eor .x .x0 .x0 .x0)]) ++ [.ldpDPost .v8 .v9 16, .restoreFrame16]

def clearKey (d : Bool) (v : S) := if d then v else {v with vg := v.vg.write .x .x0 0}

theorem clear_run (d : Bool) (v : S) :
    execBlock I (if d then [] else [.vg (.logic .eor .x .x0 .x0 .x0)]) v = some (clearKey d v, []) ∧
      Frame v (clearKey d v) [] [.x0] ∧ (clearKey d v).vg.mem = v.vg.mem := by
  cases d
  · refine ⟨?_, ?_, rfl⟩
    · rw [execBlock_acc]; a64_run [BitVec.xor_self, clearKey]; rfl
    · simp only [clearKey, Bool.false_eq_true, ↓reduceIte]; a64_out
  · exact ⟨rfl, Frame.refl _ _ _, rfl⟩

def restoreD (s v : S) := popD v .v8 .v9 (dreg s.vg .v8) (dreg s.vg .v9)

theorem restore_key (h : KeyPre a kw s) (p : EnteredKey d a s u) (q : Done (setupKey d a kw s u) v) :
    ∃ t, execBlock I (finishCode d) v = some (popFrame (restoreD s (clearKey d v)),t) ∧
      hasPair (restoreD s (clearKey d v)).vg.mem (restoreD s (clearKey d v)).vg.sp s.x29 (s.vg.gpr .x30) ∧
      (restoreD s (clearKey d v)).vg.sp = frame s := by
  obtain ⟨e, f, mem⟩ := clear_run d v
  have sp : (clearKey d v).vg.sp = s.vg.sp - 32 := by
    rw [f.sp, q.sp]; change frame (jump u) + 16 = _
    rw [p.coreSp, stackKey]; bv_omega
  have addr : (restoreD s (clearKey d v)).vg.sp = frame s := by
    change (clearKey d v).vg.sp + 16 = s.vg.sp - 16
    rw [sp]; bv_omega
  have wr : InRegions (clearKey d v).vg.wr (stackKey s) 48 := by
    rw [f.wr, q.wr, show (setupKey d a kw s u).start.vg.wr = s.vg.wr from p.regs.wr]; exact h.writable
  obtain ⟨m,fr⟩ := pair_kept h p q
  have al := h.stack
  have read : InRegions ((clearKey d v).vg.rd ++ (clearKey d v).vg.wr) (clearKey d v).vg.sp 16 := by
    rw [sp]; exact readable_of_write (lowered (n := 48) (sp := s.vg.sp) wr 32 (by decide) (by decide))
  rw [← sp, ← mem] at m
  have g := pop_d _ .v8 .v9 (by decide) (by rw [sp]; bv_omega) read m
  have pop := pop_frame (restoreD s (clearKey d v)) (by rw [addr,frame]; bv_omega)
    (by rw [addr]; exact readable_of_write (lowered (n := 48) (sp := s.vg.sp) wr 16 (by decide) (by decide)))
  refine ⟨_, execBlock_append_of e (execBlock_append_of g pop), ?_, addr⟩
  rw [addr]
  change hasPair (clearKey d v).vg.mem _ _ _
  rw [mem]; exact fr


theorem restored_low (x : Quad32) : ((x.setWidth 64).setWidth 128).extractLsb' 0 64 = x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i < 128 := by omega
  simp [hi, this]

theorem finish_key (h : KeyPre a kw s) (p : EnteredKey d a s u) (q : Done (setupKey d a kw s u) v) :
    ∃ t r, Exec I (.block (finishCode d)) v t r ∧ KeyPost d a kw s r := by
  obtain ⟨_, e, pair, sp⟩ := restore_key h p q
  let r := restoreD s (clearKey d v)
  have f := (clear_run d v).2.1
  have mem : (popFrame r).vg.mem = v.vg.mem := (clear_run d v).2.2
  refine ⟨_, popFrame r, .block e, mem ▸ rounds_kept h p q, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, pair.1⟩
  · intro i hi
    rw [mem,q.mem]; exact (setupKey d a kw s u).complete i hi
  · intro i hs hk
    rw [mem,q.mem,Setup.other (le_refl _) i (by change ¬(i - baseKey s).toNat < 240; omega)]
    exact p.other i hs hk
  · change (clearKey d v).vg.gpr .x0 = 0
    unfold clearKey
    split
    · exact q.zero
    · rfl
  · intro i hi
    change (r.vg.write .x .x30 (r.vg.mem.read (r.vg.sp+8) 8)).gpr i = _
    rw [gpr_write]
    split
    · next e => subst i; exact pair.2
    · next ne =>
      have n0 : i ≠ .x0 := by intro e; subst i; contradiction
      have nj : (jump u).vg.gpr i = u.vg.gpr i := by
        have a : i ≠ .x16 := by intro e; subst i; contradiction
        have b : i ≠ .x17 := by intro e; subst i; contradiction
        simp [jump, VG.AArch64.call, a, b, ne]
      exact (f.gpr i (by simp [n0])).trans ((q.gpr i hi ne).trans (nj.trans
        (p.regs.gpr i (by cases i <;> first | decide | contradiction))))
  · change (restoreD s (clearKey d v)).vg.sp + 16 = _
    rw [sp,frame]; bv_omega
  · intro i hi
    by_cases e8 : i = .v8
    · subst i; exact restored_low _
    by_cases e9 : i = .v9
    · subst i; exact restored_low _
    have vec : (clearKey d v).vg.v i = s.vg.v i :=
      (f.v i (by simp)).trans ((q.v i hi e8 e9).trans (p.regs.v i (by simp)))
    change (r.vg.v i).extractLsb' 0 64 = _
    simp only [r, restoreD, popD, v_setV, e8, e9, ↓reduceIte, vec]

theorem setKey_run (d : Bool) (h : KeyPre a kw s) :
    ∃ t v, Exec I (setKey d) s t v ∧ KeyPost d a kw s v := by
  obtain ⟨_, u, e, p⟩ := enter_key d h
  obtain ⟨_, v, f, q⟩ := p.core h
  obtain ⟨_, r, g, z⟩ := finish_key h p q
  cases e with | seq e₁ e₂ =>
  exact ⟨_, r, .seq e₁ (.seq e₂ (.seq f g)), z⟩


private def keyImage (kw : Words) : Mem := fun p =>
  let i := p.toNat
  if i < 32 then wbyte kw[i / 4]! (i % 4)
  else byte rows[(i-1024)/16]! ((i-1024)%16)

private def keyState (a : Algorithm) (kw : Words) : S where
  vg := {
    gpr := fun r => if r = .x1 then (keyBits a).setWidth 64 else if r = .x2 then 512 else 0
    sp := 4096
    mem := keyImage kw
    syms := fun _ => 1024
    rd := [⟨0,4 * nk a⟩,⟨1024,752⟩]
    wr := [⟨512,244⟩,⟨4048,48⟩]}
  x29 := 0

private theorem key_constants (kw : Words) (j : Nat) (hj : j < 47) :
    (keyImage kw).read (rowAddr 1024 j) 16 = rows[j]! := by
  apply Mem.read_eq_of_bytes
  intro i hi
  have addr : (rowAddr 1024 j + BitVec.ofNat 64 i).toNat = 1024 + 16*j + i := by
    unfold rowAddr; bv_omega
  simp only [keyImage, addr, show ¬1024 + 16*j + i < 32 by omega, ↓reduceIte,
    show (1024 + 16*j + i - 1024)/16 = j by omega, show (1024 + 16*j + i - 1024)%16 = i by omega, byte]

private theorem key_image (kw : Words) (j : Nat) (hj : j+4 ≤ 8) :
    (keyImage kw).read (0 + BitVec.ofNat 64 (4*j)) 16 = groupWords kw j := by
  apply Mem.read_eq_of_bytes
  intro i hi
  have addr : ((0 + BitVec.ofNat 64 (4*j)) + BitVec.ofNat 64 i).toNat = 4*j+i := by bv_omega
  change keyImage kw _ = byte (groupWords kw j) i
  simp only [keyImage, addr, show 4*j+i < 32 by omega, ↓reduceIte, groupWords, byte_mkfour _ _ _ _ hi,
    show (4*j+i)%4 = i%4 by omega]
  split_ifs with h1 h2 h3
  · rw [show (4*j+i)/4 = j by omega]
  · rw [show (4*j+i)/4 = j+1 by omega]
  · rw [show (4*j+i)/4 = j+2 by omega]
  · rw [show (4*j+i)/4 = j+3 by omega]

theorem key_witness (a : Algorithm) (kw : Words) : ∃ s, KeyPre a kw s ∧ s.vg.syms consts = 1024 := by
  have n : nk a ≤ 8 := by cases a <;> decide
  refine ⟨keyState a kw, ⟨⟨?_, key_constants kw⟩, ?_, ?_, ?_, by cases a <;> rfl, ?_,
    fun i hi => key_image kw i (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  all_goals try (cases a <;> simp only [keyState, baseKey, stackKey, src] <;> decide)
  all_goals
    intro x hx hy
    simp [keyState, src, baseKey, stackKey] at hx hy
    bv_omega

/-- The setup wrappers build the forward or reversed FIPS 197
schedule in the layout read by VPAES, without exposing the key bytes. -/
theorem setKey_correct (d : Bool) (a : Algorithm) (kw : Words) :
    (∀ s, KeyPre a kw s → ∃ t v, Exec I (setKey d) s t v ∧ KeyPost d a kw s v) ∧
    ConstantTime I (fun _ => True) (taint.Agree [consts] ⟨7, false⟩) (setKey d) ∧
    ∃ s, KeyPre a kw s :=
  ⟨fun _ => setKey_run d, setKey_constant_time d, (key_witness a kw).imp fun _ => And.left⟩

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.setKey_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.setKey_correct

/-- info: 'rind.aarch64.vpaes.KeyPost.schedule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.KeyPost.schedule
