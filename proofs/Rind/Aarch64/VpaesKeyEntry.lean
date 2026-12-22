module
public import Rind.Aarch64.VpaesStack
@[expose] public section

/-! Key setup saves d8 and d9 outside the schedule core's own frame,
writes the public round count and chooses the direction of expansion. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale
open Rind.AArch64 (dreg)

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {d : Bool} {a : Algorithm} {kw : Words} {s u : S}

theorem input_first (a : Algorithm) (kw : Words) : groupWords kw 0 = roundKey a kw 0 := by
  have hn : 4 ≤ nk a := by cases a <;> decide
  simp only [roundKey, groupWords, keyWord_key a kw (show 4*0 < nk a by omega),
    keyWord_key a kw (show 4*0+1 < nk a by omega), keyWord_key a kw (show 4*0+2 < nk a by omega),
    keyWord_key a kw (show 4*0+3 < nk a by omega)]

theorem input_short (kw : Words) : groupWords kw 2 = lastFour kw 0 := by
  simp only [lastFour, key192, (lane32_mkfour _ _ _ _).2.2.1, (lane32_mkfour _ _ _ _).2.2.2,
    keyWord_key .AES_192 kw (show 6*0+2 < nk .AES_192 by decide),
    keyWord_key .AES_192 kw (show 6*0+3 < nk .AES_192 by decide),
    keyWord_key .AES_192 kw (show 6*0+4 < nk .AES_192 by decide),
    keyWord_key .AES_192 kw (show 6*0+5 < nk .AES_192 by decide)]
  rfl

theorem input_long (kw : Words) : groupWords kw 4 = roundKey .AES_256 kw 1 := by
  simp only [roundKey, keyWord_key .AES_256 kw (show 4*1 < nk .AES_256 by decide),
    keyWord_key .AES_256 kw (show 4*1+1 < nk .AES_256 by decide),
    keyWord_key .AES_256 kw (show 4*1+2 < nk .AES_256 by decide),
    keyWord_key .AES_256 kw (show 4*1+3 < nk .AES_256 by decide)]
  rfl

def saveKey (s : S) := pushD (pushFrame s) .v8 .v9
def counted (a : Algorithm) (s : S) := s.vg.mem.write (baseKey s + 240) 4 (BitVec.ofNat 32 (nr a - 1))

def countCode : List Ins :=
  [.vg (.lsr .w .x9 .x1 5), .vg (.addImm .w .x9 .x9 5), .vg (.str .w .x9 .x2 240)]
def dirCode (d : Bool) : List Ins :=
  if d then [.vg (.lsl .w .x9 .x9 4), .vg (.addImm .x .x2 .x2 16),
    .vg (.add .x .x2 .x2 .x9), .vg (.movz .w .x3 1 0), .vg (.lsr .w .x8 .x1 1),
    .andImm .x8 .x8 1 59, .eorImm .x8 .x8 1 59]
  else [.vg (.movz .w .x3 0 0), .vg (.movz .x .x8 48 0)]

theorem count_dir (d : Bool) (a : Algorithm) (s : S) (len : s.vg.read .w .x1 = keyBits a)
    (w : InRegions s.vg.wr (s.vg.gpr .x2 + 240#64) 4) :
    ∃ u, execBlock I (countCode ++ dirCode d) s = some (u, [.addr (s.vg.gpr .x2 + 240)]) ∧
      u.vg.mem = counted a s ∧ I.eval decrypting u = some d ∧
      u.vg.gpr .x2 = rowAddr (baseKey s) (slot d a 0) ∧ u.vg.gpr .x8 = initialOffset d a ∧
      Frame s u [] [.x2,.x3,.x8,.x9] := by
  change (s.vg.gpr .x1).setWidth 32 = keyBits a at len
  cases d <;> (
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [countCode, dirCode, VG.AArch64.addr, Size.bytes, VG.AArch64.State.read, len,
        Nat.reduceLeDiff, eq_self_iff_true, ite_true]
      rfl
    · simp
    · refine ⟨?_, rfl, ?_, ?_, ?_⟩
      · cases a <;> rfl
      · simp only [baseKey, slot, rowAddr, gpr_write, gpr_write_w, gpr_setMem, reduceCtorEq, ↓reduceIte]
        cases a <;> simp [nr, nk, keyBits] <;> bv_omega
      · cases a <;> rfl
      · a64_out)

theorem save_key (h : KeyPre a kw s) :
    ∃ t, execBlock I [.stpFrame,.movFp,.stpDPre .v8 .v9 16] s = some (saveKey s,t) := by
  have w := h.writable
  have al : (pushFrame s).vg.sp.toNat % 16 = 0 := by
    change (s.vg.sp-16).toNat % 16 = 0; have := h.stack; bv_omega
  have m : InRegions (pushFrame s).vg.wr (frame (pushFrame s)) 16 := by
    rw [show frame (pushFrame s) = s.vg.sp - 32#64 by change s.vg.sp-16-16 = _; bv_omega]
    exact lowered (n := 48) (sp := s.vg.sp) w 32 (by decide) (by decide)
  exact ⟨_, execBlock_append_of (push_frame _ h.stack
    (lowered (n := 48) (sp := s.vg.sp) w 16 (by decide) (by decide))) (push_d _ _ _ al m)⟩


structure EnteredKey (d : Bool) (a : Algorithm) (s u : S) : Prop where
  mem : u.vg.mem = counted a (saveKey s)
  dir : I.eval decrypting u = some d
  dest : u.vg.gpr .x2 = rowAddr (baseKey s) (slot d a 0)
  offset : u.vg.gpr .x8 = initialOffset d a
  regs : Frame (saveKey s) u [] [.x2,.x3,.x8,.x9]

def enterKey (d : Bool) : Prog I :=
  .seq (.block ([.stpFrame,.movFp,.stpDPre .v8 .v9 16] ++ countCode)) (.block (dirCode d))

theorem enter_key (d : Bool) (h : KeyPre a kw s) :
    ∃ t u, Exec I (enterKey d) s t u ∧ EnteredKey d a s u := by
  obtain ⟨_, save⟩ := save_key h
  obtain ⟨u, e, q⟩ := count_dir d a (saveKey s) h.bits (InRegions.sub h.write 240 4 (by decide))
  rw [execBlock_append] at e
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at e
  obtain ⟨⟨_, _⟩, first, ⟨_, _⟩, last, rfl, _⟩ := e
  exact ⟨_, _, .seq (.block (execBlock_append_of save first)) (.block last), q.1, q.2.1, q.2.2.1,
    q.2.2.2.1, q.2.2.2.2⟩

def setupKey (d : Bool) (a : Algorithm) (kw : Words) (s u : S) : Setup :=
  ⟨d, a, kw, baseKey s, pushFrame (jump u)⟩

namespace EnteredKey

theorem sp (p : EnteredKey d a s u) : u.vg.sp = s.vg.sp - 32 := by
  rw [p.regs.sp]; change s.vg.sp - 16 - 16 = _; bv_omega

theorem coreSp (p : EnteredKey d a s u) : frame (jump u) = stackKey s := by
  change u.vg.sp - 16 = s.vg.sp - 48; rw [p.sp]; bv_omega

theorem source (p : EnteredKey d a s u) : src (pushFrame (jump u)) = src s :=
  p.regs.gpr .x0 (by decide)

theorem other (p : EnteredKey d a s u) (i : Addr)
    (hs : ¬(i - stackKey s).toNat < 48) (hk : ¬(i - baseKey s).toNat < 244) :
    save (jump u) i = s.vg.mem i := by
  unfold stackKey at hs
  rw [save_other _ _ (by rw [p.coreSp, stackKey]; bv_omega)]
  change u.vg.mem i = _
  rw [p.mem, counted, show baseKey (saveKey s) = baseKey s from rfl, Mem.write_apply (by bv_omega)]
  change putPair (save s) (s.vg.sp - 16 - 16) (dreg s.vg .v8) (dreg s.vg .v9) i = _
  rw [putPair_other _ _ _ _ _ (by bv_omega), save_other _ _ (by unfold frame; bv_omega)]

theorem read (p : EnteredKey d a s u) {m : Addr} {n : Nat}
    (st : Mem.Sep m n (stackKey s) 48) (key : Mem.Sep m n (baseKey s) 244) (hn : n < 2^64) :
    (save (jump u)).read m n = s.vg.mem.read m n := by
  apply Mem.read_congr
  intro j hj
  have hj' : (m + BitVec.ofNat 64 j - m).toNat < n := by rw [Mem.sub_ofNat_toNat _ (by omega)]; exact hj
  exact p.other _ (st _ hj') (key _ hj')

theorem buffers (p : EnteredKey d a s u) (h : KeyPre a kw s) : Buffers (setupKey d a kw s u) := by
  have sy : (pushFrame (jump u)).vg.syms = s.vg.syms := p.regs.syms
  have rd : (pushFrame (jump u)).vg.rd = s.vg.rd := p.regs.rd
  have wr : (pushFrame (jump u)).vg.wr = s.vg.wr := p.regs.wr
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [setupKey, sy, rd, wr]; exact h.constants.readable
  · intro j hj
    simp only [setupKey, sy]
    exact (p.read (sep_sub h.tablesSafe (16*j) 16 (by omega))
      (sep_sub h.tablesKey (16*j) 16 (by omega)) (by decide)).trans (h.constants.row j hj)
  · simp only [setupKey, sy]; exact h.aligned
  · simp only [setupKey, sy]
    exact fun i hi hy => h.tablesKey i hi (by omega)
  · simp only [setupKey, wr]
    simpa using InRegions.sub h.write 0 240 (by decide)

theorem initial (p : EnteredKey d a s u) (h : KeyPre a kw s) : Initial (setupKey d a kw s u) := by
  have len : u.vg.read .w .x1 = keyBits a := by
    simp only [VG.AArch64.State.read, p.regs.gpr .x1 (by decide)]; exact h.bits
  have group (i : Nat) (hi : i+4 ≤ nk a) :
      InRegions ((pushFrame (jump u)).vg.rd ++ (pushFrame (jump u)).vg.wr)
        (src (pushFrame (jump u)) + BitVec.ofNat 64 (4*i)) 16 ∧
      Mem.Sep (src (pushFrame (jump u)) + BitVec.ofNat 64 (4*i)) 16 (baseKey s) 240 ∧
      (save (jump u)).read (src (pushFrame (jump u)) + BitVec.ofNat 64 (4*i)) 16 = groupWords kw i := by
    rw [p.source, show (pushFrame (jump u)).vg.rd = s.vg.rd from p.regs.rd,
      show (pushFrame (jump u)).vg.wr = s.vg.wr from p.regs.wr]
    have sep := sep_sub h.inputKey (4*i) 16 (by omega)
    exact ⟨InRegions.sub h.read (4*i) 16 (by omega), fun x hx hy => sep x hx (by omega),
      (p.read (sep_sub h.inputSafe (4*i) 16 (by omega)) sep (by decide)).trans (h.data _ hi)⟩
  obtain ⟨r, _, v⟩ := group 0 (by cases a <;> decide)
  simp only [Nat.mul_zero, BitVec.add_zero] at r v
  refine ⟨p.dir, p.dest, p.offset, len, r, v.trans (input_first a kw), ?_, ?_⟩
  · intro ha
    change a = .AES_192 at ha
    subst a
    obtain ⟨r, m, v⟩ := group 2 (by decide)
    exact ⟨r, m, v.trans (input_short kw)⟩
  · intro ha
    change a = .AES_256 at ha
    subst a
    obtain ⟨r, m, v⟩ := group 4 (by decide)
    exact ⟨r, m, v.trans (input_long kw)⟩

theorem core (p : EnteredKey d a s u) (h : KeyPre a kw s) :
    ∃ t v, Exec I (helper "schedule_core" scheduleCore) u t v ∧ Done (setupKey d a kw s u) v := by
  have st := h.stack
  have al : (jump u).vg.sp.toNat % 16 = 0 := by change u.vg.sp.toNat % 16 = 0; rw [p.sp]; bv_omega
  have wr : InRegions (jump u).vg.wr (frame (jump u)) 16 := by
    rw [p.coreSp, show (jump u).vg.wr = s.vg.wr from p.regs.wr]
    simpa using InRegions.sub h.writable 0 16 (by decide)
  have sf : SavedFrame (setupKey d a kw s u) := by
    refine ⟨?_, readable_of_write wr, ?_⟩
    · change (frame (jump u)).toNat % 16 = 0; unfold frame; bv_omega
    · change Mem.Sep (frame (jump u)) 16 (baseKey s) 240
      rw [p.coreSp]
      exact fun i hi hy => h.keySafe i (by omega) (by omega)
  obtain ⟨_, v, e, q⟩ := schedule_correct rfl al wr (p.initial h) (p.buffers h) sf
  exact ⟨_, v, called _ e (q.lr.trans (getFrame (jump u)).2), q⟩

end EnteredKey
end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.EnteredKey.core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.EnteredKey.core
