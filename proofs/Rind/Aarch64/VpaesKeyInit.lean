module
public import Rind.Aarch64.VpaesKeyLast
@[expose] public section

/-! The first VPAES key store and dispatch by the public key length. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {k : Setup} {s : S}

def initialOffset (d : Bool) (alg : Algorithm) : Addr :=
  if d then BitVec.ofNat 64 (16 * (nr alg % 4)) else 48

theorem initial_shift (a : Addr) (ha : a.toNat % 128 = 0) (alg : Algorithm) :
    rowAddr a (shiftRow true alg 0) ^^^ Rind.AArch64.bitMask 2 60 =
      rowAddr a (shiftRow true alg 1) := by
  let high := BitVec.ofNat 57 (a.toNat / 128 + 1)
  have addr (j : Nat) (hj : j < 4) : rowAddr a (8+j) = high ++ BitVec.ofNat 7 (16*j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [rowAddr, high, BitVec.toNat_add, BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat]
    omega
  simp only [shiftRow, slot, ↓reduceIte]
  rw [addr _ (by omega), addr _ (by omega),
    show Rind.AArch64.bitMask 2 60 = 0#57 ++ (48#7) by decide, BitVec.xor_append, BitVec.xor_zero]
  cases alg <;> rfl

def pushFrame (s : S) : S := ⟨{s.vg with sp := frame s, mem := save s}, frame s⟩

theorem push_frame (s : S) (al : s.vg.sp.toNat % 16 = 0) (w : InRegions s.vg.wr (frame s) 16) :
    execBlock I [.stpFrame,.movFp] s = some (pushFrame s, [.addr (frame s), .addr (s.vg.sp - 8)]) := by
  obtain ⟨r, t⟩ := halves w
  unfold frame at r t
  rw [execBlock_acc]
  a64_run [al, r, t, VG.AArch64.State.store, pushFrame, frame, save]

structure Initial (k : Setup) : Prop where
  dir : I.eval decrypting k.start = some k.dec
  dest : k.start.vg.gpr .x2 = k.addr 0
  offset : k.start.vg.gpr .x8 = initialOffset k.dec k.alg
  bits : k.start.vg.read .w .x1 = keyBits k.alg
  read : InRegions (k.start.vg.rd ++ k.start.vg.wr) (src k.start) 16
  data : k.start.vg.mem.read (src k.start) 16 = k.key 0
  short : k.alg = .AES_192 →
    InRegions (k.start.vg.rd ++ k.start.vg.wr) (src k.start + 8) 16 ∧
    Mem.Sep (src k.start + 8) 16 k.base 240 ∧
    k.start.vg.mem.read (src k.start + 8) 16 = lastFour k.kw 0
  long : k.alg = .AES_256 →
    InRegions (k.start.vg.rd ++ k.start.vg.wr) (src k.start + 16) 16 ∧
    Mem.Sep (src k.start + 16) 16 k.base 240 ∧
    k.start.vg.mem.read (src k.start + 16) 16 = k.key 1

structure Prepared (k : Setup) (s : S) : Prop extends Stable k s where
  tables : KeyTables s
  mem : s.vg.mem = k.start.vg.mem
  dest : s.vg.gpr .x2 = k.addr 0
  offset : s.vg.gpr .x8 = initialOffset k.dec k.alg
  len : s.vg.read .w .x1 = keyBits k.alg
  ptr : s.vg.gpr .x0 = src k.start + 16
  rc : s.vg.v .v8 = rcon 0
  raw : s.vg.v .v3 = k.key 0
  data : s.vg.v .v0 = encode (k.key 0)

def loadFirst : List Ins := [.ld1 1 .b16 .v0 .x0 true, vop (.mov .v3 .v0)]

theorem load_first (s : S) (x : Quad32)
    (r : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x0) 16)
    (m : s.vg.mem.read (s.vg.gpr .x0) 16 = x) :
    ∃ u, execBlock I loadFirst s = some (u, [.addr (s.vg.gpr .x0)]) ∧
      u.vg.gpr .x0 = s.vg.gpr .x0 + 16 ∧ u.vg.v .v0 = x ∧ u.vg.v .v3 = x ∧
      u.vg.mem = s.vg.mem ∧ Frame s u [.v0,.v3] [.x0] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [loadFirst, vop, Rind.AArch64.ldVecs, Rind.AArch64.advance, m, Nat.reduceLeDiff,
      eq_self_iff_true, ite_true]
    rfl
  · simp
  · a64_out

theorem prepare (h : Initial k) (b : Buffers k) :
    ∃ t u, Exec I (seqs [helper "key_preheat" (.block keyPreheat), .block loadFirst, transformCall])
      k.start t u ∧ Prepared k u := by
  have init : Stable k k.start := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, h.dir⟩
  have tables : Constants (jump k.start) := ⟨b.constants.readable, b.constants.row⟩
  obtain ⟨a, e, tab, rc, mem, f⟩ := keyPreheat_correct _ tables
  have p := init.call.step f (by decide) (by decide)
  have x : a.vg.gpr .x0 = src k.start := f.gpr _ (by decide)
  have r : InRegions (a.vg.rd ++ a.vg.wr) (a.vg.gpr .x0) 16 := by rw [x, p.rd, p.wr]; exact h.read
  have m : a.vg.mem.read (a.vg.gpr .x0) 16 = k.key 0 := by rw [x,mem]; exact h.data
  obtain ⟨v, g, ptr, raw, copy, mem', f'⟩ := load_first _ _ r m
  have q := p.step f' (by decide) (by decide)
  have vt : KeyTables (jump v) := tab.keep (fun i hi => f'.v i (by cases i <;> first | decide | contradiction))
  obtain ⟨u, j, val, mem'', f''⟩ := transform_input _ vt
  have reg (i : Reg) (hi : i ∈ [Reg.x1,.x2,.x8]) : u.vg.gpr i = k.start.vg.gpr i := by
    rw [f''.gpr _ (by simp)]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      exact (f'.gpr _ (by decide)).trans (f.gpr _ (by decide))
  refine ⟨_, u, .seq (called _ (.block e) (f.gpr _ (by decide)))
    (.seq (.block g) (called _ (.block j) (f''.gpr _ (by decide)))),
    q.call.step f'' (by decide) (by decide), vt.keep ?_, mem''.trans (mem'.trans mem),
    (reg _ (by decide)).trans h.dest, (reg _ (by decide)).trans h.offset, ?_,
    (f''.gpr .x0 (by decide)).trans (ptr.trans (congrArg (· + 16) x)),
    (f''.v .v8 (by decide)).trans ((f'.v .v8 (by decide)).trans rc),
    (f''.v .v3 (by decide)).trans copy, val.trans (congrArg encode raw)⟩
  · intro i hi
    exact f''.v i (by cases i <;> first | decide | contradiction)
  · simp only [VG.AArch64.State.read, reg .x1 (by decide)]
    exact h.bits


def firstDec : List Ins := [.ld1 1 .d2 .v1 .x8 false, vop (.tbl .v3 .v3 .v1), .st1 1 .d2 .v3 .x2 false,
  .eorImm .x8 .x8 2 60]
def firstEnc : List Ins := [.st1 1 .d2 .v0 .x2 false]

def shiftStart (d : Bool) (alg : Algorithm) := shiftRow d alg (if d then 0 else 1)

theorem first_path (s : S) (d : Bool) (j : Nat)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x8) 16)
    (hm : s.vg.mem.read (s.vg.gpr .x8) 16 = rows[j]!)
    (hw : InRegions s.vg.wr (s.vg.gpr .x2) 16) :
    ∃ t u, execBlock I (if d then firstDec else firstEnc) s = some (u,t) ∧
      u.vg.gpr .x8 = (if d then s.vg.gpr .x8 ^^^ Rind.AArch64.bitMask 2 60 else s.vg.gpr .x8) ∧
      u.vg.mem = s.vg.mem.write (s.vg.gpr .x2) 16 (if d then perm j (s.vg.v .v3) else s.vg.v .v0) ∧
      Frame s u [.v1,.v3] [.x8] := by
  cases d
  · refine ⟨[.addr (s.vg.gpr .x2)], ?_⟩
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [firstEnc, Rind.AArch64.stVecs, Rind.AArch64.advance, Nat.reduceLeDiff, eq_self_iff_true, ite_true]
      rfl
    · simp
    · a64_out
  · refine ⟨[.addr (s.vg.gpr .x8),.addr (s.vg.gpr .x2)], ?_⟩
    apply ex_of_eq
    · rw [execBlock_acc]
      a64_run [firstDec, vop, fold_tbl, Rind.AArch64.ldVecs, Rind.AArch64.stVecs, Rind.AArch64.advance,
        Nat.reduceLeDiff, eq_self_iff_true, ite_true, hm]
      rfl
    · simp
    · a64_out

def setShift : List Ins := [vop (.mov .v7 .v0), .adrOffset .x10 consts 128, .vg (.add .x .x8 .x8 .x10)]

def shifted (s : S) : S :=
  let a := s.vg.syms consts + 128
  { s with vg := (((s.vg.setV .v7 (s.vg.v .v0)).write .x .x10 a).write .x .x8 (s.vg.gpr .x8 + a)) }

def withFlags (s : S) (g : VG.AArch64.State) : S :=
  { s with vg := { s.vg with c := g.c, nf := g.nf, zf := g.zf, vf := g.vf } }

def compareSize (s : S) : S :=
  withFlags s (s.vg.flagsAdd (s.vg.read .w .x1) (~~~192#32) true)

structure Started (k : Setup) (s : S) : Prop extends Written k 0 s where
  ptr : s.vg.gpr .x0 = src k.start + 16
  rc : s.vg.v .v8 = rcon 0
  v0 : s.vg.v .v0 = encode (k.key 0)
  v7 : s.vg.v .v7 = encode (k.key 0)
  hi : I.eval (.flags .hi) s = some (decide (nk k.alg = 8))
  eq : I.eval (.flags .eq) s = some (decide (nk k.alg = 6))

theorem cmp_size (s : S) (a : Algorithm) (h : s.vg.read .w .x1 = keyBits a) :
    I.eval (.flags .hi) (compareSize s) = some (decide (nk a = 8)) ∧
    I.eval (.flags .eq) (compareSize s) = some (decide (nk a = 6)) := by
  rw [compareSize, h]
  cases a <;> exact ⟨rfl, rfl⟩

theorem withFlags_frame (s : S) (g : VG.AArch64.State) :
    Frame s (withFlags s g) [] [] ∧ (withFlags s g).vg.mem = s.vg.mem :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl⟩

theorem cmp_frame (s : S) : Frame s (compareSize s) [] [] ∧ (compareSize s).vg.mem = s.vg.mem :=
  withFlags_frame s _

theorem cmp_run (s : S) (a : Algorithm) (h : s.vg.read .w .x1 = keyBits a) :
    ∃ u, Exec I (.block [.cmpImmW .x1 192]) s [] u ∧ Frame s u [] [] ∧ u.vg.mem = s.vg.mem ∧
      I.eval (.flags .hi) u = some (decide (nk a = 8)) ∧ I.eval (.flags .eq) u = some (decide (nk a = 6)) :=
  ⟨compareSize s, .block rfl, (cmp_frame s).1, (cmp_frame s).2, cmp_size _ _ h⟩

theorem first_select (d : Bool) (a : Algorithm) (x y z : Quad32)
    (r : x = z) (e : y = encode z) :
    (if d then perm (shiftStart d a) x else y) = (if d then perm (shiftRow d a 0) z else encode z) := by
  cases d
  · exact e
  · exact congrArg (perm _) r

theorem first_value (h : Prepared k s) :
    (if k.dec then perm (shiftStart k.dec k.alg) ((shifted s).vg.v .v3) else (shifted s).vg.v .v0) =
      k.value 0 :=
  (first_select k.dec k.alg ((shifted s).vg.v .v3) ((shifted s).vg.v .v0) (k.key 0) h.raw h.data).trans
    (first_correct k.dec k.alg k.kw)

theorem start_key (h : Prepared k s) (b : Buffers k) :
    ∃ t u, Exec I (seqs [.block setShift, .ite decrypting (.block firstDec) (.block firstEnc),
      .block [.cmpImmW .x1 192]]) s t u ∧ Started k u := by
  have e : Exec I (.block setShift) s [] (shifted s) := .block rfl
  have f : Frame s (shifted s) [.v7] [.x8,.x10] := by unfold shifted; a64_out
  have p := h.toStable.step f (by decide) (by decide)
  let j := shiftStart k.dec k.alg
  have bound : j < 47 := by have := (shift_bounds k.dec k.alg (if k.dec then 0 else 1)).2; unfold j shiftStart; omega
  have x : (shifted s).vg.gpr .x8 = rowAddr (k.start.vg.syms consts) j := by
    change s.vg.gpr .x8 + (s.vg.syms consts + 128) = _
    rw [h.offset, h.syms]
    unfold j shiftStart
    cases k.dec <;> cases k.alg <;> simp only [initialOffset, Bool.false_eq_true, ↓reduceIte,
      rowAddr, shiftRow, slot, order, nr] <;> bv_omega
  have r : InRegions ((shifted s).vg.rd ++ (shifted s).vg.wr) ((shifted s).vg.gpr .x8) 16 := by
    rw [p.rd,p.wr,x]; exact InRegions.sub b.constants.readable (16*j) 16 (by omega)
  have m : (shifted s).vg.mem.read ((shifted s).vg.gpr .x8) 16 = rows[j]! := by
    rw [x]; change s.vg.mem.read _ _ = _; rw [h.mem]; exact b.constants.row j bound
  have dest : (shifted s).vg.gpr .x2 = k.addr 0 := h.dest
  have w := p.writable b (Nat.zero_le _)
  rw [← dest] at w
  obtain ⟨t, u, g, off, mem, fr⟩ := first_path _ k.dec j r m w
  have test : Exec I (.ite decrypting (.block firstDec) (.block firstEnc)) (shifted s) (.branch k.dec :: t) u := by
    have dir := p.dir
    cases d : k.dec <;> rw [d] at dir g
    · exact .iteF dir (.block g)
    · exact .iteT dir (.block g)
  have len : u.vg.read .w .x1 = keyBits k.alg := by
    simp only [VG.AArch64.State.read, fr.gpr .x1 (by decide)]; exact h.len
  obtain ⟨v,cmp,cf,cm,hi,eq⟩ := cmp_run _ _ len
  have st := p.step fr (by decide) (by decide)
  have rg (i : Reg) := cf.gpr i (by simp)
  have rv (i : VReg) := cf.v i (by simp)
  refine ⟨_, _, .seq e (.seq test cmp), ⟨st.step cf (by decide) (by decide), h.tables.keep ?_,
    ?_, (rg _).trans ((fr.gpr .x2 (by decide)).trans dest), ?_⟩, (rg _).trans ((fr.gpr .x0 (by decide)).trans h.ptr),
    (rv _).trans ((fr.v .v8 (by decide)).trans h.rc), (rv _).trans ((fr.v .v0 (by decide)).trans h.data),
    (rv _).trans ((fr.v .v7 (by decide)).trans h.data), hi, eq⟩
  · intro i ge
    rw [rv]
    exact (fr.v i (by cases i <;> first | decide | contradiction)).trans
      (f.v i (by cases i <;> first | decide | contradiction))
  · have val := first_value h
    have heap : (shifted s).vg.mem = k.start.vg.mem := h.mem
    rw [cm, mem, val, heap, dest]
    rfl
  · rw [rg]
    rw [off,x]
    unfold j shiftStart Setup.shift
    cases k.dec
    · rfl
    · exact initial_shift _ b.aligned _

def chooseSchedule : Prog I :=
  .ite (.flags .hi) schedule256 (.ite (.flags .eq) schedule192 schedule128)

theorem dispatch (h : Started k s) (b : Buffers k) (i : Initial k) :
    ∃ t u, Exec I chooseSchedule s t u ∧ FinalKey k u := by
  have hi := h.hi
  have eq := h.eq
  cases a : k.alg <;> rw [a] at hi eq
  · obtain ⟨_, u, e, z⟩ := run128 a b h.toWritten h.v0 h.v7 h.rc
    exact ⟨_, u, .iteF hi (.iteF eq e), z⟩
  · obtain ⟨r, sep, m⟩ := i.short a
    have addr : tailAddr true s = src k.start + 8 := by simp only [tailAddr, ↓reduceIte, h.ptr]; bv_omega
    have input : TailInput s true (lastFour k.kw 0) := by
      constructor
      · rw [addr,h.rd,h.wr]; exact r
      · rw [addr,h.mem,Setup.read (Nat.zero_le _) (by decide) sep,m]
    obtain ⟨_, u, e, z⟩ := run192 a b h.toWritten input h.v7 h.rc
    exact ⟨_, u, .iteF hi (.iteT eq e), z⟩
  · obtain ⟨r, sep, m⟩ := i.long a
    have addr : tailAddr false s = src k.start + 16 := h.ptr
    have input : TailInput s false (k.key 1) := by
      constructor
      · rw [addr,h.rd,h.wr]; exact r
      · rw [addr,h.mem,Setup.read (Nat.zero_le _) (by decide) sep,m]
    obtain ⟨_, u, e, z⟩ := run256 a b h.toWritten input h.v7 h.rc
    exact ⟨_, u, .iteT hi e, z⟩

theorem schedule_correct (start : k.start = pushFrame s) (al : s.vg.sp.toNat % 16 = 0)
    (wr : InRegions s.vg.wr (frame s) 16) (i : Initial k) (b : Buffers k) (w : SavedFrame k) :
    ∃ t u, Exec I scheduleCore s t u ∧ Done k u := by
  have push := push_frame _ al wr
  rw [← start] at push
  obtain ⟨_, a, e, p⟩ := prepare i b
  obtain ⟨_, v, f, h⟩ := start_key p b
  obtain ⟨_, r, g, z⟩ := dispatch h b i
  obtain ⟨_, u, j, q⟩ := last_run_key z b w
  cases e with | seq e₁ e₂ =>
  cases e₂ with | seq e₂ e₃ =>
  exact ⟨_, u, .seq (.seq (.block push) (.seq e₁ (.seq e₂ (.seq e₃ f)))) (.seq g j), q⟩

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.schedule_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.schedule_correct
