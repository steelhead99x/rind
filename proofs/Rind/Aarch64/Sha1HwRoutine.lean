module
public import Rind.Aarch64.Sha1HwBlock
public import Rind.Aarch64.Sha1NohwRoutine
public import ArmPilot.Symbol
@[expose] public section

/-!
The crypto-extension SHA-1 routine end to end: the prologue saves x29 and x30,
loads the table's address with the linker's pair, and loads the chaining value and
constants; each loop iteration runs `body_ok` and the CBNZ; the epilogue stores
the digest and reloads x29 before RET. The routine's only relocations are the
table's ADRP and ADD, so `Placed` states the linked words and `placed_release`
derives it, at address 0, from the release bytes and an unrelaxed link.
-/

namespace rind.aarch64.sha1Hw
open ArmPilot ArmPilot.Routine VG rind.spec holSha1
open rind.aarch64.sha1Nohw (line line_cons join line_sound Loaded elements_cons elements_succ readLE_read
  frameAt frameAt_eq run_stpPre run_movFp run_ldrPostSp chain chain_expected length_chain inputWords write_skip)

/-! ## The emitted words -/

/-- The page delta from the ADRP at word 2 to the table fits its signed 21 bits, as the linker checks. -/
def Fits (entry table : Addr) : Prop :=
  ((delta (entry + 8) table).setWidth 21).signExtend 64 = delta (entry + 8) table

instance (entry table : Addr) : Decidable (Fits entry table) := inferInstanceAs (Decidable (_ = _))

/-- `words` with the pair the linker leaves for the table's ADRP and ADD. -/
def linked (hi lo : BitVec 32) : List (BitVec 32) := (words.set 2 hi).set 3 lo

/-- The linked words at `entry`, which `Sha1HwCheck.lean` compares with the library's symbol.
The table's pair is either one `AddressWords` allows. -/
def Placed (im : Image) (entry table : Addr) : Prop :=
  ∃ hi lo, AddressWords .x4 (entry + 8) table hi lo ∧
    ∀ i < words.length, im.fetch (entry + BitVec.ofNat 64 (4 * i)) = (linked hi lo)[i]?

theorem code_length : code.length = words.length := by
  simpa using (congrArg List.length decodes).symm

theorem segment {im : Image} {entry table : Addr} (pl : Placed im entry table) {pre fs post : List Fields}
    (h : code = pre ++ fs ++ post) (away : pre.length + fs.length ≤ 2 ∨ 4 ≤ pre.length) :
    Loaded im (entry + BitVec.ofNat 64 (4 * pre.length)) fs := by
  obtain ⟨hi', lo', -, pl⟩ := pl
  unfold Loaded
  apply List.ext_getElem?
  intro i
  by_cases hi : i < fs.length
  · have hk : pre.length + i < words.length := by
      rw [← code_length, h]; simp only [List.length_append]; omega
    have addr : entry + BitVec.ofNat 64 (4 * pre.length) + BitVec.ofNat 64 (4 * i) =
        entry + BitVec.ofNat 64 (4 * (pre.length + i)) := by
      rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    have d := congrArg (·[pre.length + i]?) decodes
    have c : code[pre.length + i]? = fs[i]? := by
      rw [h, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hi]
    have lk : (linked hi' lo')[pre.length + i]? = words[pre.length + i]? := by
      unfold linked
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    simp only [List.getElem?_map, c] at d
    simp only [elements, List.getElem?_map, List.getElem?_range (show i < fs.length from hi), Option.map_some,
      addr, pl _ hk, lk]
    rw [List.getElem?_eq_getElem hk] at d ⊢
    simpa [List.getElem?_eq_getElem hi] using d
  · simp [elements, hi]

theorem fetch_pair {im : Image} {entry table : Addr} (pl : Placed im entry table) :
    ∃ hi lo, AddressWords .x4 (entry + 8) table hi lo ∧
      im.fetch (entry + 8) = some hi ∧ im.fetch (entry + 12) = some lo := by
  obtain ⟨hi, lo, pair, pl⟩ := pl
  refine ⟨hi, lo, pair, ?_, ?_⟩
  · have := pl 2 (by decide)
    rwa [show entry + BitVec.ofNat 64 (4 * 2) = entry + 8 from rfl, linked,
      List.getElem?_set_ne (by decide), List.getElem?_set_self (by decide)] at this
  · have := pl 3 (by decide)
    rwa [show entry + BitVec.ofNat 64 (4 * 3) = entry + 12 from rfl, linked,
      List.getElem?_set_self (by rw [List.length_set]; decide)] at this

/-! ## Prologue -/

theorem line_ld1q (s : Machine) (fs : List Fields) :
    line (.ld1Post 0 0 2 7 31 1 1 :: fs) s = line fs { ({ s.writeZ 0 ((readLE s.mem (s.x 0) 16).setWidth 2048) with
      trace := s.trace ++ starts (s.x 0) 4 4 }.writeX 0 (s.x 0 + 16)) with pc := s.pc + 4 } :=
  line_cons (run_ld1q s) rfl rfl

theorem line_ld1s (s : Machine) (fs : List Fields) :
    line (.ld1S 1 0 0 0 4 0 0 1 0 :: fs) s = line fs { s.writeZ 1
      ((replaceBits (v s 1) 0 (readLE s.mem (s.x 0) 4)).setWidth 2048) with
        trace := s.trace ++ [s.x 0], pc := s.pc + 4 } :=
  line_cons (run_ld1s s) rfl rfl

theorem line_rewind (s : Machine) (fs : List Fields) :
    line (.subImm 0 0 16 0 0 1 1 :: fs) s = line fs { s.writeX 0 (s.x 0 - 16) with pc := s.pc + 4 } :=
  line_cons (run_rewind s) rfl rfl

theorem line_ld1k (s : Machine) (fs : List Fields) :
    line (.ld1 16 4 2 2 1 1 :: fs) s = line fs { ((((s.writeZ 16 ((readLE s.mem (s.x 4) 16).setWidth 2048)).writeZ 17
      ((readLE s.mem (s.x 4 + 16) 16).setWidth 2048)).writeZ 18
      ((readLE s.mem (s.x 4 + 16 + 16) 16).setWidth 2048)).writeZ 19
      ((readLE s.mem (s.x 4 + 16 + 16 + 16) 16).setWidth 2048)) with
      trace := s.trace ++ starts (s.x 4) 4 4 ++ starts (s.x 4 + 16) 4 4 ++ starts (s.x 4 + 16 + 16) 4 4 ++
        starts (s.x 4 + 16 + 16 + 16) 4 4, pc := s.pc + 4 } :=
  line_cons (run_ld1k s) rfl rfl

theorem line_stpPre (s : Machine) (al : s.sp.toNat % 16 = 0) (fs : List Fields) :
    line (.stpPre 29 31 30 0x7e 0 2 :: fs) s = line fs { s with
      sp := s.sp - 16, mem := Mem.write (Mem.write s.mem (s.sp - 16) 8 (s.x 29)) (s.sp - 16 + 8) 8 (s.x 30),
      trace := s.trace ++ [s.sp - 16, s.sp - 16 + 8], pc := s.pc + 4 } := by
  have hf : frameAt s 0x7e = s.sp - 16 := by
    rw [frameAt_eq s _ (-16) (by decide), BitVec.sub_eq_add_neg]
  have e := run_stpPre s al 0x7e
  rw [hf] at e
  exact line_cons e rfl rfl

theorem line_movFp (s : Machine) (fs : List Fields) :
    line (.add 29 31 0 0 0 0 1 :: fs) s = line fs { s.writeX 29 s.sp with pc := s.pc + 4 } :=
  line_cons (run_movFp s) rfl rfl

theorem lane_replace (w : W) : lane (replaceBits 0#128 0 w) 0 = w := by
  simp only [lane, replaceBits, Nat.mul_zero]
  bv_decide

theorem readLE_frame {m : Mem} {a : Machine} {base q : Addr} {N n : Nat} (sep : Mem.Sep base N (a.sp - 16) 16)
    (inside : ∀ i < n, (q + BitVec.ofNat 64 i - base).toNat < N)
    (out : ∀ x, ¬ (x - (a.sp - 16)).toNat < 16 → m x = a.mem x) : readLE m q n = readLE a.mem q n := by
  rw [readLE_read, readLE_read]
  exact Mem.read_congr fun i hi => out _ (sep _ (inside i hi))

theorem starts16 (p : Addr) :
    starts p 4 4 ++ starts (p + 16) 4 4 ++ starts (p + 16 + 16) 4 4 ++ starts (p + 16 + 16 + 16) 4 4 =
      elements p 4 16 := by
  have e : ∀ q d n, starts q d n = elements q d n := fun _ _ _ => rfl
  have split : elements p 4 16 = elements p 4 (4 + 4 + 4 + 4) := rfl
  rw [e, e, e, e, split, elements_add, elements_add, elements_add]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]

/-- The state after the prologue: the frame holds x29, v0 and v1 the chaining
value and v16–v19 the constants. -/
structure Entered (a : Machine) (table : Addr) (s : Machine) : Prop where
  head : Head (sha1Nohw.digest a (a.x 0)) s
  x0 : s.x 0 = a.x 0
  x1 : s.x 1 = a.x 1
  x2 : s.x 2 = a.x 2
  saved : ∀ n, (18 ≤ n ∧ n ≤ 28) ∨ n = 30 → s.x n = a.x n
  fp : s.x 29 = a.sp - 16
  sp : s.sp = a.sp - 16
  vl : s.vl = a.vl
  dit : s.dit = a.dit
  z : ∀ i, (8 ≤ i ∧ i < 16) ∨ 23 ≤ i → s.z i = a.z i
  out : ∀ x, ¬ (x - (a.sp - 16)).toNat < 16 → s.mem x = a.mem x
  frame : Mem.read s.mem (a.sp - 16) 8 = a.x 29
  trace : s.trace = a.trace ++ (elements (a.sp - 16) 8 2 ++ elements (a.x 0) 4 5 ++ elements table 4 16)

/-- STP and MOV of the frame. -/
theorem save_ok (a : Machine) (al : a.sp.toNat % 16 = 0) :
    ∃ s, line [.stpPre 29 31 30 0x7e 0 2, .add 29 31 0 0 0 0 1] a = some s ∧ s.pc = a.pc + 8 ∧
      s.x = (a.writeX 29 (a.sp - 16)).x ∧ s.sp = a.sp - 16 ∧
      s.mem = Mem.write (Mem.write a.mem (a.sp - 16) 8 (a.x 29)) (a.sp - 16 + 8) 8 (a.x 30) ∧
      s.trace = a.trace ++ elements (a.sp - 16) 8 2 ∧ s.z = a.z ∧ s.vl = a.vl ∧ s.dit = a.dit := by
  simp only [line_stpPre _ al, line_movFp, sha1Hw.line_nil]
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  · change a.pc + 4 + 4 = _
    rw [BitVec.add_assoc]; rfl
  · simp [Machine.writeX, elements, List.range_succ]

/-- The pair that loads the table's address. -/
theorem address_ok {im : Image} {entry table : Addr} (pl : Placed im entry table) (s : Machine)
    (pc : s.pc = entry + 8) :
    ∃ t, SailExec im s [s.pc, s.pc + 4] t ∧ t.pc = entry + 16 ∧ t.x 4 = table ∧
      (∀ i, i ≠ 4 → t.x i = s.x i) ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.trace = s.trace ∧ t.z = s.z ∧
      t.vl = s.vl ∧ t.dit = s.dit := by
  obtain ⟨hi, lo, pair, fetchHi, fetchLo⟩ := fetch_pair pl
  rw [← pc] at pair fetchHi
  obtain ⟨b, first, mid, second⟩ := pair.run s
  have e1 := SailExec.word fetchHi first
  have e2 := SailExec.word (im := im) (by rw [mid, pc, BitVec.add_assoc]; exact fetchLo) second
  rw [mid] at e2
  refine ⟨_, e1.seq e2, ?_, ?_, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · change s.pc + 8 = _
    rw [pc, BitVec.add_assoc]; rfl
  · simp [Machine.writeX, AArch64.Reg.index]
  · simp [Machine.writeX, AArch64.Reg.index, hi]

/-- Load the chaining value and the constants. -/
theorem load_ok (s : Machine) :
    ∃ t, line [vzero 1, .ld1Post 0 0 2 7 31 1 1, .ld1S 1 0 0 0 4 0 0 1 0, .subImm 0 0 16 0 0 1 1,
      .ld1 16 4 2 2 1 1] s = some t ∧
      v t 0 = readLE s.mem (s.x 0) 16 ∧ lane (v t 1) 0 = readLE s.mem (s.x 0 + 16) 4 ∧
      v t 16 = readLE s.mem (s.x 4) 16 ∧ v t 17 = readLE s.mem (s.x 4 + 16) 16 ∧
      v t 18 = readLE s.mem (s.x 4 + 16 + 16) 16 ∧ v t 19 = readLE s.mem (s.x 4 + 16 + 16 + 16) 16 ∧
      t.x = s.x ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.trace = s.trace ++ (elements (s.x 0) 4 5 ++ elements (s.x 4) 4 16) ∧
      (∀ i, (8 ≤ i ∧ i < 16) ∨ 23 ≤ i → t.z i = s.z i) ∧ t.vl = s.vl ∧ t.dit = s.dit := by
  simp only [line_vzero, line_ld1q, line_ld1s, line_rewind, line_ld1k, sha1Hw.line_nil, BitVec.reduceToNat]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?x, rfl, rfl, ?tr, fun i hi => ?z, rfl, rfl⟩
  case x =>
    funext i
    by_cases h : i = 0 <;> simp [setV, Machine.writeX, Machine.writeZ, h]
  case tr =>
    have h5 : elements (s.x 0) 4 5 = starts (s.x 0) 4 4 ++ [s.x 0 + 16] := elements_succ _ _ _
    rw [h5, ← starts16]
    simp [setV, Machine.writeX, Machine.writeZ]
  case z =>
    have : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 16 ∧ i ≠ 17 ∧ i ≠ 18 ∧ i ≠ 19 := by omega
    simp [setV, Machine.writeX, Machine.writeZ, this]
  all_goals simp [v, setV, Machine.writeX, Machine.writeZ, lane_replace]

theorem elements_two (q : Addr) (d : Nat) : elements q d 2 = [q, q + BitVec.ofNat 64 d] := by
  simp [elements, List.range_succ]

theorem prologue_ok {im : Image} {entry table : Addr} (pl : Placed im entry table) (a : Machine)
    (pc : a.pc = entry) (pre : Pre a table) :
    ∃ s, SailExec im a (elements a.pc 4 9) s ∧ s.pc = entry + 36 ∧ Entered a table s := by
  obtain ⟨s1, l1, p1, x1, sp1, m1, t1, z1, vl1, dit1⟩ := save_ok a pre.align
  have ld1 : Loaded im a.pc [.stpPre 29 31 30 0x7e 0 2, .add 29 31 0 0 0 0 1] := by
    have := segment pl (pre := []) (fs := [.stpPre 29 31 30 0x7e 0 2, .add 29 31 0 0 0 0 1])
      (post := [.adrp 4 0 0 1, .add 4 4 0 0 0 0 1, vzero 1, .ld1Post 0 0 2 7 31 1 1, .ld1S 1 0 0 0 4 0 0 1 0,
        .subImm 0 0 16 0 0 1 1, .ld1 16 4 2 2 1 1] ++ body ++ [.cbnz 2 0x7ff9b 1 1] ++ epilogue ++
          [.ret 0 30 0 0 2 0]) (by simp only [code, prologue, List.append_assoc]; rfl) (by decide)
    rw [pc]; simpa using this
  obtain ⟨e1, -⟩ := line_sound ld1 l1
  obtain ⟨s3, e2, p3, x34, x3, sp3, m3, t3, z3, vl3, dit3⟩ := address_ok pl s1 (by rw [p1, pc])
  obtain ⟨s4, l4, v0, v1, k0, k1, k2, k3, x4, sp4, m4, t4, z4, vl4, dit4⟩ := load_ok s3
  have ld4 : Loaded im s3.pc [vzero 1, .ld1Post 0 0 2 7 31 1 1, .ld1S 1 0 0 0 4 0 0 1 0, .subImm 0 0 16 0 0 1 1,
      .ld1 16 4 2 2 1 1] := by
    have := segment pl (pre := [.stpPre 29 31 30 0x7e 0 2, .add 29 31 0 0 0 0 1, .adrp 4 0 0 1, .add 4 4 0 0 0 0 1])
      (fs := [vzero 1, .ld1Post 0 0 2 7 31 1 1, .ld1S 1 0 0 0 4 0 0 1 0, .subImm 0 0 16 0 0 1 1, .ld1 16 4 2 2 1 1])
      (post := body ++ [.cbnz 2 0x7ff9b 1 1] ++ epilogue ++ [.ret 0 30 0 0 2 0])
      (by simp only [code, prologue, List.append_assoc]; rfl) (by decide)
    rwa [p3]
  obtain ⟨e4, p4⟩ := line_sound ld4 l4
  -- The frame writes leave every byte outside the frame.
  have out1 : ∀ x, ¬ (x - (a.sp - 16)).toNat < 16 → s1.mem x = a.mem x := by
    intro x hx
    rw [m1, write_skip (by intro h; bv_omega), write_skip (by intro h; bv_omega)]
  have tb := pre.table
  simp only [constants, elements, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true] at tb
  simp only [Nat.reduceMul, BitVec.add_zero, BitVec.ofNat_eq_ofNat] at tb
  obtain ⟨t0, t1', t2, t3', t4', t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15⟩ := tb
  have rd (q base : Addr) (N n : Nat) (sep : Mem.Sep base N (a.sp - 16) 16)
      (inside : ∀ i < n, (q + BitVec.ofNat 64 i - base).toNat < N) :
      readLE s1.mem q n = readLE a.mem q n := readLE_frame sep inside out1
  have x0 : s3.x 0 = a.x 0 := by rw [x3 0 (by decide), x1]; rfl
  refine ⟨s4, ?_, ?_, ⟨⟨?abcd, ?e, ?k0, ?k1, ?k2, ?k3⟩, ?x0, ?x1, ?x2, fun n hn => ?saved, ?fp, ?sp, ?vl, ?dit,
    fun i hi => ?z, fun x hx => ?out, ?frame, ?tr⟩⟩
  · have all := e1.seq (e2.seq e4)
    rw [p1, p3, ← pc] at all
    convert all using 1
    simp [elements, List.range_succ, BitVec.add_assoc]
  · rw [p4, p3, BitVec.add_assoc]; rfl
  case abcd =>
    rw [v0, m3, x0, rd (a.x 0) (a.x 0) 20 16 pre.stateFrame (fun i hi => by
      rw [Mem.sub_ofNat_toNat _ (by omega)]; omega), readLE_quad]
    simp [sha1Nohw.digest, elements, List.range_succ]
  case e =>
    rw [v1, m3, x0, rd (a.x 0 + 16) (a.x 0) 20 4 pre.stateFrame (fun i hi => by bv_omega)]
    simp [sha1Nohw.digest, elements, List.range_succ]
  case k0 =>
    rw [k0, m3, x34, rd table table 64 16 pre.tableFrame (fun i hi => by bv_omega), readLE_quad]
    simp [kq, k, t0, t1', t2, t3']
  case k1 =>
    rw [k1, m3, x34, rd (table + 16) table 64 16 pre.tableFrame (fun i hi => by bv_omega), readLE_quad]
    simp [kq, k, BitVec.add_assoc, t4', t5, t6, t7]
  case k2 =>
    rw [k2, m3, x34, rd (table + 16 + 16) table 64 16 pre.tableFrame (fun i hi => by bv_omega), readLE_quad]
    simp [kq, k, BitVec.add_assoc, t8, t9, t10, t11]
  case k3 =>
    rw [k3, m3, x34, rd (table + 16 + 16 + 16) table 64 16 pre.tableFrame (fun i hi => by bv_omega), readLE_quad]
    simp [kq, k, BitVec.add_assoc, t12, t13, t14, t15]
  case x0 => rw [x4, x0]
  case x1 => rw [x4, x3 1 (by decide), x1]; rfl
  case x2 => rw [x4, x3 2 (by decide), x1]; rfl
  case saved =>
    rw [x4, x3 n (by omega), x1]
    simp [Machine.writeX, show n ≠ 29 by omega]
  case fp => rw [x4, x3 29 (by decide), x1]; simp [Machine.writeX]
  case sp => rw [sp4, sp3, sp1]
  case vl => rw [vl4, vl3, vl1]
  case dit => rw [dit4, dit3, dit1]
  case z => rw [z4 i hi, z3, z1]
  case out => rw [m4, m3]; exact out1 x hx
  case frame =>
    rw [m4, m3, m1, Mem.read_write_sep (fun x h1 h2 => by bv_omega) (by decide), sha1Nohw.read_write_self _ _ _ _
      (by decide)]
  case tr => rw [t4, t3, t1, x0, x34]; simp only [List.append_assoc]

/-! ## The loop -/

/-- At word 110 the remaining count selects the epilogue or the next block.
This is the actual CBNZ encoding, including its signed PC-relative displacement. -/
theorem loopBranch (a : Machine) (entry : Addr) (pc : a.pc = entry + 440) :
    step execute 0xb5fff362 a =
      some { a with pc := if a.x 2 = 0 then entry + 444 else entry + 36 } := by
  have dec : dispatch 0xb5fff362 = some (.cbnz 2 0x7ff9b 1 1) := by rfl
  simp only [step, dec, Option.bind_eq_bind, Option.bind_some]
  simp [Fields.branch]
  simp only [execute, run, decode_cbnz_aarch64_instrs_branch_conditional_compare,
    execute_aarch64_instrs_branch_conditional_compare, X_read]
  change ((if (a.x 2 == 0) == false then do
      let p ← PC_read ()
      BranchTo (p + (-404)) .BranchType_DIR true
    else BranchNotTaken .BranchType_DIR true) a).map Prod.snd = _
  by_cases h : a.x 2 = 0#64
  · rw [ite_eq_left h, show a.x 2 = 0 from h]
    change some { a with pc := a.pc + 4 } = _
    rw [pc, BitVec.add_assoc]
    rfl
  · rw [ite_eq_right h, show (a.x 2 == 0) = false from beq_eq_false_iff_ne.mpr h]
    change some { a with pc := a.pc + (-404) } = _
    rw [pc, BitVec.add_assoc]
    rfl

/-- The loop head after `i` blocks, against the entry state `a` and the state `s0` after the prologue. -/
structure Iter (a s0 : Machine) (i : Nat) (s : Machine) : Prop where
  head : Head (chain a i) s
  data : s.x 1 = a.x 1 + BitVec.ofNat 64 (64 * i)
  count : s.x 2 = a.x 2 - BitVec.ofNat 64 i
  keep : ∀ n, n ≠ 1 → n ≠ 2 → s.x n = s0.x n
  sp : s.sp = s0.sp
  vl : s.vl = s0.vl
  dit : s.dit = s0.dit
  mem : s.mem = s0.mem
  z : ∀ i, (8 ≤ i ∧ i < 16) ∨ 23 ≤ i → s.z i = s0.z i
  trace : s.trace = s0.trace ++ (elements (a.x 1) 64 i).flatMap fun p => elements p 1 64

theorem Iter.repc {a s0 u : Machine} {i : Nat} (h : Iter a s0 i u) (p : Addr) : Iter a s0 i { u with pc := p } :=
  ⟨⟨h.head.abcd, h.head.e, h.head.k0, h.head.k1, h.head.k2, h.head.k3⟩, h.data, h.count, h.keep, h.sp, h.vl,
    h.dit, h.mem, h.z, h.trace⟩

/-- One block from the loop head. The input bytes are still the caller's: the
loop stores nothing and the prologue wrote only the frame, which is separate. -/
theorem step_ok {a s0 s : Machine} {table : Addr} {i : Nat} (pre : Pre a table) (hi : i < (a.x 2).toNat)
    (out : ∀ x, ¬ (x - (a.sp - 16)).toNat < 16 → s0.mem x = a.mem x) (hd : Iter a s0 i s) :
    ∃ u, line body s = some u ∧ Iter a s0 (i+1) u := by
  obtain ⟨u, l, hu, ru⟩ := body_ok (chain a i) (length_chain a i) s hd.head
  have input : inputWords s.mem (s.x 1) = inputWords a.mem (a.x 1 + BitVec.ofNat 64 (64 * i)) := by
    rw [hd.data, hd.mem]
    unfold inputWords
    congr 1
    apply List.map_congr_left
    intro q hq
    simp only [elements, List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    have inData : ((a.x 1 + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (1 * j)) - a.x 1).toNat <
        64 * (a.x 2).toNat := by
      have := pre.size
      bv_omega
    exact out _ (pre.dataFrame _ inData)
  rw [input] at hu
  refine ⟨u, l, hu, ?_, ?_, fun n h1 h2 => ?_, ?_, ?_, ?_, ?_, fun j hj => ?_, ?_⟩
  · rw [ru.x]; simp only [counted, Machine.writeX]; simp [hd.data]; bv_omega
  · rw [ru.x]; simp only [counted, Machine.writeX]; simp [hd.count]; bv_omega
  · rw [ru.x]; simp only [counted, Machine.writeX]; simp [h1, h2, hd.keep n h1 h2]
  · rw [ru.sp]; exact hd.sp
  · rw [ru.vl]; exact hd.vl
  · rw [ru.dit]; exact hd.dit
  · rw [ru.mem]; exact hd.mem
  · rw [ru.z j hj]; exact hd.z j hj
  · rw [ru.trace]
    simp only [counted]
    rw [hd.trace, hd.data, sha1Nohw.elements_succ (a.x 1) 64 i, List.flatMap_append, List.flatMap_singleton]
    simp only [List.append_assoc]

theorem prologue_length : prologue.length = 9 := rfl
theorem body_length : body.length = 101 := rfl

theorem fetch_cbnz {im : Image} {entry table : Addr} (pl : Placed im entry table) :
    im.fetch (entry + 440) = some 0xb5fff362 := by
  obtain ⟨hi, lo, -, pl⟩ := pl
  have := pl 110 (by decide)
  rw [show entry + BitVec.ofNat 64 (4 * 110) = entry + 440 from rfl] at this
  rw [this, linked, List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
  rfl

theorem fetch_ret {im : Image} {entry table : Addr} (pl : Placed im entry table) :
    im.fetch (entry + 456) = some 0xd65f03c0 := by
  obtain ⟨hi, lo, -, pl⟩ := pl
  have := pl 114 (by decide)
  rw [show entry + BitVec.ofNat 64 (4 * 114) = entry + 456 from rfl] at this
  rw [this, linked, List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide)]
  rfl

/-- From the loop head with `k ≥ 1` blocks left, run them all and fall through the CBNZ. -/
theorem loop_ok {im : Image} {entry table : Addr} (pl : Placed im entry table) {a s0 : Machine}
    (pre : Pre a table) (out : ∀ x, ¬ (x - (a.sp - 16)).toNat < 16 → s0.mem x = a.mem x) (k : Nat) :
    ∀ i s, i + k = (a.x 2).toNat → 0 < k → Iter a s0 i s → s.pc = entry + 36 →
      ∃ t, SailExec im s (List.replicate k (elements (entry + 36) 4 102)).flatten t ∧
        Iter a s0 (a.x 2).toNat t ∧ t.pc = entry + 444 := by
  induction k with
  | zero => intro i s _ hk; omega
  | succ k ih =>
    intro i s hik _ hd pc
    obtain ⟨u, l, hu⟩ := step_ok pre (by omega) out hd
    have ld : Loaded im s.pc body := by
      have := segment pl (pre := prologue) (fs := body)
        (post := [.cbnz 2 0x7ff9b 1 1] ++ epilogue ++ [.ret 0 30 0 0 2 0])
        (by simp only [code, List.append_assoc]) (by decide)
      rwa [prologue_length, show entry + BitVec.ofNat 64 (4 * 9) = entry + 36 from rfl, ← pc] at this
    obtain ⟨ex, upc⟩ := line_sound ld l
    rw [body_length, pc] at ex upc
    have upc' : u.pc = entry + 440 := by rw [upc, BitVec.add_assoc]; rfl
    have one : SailExec im s (elements (entry + 36) 4 102)
        { u with pc := if u.x 2 = 0 then entry + 444 else entry + 36 } := by
      rw [elements_succ, show entry + 36 + BitVec.ofNat 64 (4 * 101) = u.pc by
        rw [upc', BitVec.add_assoc]; rfl]
      exact .seq ex (.word (by rw [upc']; exact fetch_cbnz pl) (loopBranch u entry upc'))
    have n64 := pre.size
    have zero : u.x 2 = 0 ↔ k = 0 := by rw [hu.count]; constructor <;> intro h <;> bv_omega
    rw [List.replicate_succ, List.flatten_cons]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left (zero.mpr rfl)] at one
      rw [List.replicate_zero, List.flatten_nil, List.append_nil]
      refine ⟨_, one, ?_, rfl⟩
      rw [show (a.x 2).toNat = i + 1 by omega]
      exact hu.repc _
    · rw [ite_eq_right (mt zero.mp hk)] at one
      obtain ⟨t, et, ht, tpc⟩ := ih (i+1) _ (by omega) (by omega) (hu.repc (entry + 36)) rfl
      exact ⟨t, .seq one et, ht, tpc⟩

/-! ## Epilogue -/

/-- The memory after ST1 of v0 and of lane 0 of v1 at `q`. -/
def storeQ (m : Mem) (q : Addr) (x y : BitVec 128) : Mem := fun p =>
  let i := (p - (q + 16)).toNat
  if i < 4 then (y.extractLsb' 0 32).extractLsb' (8 * i) 8 else
  let i := (p - q).toNat
  if i < 16 then x.extractLsb' (8 * i) 8 else m p

theorem storeQ_out (m : Mem) (q : Addr) (x y : BitVec 128) (p : Addr) (h : ¬ (p - q).toNat < 20) :
    storeQ m q x y p = m p := by
  have h1 : ¬ (p - (q + 16)).toNat < 4 := by bv_omega
  have h2 : ¬ (p - q).toNat < 16 := by omega
  simp only [storeQ, h1, h2, ite_false]

theorem extract_lane (x : BitVec 128) (k i : Nat) (hi : i < 4) :
    (lane x k).extractLsb' (8 * i) 8 = x.extractLsb' (8 * (4 * k + i)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [lane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  rw [show 32 * k + (8 * i + j) = 8 * (4 * k + i) + j by omega]
  simp [show 8 * i + j < 32 by omega]

theorem stored_word (m : Mem) (q : Addr) (x y : BitVec 128) (k : Nat) (hk : k < 4) :
    readLE (storeQ m q x y) (q + BitVec.ofNat 64 (4 * k)) 4 = lane x k := by
  rw [readLE_read]
  apply Mem.read_eq_of_bytes
  intro i hi
  have h1 : ¬ (q + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 i - (q + 16)).toNat < 4 := by bv_omega
  have h2 : (q + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 i - q).toNat = 4 * k + i := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Mem.sub_ofNat_toNat q (by omega)]
  simp only [storeQ, h1, h2, ite_false, show 4 * k + i < 16 by omega, ite_true, extract_lane x k i hi]

theorem stored_e (m : Mem) (q : Addr) (x y : BitVec 128) :
    readLE (storeQ m q x y) (q + BitVec.ofNat 64 (4 * 4)) 4 = lane y 0 := by
  rw [readLE_read]
  apply Mem.read_eq_of_bytes
  intro i hi
  have h1 : (q + BitVec.ofNat 64 (4 * 4) + BitVec.ofNat 64 i - (q + 16)).toNat = i := by
    rw [show BitVec.ofNat 64 (4 * 4) = 16 from rfl, Mem.sub_ofNat_toNat (q + 16) (by omega)]
  simp only [storeQ, h1, hi, ite_true]
  rw [show (y.extractLsb' 0 32) = lane y 0 by simp [lane]]

theorem stored (m : Mem) (q : Addr) (x y : BitVec 128) :
    (elements q 4 5).map (fun p => readLE (storeQ m q x y) p 4) =
      [lane x 0, lane x 1, lane x 2, lane x 3, lane y 0] := by
  simp only [elements, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append]
  rw [stored_word m q x y 0 (by decide), stored_word m q x y 1 (by decide), stored_word m q x y 2 (by decide),
    stored_word m q x y 3 (by decide), stored_e]

theorem line_st1q (s : Machine) (fs : List Fields) :
    line (.st1Post 0 0 2 7 31 0 1 :: fs) s = line fs { ({ s with
      mem := fun p => let i := (p - s.x 0).toNat; if i < 16 then (v s 0).extractLsb' (8*i) 8 else s.mem p,
      trace := s.trace ++ starts (s.x 0) 4 4 }.writeX 0 (s.x 0 + 16)) with pc := s.pc + 4 } :=
  line_cons (run_st1q s) rfl rfl

theorem line_st1s (s : Machine) (fs : List Fields) :
    line (.st1S 1 0 0 0 4 0 0 0 0 :: fs) s = line fs { s with
      mem := fun p => let i := (p - s.x 0).toNat; if i < 4 then ((v s 1).extractLsb' 0 32).extractLsb' (8*i) 8
        else s.mem p,
      trace := s.trace ++ [s.x 0], pc := s.pc + 4 } :=
  line_cons (run_st1s s) rfl rfl

theorem line_ldrPostSp (s : Machine) (al : s.sp.toNat % 16 = 0) (fs : List Fields) :
    line (.ldrPost 29 31 0x10 1 3 :: fs) s = line fs { { s.writeX 29 (Mem.read s.mem s.sp 8) with
      sp := s.sp + 16, trace := s.trace ++ [s.sp] } with pc := s.pc + 4 } := by
  have e := run_ldrPostSp s al 0x10
  rw [show sign_extend (0x10 : BitVec 9) 64 = 16 by decide] at e
  exact line_cons e rfl rfl

/-- The epilogue stores the digest from v0 and v1, then reloads x29 and pops the frame. -/
theorem epilogue_ok (t : Machine) (al : t.sp.toNat % 16 = 0) :
    ∃ u, line epilogue t = some u ∧ u.mem = storeQ t.mem (t.x 0) (v t 0) (v t 1) ∧
      u.x 29 = Mem.read (storeQ t.mem (t.x 0) (v t 0) (v t 1)) t.sp 8 ∧
      (∀ n, n ≠ 0 → n ≠ 29 → u.x n = t.x n) ∧ u.sp = t.sp + 16 ∧ u.z = t.z ∧ u.vl = t.vl ∧ u.dit = t.dit ∧
      u.trace = t.trace ++ (elements (t.x 0) 4 5 ++ [t.sp]) := by
  rw [epilogue, line_st1q, line_st1s, line_ldrPostSp _ (by simpa [Machine.writeX] using al), line_nil]
  refine ⟨_, rfl, rfl, rfl, fun n h0 h29 => ?_, rfl, rfl, rfl, rfl, ?_⟩
  · simp [Machine.writeX, h0, h29]
  · have h5 : elements (t.x 0) 4 5 = starts (t.x 0) 4 4 ++ [t.x 0 + 16] := elements_succ _ _ _
    rw [h5]
    simp [Machine.writeX]

/-! ## Entry to return -/

theorem epilogue_length : epilogue.length = 3 := rfl

theorem five (H : List W) (h : H.length = 5) : [H[0]!, H[1]!, H[2]!, H[3]!, H[4]!] = H := by
  match H, h with
  | [_, _, _, _, _], _ => rfl

/-- `Sha1HwContract`'s statement holds for any image that holds the linked words at `entry`,
such as `link` of bytes `released` accepts. -/
theorem contract {im : Image} {entry table : Addr} (pl : Placed im entry table) : Contract im entry table := by
  intro a pc pre
  subst pc
  obtain ⟨s, e0, pc0, en⟩ := prologue_ok pl a rfl pre
  have h0 : Iter a s 0 s :=
    ⟨en.head, by rw [en.x1]; simp, by rw [en.x2]; simp, fun _ _ _ => rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl,
      by simp [elements]⟩
  obtain ⟨t, et, ht, tpc⟩ := loop_ok pl pre en.out (a.x 2).toNat 0 s (by omega) pre.positive h0 pc0
  have spT : t.sp = a.sp - 16 := by rw [ht.sp, en.sp]
  have x0T : t.x 0 = a.x 0 := by rw [ht.keep 0 (by decide) (by decide), en.x0]
  have alT : t.sp.toNat % 16 = 0 := by rw [spT]; have := pre.align; bv_omega
  obtain ⟨u, lu, memU, x29U, keepU, spU, zU, vlU, ditU, tU⟩ := epilogue_ok t alT
  have ldE : Loaded im t.pc epilogue := by
    have := segment pl (pre := prologue ++ body ++ [.cbnz 2 0x7ff9b 1 1]) (fs := epilogue)
      (post := [.ret 0 30 0 0 2 0]) rfl (by decide)
    rwa [List.length_append, List.length_append, prologue_length, body_length,
      show a.pc + BitVec.ofNat 64 (4 * (9 + 101 + [Fields.cbnz 2 0x7ff9b 1 1].length)) = a.pc + 444 from rfl,
      ← tpc] at this
  obtain ⟨eE, pcE⟩ := line_sound ldE lu
  rw [epilogue_length, tpc] at pcE
  rw [epilogue_length] at eE
  have pcR : u.pc = a.pc + 456 := by rw [pcE, BitVec.add_assoc]; rfl
  -- The digest stores miss the frame, so it still holds the caller's x29.
  have outState (p : Addr) (h : (p - (a.sp - 16)).toNat < 16) :
      storeQ t.mem (t.x 0) (v t 0) (v t 1) p = s.mem p := by
    rw [storeQ_out _ _ _ _ _ (by rw [x0T]; exact fun hs => pre.stateFrame p hs h), ht.mem]
  refine ⟨{ u with pc := u.x 30 }, ?_, ?_⟩
  · have ret : SailExec im u [u.pc] { u with pc := u.x 30 } := .word (by rw [pcR]; exact fetch_ret pl) rfl
    have all := SailExec.seq (SailExec.seq e0 et) (SailExec.seq eE ret)
    rw [tpc] at all
    unfold fetches
    rw [elements_succ (a.pc + 444) 4 3, show a.pc + 444 + BitVec.ofNat 64 (4 * 3) = u.pc by
      rw [pcR, BitVec.add_assoc]; rfl]
    simpa only [List.append_assoc] using all
  · have keep (n : Nat) (h : (18 ≤ n ∧ n ≤ 28) ∨ n = 30) : u.x n = a.x n := by
      rw [keepU n (by omega) (by omega), ht.keep n (by omega) (by omega), en.saved n h]
    refine ⟨?_, fun x hx => ?_, ?_, fun n lo hi => ?_, fun i hi => ?_, ?_, ?_, keep 30 (by omega), ?_⟩
    · change (elements (a.x 0) 4 5).map (fun q => readLE u.mem q 4) = _
      rw [memU, ← x0T, stored, sha1Nohw.expected, ← chain_expected, ht.head.abcd, ht.head.e,
        (lane_quad _ _ _ _).1, (lane_quad _ _ _ _).2.1, (lane_quad _ _ _ _).2.2.1, (lane_quad _ _ _ _).2.2.2]
      exact five _ (length_chain a _)
    · simp only [writable, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hx
      change u.mem x = _
      rw [memU, storeQ_out _ _ _ _ _ (by rw [x0T]; exact hx.1), ht.mem, en.out x hx.2]
    · change u.sp = _
      rw [spU, spT]; bv_omega
    · change u.x n = _
      by_cases h : n = 29
      · subst h
        rw [x29U, spT]
        exact (Mem.read_congr fun i hi => outState _ (by bv_omega)).trans en.frame
      · exact keep n (by omega)
    · change u.z i = _; rw [zU, ht.z i hi, en.z i hi]
    · change u.vl = _; rw [vlU, ht.vl, en.vl]
    · change u.dit = _; rw [ditU, ht.dit, en.dit]
    · change u.trace = _
      rw [tU, ht.trace, en.trace, x0T, spT]
      simp only [addresses, List.append_assoc]

/-! ## The release symbol -/

/-- A release symbol's bytes at address 0, with the table's ADRP and ADD resolved as
`ArmPilot.Symbol` assumes the linker does. -/
def link (code : ByteArray) (table : Addr) : Image :=
  let im := sha1Nohw.release code
  { im with fetch := fun pc =>
      if pc = 8 then some (adrpWord .x4 ((delta 8 table).setWidth 21))
      else if pc = 12 then some (loWord .x4 (table.setWidth 12))
      else im.fetch pc }

/-- The released bytes hold `words`, the table's immediates still zero, which
`Sha1HwCheck.lean` evaluates on the release symbol along with its relocations. -/
def released (code : ByteArray) : Bool :=
  (List.range words.length).all fun i => (sha1Nohw.release code).fetch (BitVec.ofNat 64 (4 * i)) == words[i]?

/-- Bytes `released` accepts, linked at address 0, hold the linked words. -/
theorem placed_release {code : ByteArray} {table : Addr} (h : released code = true) (fits : Fits 0 table) :
    Placed (link code table) 0 table := by
  refine ⟨_, _, .relocated fits, fun i hi => ?_⟩
  simp only [released, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have hl : words.length = 115 := rfl
  have at4 (j : Nat) (hj : j < 115) : (BitVec.ofNat 64 (4 * j)).toNat = 4 * j := by
    rw [BitVec.toNat_ofNat]; omega
  rw [show (0 : Addr) + BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * i) by simp, linked,
    show (0 : Addr) + 8 = 8 from rfl]
  by_cases h2 : i = 2
  · subst h2
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_self (by decide)]
    rfl
  by_cases h3 : i = 3
  · subst h3
    rw [List.getElem?_set_self (by rw [List.length_set]; decide)]
    rfl
  have n8 : BitVec.ofNat 64 (4 * i) ≠ 8 := fun e => by
    have := congrArg BitVec.toNat e; rw [at4 i (by omega)] at this; simp at this; omega
  have n12 : BitVec.ofNat 64 (4 * i) ≠ 12 := fun e => by
    have := congrArg BitVec.toNat e; rw [at4 i (by omega)] at this; simp at this; omega
  rw [List.getElem?_set_ne (Ne.symm h3), List.getElem?_set_ne (Ne.symm h2), ← h i hi]
  simp only [link, n8, n12, ite_false]

end rind.aarch64.sha1Hw
