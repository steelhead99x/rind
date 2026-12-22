module
public import Rind.Aarch64.VpaesBlocks
@[expose] public section

/-! The core enters the loop at its substitution step. After j middle
rounds, v2 and v3 hold the indices for round j+1, v16 holds its key and
x9 has already advanced to the following one. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem row_next (a : Addr) (j : Nat) : rowAddr a j + 16 = rowAddr a (j+1) := by
  simp only [rowAddr, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

/-- Clearing bit six wraps just the four rows when the static has the
128-byte alignment required by its Rust type. -/
theorem mask_next (a : Addr) (ha : a.toNat % 128 = 0) (j : Nat) :
    (rowAddr a (j%4) + 16) &&& Rind.AArch64.bitMask 63 57 = rowAddr a ((j+1)%4) := by
  let high := BitVec.ofNat 57 (a.toNat / 128)
  have addr (i : Nat) (hi : i ≤ 4) : rowAddr a i = high ++ BitVec.ofNat 7 (16*i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [rowAddr, high, BitVec.toNat_add, BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat]
    omega
  rw [row_next, addr _ (by omega), addr _ (by omega),
    show Rind.AArch64.bitMask 63 57 = BitVec.allOnes 57 ++ (63#7) by decide,
    BitVec.and_append, BitVec.and_allOnes]
  have hm : (j+1)%4 = (j%4+1)%4 := by omega
  rw [hm]
  have h := Nat.mod_lt j (by decide : 0 < 4)
  generalize j%4 = r at *
  interval_cases r <;> rfl

theorem nextRow_eq (j : Nat) :
    nextRow rows[revOrder j % 4]! = rows[revOrder (j+1) % 4]! := by
  unfold revOrder
  rw [show (j+1)%4 = (j%4+1)%4 by omega]
  have h := Nat.mod_lt j (by decide : 0 < 4)
  generalize j%4 = r at *
  interval_cases r <;> decide +kernel

theorem dec_end (s : S) (n : Nat) (hn : sizeOk n) (hc : s.vg.gpr .x8 = BitVec.ofNat 64 n) :
    endAddress s = rowAddr (s.vg.syms consts) (8 + (n+1)%4) := by
  rw [endAddress, hc, BitVec.add_comm, rowAddr, BitVec.add_assoc]
  rcases hn with rfl | rfl | rfl <;> rfl

def coreRegs : List Reg := [.x8,.x9,.x10,.x11]

structure Preserves (pair : Bool) (s u : S) : Prop where
  mem : u.vg.mem = s.vg.mem
  frame : Frame s u (scratch pair) coreRegs

theorem Preserves.step {pair : Bool} {s u v : S} {gs : List Reg}
    (h : Preserves pair s u) (m : v.vg.mem = u.vg.mem) (f : Frame u v (scratch pair) gs)
    (hg : ∀ r ∈ gs, r ∈ coreRegs) : Preserves pair s v :=
  ⟨m.trans h.mem, h.frame.trans (f.mono (fun _ h => h) hg)⟩

def Preheated (dec : Bool) (s : S) := if dec then DecTables s else EncTables s

theorem Preserves.tables {dec pair : Bool} {s u : S} (h : Preserves pair s u)
    (ht : Preheated dec s) : Preheated dec u := by
  cases dec <;> simp only [Preheated, Bool.false_eq_true, ↓reduceIte] at ht ⊢
  all_goals
    cases ht
    constructor <;> rw [h.frame.v _ (by cases pair <;> decide)] <;> assumption

structure CorePre (dec : Bool) (s : S) (n : Nat) (keys : Nat → Quad32) : Prop where
  constants : Constants s
  aligned : (s.vg.syms consts).toNat % 128 = 0
  tables : Preheated dec s
  schedule : Schedule s n keys

variable {s u : S} {pair dec : Bool} {keys : Nat → Quad32} {n : Nat}

theorem Preserves.key (p : Preserves pair s u) (h : Schedule s n keys) (j : Nat) (hj : j ≤ n+1) :
    InRegions (u.vg.rd ++ u.vg.wr) (rowAddr (s.vg.gpr .x2) j) 16 ∧
      u.vg.mem.read (rowAddr (s.vg.gpr .x2) j) 16 = keys j := by
  have hn := h.size
  unfold sizeOk at hn
  rw [p.frame.rd, p.frame.wr, p.mem]
  exact ⟨InRegions.sub h.region (16*j) 16 (by omega), h.key _ hj⟩

theorem Preserves.row (p : Preserves pair s u) (h : Constants s) (j : Nat) (hj : j < 47) :
    InRegions (u.vg.rd ++ u.vg.wr) (rowAddr (s.vg.syms consts) j) 16 ∧
      u.vg.mem.read (rowAddr (s.vg.syms consts) j) 16 = rows[j]! := by
  rw [p.frame.rd, p.frame.wr, p.mem]
  exact ⟨InRegions.sub h.readable (16*j) 16 (by omega), h.row _ hj⟩

theorem load_run (pair : Bool) (h : Schedule s n keys) :
    ∃ u, execBlock I loadRounds s = some (u, [.addr (s.vg.gpr .x2 + 240)]) ∧
      u.vg.gpr .x8 = BitVec.ofNat 64 n ∧ u.vg.gpr .x9 = s.vg.gpr .x2 ∧ Preserves pair s u := by
  have h1 := InRegions.sub h.region 240 4 (by decide)
  have h2 : s.vg.mem.read (s.vg.gpr .x2 + BitVec.ofNat 64 240) 4 = BitVec.ofNat 32 n := h.rounds
  apply ex_of_eq
  · rw [execBlock_acc, loadRounds]
    a64_run [VG.AArch64.addr, Size.bytes, h2]
    rfl
  · rfl
  · refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
    · simp only [gpr_write_w, ↓reduceIte]
      rcases h.size with rfl | rfl | rfl <;> rfl
    · rfl
    · rfl
    · unfold coreRegs
      a64_out

def rounds (dec : Bool) (keys : Nat → Quad32) (x : Quad32) :=
  if dec then decRounds keys x else encRounds keys x

def cipher (dec : Bool) (n : Nat) (keys : Nat → Quad32) (x : Quad32) :=
  if dec then decCipher n keys x else encCipher n keys x

structure Control (dec pair : Bool) (s : S) (n j : Nat) (u : S) : Prop extends Preserves pair s u where
  left : u.vg.gpr .x8 = BitVec.ofNat 64 (n-j)
  table : u.vg.gpr .x11 = if dec then rowAddr (s.vg.syms consts) (8 + (n+1)%4)
    else rowAddr (s.vg.syms consts) ((j+1)%4)
  rotation : dec → u.vg.v .v5 = rows[revOrder (j+1) % 4]!

structure Ready (dec pair : Bool) (s : S) (n : Nat) (keys : Nat → Quad32) (j : Nat) (u : S) : Prop
    extends Control dec pair s n j u where
  next : u.vg.gpr .x9 = rowAddr (s.vg.gpr .x2) (j+1)
  block : u.vg.v .v0 = rounds dec keys (s.vg.v (input pair)) j
  second : pair → u.vg.v .v8 = rounds dec keys (s.vg.v .v15) j

structure Inv (dec pair : Bool) (s : S) (n : Nat) (keys : Nat → Quad32) (j : Nat) (u : S) : Prop
    extends Control dec pair s n j u where
  next : u.vg.gpr .x9 = rowAddr (s.vg.gpr .x2) (j+2)
  key : u.vg.v .v16 = keys (j+1)
  lo : u.vg.v .v2 = (indices (rounds dec keys (s.vg.v (input pair)) j)).1
  hi : u.vg.v .v3 = (indices (rounds dec keys (s.vg.v (input pair)) j)).2
  second : pair → u.vg.v .v10 = (indices (rounds dec keys (s.vg.v .v15) j)).1 ∧
    u.vg.v .v11 = (indices (rounds dec keys (s.vg.v .v15) j)).2

private theorem init_run (pair : Bool) (h : CorePre dec s n keys) :
    ∃ t u, Exec I (.seq (.block loadRounds) (.block (initCode dec pair))) s t u ∧
      Ready dec pair s n keys 0 u := by
  obtain ⟨a, ea, a8, a9, p⟩ := load_run pair h.schedule
  obtain ⟨hr, hk⟩ := p.key h.schedule 0 (by omega)
  have z : rowAddr (s.vg.gpr .x2) 0 = s.vg.gpr .x2 := by simp [rowAddr]
  rw [z, ← a9] at hr hk
  have input0 := p.frame.v (input pair) (by cases pair <;> decide)
  have input1 := p.frame.v .v15 (by cases pair <;> decide)
  have ht := p.tables h.tables
  cases dec
  · obtain ⟨b, eb, v0, v8, addr, next, mem, f⟩ := encInit_run pair a ht hr
    refine ⟨_, b, .seq (.block ea) (.block eb), ⟨⟨p.step mem f (by decide), ?_, ?_, by simp⟩,
      ?_, ?_, ?_⟩⟩
    · rw [f.gpr _ (by decide), a8, Nat.sub_zero]
    · rw [addr, p.frame.syms]; rfl
    · rw [next, a9]; rfl
    · rw [v0, hk, input0]; rfl
    · intro yes; rw [v8 yes, hk, input1]; rfl
  · obtain ⟨readable, row⟩ := p.row h.constants 3 (by decide)
    rw [← p.frame.syms] at readable row
    obtain ⟨b, eb, v0, v8, v5, addr, next, mem, f⟩ := decInit_run pair a ht hr readable row
    refine ⟨_, b, .seq (.block ea) (.block eb), ⟨⟨p.step mem f (by decide), ?_, ?_, fun _ => v5⟩,
      ?_, ?_, ?_⟩⟩
    · rw [f.gpr _ (by decide), a8, Nat.sub_zero]
    · rw [addr, dec_end a _ h.schedule.size a8, p.frame.syms]; rfl
    · rw [next, a9]; rfl
    · rw [v0, hk, input0]; rfl
    · intro yes; rw [v8 yes, hk, input1]; rfl

private theorem enter {j : Nat} (h : CorePre dec s n keys) (a : Ready dec pair s n keys j u)
    (hj : j ≤ n) : ∃ t v, Exec I (.block (entryCode dec pair)) u t v ∧ Inv dec pair s n keys j v := by
  obtain ⟨readable, key⟩ := a.toPreserves.key h.schedule (j+1) (by omega)
  rw [← a.next] at readable key
  have ht := a.toPreserves.tables h.tables
  have base : u.vg.v .v17 = splat 15 ∧ u.vg.v .v18 = rows[12]! ∧ u.vg.v .v19 = rows[13]! := by
    cases dec <;> simp only [Preheated, Bool.false_eq_true, ↓reduceIte] at ht <;>
      exact ⟨ht.mask, ht.inv, ht.scale⟩
  obtain ⟨v, e, lo, hi, second, rot, k, next, mem, f⟩ := entry_run dec pair u base.1 base.2.1 base.2.2 readable
  refine ⟨_, v, .block e, ⟨⟨a.toPreserves.step mem f (by decide), ?_, ?_, ?_⟩,
    ?_, k.trans key, ?_, ?_, ?_⟩⟩
  · rw [f.gpr _ (by decide), a.left]
  · rw [f.gpr _ (by decide), a.table]
  · exact fun d => (rot d).trans (a.rotation d)
  · rw [next, a.next, row_next]
  · rw [lo, a.block]
  · rw [hi, a.block]
  · intro yes
    rw [← a.second yes]
    exact second yes

private theorem count_step {j : Nat} (hn : sizeOk n) (hj : j < n)
    (hc : u.vg.gpr .x8 = BitVec.ofNat 64 (n-j)) : decCount u = BitVec.ofNat 64 (n-(j+1)) := by
  unfold decCount VG.AArch64.State.read
  rw [hc]
  rcases hn with rfl | rfl | rfl <;> interval_cases j <;> decide +kernel

private theorem body_run {j : Nat} (h : CorePre dec s n keys) (a : Inv dec pair s n keys j u)
    (hj : j < n) :
    ∃ t v, Exec I (.block (bodyCode dec pair)) u t v ∧ Ready dec pair s n keys (j+1) v := by
  have ht := a.toPreserves.tables h.tables
  have count := count_step h.schedule.size hj a.left
  cases dec
  · have addr : u.vg.gpr .x11 = rowAddr (s.vg.syms consts) ((j+1)%4) := a.table
    have back : u.vg.gpr .x11 + BitVec.ofNat 64 64 = rowAddr (s.vg.syms consts) (4+(j+1)%4) := by
      rw [addr, rowAddr, rowAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofNat 64 64)]
    obtain ⟨rf, mf⟩ := a.toPreserves.row h.constants ((j+1)%4) (by omega)
    obtain ⟨rb, mb⟩ := a.toPreserves.row h.constants (4+(j+1)%4) (by omega)
    rw [← addr] at rf mf
    rw [← back] at rb mb
    obtain ⟨v, e, v0, v8, c, r, mem, f⟩ := encBody_run pair u (j+1) ht rf rb mf mb
    refine ⟨_, v, .block e, ⟨⟨a.toPreserves.step mem f (by decide), c.trans count, ?_, by simp⟩,
      ?_, ?_, ?_⟩⟩
    · rw [r, addr, mask_next _ h.aligned]; rfl
    · rw [f.gpr _ (by decide), a.next]
    · rw [v0, a.lo, a.hi, a.key, encStep_eq]; rfl
    · intro yes
      rw [v8 yes, (a.second yes).1, (a.second yes).2, a.key, encStep_eq]; rfl
  · obtain ⟨v, e, v0, v8, c, r, mem, f⟩ := decBody_run pair u ht
    refine ⟨_, v, .block e, ⟨⟨a.toPreserves.step mem f (by decide), c.trans count, ?_, ?_⟩,
      ?_, ?_, ?_⟩⟩
    · rw [f.gpr _ (by decide), a.table]; rfl
    · intro yes; rw [r, a.rotation yes, nextRow_eq]
    · rw [f.gpr _ (by decide), a.next]
    · rw [v0, a.rotation rfl, a.lo, a.hi, a.key, decStep_eq]; rfl
    · intro yes
      rw [v8 yes, a.rotation rfl, (a.second yes).1, (a.second yes).2, a.key, decStep_eq]; rfl

private def more : Rind.AArch64.Cond := .vg (.nonzero .w .x8)

private theorem test {j : Nat} (a : Inv dec pair s n keys j u) (hn : sizeOk n) :
    I.eval more u = some (decide (j < n)) := by
  change some (u.vg.read .w .x8 != 0) = _
  rw [VG.AArch64.State.read, a.left]
  by_cases hj : j < n
  · rcases hn with rfl | rfl | rfl <;> interval_cases j <;> decide +kernel
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hj), decide_eq_false hj]
    rfl

private theorem loop_run {j : Nat} (h : CorePre dec s n keys) (a : Inv dec pair s n keys j u)
    (d : Nat) (hd : j+d+1 = n) :
    ∃ t v, Exec I (.loop (.seq (.block (bodyCode dec pair)) (.block (entryCode dec pair))) more)
      u t v ∧ Inv dec pair s n keys n v := by
  induction d generalizing j u with
  | zero =>
    obtain ⟨_, _, e, c⟩ := body_run h a (by omega)
    obtain ⟨_, v, f, b⟩ := enter h c (by omega)
    rw [show j+1 = n by omega] at b
    exact ⟨_, v, .loopExit (.seq e f) (by rw [test b h.schedule.size]; simp), b⟩
  | succ d ih =>
    obtain ⟨_, _, e, c⟩ := body_run h a (by omega)
    obtain ⟨_, _, f, b⟩ := enter h c (by omega)
    obtain ⟨_, v, g, p⟩ := ih b (by omega)
    exact ⟨_, v, .loopNext (.seq e f) (by rw [test b h.schedule.size]; simp [show j+1 < n by omega]) g, p⟩

def CorePost (dec pair : Bool) (s : S) (n : Nat) (keys : Nat → Quad32) (v : S) :=
  v.vg.v .v0 = cipher dec n keys (s.vg.v (input pair)) ∧
  (pair → v.vg.v .v1 = cipher dec n keys (s.vg.v .v15)) ∧ Preserves pair s v

private theorem last_address (a : Inv dec pair s n keys n u) :
    lastAddr dec u = rowAddr (s.vg.syms consts) (8+(n+1)%4) := by
  rw [lastAddr, a.table]
  cases dec
  · simp only [Bool.false_eq_true, ↓reduceIte, rowAddr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm _ (BitVec.ofNat 64 128)]
  · rfl

private theorem finish_value (dec : Bool) (n : Nat) (keys : Nat → Quad32) (x : Quad32) :
    outStep dec (n+1) (indices (rounds dec keys x n)).1 (indices (rounds dec keys x n)).2 (keys (n+1)) =
      cipher dec n keys x := by
  refine (outStep_eq dec _ (rounds dec keys x n) _).trans ?_
  cases dec <;> simp only [cipher, rounds, Bool.false_eq_true, ↓reduceIte, decCipher, encCipher]

private theorem finish_run (h : CorePre dec s n keys) (a : Inv dec pair s n keys n u) :
    ∃ t v, Exec I (.block (lastCode dec pair)) u t v ∧ CorePost dec pair s n keys v := by
  obtain ⟨ht, mt⟩ := a.toPreserves.row h.constants (8+(n+1)%4) (by omega)
  rw [← last_address a] at ht mt
  have tabs := a.toPreserves.tables h.tables
  have out : (u.vg.v .v22 = if dec then rows[24]! else rows[16]!) ∧
      (u.vg.v .v23 = if dec then rows[25]! else rows[17]!) := by
    cases dec <;> simp only [Preheated, Bool.false_eq_true, ↓reduceIte] at tabs ⊢
    · exact ⟨tabs.sbou, tabs.sbot⟩
    · exact ⟨tabs.dsbo0, tabs.dsbo1⟩
  obtain ⟨v, e, lo, hi, mem, f⟩ := last_run dec pair u (n+1) out.1 out.2 ht mt
  refine ⟨_, v, .block e, ?_, ?_, a.toPreserves.step mem f (by decide)⟩
  · simp only [lo, a.lo, a.hi, a.key, finish_value]
  · intro yes
    simp only [hi yes, (a.second yes).1, (a.second yes).2, a.key, finish_value]

def coreCode (dec pair : Bool) : Prog I :=
  if dec then if pair then decryptPair else decryptOne
  else if pair then encryptPair else encryptOne

theorem code_eq (dec pair : Bool) : coreCode dec pair =
    core (initCode dec pair) (bodyCode dec pair) (entryCode dec pair) (lastCode dec pair) := by
  cases dec <;> cases pair <;> rfl

/-- Each core terminates and computes one or both blocks without changing
memory, the argument registers, the stack or the preheated tables. -/
theorem core_run (pair : Bool) (h : CorePre dec s n keys) :
    ∃ t v, Exec I (coreCode dec pair) s t v ∧ CorePost dec pair s n keys v := by
  have hn : 0 < n := by have := h.schedule.size; unfold sizeOk at this; omega
  obtain ⟨_, _, e, a⟩ := init_run pair h
  obtain ⟨_, _, f, b⟩ := enter h a (by omega)
  obtain ⟨_, _, g, c⟩ := loop_run h b (n-1) (by omega)
  obtain ⟨_, v, last, out⟩ := finish_run h c
  cases e with | seq e₁ e₂ =>
  rw [code_eq, core, coreRounds]
  exact ⟨_, v, .seq e₁ (.seq e₂ (.seq (.seq f (.iteT
    (by simpa only [more, decide_eq_true hn] using test b h.schedule.size) g)) last)), out⟩

def aes (dec : Bool) (alg : Algorithm) (ks : List Quad32) (x : Quad32) :=
  if dec then eqInvCipher alg x (eqInvRoundKeys alg ks) else evalCipher alg x ks

theorem cipher_correct (dec : Bool) (alg : Algorithm) (ks : List Quad32) (x : Quad32) :
    cipher dec (nr alg - 1) (expanded dec alg ks) x = aes dec alg ks x := by
  cases dec
  · exact encCipher_correct alg ks x
  · exact decCipher_correct alg _ x

theorem cores_correct (dec pair : Bool) (alg : Algorithm) (ks : List Quad32)
    (h : CorePre dec s (nr alg - 1) (expanded dec alg ks)) :
    ∃ t v, Exec I (coreCode dec pair) s t v ∧
      v.vg.v .v0 = aes dec alg ks (s.vg.v (input pair)) ∧
      (pair → v.vg.v .v1 = aes dec alg ks (s.vg.v .v15)) ∧ Preserves pair s v := by
  simpa only [CorePost, cipher_correct] using core_run pair h

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.cores_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.cores_correct
