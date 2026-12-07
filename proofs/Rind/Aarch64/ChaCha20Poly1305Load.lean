module
public import Rind.Aarch64.ChaCha20Poly1305Hash
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305 rind.spec
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# Loading ChaCha20's states and storing the key stream

Both programs start (`prologue`) by saving `d8` to `d15` in the 64 bytes
below the stack pointer (`save_ok`), then load the constants (`consts`) and
the data block, the key, the counter, and the nonce, into `v24` to `v30`
(`load_ok`): RFC 8439's state's rows (`dataState`). The paths over more
bytes load the state again for five blocks at once, four in vertical lanes
with `ld4r`, each word replicated across a register's lanes, and the fifth
in rows (`initHead_ok`, `mainHead_ok`). Then they XOR the input with the
key stream's rows and store it in place, 64 bytes at a time (`xs64_ok`).
-/

namespace rind.aarch64.chacha20poly1305asm

local notation "W" => ofVWords

/-! ## Words of memory -/

/-- The `n` little-endian words from `a` on. -/
def wordsAt (m : Mem) (a : Addr) (n : Nat) : List chacha20.Word :=
  (List.range n).map fun j => m.read (a + BitVec.ofNat 64 (4 * j)) 4

theorem wordsAt_length (m : Mem) (a : Addr) (n : Nat) : (wordsAt m a n).length = n := by simp [wordsAt]

theorem wordsAt_get (m : Mem) (a : Addr) (n j : Nat) (hj : j < n) :
    (wordsAt m a n)[j]! = m.read (a + BitVec.ofNat 64 (4 * j)) 4 := by
  simp [wordsAt, List.getElem!_eq_getElem?_getD, hj]

theorem wordsAt_succ (m : Mem) (a : Addr) (n : Nat) :
    wordsAt m a (n + 1) = wordsAt m a n ++ [m.read (a + BitVec.ofNat 64 (4 * n)) 4] := by
  simp only [wordsAt, List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem bytesAt_wordsAt (m : Mem) (a : Addr) (n : Nat) :
    bytesAt m a (4 * n) = (wordsAt m a n).flatMap BitVec.toLEBytes := by
  induction n with
  | zero => simp [wordsAt, bytesAt]
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 4 by ring, bytesAt_add, ih, wordsAt_succ]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, read_toLEBytes]

/-- A word of memory holding words' bytes. -/
theorem read4_of (m : Mem) (a : Addr) (ws : List chacha20.Word) (n : Nat) (hw : ws.length = n)
    (h : bytesAt m a (4 * n) = ws.flatMap BitVec.toLEBytes) (j : Nat) (hj : j < n) :
    m.read (a + BitVec.ofNat 64 (4 * j)) 4 = ws[j]! := by
  apply toLEBytes_inj
  rw [read_toLEBytes, ← bytesAt_take _ _ (show 4 ≤ 4 * n - 4 * j by omega),
    ← bytesAt_drop m a (show 4 * j ≤ 4 * n by omega), h, flatMap_drop4,
    List.drop_eq_getElem_cons (show j < ws.length by omega), List.flatMap_cons,
    List.take_left' (by simp [BitVec.toLEBytes_length]), getElem!_lt' ws j (by omega)]

/-- 16 bytes of memory holding words' bytes. -/
theorem read16_of (m : Mem) (a : Addr) (ws : List chacha20.Word) (n : Nat) (hw : ws.length = n)
    (h : bytesAt m a (4 * n) = ws.flatMap BitVec.toLEBytes) (i : Nat) (hi : 4 * i + 4 ≤ n) :
    m.read (a + BitVec.ofNat 64 (16 * i)) 16 = W ws[4 * i]! ws[4 * i + 1]! ws[4 * i + 2]! ws[4 * i + 3]! := by
  apply toLEBytes_inj
  rw [read_toLEBytes, ← bytesAt_take _ _ (show 16 ≤ 4 * n - 16 * i by omega),
    ← bytesAt_drop m a (show 16 * i ≤ 4 * n by omega), h, show 16 * i = 4 * (4 * i) by ring, flatMap_drop4]
  conv_lhs => rw [show (16 : Nat) = 4 * 4 from rfl]
  rw [flatMap_take4, take4_drop ws (4 * i) (by omega), toLEBytes_W]
  simp

/-! ## The state -/

/-- The words of `consts`. -/
theorem consts_length : consts.length = 16 := rfl

/-- RFC 8439's state from the data block at `a`: the constant, then the key,
the counter, and the nonce. -/
def dataState (m : Mem) (a : Addr) : List chacha20.Word := sigma ++ wordsAt m a 12

theorem dataState_length (m : Mem) (a : Addr) : (dataState m a).length = 16 := by
  simp [dataState, sigma, wordsAt_length]

theorem sigma_append (w : List chacha20.Word) (i : Nat) : (sigma ++ w)[i + 4]! = w[i]! := by
  have hs : sigma.length = 4 := rfl
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [hs]; omega), hs, Nat.add_sub_cancel,
    ← List.getElem!_eq_getElem?_getD]

/-- Word `i + 4` of the data block's state: the word `4 i` bytes into the data block. -/
theorem dataState_word (m : Mem) (a : Addr) (i : Nat) (hi : i < 12) :
    (dataState m a)[i + 4]! = m.read (a + BitVec.ofNat 64 (4 * i)) 4 := by
  rw [dataState, sigma_append, wordsAt_get _ _ _ _ hi]

theorem dataState_sigma (m : Mem) (a : Addr) (j : Nat) (hj : j < 4) : (dataState m a)[j]! = consts[j]! := by
  interval_cases j <;> rfl

/-- The data block's state is RFC 8439's of its key, counter, and nonce. -/
theorem dataState_eq (m : Mem) (a : Addr) :
    dataState m a = stateOf (bytesAt m a 32) (m.read (a + 32#64) 4) (bytesAt m (a + 36#64) 12) := by
  have h8 : chacha20.words (bytesAt m a 32) = wordsAt m a 8 := by
    rw [show (32 : Nat) = 4 * 8 from rfl, bytesAt_wordsAt, vg.words_flatMap]
  have h3 : chacha20.words (bytesAt m (a + 36#64) 12) = wordsAt m (a + 36#64) 3 := by
    rw [show (12 : Nat) = 4 * 3 from rfl, bytesAt_wordsAt, vg.words_flatMap]
  rw [dataState, stateOf, h8, h3]
  simp only [wordsAt, List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
    List.nil_append, List.append_assoc, List.cons_append, List.singleton_append]
  simp only [add_ofNat, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero]

/-- Row `k + 1` of the data block's state, as `ld1` loads it. -/
theorem read_row (m : Mem) (a : Addr) (k : Nat) (hk : k < 3) :
    m.read (a + BitVec.ofNat 64 (16 * k)) 16 = row (dataState m a) (k + 1) := by
  rw [read16_of m a (wordsAt m a 12) 12 (wordsAt_length _ _ _) (bytesAt_wordsAt m a 12) k (by omega), row,
    dataState, show 4 * (k + 1) = 4 * k + 4 by ring, show 4 * k + 4 + 1 = 4 * k + 1 + 4 by ring,
    show 4 * k + 4 + 2 = 4 * k + 2 + 4 by ring, show 4 * k + 4 + 3 = 4 * k + 3 + 4 by ring,
    sigma_append, sigma_append, sigma_append, sigma_append]

/-- Memory holding `consts` at `k`. -/
def ConstsAt (m : Mem) (k : Addr) : Prop := bytesAt m k 64 = consts.flatMap BitVec.toLEBytes

theorem ConstsAt.word {m : Mem} {k : Addr} (h : ConstsAt m k) (j : Nat) (hj : j < 16) :
    m.read (k + BitVec.ofNat 64 (4 * j)) 4 = consts[j]! :=
  read4_of m k consts 16 rfl h j hj

theorem ConstsAt.row {m : Mem} {k : Addr} (h : ConstsAt m k) (i : Nat) (hi : i < 4) :
    m.read (k + BitVec.ofNat 64 (16 * i)) 16 =
      W consts[4 * i]! consts[4 * i + 1]! consts[4 * i + 2]! consts[4 * i + 3]! :=
  read16_of m k consts 16 rfl h i (by omega)

/-- `m` bytes from `b`, `k` bytes into a region of `n`. -/
theorem inr {rs : List Region} {a : Addr} {n : Nat} (h : InRegions rs a n) (b : Addr) (k m : Nat)
    (hb : b = a + BitVec.ofNat 64 k) (hk : k + m ≤ n) : InRegions rs b m :=
  hb ▸ InRegions.sub h k m hk

theorem read4w (m : Mem) (a : Addr) : (m.read a 4).setWidth 32 = m.read a 4 := BitVec.setWidth_eq _

/-! ## Saving `d8` to `d15` -/

/-- The four stores of `d8` to `d15` below the stack pointer. -/
def saveD : List Ins := [.stpDPre .v8 .v9 64, .stpD .v10 .v11 16, .stpD .v12 .v13 32, .stpD .v14 .v15 48]

/-- `d8` to `d15` written to the 64 bytes from `a`. -/
def saved (m : Mem) (a : Addr) (v : VReg → BitVec 128) : Mem :=
  (((((((m.write a 8 ((v .v8).setWidth 64)).write (a + 8) 8 ((v .v9).setWidth 64)).write (a + 16#64) 8
    ((v .v10).setWidth 64)).write (a + 16#64 + 8) 8 ((v .v11).setWidth 64)).write (a + 32#64) 8
    ((v .v12).setWidth 64)).write (a + 32#64 + 8) 8 ((v .v13).setWidth 64)).write (a + 48#64) 8
    ((v .v14).setWidth 64)).write (a + 48#64 + 8) 8 ((v .v15).setWidth 64)

set_option maxRecDepth 8000 in
theorem save_ok (s : S) (hsp : s.vg.sp.toNat % 16 = 0) (hsp' : (s.vg.sp - 64#64).toNat % 16 = 0)
    (hfr : InRegions s.vg.wr (s.vg.sp - 64#64) 64) :
    ∃ s' t, execBlock I saveD s = some (s', t) ∧ s'.vg.mem = saved s.vg.mem (s.vg.sp - 64#64) s.vg.v ∧
      s'.vg.sp = s.vg.sp - 64#64 ∧ s'.vg.gpr = s.vg.gpr ∧ s'.vg.v = s.vg.v ∧ others s'.vg = others s.vg ∧
      s'.x29 = s.x29 := by
  have h0 : InRegions s.vg.wr (s.vg.sp - 64#64) 8 := inr hfr _ 0 8 (by simp) (by norm_num)
  have h1 : InRegions s.vg.wr (s.vg.sp - 64#64 + 8) 8 := inr hfr _ 8 8 rfl (by norm_num)
  have h2 : InRegions s.vg.wr (s.vg.sp - 64#64 + 16#64) 8 := inr hfr _ 16 8 rfl (by norm_num)
  have h3 : InRegions s.vg.wr (s.vg.sp - 64#64 + 16#64 + 8) 8 := inr hfr _ 24 8 (by bv_omega) (by norm_num)
  have h4 : InRegions s.vg.wr (s.vg.sp - 64#64 + 32#64) 8 := inr hfr _ 32 8 rfl (by norm_num)
  have h5 : InRegions s.vg.wr (s.vg.sp - 64#64 + 32#64 + 8) 8 := inr hfr _ 40 8 (by bv_omega) (by norm_num)
  have h6 : InRegions s.vg.wr (s.vg.sp - 64#64 + 48#64) 8 := inr hfr _ 48 8 rfl (by norm_num)
  have h7 : InRegions s.vg.wr (s.vg.sp - 64#64 + 48#64 + 8) 8 := inr hfr _ 56 8 (by bv_omega) (by norm_num)
  apply ex2_of_eq
  · rw [execBlock_acc]
    simp only [saveD]
    a64_run [Rind.AArch64.stD, Rind.AArch64.dreg, hsp, hsp', h0, h1, h2, h3, h4, h5, h6, h7, Nat.reduceLeDiff]
    rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem read_write8' (m : Mem) (a : Addr) (v : BitVec 64) : (m.write a 8 v).read a 8 = v := by
  simp only [Mem.read, Mem.write, BitVec.add_assoc, BitVec.reduceAdd, add_sub_left,
    BitVec.sub_self, BitVec.toNat_ofNat]
  simp only [BitVec.toNat_ofNat, Nat.reduceMul, BitVec.ofNat_eq_ofNat]
  bv_decide

theorem read_write8_eq (m : Mem) (a b : Addr) (v : BitVec 64) (h : b = a) : (m.write a 8 v).read b 8 = v := by
  subst h; exact read_write8' m b v

theorem read_write8_far (m : Mem) (a b : Addr) (v : BitVec 64) (h : 8 ≤ (b - a).toNat)
    (h' : 8 ≤ (a - b).toNat) : (m.write a 8 v).read b 8 = m.read b 8 :=
  read_write_far _ _ _ _ _ _ fun i hi => by bv_omega

/-- Memory outside the 64 bytes is as it was. -/
theorem saved_other (m : Mem) (a : Addr) (v : VReg → BitVec 128) (y : Addr) (h : 64 ≤ (y - a).toNat) :
    saved m a v y = m y := by
  simp (disch := bv_omega) only [saved, write_other]

set_option maxRecDepth 8000 in
/-- The 64 bytes hold `d8` to `d15`, in order. -/
theorem saved_read (m : Mem) (a : Addr) (v : VReg → BitVec 128) (j : Nat) (hj : j < 8) :
    (saved m a v).read (a + BitVec.ofNat 64 (8 * j)) 8 = (v frameRegs[j]!).setWidth 64 := by
  interval_cases j <;>
  · simp only [saved, Nat.reduceMul]
    simp (disch := no_recover bv_omega) only [read_write8_eq, read_write8_far]
    try rfl

/-! ## Loading the constants and the data block -/

/-- What follows the stores: the constants and the data block loaded, the
accumulator cleared, the lengths block in `v31`, and `x2` compared with 128. -/
def loadAll : List Ins :=
  [.vg (.adrSym .x11 constsName),
   .ld1 4 .b16 .v24 .x11 false,
   .ld1 3 .b16 .v28 .x5 false,
   .vg (.movz .x .x15 1 0),
   .vg (.movz .x .x8 0 0),
   .vg (.movz .x .x9 0 0),
   .vg (.movz .x .x10 0 0),
   vop (.ins .d2 .v31 0 .x4),
   vop (.ins .d2 .v31 1 .x2),
   .cmpImm .x2 128]

theorem prologue_eq : saveD ++ loadAll =
    [.stpDPre .v8 .v9 64, .stpD .v10 .v11 16, .stpD .v12 .v13 32, .stpD .v14 .v15 48,
     .vg (.adrSym .x11 constsName), .ld1 4 .b16 .v24 .x11 false, .ld1 3 .b16 .v28 .x5 false,
     .vg (.movz .x .x15 1 0), .vg (.movz .x .x8 0 0), .vg (.movz .x .x9 0 0), .vg (.movz .x .x10 0 0),
     vop (.ins .d2 .v31 0 .x4), vop (.ins .d2 .v31 1 .x2), .cmpImm .x2 128] := rfl

/-- The lengths block: `x4` in the low half, `x2` in the high. -/
theorem lens_toNat (v : BitVec 128) (a b : BitVec 64) :
    (setLane (setLane v 64 0 a) 64 1 b).toNat = a.toNat + 2 ^ 64 * b.toNat := by
  rw [← halves_toNat]
  have e0 : (setLane (setLane v 64 0 a) 64 1 b).extractLsb' 0 64 = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [setLane, Nat.reduceMul, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    simp [hi, show i < 128 by omega]
  have e1 : (setLane (setLane v 64 0 a) 64 1 b).extractLsb' 64 64 = b := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [setLane, Nat.reduceMul, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
      BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    simp [hi, show i < 128 by omega, show 64 + i < 128 by omega, show ¬ (64 + i < 64) by omega]
  rw [e0, e1]

set_option maxRecDepth 8000 in
theorem loadAll_ok (s : S) (x : List chacha20.Word) (hx : x = dataState s.vg.mem (s.vg.gpr .x5))
    (hk : ConstsAt s.vg.mem (s.vg.syms constsName))
    (hkr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms constsName) 64)
    (hd : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x5) 48) (h2 : (s.vg.gpr .x2).toNat < 2 ^ 63) :
    ∃ s' t, execBlock I loadAll s = some (s', t) ∧ Rows s' .v24 .v28 .v29 .v30 x ∧
      s'.vg.v .v25 = W 1 2 3 4 ∧ s'.vg.v .v26 = rot8Tbl ∧ s'.vg.v .v27 = clampW ∧
      (s'.vg.v .v31).toNat = (s.vg.gpr .x4).toNat + 2 ^ 64 * (s.vg.gpr .x2).toNat ∧
      s'.vg.gpr .x11 = s.vg.syms constsName ∧ s'.vg.gpr .x15 = 1#64 ∧ s'.vg.gpr .x8 = 0#64 ∧
      s'.vg.gpr .x9 = 0#64 ∧ s'.vg.gpr .x10 = 0#64 ∧ SubFlags s'.vg (s.vg.gpr .x2) 128 ∧
      s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31] [.x8, .x9, .x10, .x11, .x15] := by
  have k0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms constsName) 16 := inr hkr _ 0 16 (by simp) (by norm_num)
  have k1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms constsName + 16) 16 := inr hkr _ 16 16 rfl (by norm_num)
  have k2 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms constsName + 16 + 16) 16 :=
    inr hkr _ 32 16 (by bv_omega) (by norm_num)
  have k3 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms constsName + 16 + 16 + 16) 16 :=
    inr hkr _ 48 16 (by bv_omega) (by norm_num)
  have a0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x5) 16 := inr hd _ 0 16 (by simp) (by norm_num)
  have a1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x5 + 16) 16 := inr hd _ 16 16 rfl (by norm_num)
  have a2 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x5 + 16 + 16) 16 :=
    inr hd _ 32 16 (by bv_omega) (by norm_num)
  have r24 : s.vg.mem.read (s.vg.syms constsName) 16 = row x 0 := by
    have := hk.row 0 (by omega)
    rw [show s.vg.syms constsName + BitVec.ofNat 64 (16 * 0) = s.vg.syms constsName by simp] at this
    rw [this, hx]; rfl
  have r25 : s.vg.mem.read (s.vg.syms constsName + 16) 16 = W 1 2 3 4 := by
    rw [show s.vg.syms constsName + 16 = s.vg.syms constsName + BitVec.ofNat 64 (16 * 1) from rfl,
      hk.row 1 (by omega)]; rfl
  have r26 : s.vg.mem.read (s.vg.syms constsName + 16 + 16) 16 = rot8Tbl := by
    rw [show s.vg.syms constsName + 16 + 16 = s.vg.syms constsName + BitVec.ofNat 64 (16 * 2) by bv_omega,
      hk.row 2 (by omega)]; rfl
  have r27 : s.vg.mem.read (s.vg.syms constsName + 16 + 16 + 16) 16 = clampW := by
    rw [show s.vg.syms constsName + 16 + 16 + 16 = s.vg.syms constsName + BitVec.ofNat 64 (16 * 3) by bv_omega,
      hk.row 3 (by omega)]; rfl
  have r28 : s.vg.mem.read (s.vg.gpr .x5) 16 = row x 1 := by
    have := read_row s.vg.mem (s.vg.gpr .x5) 0 (by omega)
    rw [show s.vg.gpr .x5 + BitVec.ofNat 64 (16 * 0) = s.vg.gpr .x5 by simp] at this
    rw [hx]; exact this
  have r29 : s.vg.mem.read (s.vg.gpr .x5 + 16) 16 = row x 2 := by
    have := read_row s.vg.mem (s.vg.gpr .x5) 1 (by omega)
    rw [show s.vg.gpr .x5 + BitVec.ofNat 64 (16 * 1) = s.vg.gpr .x5 + 16 from rfl] at this
    rw [hx]; exact this
  have r30 : s.vg.mem.read (s.vg.gpr .x5 + 16 + 16) 16 = row x 3 := by
    have := read_row s.vg.mem (s.vg.gpr .x5) 2 (by omega)
    rw [show s.vg.gpr .x5 + BitVec.ofNat 64 (16 * 2) = s.vg.gpr .x5 + 16 + 16 by bv_omega] at this
    rw [hx]; exact this
  simp only [Rows]
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [loadAll, vop, Rind.AArch64.ldVecs, Rind.AArch64.advance, VReg.succ, Nat.reduceLeDiff,
      eq_self_iff_true, ite_true, k0, k1, k2, k3, a0, a1, a2, r24, r25, r26, r27, r28, r29, r30]
    rfl
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try a64_read
    case hp.refine_8 => exact lens_toNat _ _ _
    case hp.refine_14 => exact subFlags_flagsAdd _ _ _ (by norm_num) h2
    all_goals a64_out'

/-! ## Five blocks of state at once -/

/-- A word in each lane. -/
abbrev rep (w : chacha20.Word) : BitVec 128 := W w w w w

/-- One word of an `ld4r`. -/
theorem ldReps_succ (g : VG.AArch64.State) (a : Addr) (t : VReg) (k : Nat) (h : InRegions (g.rd ++ g.wr) a 4) :
    Rind.AArch64.ldReps g a t (k + 1) =
      Rind.AArch64.ldReps (g.setV t (rep ((g.mem.read a 4).setWidth 32))) (a + 4) t.succ k := by
  rw [Rind.AArch64.ldReps, load_of g h]
  rfl

/-- `ld4r` of four words from `a` into the four registers from `t`. -/
theorem ldReps4 (g : VG.AArch64.State) (a : Addr) (t : VReg)
    (h0 : InRegions (g.rd ++ g.wr) a 4) (h1 : InRegions (g.rd ++ g.wr) (a + 4) 4)
    (h2 : InRegions (g.rd ++ g.wr) (a + 4 + 4) 4) (h3 : InRegions (g.rd ++ g.wr) (a + 4 + 4 + 4) 4) :
    Rind.AArch64.ldReps g a t 4 = some ((((g.setV t (rep ((g.mem.read a 4).setWidth 32))).setV t.succ
      (rep ((g.mem.read (a + 4) 4).setWidth 32))).setV t.succ.succ
      (rep ((g.mem.read (a + 4 + 4) 4).setWidth 32))).setV t.succ.succ.succ
      (rep ((g.mem.read (a + 4 + 4 + 4) 4).setWidth 32))) := by
  rw [ldReps_succ _ _ _ _ h0, ldReps_succ _ _ _ _ (by simpa only [rd_setV, wr_setV] using h1),
    ldReps_succ _ _ _ _ (by simpa only [rd_setV, wr_setV] using h2),
    ldReps_succ _ _ _ _ (by simpa only [rd_setV, wr_setV] using h3)]
  rfl

/-- The four words at `a`, from word `4 i` of `ws`'s bytes, as `ld4r` leaves them. -/
theorem quad_words (m : Mem) (b : Addr) (ws : List chacha20.Word) (n : Nat) (hw : ws.length = n)
    (h : bytesAt m b (4 * n) = ws.flatMap BitVec.toLEBytes) (a : Addr) (j : Nat) (hj : j + 4 ≤ n)
    (ha : a = b + BitVec.ofNat 64 (4 * j)) :
    (m.read a 4).setWidth 32 = ws[j]! ∧ (m.read (a + 4) 4).setWidth 32 = ws[j + 1]! ∧
      (m.read (a + 4 + 4) 4).setWidth 32 = ws[j + 2]! ∧ (m.read (a + 4 + 4 + 4) 4).setWidth 32 = ws[j + 3]! := by
  subst ha
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [read4w]
  · exact read4_of m b ws n hw h j (by omega)
  · rw [show b + BitVec.ofNat 64 (4 * j) + 4 = b + BitVec.ofNat 64 (4 * (j + 1)) by bv_omega]
    exact read4_of m b ws n hw h _ (by omega)
  · rw [show b + BitVec.ofNat 64 (4 * j) + 4 + 4 = b + BitVec.ofNat 64 (4 * (j + 2)) by bv_omega]
    exact read4_of m b ws n hw h _ (by omega)
  · rw [show b + BitVec.ofNat 64 (4 * j) + 4 + 4 + 4 = b + BitVec.ofNat 64 (4 * (j + 3)) by bv_omega]
    exact read4_of m b ws n hw h _ (by omega)

/-- The words of the state, from memory, as the heads' `ld4r`s read them. -/
structure Words (m : Mem) (k a : Addr) (x : List chacha20.Word) : Prop where
  c0 : (m.read k 4).setWidth 32 = x[0]!
  c1 : (m.read (k + 4) 4).setWidth 32 = x[1]!
  c2 : (m.read (k + 4 + 4) 4).setWidth 32 = x[2]!
  c3 : (m.read (k + 4 + 4 + 4) 4).setWidth 32 = x[3]!
  d0 : (m.read a 4).setWidth 32 = x[4]!
  d1 : (m.read (a + 4) 4).setWidth 32 = x[5]!
  d2 : (m.read (a + 4 + 4) 4).setWidth 32 = x[6]!
  d3 : (m.read (a + 4 + 4 + 4) 4).setWidth 32 = x[7]!
  d4 : (m.read (a + 16) 4).setWidth 32 = x[8]!
  d5 : (m.read (a + 16 + 4) 4).setWidth 32 = x[9]!
  d6 : (m.read (a + 16 + 4 + 4) 4).setWidth 32 = x[10]!
  d7 : (m.read (a + 16 + 4 + 4 + 4) 4).setWidth 32 = x[11]!
  d8 : (m.read (a + 16 + 16) 4).setWidth 32 = x[12]!
  d9 : (m.read (a + 16 + 16 + 4) 4).setWidth 32 = x[13]!
  d10 : (m.read (a + 16 + 16 + 4 + 4) 4).setWidth 32 = x[14]!
  d11 : (m.read (a + 16 + 16 + 4 + 4 + 4) 4).setWidth 32 = x[15]!

theorem words_of (m : Mem) (k a : Addr) (hk : ConstsAt m k) :
    Words m k a (dataState m a) := by
  have hc := quad_words m k consts 16 rfl hk k 0 (by omega) (by simp)
  have hw := bytesAt_wordsAt m a 12
  have e0 := quad_words m a (wordsAt m a 12) 12 (wordsAt_length _ _ _) hw a 0 (by omega) (by simp)
  have e1 := quad_words m a (wordsAt m a 12) 12 (wordsAt_length _ _ _) hw (a + 16) 4 (by omega) rfl
  have e2 := quad_words m a (wordsAt m a 12) 12 (wordsAt_length _ _ _) hw (a + 16 + 16) 8 (by omega)
    (by bv_omega)
  have s : ∀ i, (dataState m a)[i + 4]! = (wordsAt m a 12)[i]! := fun i => by rw [dataState, sigma_append]
  obtain ⟨c0, c1, c2, c3⟩ := hc
  obtain ⟨d0, d1, d2, d3⟩ := e0
  obtain ⟨d4, d5, d6, d7⟩ := e1
  obtain ⟨d8, d9, d10, d11⟩ := e2
  simp only [Nat.reduceAdd] at c1 c2 c3 d1 d2 d3 d5 d6 d7 d9 d10 d11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c0]; exact (dataState_sigma m a 0 (by omega)).symm
  · rw [c1]; exact (dataState_sigma m a 1 (by omega)).symm
  · rw [c2]; exact (dataState_sigma m a 2 (by omega)).symm
  · rw [c3]; exact (dataState_sigma m a 3 (by omega)).symm
  · rw [d0]; exact (s 0).symm
  · rw [d1]; exact (s 1).symm
  · rw [d2]; exact (s 2).symm
  · rw [d3]; exact (s 3).symm
  · rw [d4]; exact (s 4).symm
  · rw [d5]; exact (s 5).symm
  · rw [d6]; exact (s 6).symm
  · rw [d7]; exact (s 7).symm
  · rw [d8]; exact (s 8).symm
  · rw [d9]; exact (s 9).symm
  · rw [d10]; exact (s 10).symm
  · rw [d11]; exact (s 11).symm

/-- The 4-byte loads of the heads, readable. -/
structure HeadRegions (g : VG.AArch64.State) (k a : Addr) : Prop where
  c0 : InRegions (g.rd ++ g.wr) k 4
  c1 : InRegions (g.rd ++ g.wr) (k + 4) 4
  c2 : InRegions (g.rd ++ g.wr) (k + 4 + 4) 4
  c3 : InRegions (g.rd ++ g.wr) (k + 4 + 4 + 4) 4
  d0 : InRegions (g.rd ++ g.wr) a 4
  d1 : InRegions (g.rd ++ g.wr) (a + 4) 4
  d2 : InRegions (g.rd ++ g.wr) (a + 4 + 4) 4
  d3 : InRegions (g.rd ++ g.wr) (a + 4 + 4 + 4) 4
  d4 : InRegions (g.rd ++ g.wr) (a + 16) 4
  d5 : InRegions (g.rd ++ g.wr) (a + 16 + 4) 4
  d6 : InRegions (g.rd ++ g.wr) (a + 16 + 4 + 4) 4
  d7 : InRegions (g.rd ++ g.wr) (a + 16 + 4 + 4 + 4) 4
  d8 : InRegions (g.rd ++ g.wr) (a + 16 + 16) 4
  d9 : InRegions (g.rd ++ g.wr) (a + 16 + 16 + 4) 4
  d10 : InRegions (g.rd ++ g.wr) (a + 16 + 16 + 4 + 4) 4
  d11 : InRegions (g.rd ++ g.wr) (a + 16 + 16 + 4 + 4 + 4) 4

theorem headRegions_of (g : VG.AArch64.State) (k a : Addr) (hk : InRegions (g.rd ++ g.wr) k 64)
    (ha : InRegions (g.rd ++ g.wr) a 48) : HeadRegions g k a :=
  ⟨inr hk _ 0 4 (by simp) (by norm_num), inr hk _ 4 4 rfl (by norm_num),
   inr hk _ 8 4 (by bv_omega) (by norm_num), inr hk _ 12 4 (by bv_omega) (by norm_num),
   inr ha _ 0 4 (by simp) (by norm_num), inr ha _ 4 4 rfl (by norm_num),
   inr ha _ 8 4 (by bv_omega) (by norm_num), inr ha _ 12 4 (by bv_omega) (by norm_num),
   inr ha _ 16 4 rfl (by norm_num), inr ha _ 20 4 (by bv_omega) (by norm_num),
   inr ha _ 24 4 (by bv_omega) (by norm_num), inr ha _ 28 4 (by bv_omega) (by norm_num),
   inr ha _ 32 4 (by bv_omega) (by norm_num), inr ha _ 36 4 (by bv_omega) (by norm_num),
   inr ha _ 40 4 (by bv_omega) (by norm_num), inr ha _ 44 4 (by bv_omega) (by norm_num)⟩

/-- Seal's first five blocks' states, before the AAD: four from the next
counters in vertical lanes, and the counter itself, Poly1305's key, in rows. -/
def initHead : List Ins :=
  [.ld4r .v0 .x11 false,
   vop (.mov .v4 .v24),
   .ld4r .v5 .x5 true,
   vop (.mov .v9 .v28),
   .ld4r .v10 .x5 true,
   vop (.mov .v14 .v29),
   .ld4r .v15 .x5 false,
   vop (.add .s4 .v15 .v15 .v25),
   vop (.mov .v19 .v30),
   .vg (.subImm .x .x5 .x5 32),
   .vg (.movz .x .x6 10 0),
   .vg (.align 5)]

set_option maxRecDepth 8000 in
theorem initHead_ok (s : S) (x : List chacha20.Word) (hxl : x.length = 16)
    (hw : Words s.vg.mem (s.vg.gpr .x11) (s.vg.gpr .x5) x) (hr : HeadRegions s.vg (s.vg.gpr .x11) (s.vg.gpr .x5))
    (h : Rows s .v24 .v28 .v29 .v30 x) (h25 : s.vg.v .v25 = W 1 2 3 4) :
    ∃ s' t, execBlock I initHead s = some (s', t) ∧ Vert s' (bump x 1) (bump x 2) (bump x 3) (bump x 4) ∧
      Rows s' .v4 .v9 .v14 .v19 x ∧ s'.vg.gpr .x6 = 10#64 ∧ s'.vg.gpr .x5 = s.vg.gpr .x5 ∧
      s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
        .v17, .v18, .v19] [.x5, .x6] := by
  obtain ⟨c0, c1, c2, c3, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := hw
  obtain ⟨g0, g1, g2, g3, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hr
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [Vert, Rows, lanes]
  simp (disch := decide) only [row, Nat.reduceMul, Nat.reduceAdd, bump_get x hxl, Nat.reduceEqDiff, ↓reduceIte]
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3
  apply ex2_of_eq
  · rw [execBlock_acc]
    simp only [initHead]
    a64_run [vop, ldReps4, rep, VReg.succ, h0, h1, h2, h3, h25, add_W, c0, c1, c2, c3, d0, d1, d2, d3, d4, d5, d6, d7,
      d8, d9, d10, d11, g0, g1, g2, g3, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11]
    rfl
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    all_goals try a64_read
    case hp.refine_22 => bv_omega
    all_goals a64_out'

/-- Seal's main loop's five blocks' states, from the counters in `v25` on:
four in vertical lanes, the fifth in rows. -/
def mainHead : List Ins :=
  [.vg (.adrSym .x11 constsName),
   .ld4r .v0 .x11 false,
   vop (.mov .v4 .v24),
   .ld4r .v5 .x5 true,
   vop (.mov .v9 .v28),
   .ld4r .v10 .x5 true,
   vop (.mov .v14 .v29),
   .ld4r .v15 .x5 false,
   vop (.add .s4 .v15 .v15 .v25),
   vop (.mov .v19 .v30),
   vop (.logic .eor .v20 .v20 .v20),
   vop (.not .v21 .v20),
   vop (.sub .s4 .v21 .v25 .v21),
   vop (.ext .v20 .v21 .v20 12),
   vop (.add .s4 .v19 .v19 .v20),
   .vg (.subImm .x .x5 .x5 32),
   .vg (.align 5)]

set_option maxRecDepth 8000 in
theorem mainHead_ok (s : S) (x : List chacha20.Word) (hxl : x.length = 16) (n : Nat)
    (hw : Words s.vg.mem (s.vg.syms constsName) (s.vg.gpr .x5) x)
    (hr : HeadRegions s.vg (s.vg.syms constsName) (s.vg.gpr .x5))
    (h : Rows s .v24 .v28 .v29 .v30 x) (h25 : s.vg.v .v25 = ctrs n) :
    ∃ s' t, execBlock I mainHead s = some (s', t) ∧
      Vert s' (bump x n) (bump x (n + 1)) (bump x (n + 2)) (bump x (n + 3)) ∧
      Rows s' .v4 .v9 .v14 .v19 (bump x (n + 4)) ∧ s'.vg.gpr .x5 = s.vg.gpr .x5 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16,
        .v17, .v18, .v19, .v20, .v21] [.x5, .x11] := by
  obtain ⟨c0, c1, c2, c3, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := hw
  obtain ⟨g0, g1, g2, g3, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hr
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [ctrs] at h25
  simp only [Vert, Rows, lanes]
  simp (disch := decide) only [row, Nat.reduceMul, Nat.reduceAdd, bump_get x hxl, Nat.reduceEqDiff, ↓reduceIte]
  simp only [row, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3
  apply ex2_of_eq
  · rw [execBlock_acc]
    simp only [mainHead]
    a64_run [vop, ldReps4, rep, VReg.succ, h0, h1, h2, h3, h25, add_W, sub_W, not_W, BitVec.xor_self, zero_W',
      ext12g_W, c0, c1, c2, c3, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, g0, g1, g2, g3, e0, e1, e2, e3,
      e4, e5, e6, e7, e8, e9, e10, e11]
    rfl
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals try a64_read
    all_goals try (simp only [counter5, add_zero32]; done)
    case hp.refine_21 => bv_omega
    all_goals a64_out'

/-! ## Storing the key stream XOR the input -/

theorem vr0 : vr 0 = .v0 := rfl
theorem vr1 : vr 1 = .v1 := rfl
theorem vr2 : vr 2 = .v2 := rfl
theorem vr3 : vr 3 = .v3 := rfl
theorem vr4 : vr 4 = .v4 := rfl
theorem vr5 : vr 5 = .v5 := rfl
theorem vr6 : vr 6 = .v6 := rfl
theorem vr7 : vr 7 = .v7 := rfl
theorem vr8 : vr 8 = .v8 := rfl
theorem vr9 : vr 9 = .v9 := rfl
theorem vr10 : vr 10 = .v10 := rfl
theorem vr11 : vr 11 = .v11 := rfl
theorem vr12 : vr 12 = .v12 := rfl
theorem vr13 : vr 13 = .v13 := rfl
theorem vr14 : vr 14 = .v14 := rfl
theorem vr15 : vr 15 = .v15 := rfl
theorem vr16 : vr 16 = .v16 := rfl
theorem vr17 : vr 17 = .v17 := rfl
theorem vr18 : vr 18 = .v18 := rfl
theorem vr19 : vr 19 = .v19 := rfl

/-- `g'` has `g`'s flags. -/
structure SameFlags (g g' : VG.AArch64.State) : Prop where
  nf : g'.nf = g.nf
  zf : g'.zf = g.zf
  vf : g'.vf = g.vf
  c : g'.c = g.c

theorem SameFlags.refl (g : VG.AArch64.State) : SameFlags g g := ⟨rfl, rfl, rfl, rfl⟩

theorem SameFlags.trans {g g' g'' : VG.AArch64.State} (h : SameFlags g g') (h' : SameFlags g' g'') :
    SameFlags g g'' :=
  ⟨h'.nf.trans h.nf, h'.zf.trans h.zf, h'.vf.trans h.vf, h'.c.trans h.c⟩

theorem SubFlags.move {g g' : VG.AArch64.State} {a : BitVec 64} {imm : Nat} (h : SubFlags g a imm)
    (f : SameFlags g g') : SubFlags g' a imm :=
  ⟨f.nf.trans h.nf, f.vf.trans h.vf, f.zf.trans h.zf, f.c.trans h.c⟩

/-- 64 bytes loaded from `x1`, XORed with a block's rows in `r0` to `r3`, and stored at `x0`. -/
def xs64 (r0 r1 r2 r3 : VReg) : List Ins :=
  [.ld1 4 .b16 .v20 .x1 true,
   vop (.logic .eor .v20 .v20 r0),
   vop (.logic .eor .v21 .v21 r1),
   vop (.logic .eor .v22 .v22 r2),
   vop (.logic .eor .v23 .v23 r3),
   .st1 4 .b16 .v20 .x0 true]

theorem xs64_raw (s : S) (i : Nat) (hi : i < 5)
    (h0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 16)
    (h1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1 + 16) 16)
    (h2 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1 + 16 + 16) 16)
    (h3 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1 + 16 + 16 + 16) 16)
    (w0 : InRegions s.vg.wr (s.vg.gpr .x0) 16) (w1 : InRegions s.vg.wr (s.vg.gpr .x0 + 16) 16)
    (w2 : InRegions s.vg.wr (s.vg.gpr .x0 + 16 + 16) 16)
    (w3 : InRegions s.vg.wr (s.vg.gpr .x0 + 16 + 16 + 16) 16) :
    ∃ s' t, execBlock I (xs64 (vr i) (vr (5 + i)) (vr (10 + i)) (vr (15 + i))) s = some (s', t) ∧
      s'.vg.mem = (((s.vg.mem.write (s.vg.gpr .x0) 16 (s.vg.mem.read (s.vg.gpr .x1) 16 ^^^ s.vg.v (vr i))).write
        (s.vg.gpr .x0 + 16) 16 (s.vg.mem.read (s.vg.gpr .x1 + 16) 16 ^^^ s.vg.v (vr (5 + i)))).write
        (s.vg.gpr .x0 + 16 + 16) 16 (s.vg.mem.read (s.vg.gpr .x1 + 16 + 16) 16 ^^^ s.vg.v (vr (10 + i)))).write
        (s.vg.gpr .x0 + 16 + 16 + 16) 16
          (s.vg.mem.read (s.vg.gpr .x1 + 16 + 16 + 16) 16 ^^^ s.vg.v (vr (15 + i))) ∧
      s'.vg.gpr .x0 = s.vg.gpr .x0 + 64#64 ∧ s'.vg.gpr .x1 = s.vg.gpr .x1 + 64#64 ∧
      s'.vg.nf = s.vg.nf ∧ s'.vg.zf = s.vg.zf ∧ s'.vg.vf = s.vg.vf ∧ s'.vg.c = s.vg.c ∧
      Frame s s' [.v20, .v21, .v22, .v23] [.x0, .x1] := by
  interval_cases i <;>
  · simp only [Nat.reduceAdd, vr0, vr1, vr2, vr3, vr4, vr5, vr6, vr7, vr8, vr9, vr10, vr11, vr12, vr13, vr14,
      vr15, vr16, vr17, vr18, vr19]
    apply ex2_of_eq
    · rw [execBlock_acc]
      a64_run [xs64, vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs, Rind.AArch64.advance, VReg.succ,
        Nat.reduceLeDiff, eq_self_iff_true, ite_true]
      rfl
    · a64_out

/-- `xs64` with block `i` of the five in registers, block `b` of the key
stream: the output's next 64 bytes stored. -/
theorem xs64_ok (c : Tc) (x : List chacha20.Word) (hx : x.length = 16) (N : Nat) (hks : c.ks = ksOf x N)
    (hkl : c.len ≤ c.ks.length) (hl : c.len < 2 ^ 62) (s : S) (i b : Nat) (hi : i < 5) (hb : b < N)
    (hj : 64 * b + 64 ≤ c.len)
    (hx0 : s.vg.gpr .x0 = c.buf + BitVec.ofNat 64 (64 * b))
    (hx1 : s.vg.gpr .x1 = c.buf + BitVec.ofNat 64 (64 * b))
    (hw : InRegions s.vg.wr c.buf c.len) (hm : MemOut s.vg.mem c.Mb c.buf (c.out.take (64 * b)))
    (hr : RowsAt s i (keyBlock (bump x (b + 1)))) :
    ∃ s' t, execBlock I (xs64 (vr i) (vr (5 + i)) (vr (10 + i)) (vr (15 + i))) s = some (s', t) ∧
      MemOut s'.vg.mem c.Mb c.buf (c.out.take (64 * b + 64)) ∧
      s'.vg.gpr .x0 = c.buf + BitVec.ofNat 64 (64 * b + 64) ∧
      s'.vg.gpr .x1 = c.buf + BitVec.ofNat 64 (64 * b + 64) ∧ SameFlags s.vg s'.vg ∧
      Frame s s' [.v20, .v21, .v22, .v23] [.x0, .x1] := by
  set j := 64 * b with hjdef
  set y := keyBlock (bump x (b + 1)) with hy
  have hlen := take_len c hkl
  have rg : ∀ k, k + 16 ≤ c.len → InRegions s.vg.wr (c.buf + BitVec.ofNat 64 k) 16 := fun k hk =>
    InRegions.sub hw k 16 hk
  obtain ⟨s', t, x', m', a0, a1, n', z', v', c', f'⟩ := xs64_raw s i hi
    (by rw [hx1]; exact inRegions_rw (rg j (by omega)))
    (by rw [hx1, add16]; exact inRegions_rw (rg _ (by omega)))
    (by rw [hx1, add16, add16]; exact inRegions_rw (rg _ (by omega)))
    (by rw [hx1, add16, add16, add16]; exact inRegions_rw (rg _ (by omega)))
    (by rw [hx0]; exact rg j (by omega)) (by rw [hx0, add16]; exact rg _ (by omega))
    (by rw [hx0, add16, add16]; exact rg _ (by omega)) (by rw [hx0, add16, add16, add16]; exact rg _ (by omega))
  obtain ⟨r0, r1, r2, r3⟩ := hr
  have k0 : (row y 0).toLEBytes = (c.ks.drop j).take 16 := by
    rw [hks, show j = 64 * b + 16 * 0 by omega, ksOf_chunk x hx N b 0 hb (by omega)]
  have k1 : (row y 1).toLEBytes = (c.ks.drop (j + 16)).take 16 := by
    rw [hks, show j + 16 = 64 * b + 16 * 1 by omega, ksOf_chunk x hx N b 1 hb (by omega)]
  have k2 : (row y 2).toLEBytes = (c.ks.drop (j + 16 + 16)).take 16 := by
    rw [hks, show j + 16 + 16 = 64 * b + 16 * 2 by omega, ksOf_chunk x hx N b 2 hb (by omega)]
  have k3 : (row y 3).toLEBytes = (c.ks.drop (j + 16 + 16 + 16)).take 16 := by
    rw [hks, show j + 16 + 16 + 16 = 64 * b + 16 * 3 by omega, ksOf_chunk x hx N b 3 hb (by omega)]
  have o0 := out_chunk c j (by omega) _ k0
  have o1 := out_chunk c (j + 16) (by omega) _ k1
  have o2 := out_chunk c (j + 16 + 16) (by omega) _ k2
  have o3 := out_chunk c (j + 16 + 16 + 16) (by omega) _ k3
  rw [hx0, hx1, add16, add16, add16, r0, r1, r2, r3,
    memOut_read hm j 16 (by rw [hlen j (by omega)]) (by omega),
    memOut_read hm (j + 16) 16 (by rw [hlen j (by omega)]; omega) (by omega),
    memOut_read hm (j + 16 + 16) 16 (by rw [hlen j (by omega)]; omega) (by omega),
    memOut_read hm (j + 16 + 16 + 16) 16 (by rw [hlen j (by omega)]; omega) (by omega)] at m'
  have w1 := memOut_write hm j 16 (hlen j (by omega))
    (c.Mb.read (c.buf + BitVec.ofNat 64 j) 16 ^^^ row y 0) (by omega)
  rw [o0, ← List.take_add] at w1
  have w2 := memOut_write w1 (j + 16) 16 (hlen _ (by omega))
    (c.Mb.read (c.buf + BitVec.ofNat 64 (j + 16)) 16 ^^^ row y 1) (by omega)
  rw [o1, ← List.take_add] at w2
  have w3 := memOut_write w2 (j + 16 + 16) 16 (hlen _ (by omega))
    (c.Mb.read (c.buf + BitVec.ofNat 64 (j + 16 + 16)) 16 ^^^ row y 2) (by omega)
  rw [o2, ← List.take_add] at w3
  have w4 := memOut_write w3 (j + 16 + 16 + 16) 16 (hlen _ (by omega))
    (c.Mb.read (c.buf + BitVec.ofNat 64 (j + 16 + 16 + 16)) 16 ^^^ row y 3) (by omega)
  rw [o3, ← List.take_add] at w4
  refine ⟨s', t, x', ?_, ?_, ?_, ⟨n', z', v', c'⟩, f'⟩
  · rw [m', show j + 64 = j + 16 + 16 + 16 + 16 by ring]; exact w4
  · rw [a0, hx0, add_ofNat]
  · rw [a1, hx1, add_ofNat]

end rind.aarch64.chacha20poly1305asm
