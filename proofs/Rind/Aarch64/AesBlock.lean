module
public import Rind.Aarch64.AesGcm8x192Ops
public import Rind.Aarch64.AsmRuns
public import Rind.Aarch64.Taint
public import Rind.Aes
public import RindIsa.AArch64.AesBlock
@[expose] public section

/-! The single-block AES and key schedule kernels, on the RindIsa programs checked against
the ELF objects. The functional proof includes the key loads, the last
round without MixColumns, and the final store. `AesSail` states each
routine's contract on Arm's Sail model. -/

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64.AesBlock rind.vale rind.aarch64.asm

namespace rind.aarch64.aesBlock

set_option maxRecDepth 16000

private def inverseByte (n : Nat) : Bool :=
  let b := BitVec.ofNat 8 n
  aesInvSbox b == invAffine (sboxTree (invAffine b)) &&
    aesMul 14 b == gfMul b 14 && aesMul 11 b == gfMul b 11 &&
    aesMul 13 b == gfMul b 13 && aesMul 9 b == gfMul b 9

private theorem inverse_checked : (List.range 256).all inverseByte = true := by decide +kernel

private theorem inverse_byte (b : BitVec 8) :
    aesInvSbox b = invSbox b ∧ aesMul 14 b = gfMul b 14 ∧ aesMul 11 b = gfMul b 11 ∧
    aesMul 13 b = gfMul b 13 ∧ aesMul 9 b = gfMul b 9 := by
  have h := List.all_eq_true.1 inverse_checked b.toNat (List.mem_range.2 b.isLt)
  simpa only [inverseByte, BitVec.ofNat_toNat, BitVec.setWidth_eq, Bool.and_eq_true, beq_iff_eq,
    invSbox_eq_invAffine, sbox_eq_tree, and_assoc] using h

theorem aesd_eq (x : BitVec 128) :
    aesMapBytes aesInvSbox (aesInvShiftRows x) = invSubBytes (invShiftRows x) := by
  simp only [aesMapBytes, aesInvShiftRows, invShiftRows, invSubBytes, gcm8x192.ofVBytes_eq,
    gcm8x192.vbyte_eq, (inverse_byte _).1]

theorem aesimc_eq (x : BitVec 128) : aesInvMixColumns x = invMixColumns x := by
  rw [invMixColumns_eq]
  simp only [aesInvMixColumns, aesMixWith, fips197InvMixColumns, gcm8x192.ofVBytes_eq,
    gcm8x192.vbyte_eq, (inverse_byte _).2.1, (inverse_byte _).2.2.1, (inverse_byte _).2.2.2.1,
    (inverse_byte _).2.2.2.2, Nat.mul_comm 4, Nat.add_comm _ (_ * 4)]

/-- The shared round expressions of the assembly and the Rust callers. -/
def last (dec : Bool) (x k : BitVec 128) : BitVec 128 :=
  if dec then invSubBytes (invShiftRows (x ^^^ k)) else shiftRows (subBytes (x ^^^ k))

def step (dec : Bool) (x k : BitVec 128) : BitVec 128 :=
  if dec then invMixColumns (last dec x k) else mixColumns (last dec x k)

def result (dec : Bool) (n : Nat) (x : BitVec 128) (rk : List (BitVec 128)) :=
  last dec ((rk.take (n - 1)).foldl (step dec) x) rk[n - 1]! ^^^ rk[n]!

private theorem single {s t : S} {i : Ins} (h : Rind.AArch64.exec i s = some t) : Runs [i] s t := by
  unfold Runs
  rw [execBlock_acc, execAcc_cons, h, execAcc_nil]
  exact ⟨_, rfl⟩

private def put (s : S) (r : VReg) (v : BitVec 128) : S := { s with vg := s.vg.setV r v }

private theorem load (s : S) (r : VReg) (p : Reg) (i : Nat) (hi : i < 4096) (v : BitVec 128)
    (h : s.vg.load (s.vg.gpr p + BitVec.ofNat 64 (16 * i)) 16 = some v) :
    Runs [.vg (.ldrq r p (16 * i))] s (put s r v) := by
  apply single
  simp only [Rind.AArch64.exec, VG.AArch64.exec, addr, Nat.mul_mod_right, true_and,
    ite_eq_left (show 16 * i < 4096 * 16 by omega), Option.bind_some, h, Option.map_some, put]

private theorem aes (dec : Bool) (s : S) :
    Runs [roundOp dec] s (put s .v0 (last dec (s.vg.v .v0) (s.vg.v .v1))) := by
  apply single
  cases dec <;> simp only [roundOp, last, Bool.false_eq_true, ↓reduceIte, Rind.AArch64.exec,
    VG.AArch64.exec, VOp.eval, Option.map_some, gcm8x192.aese_eq, aesd_eq, put]

private theorem full (dec : Bool) (s : S) :
    Runs [roundOp dec, mix dec] s
      (put (put s .v0 (last dec (s.vg.v .v0) (s.vg.v .v1))) .v0 (step dec (s.vg.v .v0) (s.vg.v .v1))) := by
  apply Runs.append (a := [roundOp dec]) (b := [mix dec]) (aes dec s)
  apply single
  cases dec <;> simp [mix, step, put, Rind.AArch64.exec, VG.AArch64.exec, VOp.eval,
    gcm8x192.aesMixColumns_eq, aesimc_eq]

private def regs (s : S) (v : VReg → BitVec 128) : S := { s with vg := { s.vg with v := v } }

/-- Every scheduled key is a permitted load at its byte offset from x1. -/
def Keys (s : S) (rk : List (BitVec 128)) : Prop :=
  ∀ i < rk.length, s.vg.load (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!

private theorem rounds (dec : Bool) (s : S) (rk : List (BitVec 128)) (hk : Keys s rk)
    (n : Nat) (hn : n ≤ rk.length) (hb : n < 4096) :
    ∃ v, Runs (middle dec n) s (regs s v) ∧
      v .v0 = (rk.take n).foldl (step dec) (s.vg.v .v0) := by
  induction n with
  | zero => exact ⟨s.vg.v, ⟨[], rfl⟩, rfl⟩
  | succ i ih =>
    obtain ⟨v, h, hv⟩ := ih (by omega) (by omega)
    have k := load (regs s v) .v1 .x1 i (by omega) rk[i]! (hk i (by omega))
    let t := put (regs s v) .v1 rk[i]!
    let u := put (put t .v0 (last dec (t.vg.v .v0) (t.vg.v .v1))) .v0 (step dec (t.vg.v .v0) (t.vg.v .v1))
    have a : Runs _ (regs s v) u := k.append (full dec t)
    rw [middle]
    rw [List.take_add_one, List.getElem?_eq_getElem (show i < rk.length by omega),
      List.foldl_append, ← hv]
    refine ⟨u.vg.v, h.append a, ?_⟩
    simp only [u, t, put, v_setV, regs, ↓reduceIte, Option.toList_some, List.foldl_cons, List.foldl_nil]
    rw [ite_eq_right (by decide : VReg.v0 ≠ VReg.v1), getElem!_pos rk i (by omega)]

private theorem storeResult (s : S) (r : Reg) (hw : InRegions s.vg.wr (s.vg.gpr r) 16) :
    Runs [.vg (.strq .v0 r 0)] s
      { s with vg := setMem s.vg (s.vg.mem.write (s.vg.gpr r) 16 (s.vg.v .v0)) } := by
  apply single
  simp [Rind.AArch64.exec, VG.AArch64.exec, addr, store_of _ hw]

set_option maxHeartbeats 1200000 in
/-- The input and schedule may be arbitrary. Only the output block is
written, even when decryption reads and writes the same address. -/
theorem correct (dec : Bool) (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (s : S) (x : BitVec 128) (rk : List (BitVec 128)) (hl : rk.length = n + 1)
    (hx : s.vg.load (s.vg.gpr .x0) 16 = some x) (hk : Keys s rk)
    (hw : InRegions s.vg.wr (s.vg.gpr (dest dec)) 16) :
    ∃ t tr, Exec I (prog dec n) s tr t ∧
      t.vg.mem = s.vg.mem.write (s.vg.gpr (dest dec)) 16 (result dec n x rk) := by
  have h := load s .v0 .x0 0 (by decide) x (by simpa using hx)
  obtain ⟨v, hm, hv⟩ := rounds dec (put s .v0 x) rk hk (n - 1) (by omega) (by omega)
  let a := regs (put s .v0 x) v
  have k := load a .v1 .x1 (n - 1) (by omega) rk[n - 1]! (hk _ (by omega))
  let b := put a .v1 rk[n - 1]!
  have e := aes dec b
  let c := put b .v0 (last dec (b.vg.v .v0) (b.vg.v .v1))
  have j := load c .v1 .x1 n (by omega) rk[n]! (hk n (by omega))
  let d := put c .v1 rk[n]!
  let y := d.vg.v .v0 ^^^ d.vg.v .v1
  have hx' : y = result dec n x rk := by
    change last dec (v .v0) rk[n - 1]! ^^^ rk[n]! = _
    rw [hv]; rfl
  have xor : Runs [.vg (.vop (.logic .eor .v0 .v0 .v1))] d (put d .v0 y) := single rfl
  let u := put d .v0 y
  have store := storeResult u (dest dec) hw
  obtain ⟨tr, ht⟩ := (h.append hm).append (k.append (e.append (j.append (xor.append store))))
  refine ⟨{ u with vg := setMem u.vg (u.vg.mem.write (u.vg.gpr (dest dec)) 16 (u.vg.v .v0)) },
    tr, Exec.block ht, ?_⟩
  rw [← hx']; rfl

open rind.aarch64.taint in
theorem constant_time (dec : Bool) (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    ConstantTime I (fun _ => True) (Agree [] ⟨if dec then 3 else 7, false⟩) (prog dec n) := by
  apply constantTime_of_check (a' := ⟨if dec then 3 else 7, false⟩)
  rcases hn with rfl | rfl | rfl <;> cases dec <;> decide +kernel

/-! In-place KeyExpansionEIC. First collect all keys in distinct registers,
then write the equivalent inverse schedule in decryption order. -/

private theorem slot_ne {i j : Nat} (hi : i < 15) (hj : j < i) : slot j ≠ slot i := by
  have idx : ∀ k : Fin 15, (slot k.val).index = 16 + k.val := by decide +kernel
  intro eq
  have h := congrArg VReg.index eq
  rw [show (slot j).index = 16 + j from idx ⟨j, by omega⟩,
    show (slot i).index = 16 + i from idx ⟨i, hi⟩] at h
  omega

private theorem prepared (s : S) (rk : List (BitVec 128)) (n : Nat) (hn : n < 15)
    (hk : ∀ i ≤ n, s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!)
    (count : Nat) (hc : count ≤ n + 1) :
    ∃ v, Runs (prepare n count) s (regs s v) ∧ ∀ j < count, v (slot j) = invKey rk n j := by
  induction count with
  | zero => exact ⟨s.vg.v, ⟨[], rfl⟩, by simp⟩
  | succ i ih =>
    obtain ⟨v, run, hv⟩ := ih (by omega)
    have read := load (regs s v) (slot i) .x0 (n - i) (by omega) rk[n - i]! (hk _ (by omega))
    let t := put (regs s v) (slot i) rk[n - i]!
    have keep (j : Nat) (hj : j < i) : t.vg.v (slot j) = invKey rk n j := by
      simp only [t, put, v_setV, ite_eq_right (slot_ne (by omega) hj), regs, hv j hj]
    rw [prepare]
    split
    · rename_i outer
      rw [List.append_nil]
      refine ⟨t.vg.v, run.append read, ?_⟩
      intro j hj
      by_cases h : j = i
      · subst j
        rcases outer with h | h <;> subst i <;> simp [t, put, invKey]
        rintro rfl; rfl
      · exact keep j (by omega)
    · rename_i inner
      have imc : Runs [.vg (.vop (.aesimc (slot i) (slot i)))] t
          (put t (slot i) (invMixColumns rk[n - i]!)) := by
        apply single
        simp [Rind.AArch64.exec, VG.AArch64.exec, VOp.eval, aesimc_eq, t, put]
      refine ⟨_, (run.append read).append imc, ?_⟩
      intro j hj
      by_cases h : j = i
      · subst j
        simp [invKey, show i ≠ 0 by omega, show i ≠ n by omega]
      · simp only [ite_eq_right (slot_ne (by omega) (show j < i by omega)), keep j (by omega)]

/-- The exact memory image after writing the first count round keys at p. -/
def writeKeys (m : Mem) (p : Addr) (keys : List (BitVec 128)) : Nat → Mem
  | 0 => m
  | i + 1 => (writeKeys m p keys i).write (p + BitVec.ofNat 64 (16 * i)) 16 keys[i]!

private theorem saved (s : S) (keys : List (BitVec 128)) (count : Nat) (hc : count ≤ 15)
    (hv : ∀ i < count, s.vg.v (slot i) = keys[i]!)
    (hw : ∀ i < count, InRegions s.vg.wr (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16) :
    Runs (save count) s
      { s with vg := setMem s.vg (writeKeys s.vg.mem (s.vg.gpr .x0) keys count) } := by
  induction count with
  | zero => exact ⟨[], rfl⟩
  | succ i ih =>
    rw [save]
    apply Runs.append (ih (by omega) (fun j hj => hv j (by omega)) (fun j hj => hw j (by omega)))
    apply single
    simp only [Rind.AArch64.exec, VG.AArch64.exec, addr, Nat.mul_mod_right, true_and,
      ite_eq_left (show 16 * i < 4096 * 16 by omega), Option.bind_some, gpr_setMem, v_setMem,
      hv i (by omega), VG.AArch64.State.store, wr_setMem, ite_eq_left (hw i (by omega)), writeKeys]
    rfl

/-- Every input schedule is converted in place, including both outer keys.
No other memory or general-purpose register changes. -/
theorem invert_correct (alg : Algorithm) (s : S) (rk : List (BitVec 128))
    (hk : ∀ i ≤ nr alg, s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!)
    (hw : ∀ i ≤ nr alg, InRegions s.vg.wr (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16) :
    ∃ t tr, Exec I (invert (nr alg)) s tr t ∧ t.vg.gpr = s.vg.gpr ∧
      t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x0) (eqInvRoundKeys alg rk).reverse (nr alg + 1) := by
  have hn : nr alg < 15 := by cases alg <;> decide
  obtain ⟨v, run, hv⟩ := prepared s rk _ hn hk (nr alg + 1) le_rfl
  let keys := (List.range (nr alg + 1)).map fun i => v (slot i)
  have hkeys (i : Nat) (hi : i < nr alg + 1) : keys[i]! = v (slot i) := by
    rw [getElem!_pos keys i (by simp [keys, hi])]
    simp [keys]
  have he := invKeys_reverse alg rk keys (by simp [keys]) (fun i hi => (hkeys i hi).trans (hv i hi))
  obtain ⟨tr, ht⟩ := run.append (saved (regs s v) keys (nr alg + 1) (by omega)
    (fun i hi => (hkeys i hi).symm) (fun i hi => hw i (by omega)))
  rw [← he, List.reverse_reverse]
  exact ⟨_, tr, Exec.block ht, rfl, rfl⟩

open rind.aarch64.taint in
theorem invert_constant_time (alg : Algorithm) :
    ConstantTime I (fun _ => True) (Agree [] ⟨1, false⟩) (invert (nr alg)) := by
  apply constantTime_of_check (a' := ⟨1, false⟩)
  cases alg <;> decide +kernel

/-! AES-128 KeyExpansion (FIPS 197 §5.2). -/

open rind.simd

private def shuffle : BitVec 128 := ofLanes32 fun _ => 0x0c0f0e0d

private theorem rotate (x : BitVec 128) :
    (ofVBytes fun i => if (vbyte shuffle i).toNat < 16 then vbyte x (vbyte shuffle i).toNat else 0) =
      ofLanes32 fun _ => rotWord (lane32 x 3) := by
  apply eq_of_byte_eq
  intro i hi
  interval_cases i <;>
    simp (config := { decide := true }) [gcm8x192.byte_ofVBytes, gcm8x192.vbyte_eq, shuffle,
      byte_ofLanes32, wbyte_rotWord, wbyte_lane32] <;> rfl

private theorem prefix_shift (x : BitVec 128) :
    ((x ++ (0 : BitVec 128)) >>> 96).extractLsb' 0 128 = x <<< 32 ∧
    ((x ++ (0 : BitVec 128)) >>> 64).extractLsb' 0 128 = x <<< 64 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, Nat.zero_add] <;>
    interval_cases i <;> simp

private theorem update (x : BitVec 128) (w : BitVec 32) (i : Nat) (hi : i < 10) :
    let a := x ^^^ x <<< 32
    a ^^^ (ofLanes32 fun _ => (rc i).setWidth 32)
      ^^^ a <<< 64 ^^^ shiftRows (subBytes (ofLanes32 fun _ => rotWord w)) =
      nextKey x (subWord (rotWord w) ^^^ aesRcon i) := by
  have hrc : (rc i).setWidth 32 = aesRcon i := by interval_cases i <;> decide
  dsimp only
  rw [hrc, ← subBytes_shiftRows, subBytes_shiftRows_dup, ← nextKey_eq]
  have dup (w c : BitVec 32) :
      (ofLanes32 fun _ => w ^^^ c) = (ofLanes32 fun _ => w) ^^^ (ofLanes32 fun _ => c) := by
    apply eq_of_byte_eq
    intro j hj
    rw [byte_xor, byte_ofLanes32 _ hj, byte_ofLanes32 _ hj, byte_ofLanes32 _ hj, wbyte_xor]
  rw [dup, xorPrefix]
  have regroup (a b c d : BitVec 128) : a ^^^ b ^^^ c ^^^ d = a ^^^ c ^^^ (d ^^^ b) := by
    ac_rfl
  exact regroup _ _ _ _

private def Ready (s : S) (x : BitVec 128) (p : Addr) (m : Mem) (base : S) : Prop :=
  s.vg.v .v0 = x ∧ s.vg.v .v1 = shuffle ∧ s.vg.v .v2 = 0 ∧
  s.vg.gpr .x1 = p ∧ s.vg.mem = m ∧ s.vg.wr = base.vg.wr

set_option maxHeartbeats 1000000 in
private theorem advance (s : S) (x : BitVec 128) (p : Addr) (m : Mem) (base : S)
    (h : Ready s x p m base) (i : Nat) (hi : i < 10) :
    ∃ t, execBlock I (firstFour .v0 i) s = some (t, []) ∧
      Ready t (nextKey x (subWord (rotWord (lane32 x 3)) ^^^ aesRcon i)) p m base := by
  obtain ⟨h0, h1, h2, hp, hm, hw⟩ := h
  apply ex_of_eq
  · rw [execBlock_acc, firstFour]
    a64_run [h0, h1, h2, rotate,
      show ∀ x : BitVec 128, x ^^^ (0 : BitVec 128) = x from fun x => BitVec.xor_zero,
      gcm8x192.aese_eq, (prefix_shift _).1,
      (prefix_shift _).2, BitVec.shiftLeft_zero, BitVec.setWidth_setWidth_of_le]
    rfl
  · rfl
  · exact ⟨update x (lane32 x 3) i hi, h1, h2, hp, hm, hw⟩

private theorem emit (s : S) (kw : List (BitVec 32)) (i : Nat) (hi : i ≤ 10)
    (hw : InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16)
    (t : S) (h : Ready t (roundKey .AES_128 kw i) (s.vg.gpr .x1)
      (writeKeys s.vg.mem (s.vg.gpr .x1) (keyToRoundKeys .AES_128 kw) i) s) :
    ∃ u, Runs (emitKey i) t u ∧ Ready u (roundKey .AES_128 kw i) (s.vg.gpr .x1)
      (writeKeys s.vg.mem (s.vg.gpr .x1) (keyToRoundKeys .AES_128 kw) (i + 1)) s := by
  obtain ⟨h0, h1, h2, hp, hm, hw'⟩ := h
  let a := s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)
  refine ⟨{ t with vg := setMem t.vg (t.vg.mem.write a 16 (t.vg.v .v0)) },
    single ?_, h0, h1, h2, hp, ?_, hw'⟩
  · simp only [Rind.AArch64.exec, VG.AArch64.exec, addr, Nat.mul_mod_right, true_and,
      ite_eq_left (show 16 * i < 4096 * 16 by omega), Option.bind_some, hp]
    rw [store_of t.vg (show InRegions t.vg.wr a 16 by rw [hw']; exact hw)]
    rfl
  · have hk : (keyToRoundKeys .AES_128 kw)[i]! = roundKey .AES_128 kw i := by
      rw [keyToRoundKeys_eq, getElem!_pos _ _ (by simp [nr]; omega)]
      simp
    simp only [mem_setMem, hm, h0, writeKeys, hk, a]

private theorem expanded (s : S) (kw : List (BitVec 32))
    (hx : s.vg.load (s.vg.gpr .x0) 16 = some (roundKey .AES_128 kw 0))
    (hw : ∀ i ≤ 10, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16)
    (i : Nat) (hi : i ≤ 10) :
    ∃ t, Runs (expand128 i) s t ∧ Ready t (roundKey .AES_128 kw i) (s.vg.gpr .x1)
      (writeKeys s.vg.mem (s.vg.gpr .x1) (keyToRoundKeys .AES_128 kw) (i + 1)) s := by
  induction i with
  | zero =>
    have init : ∃ t, execBlock I init128 s = some (t, [.addr (s.vg.gpr .x0)]) ∧
        Ready t (roundKey .AES_128 kw 0) (s.vg.gpr .x1) s.vg.mem s := by
      apply ex_of_eq
      · rw [execBlock_acc, init128]
        a64_run [addr, hx, BitVec.add_zero, VG.AArch64.State.read]
        rfl
      · rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨t, run, h⟩ := init
    obtain ⟨u, st, hu⟩ := emit s kw 0 (by decide) (hw 0 (by decide)) t h
    rw [expand128]
    exact ⟨u, Runs.append ⟨_, run⟩ st, hu⟩
  | succ j ih =>
    obtain ⟨t, run, h⟩ := ih (by omega)
    obtain ⟨u, step, hu⟩ := advance t _ _ _ _ h j (by omega)
    have eq : nextKey (roundKey .AES_128 kw j)
        (subWord (rotWord (lane32 (roundKey .AES_128 kw j) 3)) ^^^ aesRcon j) =
        roundKey .AES_128 kw (j + 1) := by
      rw [roundKey128_succ]
      simp only [roundKey, (lane32_mkfour _ _ _ _).2.2.2]
    rw [eq] at hu
    obtain ⟨v, st, hv⟩ := emit s kw (j + 1) hi (hw _ hi) u hu
    rw [expand128]
    exact ⟨v, (run.append ⟨[], step⟩).append st, hv⟩

/-- The kernel writes all eleven FIPS 197 keys, leaving all other memory intact. -/
theorem expand_correct (s : S) (key : List (BitVec 8)) (hl : key.length = 16)
    (hx : s.vg.load (s.vg.gpr .x0) 16 = some (leBytesToQuad32 key))
    (hw : ∀ i ≤ 10, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16) :
    ∃ t tr, Exec I schedule128 s tr t ∧
      t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x1) (keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE key)) 11 := by
  let kw := seqNat8ToSeqNat32LE key
  have h0 : leBytesToQuad32 key = roundKey .AES_128 kw 0 := by
    simp only [roundKey, keyWord_key .AES_128 kw (show 0 < 4 by decide),
      keyWord_key .AES_128 kw (show 1 < 4 by decide), keyWord_key .AES_128 kw (show 2 < 4 by decide),
      keyWord_key .AES_128 kw (show 3 < 4 by decide), Nat.mul_zero, Nat.zero_add]
    exact load_eq_mkfour _ hl
  rw [h0] at hx
  obtain ⟨t, ⟨tr, run⟩, _, _, _, _, hm, _⟩ := expanded s kw hx hw 10 le_rfl
  exact ⟨t, tr, Exec.block run, hm⟩

open rind.aarch64.taint in
theorem expand_constant_time :
    ConstantTime I (fun _ => True) (Agree [] ⟨3, false⟩) schedule128 := by
  apply constantTime_of_check (a' := ⟨7, false⟩)
  decide +kernel

/-! AES-192 and AES-256. The first four words use the same prefix XOR
as AES-128, with RotWord drawn from v6. Only its low two words are live
for AES-192. Track the exact memory image after each complete key. -/

private def shuffle192 : BitVec 128 := ofLanes32 fun _ => 0x04070605

private theorem rotate192 (x : BitVec 128) :
    (ofVBytes fun i => if (vbyte shuffle192 i).toNat < 16 then vbyte x (vbyte shuffle192 i).toNat else 0) =
      ofLanes32 fun _ => rotWord (lane32 x 1) := by
  apply eq_of_byte_eq
  intro i hi
  interval_cases i <;>
    simp (config := { decide := true }) [gcm8x192.byte_ofVBytes, gcm8x192.vbyte_eq, shuffle192,
      byte_ofLanes32, wbyte_rotWord, wbyte_lane32] <;> rfl

private def Wide (base s : S) (mask a b : BitVec 128) (m : Mem) : Prop :=
  s.vg.v .v0 = a ∧ s.vg.v .v6 = b ∧ s.vg.v .v1 = mask ∧ s.vg.v .v2 = 0 ∧
  s.vg.gpr .x1 = base.vg.gpr .x1 ∧ s.vg.mem = m ∧ s.vg.wr = base.vg.wr

set_option maxHeartbeats 1000000 in
private theorem four {s t : S} {mask a b : BitVec 128} {m : Mem}
    (h : Wide s t mask a b m) (i : Nat) (hi : i < 10) (w : BitVec 32)
    (rot : (ofVBytes fun j => if (vbyte mask j).toNat < 16 then vbyte b (vbyte mask j).toNat else 0) =
      ofLanes32 fun _ => rotWord w) :
    ∃ u, Runs (firstFour .v6 i) t u ∧
      Wide s u mask (nextKey a (subWord (rotWord w) ^^^ aesRcon i)) b m := by
  obtain ⟨ha, hb, hm, hz, hp, hmem, hw⟩ := h
  apply runOf
  · rw [execBlock_acc, firstFour]
    a64_run [ha, hb, hm, hz, rot, show ∀ x : BitVec 128, x ^^^ (0 : BitVec 128) = x from fun x => BitVec.xor_zero,
      gcm8x192.aese_eq,
      (prefix_shift _).1, (prefix_shift _).2, BitVec.shiftLeft_zero, BitVec.setWidth_setWidth_of_le]
    rfl
  · exact ⟨update a w i hi, hb, hm, hz, hp, hmem, hw⟩

set_option maxHeartbeats 1000000 in
private theorem four256 {s t : S} {a b : BitVec 128} {m : Mem}
    (h : Wide s t shuffle a b m) :
    ∃ u, Runs lastFour t u ∧ Wide s u shuffle a (nextKey b (subWord (lane32 a 3))) m := by
  obtain ⟨ha, hb, hm, hz, hp, hmem, hw⟩ := h
  apply runOf
  · rw [execBlock_acc, lastFour]
    a64_run [ha, hb, hz, VArr.esize, show ∀ x : BitVec 128, x ^^^ (0 : BitVec 128) = x from fun x => BitVec.xor_zero,
      gcm8x192.aese_eq,
      (prefix_shift _).1, (prefix_shift _).2]
    rfl
  · simp only [Wide, v_setV, gpr_setV, mem_setV, wr_setV, reduceCtorEq, ↓reduceIte,
      ha, hm, hz, hp, hmem, hw, true_and, and_true]
    change xorPrefix b ^^^ shiftRows (subBytes (ofLanes32 fun _ => lane32 a 3)) = _
    rw [← subBytes_shiftRows, subBytes_shiftRows_dup, nextKey_eq]

private theorem two192 {s t : S} {a b : BitVec 128} {m : Mem}
    (h : Wide s t shuffle192 a b m) :
    ∃ u, Runs lastTwo t u ∧ Wide s u shuffle192 a
      (b ^^^ b <<< 32 ^^^ ofLanes32 fun _ => lane32 a 3) m := by
  obtain ⟨ha, hb, hm, hz, hp, hmem, hw⟩ := h
  apply runOf
  · rw [execBlock_acc, lastTwo]
    a64_run [ha, hb, hz, VArr.esize, (prefix_shift _).1]
    rfl
  · exact ⟨ha, rfl, hm, hz, hp, hmem, hw⟩

private def image (s : S) (alg : Algorithm) (kw : List (BitVec 32)) (i : Nat) :=
  writeKeys s.vg.mem (s.vg.gpr .x1) (keyToRoundKeys alg kw) i

private theorem image_step (s : S) (alg : Algorithm) (kw : List (BitVec 32)) (i : Nat) (hi : i ≤ nr alg) :
    image s alg kw (i + 1) = (image s alg kw i).write
      (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16 (roundKey alg kw i) := by
  unfold image
  rw [writeKeys, keyToRoundKeys_eq, getElem!_range_map _ (by omega)]

private def Space (s : S) (alg : Algorithm) :=
  ∀ i ≤ nr alg, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16

private theorem saveOne {s t : S} {mask a b : BitVec 128} {alg : Algorithm}
    {kw : List (BitVec 32)} {i : Nat}
    (h : Wide s t mask a b (image s alg kw i)) (hw : Space s alg) (hi : i ≤ nr alg)
    (r : VReg) (hr : t.vg.v r = roundKey alg kw i) :
    ∃ u, Runs [.vg (.strq r .x1 (16 * i))] t u ∧ Wide s u mask a b (image s alg kw (i + 1)) := by
  obtain ⟨ha, hb, hm, hz, hp, hmem, hwr⟩ := h
  have bound : nr alg ≤ 14 := by cases alg <;> decide
  have w := hw i hi
  rw [← hwr] at w
  refine ⟨{ t with vg := setMem t.vg (t.vg.mem.write (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i))
    16 (t.vg.v r)) }, single ?_, ha, hb, hm, hz, hp, ?_, hwr⟩
  · simp only [Rind.AArch64.exec, VG.AArch64.exec, addr, Nat.mul_mod_right, true_and,
      ite_eq_left (show 16 * i < 4096 * 16 by omega), Option.bind_some, hp, store_of t.vg w]
    rfl
  · rw [image_step s alg kw i hi, mem_setMem, hr, hmem]

private theorem savePair {s t : S} {kw : List (BitVec 32)} {i : Nat}
    (h : Wide s t shuffle (roundKey .AES_256 kw i) (roundKey .AES_256 kw (i + 1))
      (image s .AES_256 kw i)) (hw : Space s .AES_256) (hi : i < 14) :
    ∃ u, Runs (pairKeys i) t u ∧ Wide s u shuffle (roundKey .AES_256 kw i)
      (roundKey .AES_256 kw (i + 1)) (image s .AES_256 kw (i + 2)) := by
  obtain ⟨ha, hb, hm, hz, hp, hmem, hwr⟩ := h
  have w := hw i (by show i ≤ 14; omega)
  have w' := hw (i + 1) (by show i + 1 ≤ 14; omega)
  rw [← hwr] at w w'
  have off : (Fin.ofNat 64 i).val = i := Nat.mod_eq_of_lt (by omega)
  have add : s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 =
      s.vg.gpr .x1 + BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  apply runOf
  · rw [execBlock_acc, pairKeys]
    a64_run [off, hp, Rind.AArch64.stQ, add, store_of t.vg w,
      store_of (setMem t.vg _) (show InRegions (setMem t.vg _).wr _ 16 from w')]
    rfl
  · refine ⟨ha, hb, hm, hz, hp, ?_, hwr⟩
    rw [image_step _ _ _ (i + 1) (by show i + 1 ≤ 14; omega),
      image_step _ _ _ i (by show i ≤ 14; omega)]
    simp only [mem_setMem, hmem, ha, hb]

private theorem loadAfterV (g : VG.AArch64.State) (r : VReg) (v : BitVec 128) (p : Addr) (n : Nat) :
    (g.setV r v).load p n = g.load p n := rfl

private theorem expanded256 (s : S) (kw : List (BitVec 32))
    (ha : s.vg.load (s.vg.gpr .x0) 16 = some (roundKey .AES_256 kw 0))
    (hb : s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 16) 16 = some (roundKey .AES_256 kw 1))
    (hw : Space s .AES_256) (i : Nat) (hi : i ≤ 6) :
    ∃ t, Runs (expand256 i) s t ∧ Wide s t shuffle (roundKey .AES_256 kw (2 * i))
      (roundKey .AES_256 kw (2 * i + 1)) (image s .AES_256 kw (2 * i + 2)) := by
  induction i with
  | zero =>
    have init : ∃ t, Runs init256 s t ∧ Wide s t shuffle (roundKey .AES_256 kw 0)
        (roundKey .AES_256 kw 1) (image s .AES_256 kw 0) := by
      apply runOf
      · rw [execBlock_acc, init256]
        a64_run [addr, loadAfterV, ha, hb, BitVec.add_zero, VG.AArch64.State.read]
        rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨t, run, h⟩ := init
    obtain ⟨u, st, hu⟩ := savePair h hw (by decide)
    exact ⟨u, run.append st, hu⟩
  | succ j ih =>
    obtain ⟨t, run, h⟩ := ih (by omega)
    obtain ⟨u, r, hu⟩ := four h j (by omega) _ (rotate _)
    rw [← roundKey256_even] at hu
    obtain ⟨v, r', hv⟩ := four256 hu
    rw [← roundKey256_odd] at hv
    obtain ⟨w, st, hw'⟩ := savePair (i := 2 * j + 2) hv hw (by omega)
    rw [expand256, Nat.mul_succ]
    exact ⟨w, ((run.append r).append r').append st, hw'⟩

private theorem loadRaw (alg : Algorithm) (key : List (BitVec 8)) (q : Nat)
    (hl : 16*q+16 ≤ key.length) (hq : 4*q+3 < nk alg) :
    leBytesToQuad32 (key.drop (16*q)) = roundKey alg (seqNat8ToSeqNat32LE key) q := by
  rw [load_words key _ q hl (by intro i _; simp [List.getElem!_eq_getElem?_getD]), roundKey,
    keyWord_key alg _ (show 4*q < nk alg by omega),
    keyWord_key alg _ (show 4*q+1 < nk alg by omega),
    keyWord_key alg _ (show 4*q+2 < nk alg by omega), keyWord_key alg _ hq]

/-- AES-256 writes seven pairs and the last key, exactly 240 bytes. -/
theorem expand256_correct (s : S) (key : List (BitVec 8)) (hl : key.length = 32)
    (ha : s.vg.load (s.vg.gpr .x0) 16 = some (leBytesToQuad32 key))
    (hb : s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 16) 16 = some (leBytesToQuad32 (key.drop 16)))
    (hw : ∀ i ≤ 14, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16) :
    ∃ t tr, Exec I schedule256 s tr t ∧
      t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x1) (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE key)) 15 := by
  have h0 := loadRaw .AES_256 key 0 (by omega) (by decide)
  have h1 := loadRaw .AES_256 key 1 (by omega) (by decide)
  simp only [Nat.mul_zero, Nat.mul_one, List.drop_zero] at h0 h1
  rw [h0] at ha
  rw [h1] at hb
  obtain ⟨t, run, h⟩ := expanded256 s _ ha hb hw 6 le_rfl
  obtain ⟨u, r, hu⟩ := four h 6 (by decide) _ (rotate _)
  rw [← roundKey256_even] at hu
  obtain ⟨v, st, hv⟩ := saveOne hu hw (by decide) .v0 hu.1
  obtain ⟨tr, he⟩ := (run.append r).append st
  exact ⟨v, tr, Exec.block he, hv.2.2.2.2.2.1⟩

private def Tail (kw : List (BitVec 32)) (j : Nat) (b : BitVec 128) :=
  lane32 b 0 = keyWord .AES_192 kw (6 * j + 4) ∧ lane32 b 1 = keyWord .AES_192 kw (6 * j + 5)

private theorem head192 {s t : S} {kw : List (BitVec 32)} {j : Nat} {b : BitVec 128} {m : Mem}
    (h : Wide s t shuffle192 (key192 kw j) b m) (hb : Tail kw j b) (hj : j < 10) :
    ∃ u, Runs (firstFour .v6 j) t u ∧ Wide s u shuffle192 (key192 kw (j + 1)) b m := by
  obtain ⟨u, r, hu⟩ := four h j hj _ (rotate192 b)
  rw [hb.2, ← key192_succ] at hu
  exact ⟨u, r, hu⟩

private theorem tail192 {s t : S} {kw : List (BitVec 32)} {j : Nat} {b : BitVec 128} {m : Mem}
    (h : Wide s t shuffle192 (key192 kw (j + 1)) b m) (hb : Tail kw j b) :
    ∃ u b', Runs lastTwo t u ∧ Wide s u shuffle192 (key192 kw (j + 1)) b' m ∧ Tail kw (j + 1) b' := by
  obtain ⟨u, r, hu⟩ := two192 h
  exact ⟨u, _, r, hu, key192_b kw j b hb.1 hb.2⟩

private theorem pack {s t : S} {a b : BitVec 128} {kw : List (BitVec 32)} {i : Nat}
    (h : Wide s t shuffle192 a b (image s .AES_192 kw i)) (hw : Space s .AES_192) (hi : i ≤ 12)
    (op : VOp) (v : BitVec 128) (he : op.eval t.vg = some (.v7, v)) (hv : v = roundKey .AES_192 kw i) :
    ∃ u, Runs [.vg (.vop op), .vg (.strq .v7 .x1 (16 * i))] t u ∧
      Wide s u shuffle192 a b (image s .AES_192 kw (i + 1)) := by
  have run : Runs [.vg (.vop op)] t (put t .v7 v) := by
    apply single
    simp [Rind.AArch64.exec, VG.AArch64.exec, he, put]
  have h' : Wide s (put t .v7 v) shuffle192 a b (image s .AES_192 kw i) := by
    simpa [Wide, put] using h
  obtain ⟨u, r, hu⟩ := saveOne h' hw hi .v7 (by simpa [put] using hv)
  exact ⟨u, run.append r, hu⟩

private theorem zip_eq (a b : BitVec 128) :
    VPermOp.zip1.eval .d2 b a = lane64 a 0 ++ lane64 b 0 := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, ofVDwords, vdword, lane64]

private theorem groupRun {s t : S} {kw : List (BitVec 32)} {j : Nat} {b : BitVec 128}
    (h : Wide s t shuffle192 (key192 kw (2 * j)) b (image s .AES_192 kw (3 * j + 1)))
    (hb : Tail kw (2 * j) b) (hw : Space s .AES_192) (hj : j < 4) :
    ∃ u b', Runs (group192 j) t u ∧
      Wide s u shuffle192 (key192 kw (2 * j + 2)) b' (image s .AES_192 kw (3 * j + 4)) ∧
      Tail kw (2 * j + 1) b' := by
  obtain ⟨u, r1, hu⟩ := head192 h hb (by omega)
  obtain ⟨v, r2, hv⟩ := pack hu hw (by omega) (.perm .zip1 .d2 .v7 .v6 .v0)
    (lane64 (key192 kw (2 * j + 1)) 0 ++ lane64 b 0)
    (by simp only [VOp.eval, hu.1, hu.2.1, zip_eq])
    (by rw [zip_lo, hb.1, hb.2, roundKey192_odd1])
  obtain ⟨w, b', r3, hw', hb'⟩ := tail192 hv hb
  obtain ⟨x, r4, hx⟩ := pack hw' hw (by omega) (.ext .v7 .v0 .v6 8)
    (((b' ++ key192 kw (2 * j + 1)) >>> 64).setWidth 128)
    (by simp only [VOp.eval, hw'.1, hw'.2.1]; rfl)
    (by rw [ext_hi, hb'.1, hb'.2, roundKey192_odd2])
  obtain ⟨y, r5, hy⟩ := head192 hx hb' (by omega)
  obtain ⟨z, r6, hz⟩ := saveOne hy hw (by show 3 * j + 3 ≤ 12; omega) .v0
    (by rw [hy.1, roundKey192_even])
  exact ⟨z, b', ((((r1.append r2).append r3).append r4).append r5).append r6, hz, hb'⟩

private theorem initTail (kw : List (BitVec 32)) :
    Tail kw 0 (setLane 0 64 0 (kw[5]! ++ kw[4]!)) := by
  unfold Tail
  rw [keyWord_key .AES_192 _ (show 6*0 + 4 < 6 by decide), keyWord_key .AES_192 _ (show 6*0 + 5 < 6 by decide)]
  have low (x y : BitVec 32) :
      lane32 (setLane 0 64 0 (y ++ x)) 0 = x ∧ lane32 (setLane 0 64 0 (y ++ x)) 1 = y := by
    simp only [lane32, setLane]
    bv_decide
  exact low _ _

private theorem expanded192 (s : S) (kw : List (BitVec 32))
    (ha : s.vg.load (s.vg.gpr .x0) 16 = some (key192 kw 0))
    (hb : s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 16) 8 = some (kw[5]! ++ kw[4]!))
    (hw : Space s .AES_192) (i : Nat) (hi : i ≤ 3) :
    ∃ t b, Runs (expand192 i) s t ∧
      Wide s t shuffle192 (key192 kw (2 * i)) b (image s .AES_192 kw (3 * i + 1)) ∧ Tail kw (2 * i) b := by
  induction i with
  | zero =>
    have init : ∃ t, Runs init192 s t ∧ Wide s t shuffle192 (key192 kw 0)
        (setLane 0 64 0 (kw[5]! ++ kw[4]!)) (image s .AES_192 kw 0) := by
      apply runOf
      · rw [execBlock_acc, init192]
        a64_run [addr, Size.bytes, loadAfterV, ha, hb, BitVec.add_zero, VG.AArch64.State.read]
        rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨t, run, h⟩ := init
    obtain ⟨u, st, hu⟩ := saveOne h hw (by decide) .v0 h.1
    exact ⟨u, _, run.append st, hu, initTail kw⟩
  | succ j ih =>
    obtain ⟨t, b, run, h, hb⟩ := ih (by omega)
    obtain ⟨u, b', r, hu, hb'⟩ := groupRun h hb hw (by omega)
    obtain ⟨v, b'', r', hv, hb''⟩ := tail192 hu hb'
    rw [expand192, Nat.mul_succ, Nat.mul_succ]
    exact ⟨v, b'', (run.append r).append r', hv, hb''⟩

/-- AES-192 reads exactly six input words and writes all 208 schedule bytes.
The eight-byte load is the final two little-endian words of the key. -/
theorem expand192_correct (s : S) (key : List (BitVec 8)) (hl : key.length = 24)
    (ha : s.vg.load (s.vg.gpr .x0) 16 = some (leBytesToQuad32 key))
    (hb : s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 16) 8 =
      some ((seqNat8ToSeqNat32LE key)[5]! ++ (seqNat8ToSeqNat32LE key)[4]!))
    (hw : ∀ i ≤ 12, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16) :
    ∃ t tr, Exec I schedule192 s tr t ∧
      t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x1) (keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE key)) 13 := by
  have h0 := loadRaw .AES_192 key 0 (by omega) (by decide)
  simp only [Nat.mul_zero, List.drop_zero, roundKey192_zero] at h0
  rw [h0] at ha
  obtain ⟨t, b, run, h, ht⟩ := expanded192 s _ ha hb hw 3 le_rfl
  obtain ⟨u, _, r, hu, _⟩ := groupRun h ht hw (by decide)
  obtain ⟨tr, he⟩ := run.append r
  exact ⟨u, tr, Exec.block he, hu.2.2.2.2.2.1⟩

open rind.aarch64.taint in
theorem expand192_constant_time :
    ConstantTime I (fun _ => True) (Agree [] ⟨3, false⟩) schedule192 := by
  apply constantTime_of_check (a' := ⟨7, false⟩)
  decide +kernel

open rind.aarch64.taint in
theorem expand256_constant_time :
    ConstantTime I (fun _ => True) (Agree [] ⟨3, false⟩) schedule256 := by
  apply constantTime_of_check (a' := ⟨7, false⟩)
  decide +kernel

open rind.aarch64.taint in
/-- x3, the chunk count, is public with the pointers: the loop branches on it. -/
theorem ctr8_constant_time (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    ConstantTime I (fun _ => True) (Agree [] ⟨15, false⟩) (ctr8 n) := by
  apply constantTime_of_check (a' := ⟨15, false⟩)
  rcases hn with rfl | rfl | rfl <;> decide +kernel

end rind.aarch64.aesBlock
