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

private def regs (s : S) (v : VReg → BitVec 128) : S := { s with vg := { s.vg with v := v } }

/-- Every scheduled key is a permitted load at its byte offset from x1. -/
def Keys (s : S) (rk : List (BitVec 128)) : Prop :=
  ∀ i < rk.length, s.vg.load (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16 = some rk[i]!

theorem Keys.keep {t u : S} {rk : List (BitVec 128)} {vs : List VReg} {gs : List Reg}
    (hk : Keys t rk) (h : Keeps t u vs gs) (hx : Reg.x1 ∉ gs) : Keys u rk := fun i hi => by
  rw [h.frame.gpr .x1 hx, load_congr h.frame.rd h.frame.wr (by rw [h.2])]; exact hk i hi

/-- Keys `i` and `i + 1`. -/
theorem keyPair (u : S) (a b : VReg) (ne : a ≠ b) (i : Nat) (hi : i ≤ 14) (he : i % 2 = 0)
    (x y : BitVec 128)
    (hx : u.vg.load (u.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16 = some x)
    (hy : u.vg.load (u.vg.gpr .x1 + BitVec.ofNat 64 (16 * (i + 1))) 16 = some y) :
    ∃ u', Runs [.ldpQ a b .x1 ((16 * i : Nat) : Int)] u u' ∧ u'.vg.v a = x ∧ u'.vg.v b = y ∧
      Keeps u u' [a, b] [] := by
  have c : ((16 * i : Nat) : Int) % 16 = 0 ∧ -1024 ≤ ((16 * i : Nat) : Int) ∧
      ((16 * i : Nat) : Int) < 1024 := by omega
  have a0 : BitVec.ofInt 64 ((16 * i : Nat) : Int) = BitVec.ofNat 64 (16 * i) :=
    BitVec.ofInt_natCast _ _
  have a1 : BitVec.ofInt 64 (((16 * i : Nat) : Int) + 16) = BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [show ((16 * i : Nat) : Int) + 16 = ((16 * (i + 1) : Nat) : Int) by push_cast; ring]
    exact BitVec.ofInt_natCast _ _
  apply runOf
  · rw [execBlock_acc]
    a64_run [Rind.AArch64.ldQ, c, a0, a1, hx, hy, ne, Ne.symm ne]
    rfl
  · refine ⟨by simp [ne], by simp, ⟨⟨fun r _ => rfl, fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [hr]

/-- Keys `off` to `n` into the registers `key` names, in pairs, then key `n` alone. -/
theorem keysIn (key : Nat → VReg) (off n : Nat) (h14 : n ≤ 14)
    (he : off % 2 = 0 ∧ 2 * ((n - off) / 2) + off = n) (vs : List VReg)
    (mem : ∀ i, off ≤ i → i ≤ n → key i ∈ vs) (inj : ∀ i ≤ n, ∀ j ≤ n, key i = key j → i = j)
    {rk : List (BitVec 128)} (hl : rk.length = n + 1) {t : S} (hk : Keys t rk) :
    ∃ u, Runs ((List.range ((n - off) / 2)).map (fun j => Rind.AArch64.Instr.ldpQ (key (2 * j + off))
        (key (2 * j + off + 1)) .x1 ((16 * (2 * j + off) : Nat) : Int)) ++
        [.vg (.ldrq (key n) .x1 (16 * n))]) t u ∧
      Keeps t u vs [] ∧ ∀ i, off ≤ i → i ≤ n → u.vg.v (key i) = rk[i]! := by
  rw [List.map_eq_flatMap]
  obtain ⟨u, r, k, hu⟩ := runs_range _ (fun j u => Keeps t u vs [] ∧
      ∀ i, off ≤ i → i < 2 * j + off → u.vg.v (key i) = rk[i]!)
    ⟨⟨Frame.refl _ _ _, rfl⟩, fun i hi hi' => by omega⟩ ((n - off) / 2) (fun j u hj ⟨k, hu⟩ => by
      have hk' := hk.keep k (by simp)
      obtain ⟨u', r, x, y, k'⟩ := keyPair u (key (2 * j + off)) (key (2 * j + off + 1))
        (fun e => by have := inj _ (by omega) _ (by omega) e; omega) (2 * j + off) (by omega) (by omega)
        rk[2 * j + off]! rk[2 * j + off + 1]! (hk' _ (by omega)) (hk' _ (by omega))
      refine ⟨u', r, k.trans (k'.mono (fun r hr => ?_) (fun _ h => h)), fun i hi hi' => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact mem _ (by omega) (by omega)
      · by_cases e2 : i = 2 * j + off
        · subst e2; exact x
        by_cases e3 : i = 2 * j + off + 1
        · subst e3; exact y
        rw [k'.frame.v _ ?_, hu i hi (by omega)]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => e2 (inj _ (by omega) _ (by omega) e),
          fun e => e3 (inj _ (by omega) _ (by omega) e)⟩)
  have last := hk.keep k (by simp) n (by omega)
  obtain ⟨u', r', v', k'⟩ : ∃ u', Runs [.vg (.ldrq (key n) .x1 (16 * n))] u u' ∧
      u'.vg.v (key n) = rk[n]! ∧ Keeps u u' [key n] [] := by
    apply runOf
    · rw [execBlock_acc]
      a64_run [VG.AArch64.addr, Nat.mul_mod_right, show 16 * n < 4096 * 16 by omega, last]
      rfl
    · refine ⟨by simp, ⟨⟨fun r _ => rfl, fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩⟩
      simp only [List.mem_singleton] at hr; simp [hr]
  refine ⟨u', r.append r', k.trans (k'.mono (fun r hr => ?_) (fun _ h => h)), fun i hi hi' => ?_⟩
  · simp only [List.mem_singleton] at hr; exact hr ▸ mem n (by omega) le_rfl
  · by_cases e : i = n
    · subst e; exact v'
    · rw [k'.frame.v _ (by simpa using fun e' => e (inj _ (by omega) _ (by omega) e')),
        hu i hi (by omega)]

/-- The registers keys 0 to 14 load into. -/
def slotRegs : List VReg :=
  [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30]

theorem slot_mem : ∀ i ≤ 14, slot i ∈ slotRegs := by decide
theorem slot_inj : ∀ i ≤ 14, ∀ j ≤ 14, slot i = slot j → i = j := by decide

theorem loaded {n : Nat} (hn : n = 10 ∨ n = 12 ∨ n = 14) {rk : List (BitVec 128)}
    (hl : rk.length = n + 1) {t : S} (hk : Keys t rk) :
    ∃ u, Runs (loadKeys n) t u ∧ Keeps t u slotRegs [] ∧ ∀ i ≤ n, u.vg.v (slot i) = rk[i]! := by
  obtain ⟨u, run, keep, keys⟩ := keysIn slot 0 n (by omega) (by omega) slotRegs
    (fun i _ hi => slot_mem i (by omega)) (fun i hi j hj => slot_inj i (by omega) j (by omega)) hl hk
  have pad : Runs (if n = 12 then [] else [.nop]) u u := by split <;> exact ⟨[], rfl⟩
  refine ⟨u, ?_, keep, fun i => keys i (Nat.zero_le _)⟩
  simpa only [loadKeys, List.append_assoc, List.cons_append, List.nil_append, Nat.sub_zero,
    Nat.add_zero] using run.append pad

private theorem aes (dec : Bool) (r k : VReg) (s : S) :
    Runs [roundOp dec r k] s (put s r (last dec (s.vg.v r) (s.vg.v k))) := by
  apply single
  cases dec <;> simp only [roundOp, last, Bool.false_eq_true, ↓reduceIte, Rind.AArch64.exec,
    VG.AArch64.exec, VOp.eval, Option.map_some, gcm8x192.aese_eq, aesd_eq, put]

private theorem full (dec : Bool) (r k : VReg) (s : S) :
    Runs [roundOp dec r k, mix dec r] s
      (put (put s r (last dec (s.vg.v r) (s.vg.v k))) r (step dec (s.vg.v r) (s.vg.v k))) := by
  apply Runs.append (a := [roundOp dec r k]) (b := [mix dec r]) (aes dec r k s)
  apply single
  cases dec <;> simp [mix, step, put, Rind.AArch64.exec, VG.AArch64.exec, VOp.eval,
    gcm8x192.aesMixColumns_eq, aesimc_eq]

private theorem put_keeps (s : S) (r : VReg) (v : BitVec 128) : Keeps s (put s r v) [r] [] :=
  ⟨⟨fun _ _ => rfl, fun x hx => by simp only [List.mem_singleton] at hx; simp [put, hx],
    rfl, rfl, rfl⟩, rfl⟩

/-- One block through every round, with the keys already in registers. -/
theorem block_rounds (dec : Bool) (r : VReg) {n : Nat} (hn : 0 < n) (hr : ∀ i ≤ n, slot i ≠ r)
    {rk : List (BitVec 128)} (hl : rk.length = n + 1) {t : S}
    (keys : ∀ i ≤ n, t.vg.v (slot i) = rk[i]!) :
    ∃ u, Runs (rounds dec r n) t u ∧ Keeps t u [r] [] ∧
      u.vg.v r = result dec n (t.vg.v r) rk := by
  have key {u : S} (k : Keeps t u [r] []) (i : Nat) (hi : i ≤ n) : u.vg.v (slot i) = rk[i]! := by
    rw [k.frame.v _ (by simpa using hr i hi), keys i hi]
  obtain ⟨u, run, keep, val⟩ := runs_range (fun i => [roundOp dec r (slot i), mix dec r])
    (fun i u => Keeps t u [r] [] ∧ u.vg.v r = (rk.take i).foldl (step dec) (t.vg.v r))
    ⟨⟨Frame.refl _ _ _, rfl⟩, rfl⟩ (n - 1) (fun i u hi ⟨k, v⟩ => by
      refine ⟨_, full dec r (slot i) u, (k.trans (put_keeps _ _ _)).trans (put_keeps _ _ _), ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem (show i < rk.length by omega),
        List.foldl_append, ← v, key k i (by omega), getElem!_pos rk i (by omega)]
      simp [put])
  let y := last dec (u.vg.v r) rk[n - 1]!
  have a := aes dec r (slot (n - 1)) u
  rw [key keep _ (by omega)] at a
  have k := keep.trans (put_keeps u r y)
  have b : Runs [.vg (.vop (.logic .eor r r (slot n)))] (put u r y) (put (put u r y) r (y ^^^ rk[n]!)) := by
    apply single
    rw [← key k n le_rfl]
    simp [put, Rind.AArch64.exec, VG.AArch64.exec, VOp.eval]
  refine ⟨_, run.append (a.append b), k.trans (put_keeps _ _ _), ?_⟩
  simp only [put, v_setV, ↓reduceIte, y, val, result]

private theorem storeResult (s : S) (r : Reg) (hw : InRegions s.vg.wr (s.vg.gpr r) 16) :
    Runs [.vg (.strq .v0 r 0)] s
      { s with vg := setMem s.vg (s.vg.mem.write (s.vg.gpr r) 16 (s.vg.v .v0)) } := by
  apply single
  simp [Rind.AArch64.exec, VG.AArch64.exec, addr, store_of _ hw]

/-- The input and schedule may be arbitrary. Only the output block is
written, even when decryption reads and writes the same address. -/
theorem correct (dec : Bool) (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (s : S) (x : BitVec 128) (rk : List (BitVec 128)) (hl : rk.length = n + 1)
    (hx : s.vg.load (s.vg.gpr .x0) 16 = some x) (hk : Keys s rk)
    (hw : InRegions s.vg.wr (s.vg.gpr (dest dec)) 16) :
    ∃ t tr, Exec I (prog dec n) s tr t ∧
      t.vg.mem = s.vg.mem.write (s.vg.gpr (dest dec)) 16 (result dec n x rk) := by
  obtain ⟨u, a, k, keys⟩ := loaded hn hl hk
  have hx' : u.vg.load (u.vg.gpr .x0 + BitVec.ofNat 64 (16 * 0)) 16 = some x := by
    rw [k.frame.gpr _ (by simp), load_congr k.frame.rd k.frame.wr (by rw [k.2])]
    simpa using hx
  have b := load u .v0 .x0 0 (by decide) x hx'
  have ne : ∀ i ≤ 14, slot i ≠ .v0 := by decide
  obtain ⟨w, c, l, val⟩ := block_rounds dec .v0 (by omega) (fun i hi => ne i (by omega)) hl
    (t := put u .v0 x) (fun i hi => by simp [put, ne i (by omega), keys i hi])
  have kw : Frame s w (.v0 :: slotRegs) [] := (k.frame.mono (fun _ => List.mem_cons_of_mem _) (by simp)).trans
    (((put_keeps u .v0 x).trans l).frame.mono (by simp) (by simp))
  have d := storeResult w (dest dec) (by rw [kw.wr, kw.gpr _ (by simp)]; exact hw)
  have run := (a.append (b.append c)).append d
  have shape : loadKeys n ++ ([.vg (.ldrq .v0 .x0 (16 * 0))] ++ rounds dec .v0 n) ++
      [.vg (.strq .v0 (dest dec) 0)] = loadKeys n ++ .vg (.ldrq .v0 .x0 0) :: rounds dec .v0 n ++
      [.vg (.strq .v0 (dest dec) 0)] := rfl
  rw [shape] at run
  obtain ⟨tr, run⟩ := run
  refine ⟨_, tr, Exec.block run, ?_⟩
  rw [mem_setMem, val, kw.gpr _ (by simp), l.2]
  simp only [put, v_setV, ↓reduceIte, mem_setV, k.2]

open rind.aarch64.taint in
theorem constant_time (dec : Bool) (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    ConstantTime I (fun _ => True) (Agree [] ⟨if dec then 3 else 7, false⟩) (prog dec n) := by
  apply constantTime_of_check (a' := ⟨if dec then 3 else 7, false⟩)
  rcases hn with rfl | rfl | rfl <;> cases dec <;> decide +kernel

/-! The key schedules' stores. For decryption a routine writes KeyExpansionEIC's
schedule from its end, inverting each round key as it is made. -/

/-- The exact memory image after writing the first count round keys at p. -/
def writeKeys (m : Mem) (p : Addr) (keys : List (BitVec 128)) : Nat → Mem
  | 0 => m
  | i + 1 => (writeKeys m p keys i).write (p + BitVec.ofNat 64 (16 * i)) 16 keys[i]!

/-- The schedule a routine leaves: FIPS 197's, or for decryption
KeyExpansionEIC's in the order `aesd` reads it. -/
def schedule (dec : Bool) (alg : Algorithm) (rk : List (BitVec 128)) : List (BitVec 128) :=
  if dec then (eqInvRoundKeys alg rk).reverse else rk

/-- Where round key `i` of `n` goes. -/
private def place (dec : Bool) (n i : Nat) : Nat := if dec then n - i else i

private def value (dec : Bool) (n i : Nat) (x : BitVec 128) : BitVec 128 :=
  if dec ∧ i ≠ 0 ∧ i ≠ n then invMixColumns x else x

/-- The memory after a routine makes its first round keys. -/
private def image (s : S) (dec : Bool) (alg : Algorithm) (kw : List (BitVec 32)) : Nat → Mem
  | 0 => s.vg.mem
  | i + 1 => (image s dec alg kw i).write (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * place dec (nr alg) i)) 16
      (value dec (nr alg) i (roundKey alg kw i))

private theorem writeKeys_first (p : Addr) (keys : List (BitVec 128)) (k : Nat) (hk : k < 16) (v : BitVec 128)
    (m : Mem) (j : Nat) (hj : j ≤ k) :
    writeKeys (m.write (p + BitVec.ofNat 64 (16 * k)) 16 v) p keys j =
      (writeKeys m p keys j).write (p + BitVec.ofNat 64 (16 * k)) 16 v := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [writeKeys, writeKeys, ih (by omega), gcm8x192.write_commute]
    intro i hi
    bv_omega

/-- The keys stored back to front leave the same memory as in order. -/
private theorem image_eq (s : S) (dec : Bool) (alg : Algorithm) (kw : List (BitVec 32)) :
    image s dec alg kw (nr alg + 1) =
      writeKeys s.vg.mem (s.vg.gpr .x1) (schedule dec alg (keyToRoundKeys alg kw)) (nr alg + 1) := by
  have hn : nr alg < 15 := by cases alg <;> decide
  have key (i : Nat) (hi : i ≤ nr alg) : (keyToRoundKeys alg kw)[i]! = roundKey alg kw i := by
    rw [keyToRoundKeys_eq, getElem!_range_map _ (by omega)]
  cases dec
  · have all (c : Nat) (hc : c ≤ nr alg + 1) : image s false alg kw c =
        writeKeys s.vg.mem (s.vg.gpr .x1) (keyToRoundKeys alg kw) c := by
      induction c with
      | zero => rfl
      | succ i ih => rw [image, writeKeys, ih (by omega), key i (by omega)]; simp [place, value]
    exact all _ le_rfl
  · let keys := (List.range (nr alg + 1)).map (invKey (keyToRoundKeys alg kw) (nr alg))
    have at_ (i : Nat) (hi : i < nr alg + 1) : keys[i]! = invKey (keyToRoundKeys alg kw) (nr alg) i :=
      getElem!_range_map _ hi
    have he : schedule true alg (keyToRoundKeys alg kw) = keys := by
      rw [schedule, ← invKeys_reverse alg (keyToRoundKeys alg kw) keys (by simp [keys]) at_]
      simp
    have all (c : Nat) (hc : c ≤ nr alg + 1) :
        writeKeys (image s true alg kw c) (s.vg.gpr .x1) keys (nr alg + 1 - c) =
          writeKeys s.vg.mem (s.vg.gpr .x1) keys (nr alg + 1) := by
      induction c with
      | zero => rfl
      | succ i ih =>
        have v : value true (nr alg) i (roundKey alg kw i) = keys[nr alg - i]! := by
          rw [at_ _ (by omega), invKey, key 0 (by omega), key (nr alg) le_rfl, key _ (by omega),
            show nr alg - (nr alg - i) = i by omega, value]
          by_cases h0 : i = 0
          · subst h0; rw [ite_eq_right (by simp)]; split <;> simp_all
          · by_cases h : i = nr alg
            · subst h; simp
            · rw [ite_eq_left ⟨rfl, h0, h⟩, ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [← ih (by omega), show nr alg + 1 - i = nr alg - i + 1 by omega, writeKeys, image, v,
          show nr alg + 1 - (i + 1) = nr alg - i by omega, place, ite_eq_left rfl,
          writeKeys_first _ _ _ (by omega) _ _ _ le_rfl]
    have := all (nr alg + 1) le_rfl
    rw [Nat.sub_self] at this
    rw [he, ← this]; rfl

private def Space (s : S) (alg : Algorithm) :=
  ∀ i ≤ nr alg, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16

/-- Storing one round key changes only v7 and its place in memory. -/
private theorem emitted {s t : S} {dec : Bool} {alg : Algorithm} {kw : List (BitVec 32)} {i : Nat} {r : VReg}
    (hp : t.vg.gpr .x1 = s.vg.gpr .x1) (hm : t.vg.mem = image s dec alg kw i) (hwr : t.vg.wr = s.vg.wr)
    (hw : Space s alg) (hi : i ≤ nr alg) (hr : t.vg.v r = roundKey alg kw i) :
    ∃ u, Runs (emitKey dec (nr alg) r i) t u ∧ (∀ q, q ≠ .v7 → u.vg.v q = t.vg.v q) ∧
      u.vg.gpr = t.vg.gpr ∧ u.vg.mem = image s dec alg kw (i + 1) ∧ u.vg.wr = t.vg.wr := by
  have bound : nr alg ≤ 14 := by cases alg <;> decide
  have store (t : S) (r : VReg) (j : Nat) (hj : j ≤ nr alg) (hp : t.vg.gpr .x1 = s.vg.gpr .x1)
      (hwr : t.vg.wr = s.vg.wr) : Runs [.vg (.strq r .x1 (16 * j))] t
        { t with vg := setMem t.vg (t.vg.mem.write (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * j)) 16 (t.vg.v r)) } := by
    have w := hw j hj
    rw [← hwr] at w
    apply single
    simp only [Rind.AArch64.exec, VG.AArch64.exec, addr, Nat.mul_mod_right, true_and,
      ite_eq_left (show 16 * j < 4096 * 16 by omega), Option.bind_some, hp, store_of t.vg w]
    rfl
  cases dec
  · exact ⟨_, store t r i hi hp hwr, fun _ _ => rfl, rfl, by simp [image, place, value, hm, hr], rfl⟩
  · rw [emitKey, ite_eq_left rfl]
    split
    · rename_i outer
      refine ⟨_, store t r (nr alg - i) (by omega) hp hwr, fun _ _ => rfl, rfl, ?_, rfl⟩
      rw [mem_setMem, image, hm, hr, place, ite_eq_left rfl, value, ite_eq_right (by tauto)]
    · rename_i inner
      have imc : Runs [.vg (.vop (.aesimc .v7 r))] t (put t .v7 (invMixColumns (t.vg.v r))) := by
        apply single
        simp [Rind.AArch64.exec, VG.AArch64.exec, VOp.eval, aesimc_eq, put]
      refine ⟨_, imc.append (store (put t .v7 _) .v7 (nr alg - i) (by omega) hp hwr),
        fun q hq => by simp [put, hq], rfl, ?_, rfl⟩
      rw [mem_setMem, image, place, ite_eq_left rfl, value, ite_eq_left ⟨rfl, by tauto, by tauto⟩, ← hr, ← hm]
      simp [put]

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

private theorem emit {s t : S} {dec : Bool} {kw : List (BitVec 32)} {i : Nat} (hi : i ≤ 10)
    (hw : Space s .AES_128)
    (h : Ready t (roundKey .AES_128 kw i) (s.vg.gpr .x1) (image s dec .AES_128 kw i) s) :
    ∃ u, Runs (emitKey dec 10 .v0 i) t u ∧
      Ready u (roundKey .AES_128 kw i) (s.vg.gpr .x1) (image s dec .AES_128 kw (i + 1)) s := by
  obtain ⟨h0, h1, h2, hp, hm, hwr⟩ := h
  obtain ⟨u, run, v, g, m, wr⟩ := emitted hp hm hwr hw hi h0
  exact ⟨u, run, by rw [v _ (by decide), h0], by rw [v _ (by decide), h1], by rw [v _ (by decide), h2],
    by rw [g, hp], m, wr.trans hwr⟩

private theorem expanded (s : S) (dec : Bool) (kw : List (BitVec 32))
    (hx : s.vg.load (s.vg.gpr .x0) 16 = some (roundKey .AES_128 kw 0))
    (hw : Space s .AES_128) (i : Nat) (hi : i ≤ 10) :
    ∃ t, Runs (expand128 dec i) s t ∧ Ready t (roundKey .AES_128 kw i) (s.vg.gpr .x1)
      (image s dec .AES_128 kw (i + 1)) s := by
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
    obtain ⟨u, st, hu⟩ := emit (dec := dec) (by decide) hw h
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
    obtain ⟨v, st, hv⟩ := emit hi hw hu
    rw [expand128]
    exact ⟨v, (run.append ⟨[], step⟩).append st, hv⟩

/-- The kernel writes all eleven round keys, leaving all other memory intact. -/
theorem expand_correct (dec : Bool) (s : S) (key : List (BitVec 8)) (hl : key.length = 16)
    (hx : s.vg.load (s.vg.gpr .x0) 16 = some (leBytesToQuad32 key))
    (hw : ∀ i ≤ 10, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16) :
    ∃ t tr, Exec I (schedule128 dec) s tr t ∧
      t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x1)
        (schedule dec .AES_128 (keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE key))) 11 := by
  let kw := seqNat8ToSeqNat32LE key
  have h0 : leBytesToQuad32 key = roundKey .AES_128 kw 0 := by
    simp only [roundKey, keyWord_key .AES_128 kw (show 0 < 4 by decide),
      keyWord_key .AES_128 kw (show 1 < 4 by decide), keyWord_key .AES_128 kw (show 2 < 4 by decide),
      keyWord_key .AES_128 kw (show 3 < 4 by decide), Nat.mul_zero, Nat.zero_add]
    exact load_eq_mkfour _ hl
  rw [h0] at hx
  obtain ⟨t, ⟨tr, run⟩, _, _, _, _, hm, _⟩ := expanded s dec kw hx hw 10 le_rfl
  exact ⟨t, tr, Exec.block run, hm.trans (image_eq s dec .AES_128 kw)⟩

open rind.aarch64.taint in
theorem expand_constant_time (dec : Bool) :
    ConstantTime I (fun _ => True) (Agree [] ⟨3, false⟩) (schedule128 dec) := by
  apply constantTime_of_check (a' := ⟨7, false⟩)
  cases dec <;> decide +kernel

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

private theorem saveOne {s t : S} {dec : Bool} {mask a b : BitVec 128} {alg : Algorithm}
    {kw : List (BitVec 32)} {i : Nat}
    (h : Wide s t mask a b (image s dec alg kw i)) (hw : Space s alg) (hi : i ≤ nr alg)
    (r : VReg) (hr : t.vg.v r = roundKey alg kw i) :
    ∃ u, Runs (emitKey dec (nr alg) r i) t u ∧ Wide s u mask a b (image s dec alg kw (i + 1)) := by
  obtain ⟨ha, hb, hm, hz, hp, hmem, hwr⟩ := h
  obtain ⟨u, run, v, g, m, wr⟩ := emitted hp hmem hwr hw hi hr
  exact ⟨u, run, by rw [v _ (by decide), ha], by rw [v _ (by decide), hb], by rw [v _ (by decide), hm],
    by rw [v _ (by decide), hz], by rw [g, hp], m, wr.trans hwr⟩

private theorem savePair {s t : S} {dec : Bool} {kw : List (BitVec 32)} {i : Nat}
    (h : Wide s t shuffle (roundKey .AES_256 kw i) (roundKey .AES_256 kw (i + 1))
      (image s dec .AES_256 kw i)) (hw : Space s .AES_256) (hi : i < 14) :
    ∃ u, Runs (pairKeys dec i) t u ∧ Wide s u shuffle (roundKey .AES_256 kw i)
      (roundKey .AES_256 kw (i + 1)) (image s dec .AES_256 kw (i + 2)) := by
  cases dec
  swap
  · obtain ⟨u, r, hu⟩ := saveOne h hw (show i ≤ 14 by omega) .v0 h.1
    obtain ⟨v, r', hv⟩ := saveOne hu hw (show i + 1 ≤ 14 by omega) .v6 hu.2.1
    exact ⟨v, r.append r', hv⟩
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
      store_of (setMem t.vg _) (show InRegions (setMem t.vg _).wr _ 16 from w'), Bool.false_eq_true, ↓reduceIte]
    rfl
  · refine ⟨ha, hb, hm, hz, hp, ?_, hwr⟩
    simp [image, place, value, hmem, ha, hb]

private theorem loadAfterV (g : VG.AArch64.State) (r : VReg) (v : BitVec 128) (p : Addr) (n : Nat) :
    (g.setV r v).load p n = g.load p n := rfl

private theorem expanded256 (s : S) (dec : Bool) (kw : List (BitVec 32))
    (ha : s.vg.load (s.vg.gpr .x0) 16 = some (roundKey .AES_256 kw 0))
    (hb : s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 16) 16 = some (roundKey .AES_256 kw 1))
    (hw : Space s .AES_256) (i : Nat) (hi : i ≤ 6) :
    ∃ t, Runs (expand256 dec i) s t ∧ Wide s t shuffle (roundKey .AES_256 kw (2 * i))
      (roundKey .AES_256 kw (2 * i + 1)) (image s dec .AES_256 kw (2 * i + 2)) := by
  induction i with
  | zero =>
    have init : ∃ t, Runs init256 s t ∧ Wide s t shuffle (roundKey .AES_256 kw 0)
        (roundKey .AES_256 kw 1) (image s dec .AES_256 kw 0) := by
      apply runOf
      · rw [execBlock_acc, init256]
        a64_run [addr, loadAfterV, ha, hb, BitVec.add_zero, VG.AArch64.State.read]
        rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨t, run, h⟩ := init
    obtain ⟨u, st, hu⟩ := savePair (dec := dec) h hw (by decide)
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
theorem expand256_correct (dec : Bool) (s : S) (key : List (BitVec 8)) (hl : key.length = 32)
    (ha : s.vg.load (s.vg.gpr .x0) 16 = some (leBytesToQuad32 key))
    (hb : s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 16) 16 = some (leBytesToQuad32 (key.drop 16)))
    (hw : ∀ i ≤ 14, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16) :
    ∃ t tr, Exec I (schedule256 dec) s tr t ∧
      t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x1)
        (schedule dec .AES_256 (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE key))) 15 := by
  have h0 := loadRaw .AES_256 key 0 (by omega) (by decide)
  have h1 := loadRaw .AES_256 key 1 (by omega) (by decide)
  simp only [Nat.mul_zero, Nat.mul_one, List.drop_zero] at h0 h1
  rw [h0] at ha
  rw [h1] at hb
  obtain ⟨t, run, h⟩ := expanded256 s dec _ ha hb hw 6 le_rfl
  obtain ⟨u, r, hu⟩ := four h 6 (by decide) _ (rotate _)
  rw [← roundKey256_even] at hu
  obtain ⟨v, st, hv⟩ := saveOne hu hw (by decide) .v0 hu.1
  obtain ⟨tr, he⟩ := (run.append r).append st
  exact ⟨v, tr, Exec.block he, hv.2.2.2.2.2.1.trans (image_eq s dec .AES_256 _)⟩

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

private theorem pack {s t : S} {dec : Bool} {a b : BitVec 128} {kw : List (BitVec 32)} {i : Nat}
    (h : Wide s t shuffle192 a b (image s dec .AES_192 kw i)) (hw : Space s .AES_192) (hi : i ≤ 12)
    (op : VOp) (v : BitVec 128) (he : op.eval t.vg = some (.v7, v)) (hv : v = roundKey .AES_192 kw i) :
    ∃ u, Runs ([.vg (.vop op)] ++ emitKey dec 12 .v7 i) t u ∧
      Wide s u shuffle192 a b (image s dec .AES_192 kw (i + 1)) := by
  have run : Runs [.vg (.vop op)] t (put t .v7 v) := by
    apply single
    simp [Rind.AArch64.exec, VG.AArch64.exec, he, put]
  have h' : Wide s (put t .v7 v) shuffle192 a b (image s dec .AES_192 kw i) := by
    simpa [Wide, put] using h
  obtain ⟨u, r, hu⟩ := saveOne h' hw hi .v7 (by simpa [put] using hv)
  exact ⟨u, run.append r, hu⟩

private theorem zip_eq (a b : BitVec 128) :
    VPermOp.zip1.eval .d2 b a = lane64 a 0 ++ lane64 b 0 := by
  simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, ofVDwords, vdword, lane64]

private theorem groupRun {s t : S} {dec : Bool} {kw : List (BitVec 32)} {j : Nat} {b : BitVec 128}
    (h : Wide s t shuffle192 (key192 kw (2 * j)) b (image s dec .AES_192 kw (3 * j + 1)))
    (hb : Tail kw (2 * j) b) (hw : Space s .AES_192) (hj : j < 4) :
    ∃ u b', Runs (group192 dec j) t u ∧
      Wide s u shuffle192 (key192 kw (2 * j + 2)) b' (image s dec .AES_192 kw (3 * j + 4)) ∧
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

private theorem expanded192 (s : S) (dec : Bool) (kw : List (BitVec 32))
    (ha : s.vg.load (s.vg.gpr .x0) 16 = some (key192 kw 0))
    (hb : s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 16) 8 = some (kw[5]! ++ kw[4]!))
    (hw : Space s .AES_192) (i : Nat) (hi : i ≤ 3) :
    ∃ t b, Runs (expand192 dec i) s t ∧
      Wide s t shuffle192 (key192 kw (2 * i)) b (image s dec .AES_192 kw (3 * i + 1)) ∧ Tail kw (2 * i) b := by
  induction i with
  | zero =>
    have init : ∃ t, Runs init192 s t ∧ Wide s t shuffle192 (key192 kw 0)
        (setLane 0 64 0 (kw[5]! ++ kw[4]!)) (image s dec .AES_192 kw 0) := by
      apply runOf
      · rw [execBlock_acc, init192]
        a64_run [addr, Size.bytes, loadAfterV, ha, hb, BitVec.add_zero, VG.AArch64.State.read]
        rfl
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨t, run, h⟩ := init
    obtain ⟨u, st, hu⟩ := saveOne (dec := dec) h hw (by decide) .v0 h.1
    exact ⟨u, _, run.append st, hu, initTail kw⟩
  | succ j ih =>
    obtain ⟨t, b, run, h, hb⟩ := ih (by omega)
    obtain ⟨u, b', r, hu, hb'⟩ := groupRun h hb hw (by omega)
    obtain ⟨v, b'', r', hv, hb''⟩ := tail192 hu hb'
    rw [expand192, Nat.mul_succ, Nat.mul_succ]
    exact ⟨v, b'', (run.append r).append r', hv, hb''⟩

/-- AES-192 reads exactly six input words and writes all 208 schedule bytes.
The eight-byte load is the final two little-endian words of the key. -/
theorem expand192_correct (dec : Bool) (s : S) (key : List (BitVec 8)) (hl : key.length = 24)
    (ha : s.vg.load (s.vg.gpr .x0) 16 = some (leBytesToQuad32 key))
    (hb : s.vg.load (s.vg.gpr .x0 + BitVec.ofNat 64 16) 8 =
      some ((seqNat8ToSeqNat32LE key)[5]! ++ (seqNat8ToSeqNat32LE key)[4]!))
    (hw : ∀ i ≤ 12, InRegions s.vg.wr (s.vg.gpr .x1 + BitVec.ofNat 64 (16 * i)) 16) :
    ∃ t tr, Exec I (schedule192 dec) s tr t ∧
      t.vg.mem = writeKeys s.vg.mem (s.vg.gpr .x1)
        (schedule dec .AES_192 (keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE key))) 13 := by
  have h0 := loadRaw .AES_192 key 0 (by omega) (by decide)
  simp only [Nat.mul_zero, List.drop_zero, roundKey192_zero] at h0
  rw [h0] at ha
  obtain ⟨t, b, run, h, ht⟩ := expanded192 s dec _ ha hb hw 3 le_rfl
  obtain ⟨u, _, r, hu, _⟩ := groupRun h ht hw (by decide)
  obtain ⟨tr, he⟩ := run.append r
  exact ⟨u, tr, Exec.block he, hu.2.2.2.2.2.1.trans (image_eq s dec .AES_192 _)⟩

open rind.aarch64.taint in
theorem expand192_constant_time (dec : Bool) :
    ConstantTime I (fun _ => True) (Agree [] ⟨3, false⟩) (schedule192 dec) := by
  apply constantTime_of_check (a' := ⟨7, false⟩)
  cases dec <;> decide +kernel

open rind.aarch64.taint in
theorem expand256_constant_time (dec : Bool) :
    ConstantTime I (fun _ => True) (Agree [] ⟨3, false⟩) (schedule256 dec) := by
  apply constantTime_of_check (a' := ⟨7, false⟩)
  cases dec <;> decide +kernel

open rind.aarch64.taint in
/-- x3, the chunk count, is public with the pointers: the loop branches on it. -/
theorem ctr8_constant_time (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    ConstantTime I (fun _ => True) (Agree [] ⟨15, false⟩) (ctr8 n) := by
  apply constantTime_of_check (a' := ⟨15, false⟩)
  rcases hn with rfl | rfl | rfl <;> decide +kernel

end rind.aarch64.aesBlock
