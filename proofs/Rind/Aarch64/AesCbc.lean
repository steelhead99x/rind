module
public import Rind.Aarch64.AesCtr8
import all Rind.Aarch64.AesCtr8
public import Rind.Aarch64.Taint
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64.AesBlock rind.aarch64.asm
open rind.simd rind.vale

namespace rind.aarch64.aesBlock

/-! CBC's only control-flow input is the public block count. The round count is
fixed by the selected entry, and all loads and stores use its fixed schedule. -/

open rind.aarch64.taint in
theorem cbcEnc_constant_time (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    ConstantTime I (fun _ => True) (Agree [] ⟨15, false⟩) (cbcEnc n) := by
  apply constantTime_of_check (a' := ⟨15, false⟩)
  rcases hn with rfl | rfl | rfl <;> decide +kernel

open rind.aarch64.taint in
theorem cbcDec_constant_time (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) :
    ConstantTime I (fun _ => True) (Agree [] ⟨15, false⟩) (cbcDec n) := by
  apply constantTime_of_check (a' := ⟨15, false⟩)
  rcases hn with rfl | rfl | rfl <;> decide +kernel


/-! The same block functions drive the Aeneas bindings and the machine
postcondition. The input always names the original, unmodified slice. -/

structure Cbc where
  n : Nat
  rk : List (BitVec 128)
  iv : BitVec 128
  input : Nat → BitVec 128

def Cbc.chain (p : Cbc) : Nat → BitVec 128
  | 0 => p.iv
  | i + 1 => result false p.n (p.input i ^^^ p.chain i) p.rk

def Cbc.prev (p : Cbc) : Nat → BitVec 128
  | 0 => p.iv
  | i + 1 => p.input i

def Cbc.output (p : Cbc) (dec : Bool) (i : Nat) :=
  if dec then result true p.n (p.input i) p.rk ^^^ p.prev i else p.chain (i + 1)

/-- The first two decryption keys are reloaded in each iteration. -/
structure CbcPre (p : Cbc) (count : Nat) (s : S) : Prop where
  rounds : p.n = 10 ∨ p.n = 12 ∨ p.n = 14
  length : p.rk.length = p.n + 1
  keys : Keys s p.rk
  iv : s.vg.load (s.vg.gpr .x0) 16 = some p.iv
  blocks : InRegions s.vg.wr (s.vg.gpr .x2) (16 * count)
  input : ∀ i < count, s.vg.mem.read (s.vg.gpr .x2 + BitVec.ofNat 64 (16 * i)) 16 = p.input i
  x3 : (s.vg.gpr .x3).toNat = count
  fits : 16 * count < 2 ^ 64
  apart : ∀ k < 32, 16 * count ≤ (s.vg.gpr .x1 + BitVec.ofNat 64 k - s.vg.gpr .x2).toNat

def cbcStores (m : Mem) (a : Addr) (f : Nat → BitVec 128) : Nat → Mem
  | 0 => m
  | i + 1 => (cbcStores m a f i).write (a + BitVec.ofNat 64 (16 * i)) 16 (f i)

/-- Exact in-place stores and preservation of the AAPCS64 nonvolatile registers. -/
structure CbcPost (dec : Bool) (p : Cbc) (count : Nat) (s t : S) : Prop where
  mem : t.vg.mem = cbcStores s.vg.mem (s.vg.gpr .x2) (p.output dec) count
  frame : Frame s t ctrVectors [.x2, .x3, .x4, .x5]

namespace cbc

variable {p : Cbc} {count i : Nat} {s t u : S} {d : Bool}

private theorem untouched (m : Mem) (a : Addr) (f : Nat → BitVec 128) (i : Nat) (b : Addr)
    (hi : 16 * i ≤ 2 ^ 64) (h : ∀ j < 16, 16 * i ≤ (b + BitVec.ofNat 64 j - a).toNat) :
    (cbcStores m a f i).read b 16 = m.read b 16 := by
  apply Mem.read_congr
  intro j hj
  specialize h j hj
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cbcStores, write_other _ _ _ _ _ (by bv_omega), ih (by omega) (by omega)]

private def work : List VReg := ctrLanes ++ [.v16, .v17, .v31]

private def ready (p : Cbc) (d : Bool) (i : Nat) (t : S) : Prop :=
  if d then
    t.vg.v .v31 = p.prev i ∧ ∀ k, 2 ≤ k → k ≤ p.n → t.vg.v (decKey k) = p.rk[k]!
  else
    t.vg.v .v31 = p.chain i ^^^ p.rk[p.n]! ∧ t.vg.v .v16 = p.rk[p.n]! ∧
    t.vg.v .v17 = p.rk[0]! ^^^ p.rk[p.n]! ∧
    ∀ k, 1 ≤ k → k < p.n → t.vg.v (encKey k) = p.rk[k]!

private structure Cursor (p : Cbc) (d : Bool) (s : S) (i : Nat) (t : S)
    : Prop extends CbcPost d p i s t where
  ptr : t.vg.gpr .x2 = s.vg.gpr .x2 + BitVec.ofNat 64 (16 * i)
  regs : ready p d i t

private theorem Cursor.writable (c : Cursor p d s i t) (h : CbcPre p count s)
    (j : Nat) (hj : i + j < count) :
    InRegions t.vg.wr (t.vg.gpr .x2 + BitVec.ofNat 64 (16 * j)) 16 := by
  rw [c.frame.wr, c.ptr, add_ofNat]
  exact InRegions.sub h.blocks _ _ (by omega)

private theorem Cursor.read (c : Cursor p d s i t) (h : CbcPre p count s)
    (j : Nat) (hj : i + j < count) :
    t.vg.load (t.vg.gpr .x2 + BitVec.ofNat 64 (16 * j)) 16 = some (p.input (i + j)) := by
  have := h.fits
  rw [load_of _ (inRead (c.writable h j hj)), c.mem, c.ptr, add_ofNat, ← Nat.mul_add,
    untouched _ _ _ _ _ (by omega) ?_, h.input _ hj]
  intro k hk
  rw [add_ofNat, Mem.sub_ofNat_toNat _ (by omega)]
  omega

private theorem Cursor.key (c : Cursor p d s i t) (h : CbcPre p count s)
    (hi : i ≤ count) (k : Nat) (hk : k < 2) :
    t.vg.load (t.vg.gpr .x1 + BitVec.ofNat 64 (16 * k)) 16 = some p.rk[k]! := by
  rw [c.frame.gpr .x1 (by decide), load_congr (a := s.vg.gpr .x1 + BitVec.ofNat 64 (16 * k))
    (n := 16) c.frame.rd c.frame.wr ?_]
  · exact h.keys k (by have := h.rounds; rw [h.length]; omega)
  rw [c.mem]
  refine untouched _ _ _ _ _ (by have := h.fits; omega) fun j hj => ?_
  rw [add_ofNat]; have := h.apart (16 * k + j) (by omega); omega

/-! Each loop checks its count before entering and ends with ADD, SUBS, B.NE. -/

private theorem loop (r : Reg) (body : List Ins) (Q : Nat → S → Prop) (m : Nat)
    (init : Q 0 t) (x : (t.vg.gpr r).toNat = m)
    (step : ∀ j v, Q j v → j < m → ∃ w, Runs body v w ∧ Q (j+1) w ∧
      w.vg.gpr r = v.vg.gpr r - 1 ∧ I.eval (.flags .ne) w = some (!decide (w.vg.gpr r = 0))) :
    ∃ u tr, Exec I (.ite (.vg (.zero .x r)) (.block []) (.loop (.block body) (.flags .ne)))
      t tr u ∧ Q m u := by
  by_cases hm : m = 0
  · rw [hm]
    exact ⟨t, _, Exec.iteT (by rw [eval_cbz x, decide_eq_true hm]) (Exec.block rfl), init⟩
  obtain ⟨u, _, e, q⟩ := count_down r body Q (by omega) init x step
  exact ⟨u, _, Exec.iteF (by rw [eval_cbz x, decide_eq_false hm]) e, q⟩


private theorem finish {stride : Nat} {r : Reg} {body : List Ins}
    (c : Cursor p d s i t) (hs : stride ≤ 8) (hr : r ∈ [Reg.x3, .x4, .x5])
    (run : Runs body t u) (f : Frame t u ctrVectors [])
    (mem : u.vg.mem = cbcStores s.vg.mem (s.vg.gpr .x2) (p.output d) (i+stride))
    (regs : ready p d (i+stride) u) :
    ∃ w, Runs (body ++ [.vg (.addImm .x .x2 .x2 (16 * stride)), .subsImm r r 1]) t w ∧
      Cursor p d s (i+stride) w ∧ w.vg.gpr r = t.vg.gpr r - 1 ∧
      I.eval (.flags .ne) w = some (!decide (w.vg.gpr r = 0)) ∧
      ∀ x, x ≠ .x2 → x ≠ r → w.vg.gpr x = t.vg.gpr x := by
  obtain ⟨w, a, ptr, cnt, flag, k⟩ := advance u r (by rintro rfl; contradiction) (16 * stride) (by omega)
  have v : w.vg.v = u.vg.v := funext fun x => k.frame.v x (by simp)
  refine ⟨w, run.append a, ⟨⟨k.2.trans mem, c.frame.trans ((f.mono (by simp) (by simp)).trans
    (k.frame.mono (by simp) (by simp at hr ⊢; exact Or.inr hr)))⟩, ?_, ?_⟩, ?_, flag, fun x hx hx' => ?_⟩
  · rw [ptr, f.gpr _ (by simp), c.ptr, add_ofNat, Nat.mul_add]
  · unfold ready at *; rwa [v]
  · rw [cnt, f.gpr _ (by simp)]
  · rw [k.frame.gpr _ (by simp [hx, hx']), f.gpr _ (by simp)]

/-! Schedule loads for both entry sequences. -/

private def middleRegs : List VReg :=
  [.v18,.v19,.v20,.v21,.v22,.v23,.v24,.v25,.v26,.v27,.v28,.v29,.v30]

private theorem loads (t : S) (rk : List (BitVec 128)) (hk : Keys t rk)
    (off m : Nat) (hm : m + off ≤ rk.length) (hl : rk.length ≤ 15)
    (key : Nat → VReg) (vs : List VReg)
    (mem : ∀ j < m, key (j+off) ∈ vs)
    (inj : ∀ j < m, ∀ k < m, key (j+off) = key (k+off) → j = k) :
    ∃ u, Runs ((List.range m).map fun j => .vg (.ldrq (key (j+off)) .x1 (16 * (j+off)))) t u ∧
      Keeps t u vs [] ∧ ∀ j < m, u.vg.v (key (j+off)) = rk[j+off]! := by
  rw [List.map_eq_flatMap]
  apply runs_range _ (fun l u => Keeps t u vs [] ∧ ∀ j < l, u.vg.v (key (j+off)) = rk[j+off]!)
    ⟨⟨Frame.refl _ _ _, rfl⟩, fun j hj => by omega⟩
  intro j u hj ⟨k, prev⟩
  have load := hk.keep k (by simp) (j+off) (by omega)
  obtain ⟨w, run, val, k'⟩ : ∃ w, Runs [.vg (.ldrq (key (j+off)) .x1 (16 * (j+off)))] u w ∧
      w.vg.v (key (j+off)) = rk[j+off]! ∧ Keeps u w [key (j+off)] [] := by
    apply runOf
    · rw [execBlock_acc]
      a64_run [VG.AArch64.addr, Nat.mul_mod_right, show 16 * (j+off) < 4096 * 16 by omega, load]
      rfl
    · refine ⟨by simp, ⟨⟨fun _ _ => rfl, fun x hx => ?_, rfl, rfl, rfl⟩, rfl⟩⟩
      simp only [List.mem_singleton] at hx; simp [hx]
  refine ⟨w, run, k.trans (k'.mono (by simp [mem j hj]) (by simp)), fun l h => ?_⟩
  by_cases e : l = j
  · subst l; exact val
  rw [k'.frame.v _ (by simpa using fun eq => e (inj l (by omega) j hj eq)), prev l (by omega)]

private theorem encMem : ∀ i < 13, encKey (i+1) ∈ middleRegs := by decide
private theorem encInj : ∀ i < 13, ∀ j < 13, encKey (i+1) = encKey (j+1) → i = j := by decide
private theorem encMid : ∀ i, 1 ≤ i → i < 14 → encKey i ∈ middleRegs := by decide
private theorem decMem : ∀ i < 15, decKey i ∈ [.v16,.v17] ++ middleRegs := by decide
private theorem decInj : ∀ i < 15, ∀ j < 15, decKey i = decKey j → i = j := by decide
private theorem decMid : ∀ i, 2 ≤ i → i ≤ 14 → decKey i ∈ middleRegs := by decide
private theorem decLane : ∀ i ≤ 14, decKey i ∉ ctrLanes := by decide
private theorem midWork : ∀ v ∈ middleRegs, v ∉ work := by decide

private theorem encSetup (h : CbcPre p count s) :
    ∃ t, Runs (cbcEncSetup p.n) s t ∧ Cursor p false s 0 t ∧ (t.vg.gpr .x3).toNat = count := by
  have hn := h.rounds
  have hl := h.length
  have k0 : s.vg.load (s.vg.gpr .x1) 16 = some p.rk[0]! := by simpa using h.keys 0 (by omega)
  have kn := h.keys p.n (by omega)
  obtain ⟨u, a, k, vn, v0⟩ : ∃ u, Runs [.vg (.ldrq .v16 .x1 (16 * p.n)), .vg (.ldrq .v17 .x1 0),
      .vg (.vop (.logic .eor .v17 .v17 .v16))] s u ∧ Keeps s u [.v16,.v17] [] ∧
      u.vg.v .v16 = p.rk[p.n]! ∧ u.vg.v .v17 = p.rk[0]! ^^^ p.rk[p.n]! := by
    apply runOf
    · rw [execBlock_acc]
      a64_run [VG.AArch64.addr, Nat.mul_mod_right, show 16 * p.n < 4096 * 16 by omega,
        kn, load_setV, BitVec.add_zero, k0]
      rfl
    · unfold Keeps; a64_out
  obtain ⟨v, b, l, keys⟩ := loads u p.rk (h.keys.keep k (by decide)) 1 (p.n-1)
    (by omega) (by omega) encKey middleRegs (fun i hi => encMem i (by omega))
    (fun i hi j hj => encInj i (by omega) j (by omega))
  have kl : Keeps s v ctrVectors [] :=
    (k.mono (by decide) (by decide)).trans (l.mono (by decide) (by decide))
  have iv : v.vg.load (v.vg.gpr .x0) 16 = some p.iv := by
    rw [kl.frame.gpr _ (by simp), load_congr kl.frame.rd kl.frame.wr (by rw [kl.2])]
    exact h.iv
  obtain ⟨w, e, z, chain⟩ : ∃ w, Runs [.vg (.ldrq .v31 .x0 0), .vg (.vop (.logic .eor .v31 .v31 .v16))]
      v w ∧ Keeps v w [.v31] [] ∧ w.vg.v .v31 = p.iv ^^^ v.vg.v .v16 := by
    apply runOf
    · rw [execBlock_acc]; a64_run [VG.AArch64.addr, BitVec.add_zero, iv]; rfl
    · unfold Keeps; a64_out
  have all := kl.trans (z.mono (by decide) (by decide))
  refine ⟨w, (a.append b).append e, ⟨⟨all.2, all.frame.mono (by simp) (by simp)⟩,
    by rw [all.frame.gpr _ (by simp)]; simp, ?_⟩, by rw [all.frame.gpr _ (by simp), h.x3]⟩
  simp only [ready, Bool.false_eq_true, ↓reduceIte, Cbc.chain, chain, z.frame.v .v16 (by decide),
    z.frame.v .v17 (by decide), l.frame.v .v16 (by decide), l.frame.v .v17 (by decide), vn, v0, true_and]
  rintro (_|i) hi hi'
  · omega
  rw [z.frame.v _ (fun e => midWork _ (encMid _ hi (by omega)) (List.mem_append_right _ (by simp [e])))]
  exact keys i (by omega)


/-! Encryption carries the ciphertext before the final XOR in v31.
The final key cancels the copy folded into the first round key. -/

private theorem first (a b c k : BitVec 128) :
    step false (a ^^^ k) (b ^^^ (c ^^^ k)) = step false (b ^^^ a) c := by
  have e : (a ^^^ k) ^^^ (b ^^^ (c ^^^ k)) = (b ^^^ a) ^^^ c := by
    calc
      _ = (k ^^^ k) ^^^ ((b ^^^ a) ^^^ c) := by ac_rfl
      _ = _ := by rw [BitVec.xor_self, BitVec.zero_xor]
  simp only [step, last, Bool.false_eq_true, ↓reduceIte, e]

private theorem encMix (t : S) (k : VReg) :
    ∃ u, Runs [.vg (.vop (.aese .v31 k)), .vg (.vop (.aesmc .v31 .v31))] t u ∧
      Keeps t u [.v31] [] ∧ u.vg.v .v31 = step false (t.vg.v .v31) (t.vg.v k) := by
  apply runOf
  · rw [execBlock_acc]; a64_run [ne_eq]; rfl
  · unfold Keeps; a64_out
    simp [step, last, gcm8x192.aese_eq, gcm8x192.aesMixColumns_eq]

private theorem encBody (h : CbcPre p count s) (c : Cursor p false s i t) (hi : i < count) :
    ∃ w, Runs (cbcEncBody p.n) t w ∧ Cursor p false s (i+1) w ∧
      w.vg.gpr .x3 = t.vg.gpr .x3 - 1 ∧ I.eval (.flags .ne) w = some (!decide (w.vg.gpr .x3 = 0)) := by
  have hn := h.rounds
  have hl := h.length
  have ⟨chain, vn, v0, keys⟩ := (show t.vg.v .v31 = p.chain i ^^^ p.rk[p.n]! ∧
      t.vg.v .v16 = p.rk[p.n]! ∧ t.vg.v .v17 = p.rk[0]! ^^^ p.rk[p.n]! ∧
      ∀ k, 1 ≤ k → k < p.n → t.vg.v (encKey k) = p.rk[k]! from c.regs)
  have inp : t.vg.load (t.vg.gpr .x2) 16 = some (p.input i) := by simpa using c.read h 0 hi
  obtain ⟨u, a, k, v⟩ : ∃ u, Runs [.vg (.ldrq .v0 .x2 0), .vg (.vop (.logic .eor .v0 .v0 .v17))] t u ∧
      Keeps t u [.v0] [] ∧ u.vg.v .v0 = p.input i ^^^ t.vg.v .v17 := by
    apply runOf
    · rw [execBlock_acc]; a64_run [VG.AArch64.addr, BitVec.add_zero, inp]; rfl
    · unfold Keeps; a64_out
  obtain ⟨u₁, b, l, v₁⟩ := encMix u .v0
  let x := p.input i ^^^ p.chain i
  let vs : List VReg := [.v0,.v31]
  have keep : Keeps t u₁ vs [] := (k.mono (by decide) (by decide)).trans (l.mono (by decide) (by decide))
  have eq : u₁.vg.v .v31 = (p.rk.take 1).foldl (step false) x := by
    rw [v₁, v, k.frame.v _ (by decide), chain, v0, first, List.take_add_one,
      List.getElem?_eq_getElem (show 0 < p.rk.length by omega), getElem!_pos p.rk 0 (by omega)]
    rfl
  have outside (j : Nat) (hj : 1 ≤ j) (hj' : j < p.n) : encKey j ∉ vs := by
    have := midWork _ (encMid j hj (by omega))
    exact fun e => this ((by decide : ∀ r ∈ [.v0,.v31], r ∈ work) _ e)
  obtain ⟨u₂, mid, keep₂, v₂⟩ := runs_range _
    (fun m z => Keeps t z vs [] ∧ z.vg.v .v31 = (p.rk.take (m+1)).foldl (step false) x)
    ⟨keep, eq⟩ (p.n-2) (fun j z hj ⟨f, val⟩ => by
      obtain ⟨w, run, f', e⟩ := encMix z (encKey (j+1))
      refine ⟨w, run, f.trans (f'.mono (by decide) (by decide)), ?_⟩
      rw [e, val, f.frame.v _ (outside _ (by omega) (by omega)), keys _ (by omega) (by omega),
        List.take_add_one (i := j+1), List.getElem?_eq_getElem (show j+1 < p.rk.length by omega),
        List.foldl_append, getElem!_pos p.rk (j+1) (by omega)]
      rfl)
  rw [show p.n-2+1 = p.n-1 by omega] at v₂
  have wr : InRegions u₂.vg.wr (u₂.vg.gpr .x2) 16 := by
    rw [keep₂.frame.wr, keep₂.frame.gpr _ (by simp)]
    simpa using c.writable h 0 hi
  let y := last false (u₂.vg.v .v31) (u₂.vg.v (encKey (p.n-1)))
  obtain ⟨w, e, f, mem, val⟩ : ∃ w, Runs [.vg (.vop (.aese .v31 (encKey (p.n-1)))),
      .vg (.vop (.logic .eor .v0 .v31 .v16)), .vg (.strq .v0 .x2 0)] u₂ w ∧ Frame u₂ w vs [] ∧
      w.vg.mem = u₂.vg.mem.write (u₂.vg.gpr .x2) 16 (y ^^^ u₂.vg.v .v16) ∧ w.vg.v .v31 = y := by
    apply runOf
    · rw [execBlock_acc]; a64_run [VG.AArch64.addr, BitVec.add_zero]; rfl
    · unfold vs; a64_out <;> simp [y, v₂, last, gcm8x192.aese_eq]
  have out : y ^^^ u₂.vg.v .v16 = p.chain (i+1) := by
    unfold y
    rw [v₂, keep₂.frame.v _ (outside _ (by omega) (by omega)), keys _ (by omega) (by omega),
      keep₂.frame.v _ (by decide), vn]; rfl
  have ff := keep₂.frame.trans f
  obtain ⟨z, run, next, sub, flag, _⟩ := finish (r := .x3) (stride := 1) c (by decide) (by decide)
    (((a.append b).append mid).append e) (ff.mono (by decide) (by decide)) (by
      rw [mem, out, keep₂.frame.gpr _ (by simp), c.ptr, keep₂.2, c.mem]; rfl) (by
      simp only [ready, Bool.false_eq_true, ↓reduceIte, val, ← out, keep₂.frame.v .v16 (by decide),
        ff.v .v16 (by decide), ff.v .v17 (by decide), vn, v0, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, true_and]
      intro j hj hj'; rw [ff.v _ (outside _ hj hj'), keys j hj hj'])
  refine ⟨z, ?_, next, sub, flag⟩
  simpa only [cbcEncBody, cbcEncRounds, List.append_assoc, List.cons_append, List.nil_append] using run

end cbc

theorem cbcEnc_correct {p : Cbc} {count : Nat} {s : S} (h : CbcPre p count s) :
    ∃ t tr, Exec I (cbcEnc p.n) s tr t ∧ CbcPost false p count s t := by
  obtain ⟨u, ⟨_, a⟩, init, cnt⟩ := cbc.encSetup h
  obtain ⟨t, _, e, c⟩ := cbc.loop .x3 (cbcEncBody p.n) (cbc.Cursor p false s) count init cnt
    fun _ _ => cbc.encBody h
  exact ⟨t, _, Exec.seq (Exec.block a) e, c.toCbcPost⟩

namespace cbc
variable {p : Cbc} {count i : Nat} {s t : S}


private theorem decSetup (h : CbcPre p count s) :
    ∃ t, Runs (cbcDecSetup p.n) s t ∧ Cursor p true s 0 t ∧
      (t.vg.gpr .x4).toNat = count / 8 ∧ (t.vg.gpr .x5).toNat = count % 8 := by
  have hn := h.rounds
  have hl := h.length
  obtain ⟨u, a, k, v⟩ : ∃ u, Runs [.vg (.ldrq .v31 .x0 0)] s u ∧ Keeps s u [.v31] [] ∧
      u.vg.v .v31 = p.iv := by
    apply runOf
    · rw [execBlock_acc]; a64_run [VG.AArch64.addr, BitVec.add_zero, h.iv]; rfl
    · unfold Keeps; a64_out
  obtain ⟨z, b, l, keys⟩ := loads u p.rk (h.keys.keep k (by decide)) 0 (p.n+1)
    (by omega) (by omega) decKey ([.v16,.v17] ++ middleRegs) (fun i hi => decMem i (by omega))
    (fun i hi j hj => decInj i (by omega) j (by omega))
  obtain ⟨w, e, f, x4, x5⟩ : ∃ w, Runs [.vg (.lsr .x .x4 .x3 3), .andImm .x5 .x3 3 0] z w ∧
      Keeps z w [] [.x4,.x5] ∧ w.vg.gpr .x4 = z.vg.gpr .x3 >>> 3 ∧
      w.vg.gpr .x5 = z.vg.gpr .x3 &&& Rind.AArch64.bitMask 3 0 := by
    apply runOf
    · rw [execBlock_acc]; a64_run [ne_eq]; rfl
    · unfold Keeps; a64_out
  have kl : Keeps s z ctrVectors [] :=
    (k.mono (by decide) (by decide)).trans (l.mono (by decide) (by decide))
  have x3 : (z.vg.gpr .x3).toNat = count := by rw [kl.frame.gpr _ (by simp), h.x3]
  refine ⟨w, (a.append b).append e, ⟨⟨f.2.trans kl.2, (kl.frame.mono (by simp) (by simp)).trans
      (f.frame.mono (by simp) (by decide))⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [f.frame.gpr _ (by decide), kl.frame.gpr _ (by simp)]; simp
  · simp only [ready, ↓reduceIte, Cbc.prev, f.frame.v _ (by simp), l.frame.v .v31 (by decide), v,
      true_and]
    exact fun j _ hj => keys j (by omega)
  · rw [x4, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, x3]
  · rw [x5, BitVec.toNat_and, x3, show (Rind.AArch64.bitMask 3 0).toNat = 2^3 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]

/-! Both decryption loops apply exactly the same sequence to each live lane. -/

private def decOps (mix : Bool) (k : VReg) (j : Nat) : List Ins :=
  .vg (.vop (.aesd (lane j) k)) ::
    if mix then [.vg (.vop (.aesimc (lane j) (lane j)))] else []

private theorem decOne (mix : Bool) (k : VReg) (j : Nat) (t : S) :
    ∃ u, Runs (decOps mix k j) t u ∧
      u.vg.v (lane j) = (if mix then step true else last true) (t.vg.v (lane j)) (t.vg.v k) ∧
      Keeps t u [lane j] [] := by
  cases mix <;> apply runOf
  all_goals first
    | (rw [execBlock_acc]; a64_run [decOps]; rfl)
    | (unfold Keeps; a64_out; simp [step, last, aesd_eq, aesimc_eq])

private theorem decRound (m : Nat) (hm : m = 1 ∨ m = 8) (mix : Bool) (k : VReg)
    (hk : k ∉ ctrLanes) (t : S) :
    ∃ u, Runs ((List.range m).flatMap (decOps mix k)) t u ∧ Keeps t u ctrLanes [] ∧
      ∀ j < m, u.vg.v (lane j) = (if mix then step true else last true) (t.vg.v (lane j)) (t.vg.v k) := by
  rcases hm with rfl | rfl
  · obtain ⟨u, run, val, keep⟩ := decOne mix k 0 t
    refine ⟨u, ?_, keep.mono (by decide) (by simp), fun j hj => ?_⟩
    · simpa using run
    · rwa [show j = 0 by omega]
  · exact allLanes _ _ _ hk (decOne mix k) t

private def decRounds (n m : Nat) : List Ins :=
  (List.range (n-1)).flatMap (fun i => (List.range m).flatMap (decOps true (decKey i))) ++
  (List.range m).flatMap (decOps false (decKey (n-1)))

private theorem decCipher (h : CbcPre p count s) (m : Nat) (hm : m = 1 ∨ m = 8)
    (keys : ∀ j ≤ p.n, t.vg.v (decKey j) = p.rk[j]!)
    (inp : ∀ j < m, t.vg.v (lane j) = p.input (i+j)) :
    ∃ u, Runs (decRounds p.n m) t u ∧ Keeps t u ctrLanes [] ∧
      ∀ j < m, u.vg.v (lane j) ^^^ p.rk[p.n]! = result true p.n (p.input (i+j)) p.rk := by
  have hn := h.rounds
  have hl := h.length
  obtain ⟨u, run, keep, lanes⟩ := runs_range _
    (fun k u => Keeps t u ctrLanes [] ∧ ∀ j < m,
      u.vg.v (lane j) = (p.rk.take k).foldl (step true) (p.input (i+j)))
    ⟨⟨Frame.refl _ _ _, rfl⟩, inp⟩ (p.n-1) (fun k z hk ⟨f, l⟩ => by
      obtain ⟨w, r, f', l'⟩ := decRound m hm true (decKey k) (decLane _ (by omega)) z
      refine ⟨w, r, f.trans f', fun j hj => ?_⟩
      rw [l' j hj, l j hj, f.frame.v _ (decLane k (by omega)), keys k (by omega),
        List.take_add_one, List.getElem?_eq_getElem (show k < p.rk.length by omega),
        List.foldl_append, getElem!_pos p.rk k (by omega)]
      rfl)
  obtain ⟨w, e, f, l⟩ := decRound m hm false (decKey (p.n-1)) (decLane _ (by omega)) u
  refine ⟨w, run.append e, keep.trans f, fun j hj => ?_⟩
  rw [l j hj, lanes j hj, keep.frame.v _ (decLane _ (by omega)), keys _ (by omega)]
  rfl


private def decLoad (m : Nat) : List Ins :=
  [.vg (.ldrq .v16 .x1 0), .vg (.ldrq .v17 .x1 16)] ++
    if m = 1 then [.vg (.ldrq .v0 .x2 0)] else
      [.ldpQ .v0 .v1 .x2 0, .ldpQ .v2 .v3 .x2 32, .ldpQ .v4 .v5 .x2 64, .ldpQ .v6 .v7 .x2 96]

private def scratch : List VReg := ctrLanes ++ [.v16,.v17]

private theorem decStart (h : CbcPre p count s) (c : Cursor p true s i t)
    (m : Nat) (hm : m = 1 ∨ m = 8) (hi : i+m ≤ count) :
    ∃ u, Runs (decLoad m ++ decRounds p.n m) t u ∧ Keeps t u scratch [] ∧
      ∀ j < m, u.vg.v (lane j) ^^^ p.rk[p.n]! = result true p.n (p.input (i+j)) p.rk := by
  have k0 : t.vg.load (t.vg.gpr .x1) 16 = some p.rk[0]! := by
    simpa using c.key h (by omega) 0 (by decide)
  have k1 : t.vg.load (t.vg.gpr .x1 + 16#64) 16 = some p.rk[1]! := c.key h (by omega) 1 (by decide)
  have x0 : t.vg.load (t.vg.gpr .x2) 16 = some (p.input i) := by
    simpa using c.read h 0 (by omega)
  obtain ⟨z, a, f, v16, v17, inp⟩ : ∃ z, Runs (decLoad m) t z ∧ Keeps t z scratch [] ∧
      z.vg.v .v16 = p.rk[0]! ∧ z.vg.v .v17 = p.rk[1]! ∧
      ∀ j < m, z.vg.v (lane j) = p.input (i+j) := by
    rcases hm with rfl | rfl
    · apply runOf
      · rw [execBlock_acc]; a64_run [decLoad, VG.AArch64.addr, BitVec.add_zero, load_setV, x0, k0, k1]; rfl
      · unfold Keeps scratch ctrLanes; simp only [List.cons_append, List.nil_append]; a64_out
        intro j hj; rw [show j = 0 by omega]; rfl
    · have x1 := c.read h 1 (by omega)
      have x2 := c.read h 2 (by omega)
      have x3 := c.read h 3 (by omega)
      have x4 := c.read h 4 (by omega)
      have x5 := c.read h 5 (by omega)
      have x6 := c.read h 6 (by omega)
      have x7 := c.read h 7 (by omega)
      simp only [Nat.reduceMul] at x1 x2 x3 x4 x5 x6 x7
      apply runOf
      · rw [execBlock_acc]
        a64_run [decLoad, show ¬ (8:Nat) = 1 by decide, VG.AArch64.addr, BitVec.add_zero, load_setV,
          Rind.AArch64.ldQ, k0, k1, x0, x1, x2, x3, x4, x5, x6, x7]
        rfl
      · unfold Keeps scratch ctrLanes; simp only [List.cons_append, List.nil_append]; a64_out
        intro j hj; interval_cases j <;> rfl
  have regs := c.regs
  simp only [ready, ↓reduceIte] at regs
  obtain ⟨w, b, g, vals⟩ := decCipher h m hm (t := z) (by
    rintro (_|_|j) hj
    · exact v16
    · exact v17
    rw [f.frame.v _ (fun e => midWork _ (decMid _ (by omega) (by have := h.rounds; omega))
      ((by decide : ∀ v ∈ scratch, v ∈ work) _ e)), regs.2 _ (by omega) hj]) inp
  exact ⟨w, a.append b, f.trans (g.mono (by decide) (by simp)), vals⟩

private theorem decReady (h : CbcPre p count s) (c : Cursor p true s i t)
    {u : S} (f : Frame t u work []) {j : Nat} (chain : u.vg.v .v31 = p.prev j) :
    ready p true j u := by
  have regs := c.regs
  simp only [ready, ↓reduceIte] at regs ⊢
  refine ⟨chain, fun k hk hk' => ?_⟩
  rw [f.v _ (midWork _ (decMid _ hk (by have := h.rounds; omega))), regs.2 k hk hk']

private theorem decTail (h : CbcPre p count s) (c : Cursor p true s i t) (hi : i < count) :
    ∃ w, Runs (cbcDecTail p.n) t w ∧ Cursor p true s (i+1) w ∧
      w.vg.gpr .x5 = t.vg.gpr .x5 - 1 ∧ I.eval (.flags .ne) w = some (!decide (w.vg.gpr .x5 = 0)) := by
  obtain ⟨u, run, k, vals⟩ := decStart h c 1 (by decide) hi
  have x : u.vg.load (u.vg.gpr .x2) 16 = some (p.input i) := by
    rw [k.frame.gpr _ (by simp), load_congr k.frame.rd k.frame.wr (by rw [k.2])]
    simpa using c.read h 0 hi
  have wr : InRegions u.vg.wr (u.vg.gpr .x2) 16 := by
    rw [k.frame.wr, k.frame.gpr _ (by simp)]; simpa using c.writable h 0 hi
  have regs := c.regs
  simp only [ready, ↓reduceIte] at regs
  have hn := h.rounds
  have mid := midWork _ (decMid p.n (by omega) (by omega))
  have key : u.vg.v (decKey p.n) = p.rk[p.n]! := by
    rw [k.frame.v _ (fun e => mid ((by decide : ∀ v ∈ scratch, v ∈ work) _ e)), regs.2 _ (by omega) le_rfl]
  have prev : u.vg.v .v31 = p.prev i := (k.frame.v _ (by decide)).trans regs.1
  have val : u.vg.v .v0 ^^^ p.rk[p.n]! = result true p.n (p.input i) p.rk := vals 0 (by decide)
  have ne : decKey p.n ≠ .v16 := fun e => mid (by rw [e]; decide)
  obtain ⟨v, a, f, mem, chain⟩ : ∃ v, Runs [.vg (.ldrq .v16 .x2 0),
      .vg (.vop (.logic .eor .v0 .v0 (decKey p.n))), .vg (.vop (.logic .eor .v0 .v0 .v31)),
      .vg (.strq .v0 .x2 0), .vg (.vop (.mov .v31 .v16))] u v ∧ Frame u v work [] ∧
      v.vg.mem = u.vg.mem.write (u.vg.gpr .x2) 16 (p.output true i) ∧ v.vg.v .v31 = p.input i := by
    apply runOf
    · rw [execBlock_acc]; a64_run [VG.AArch64.addr, BitVec.add_zero, x, ne, key, prev, val]; rfl
    · unfold work ctrLanes; simp only [List.cons_append, List.nil_append]; a64_out
  have ff := (k.frame.mono (by decide) (by simp)).trans f
  obtain ⟨w, e, q, sub, flag, _⟩ := finish (r := .x5) (stride := 1) c (by decide) (by decide)
    (run.append a) (ff.mono (by decide) (by simp)) (by
      rw [mem, k.2, k.frame.gpr _ (by simp), c.ptr, c.mem]; rfl) (decReady h c ff chain)
  refine ⟨w, ?_, q, sub, flag⟩
  simpa only [cbcDecTail, decLoad, decRounds, decOps, List.range_one, List.flatMap_cons,
    List.flatMap_nil, List.append_assoc, List.cons_append, List.nil_append, lane, Bool.false_eq_true, Nat.mul_one, ↓reduceIte] using e


/-! The pair at offsets 64 and 80 is written before the last three
ciphertext reloads. None of those reloads touches that pair. -/

private theorem reload (g : VG.AArch64.State) (a : Addr) (x y : BitVec 128) (j : Nat)
    (hj : j = 0 ∨ j = 16 ∨ j = 112) :
    (setMem g ((g.mem.write (a + 64#64) 16 x).write (a + 80#64) 16 y)).load
      (a + BitVec.ofNat 64 j) 16 = g.load (a + BitVec.ofNat 64 j) 16 := by
  unfold VG.AArch64.State.load
  split
  · rename_i ok
    have e : InRegions (g.rd ++ g.wr) (a + BitVec.ofNat 64 j) 16 := ok
    rw [ite_eq_left e, mem_setMem, Mem.read_write_sep (by intro z hz; bv_omega) (by decide),
      Mem.read_write_sep (by intro z hz; bv_omega) (by decide)]
  · rename_i bad
    exact (ite_eq_right bad).symm

private def eight (m : Mem) (a : Addr) (f : Nat → BitVec 128) :=
  let m := (m.write (a + 64#64) 16 (f 4)).write (a + 80#64) 16 (f 5)
  let m := (m.write (a + 96#64) 16 (f 6)).write (a + 112#64) 16 (f 7)
  let m := (m.write (a + 32#64) 16 (f 2)).write (a + 48#64) 16 (f 3)
  (m.write a 16 (f 0)).write (a + 16#64) 16 (f 1)

private theorem eight_eq (m : Mem) (a : Addr) (f : Nat → BitVec 128) (i : Nat) :
    eight (cbcStores m a f i) (a + BitVec.ofNat 64 (16*i)) (fun j => f (i+j)) =
      cbcStores m a f (i+8) := by
  have e (b : Addr) (m : Mem) (g : Nat → BitVec 128) : eight m b g = cbcStores m b g 8 := by
    funext x
    simp only [eight, cbcStores, Nat.reduceMul, BitVec.add_zero, Mem.write]
    by_cases h : (x-b).toNat < 64
    · have hi (j : Nat) (hj : 64 ≤ j) (hl : j ≤ 112) :
          ¬ (x - (b + BitVec.ofNat 64 j)).toNat < 16 := by bv_omega
      simp only [hi 64 (by decide) (by decide), hi 80 (by decide) (by decide),
        hi 96 (by decide) (by decide), hi 112 (by decide) (by decide), ↓reduceIte]
      by_cases k : (x-b).toNat < 32
      · simp only [ite_eq_right (show ¬ (x - (b + 32#64)).toNat < 16 by bv_omega),
          ite_eq_right (show ¬ (x - (b + 48#64)).toNat < 16 by bv_omega)]
      · simp only [ite_eq_right (show ¬ (x-b).toNat < 16 by omega),
          ite_eq_right (show ¬ (x - (b + 16#64)).toNat < 16 by bv_omega)]
    · simp only [ite_eq_right (show ¬ (x-b).toNat < 16 by omega),
        ite_eq_right (show ¬ (x - (b + 16#64)).toNat < 16 by bv_omega),
        ite_eq_right (show ¬ (x - (b + 32#64)).toNat < 16 by bv_omega),
        ite_eq_right (show ¬ (x - (b + 48#64)).toNat < 16 by bv_omega)]
  rw [e]
  simp only [cbcStores, add_ofNat, Nat.mul_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
    Nat.reduceMul]

set_option maxHeartbeats 2000000 in
private theorem store8 (u : S) (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14)
    (read : ∀ j < 8, u.vg.load (u.vg.gpr .x2 + BitVec.ofNat 64 (16*j)) 16 = some (p.input (i+j)))
    (wr : ∀ j < 8, InRegions u.vg.wr (u.vg.gpr .x2 + BitVec.ofNat 64 (16*j)) 16)
    (prev : u.vg.v .v31 = p.prev i)
    (vals : ∀ j < 8, u.vg.v (lane j) ^^^ u.vg.v (decKey n) = result true p.n (p.input (i+j)) p.rk) :
    ∃ v, Runs (cbcDecStores n) u v ∧ Frame u v work [] ∧
      v.vg.mem = eight u.vg.mem (u.vg.gpr .x2) (fun j => p.output true (i+j)) ∧
      v.vg.v .v31 = p.input (i+7) := by
  have mid := midWork _ (decMid n (by omega) (by omega))
  simp only [work, ctrLanes, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at mid
  have x0 := read 0 (by decide)
  have x1 := read 1 (by decide)
  have x2 := read 2 (by decide)
  have x3 := read 3 (by decide)
  have x4 := read 4 (by decide)
  have x5 := read 5 (by decide)
  have x6 := read 6 (by decide)
  have x7 := read 7 (by decide)
  have w0 := wr 0 (by decide)
  have w1 := wr 1 (by decide)
  have w2 := wr 2 (by decide)
  have w3 := wr 3 (by decide)
  have w4 := wr 4 (by decide)
  have w5 := wr 5 (by decide)
  have w6 := wr 6 (by decide)
  have w7 := wr 7 (by decide)
  simp only [Nat.reduceMul] at x0 x1 x2 x3 x4 x5 x6 x7 w0 w1 w2 w3 w4 w5 w6 w7
  have erase (g : VG.AArch64.State) (m m' : Mem) : setMem (setMem g m) m' = setMem g m' := rfl
  have skip (g : VG.AArch64.State) (r : VReg) (v : BitVec 128) (m : Mem) (a : Addr) :
      (setMem (g.setV r v) m).load a 16 = (setMem g m).load a 16 := rfl
  apply runOf
  · rw [execBlock_acc]
    a64_run [cbcDecStores, Rind.AArch64.ldQ, Rind.AArch64.stQ, VG.AArch64.addr, add_ofNat,
      Fin.ofNat, load_setV, erase, skip, reload, mid, x0, x1, x2, x3, x4, x5, x6, x7]
    rfl
  · unfold work ctrLanes; simp only [List.cons_append, List.nil_append]; a64_out
    have v0 := vals 0 (by decide)
    have v1 := vals 1 (by decide)
    have v2 := vals 2 (by decide)
    have v3 := vals 3 (by decide)
    have v4 := vals 4 (by decide)
    have v5 := vals 5 (by decide)
    have v6 := vals 6 (by decide)
    have v7 := vals 7 (by decide)
    simp only [lane, VReg.succ] at v0 v1 v2 v3 v4 v5 v6 v7
    simp only [eight, Cbc.output, ↓reduceIte, v0, v1, v2, v3, v4, v5, v6, v7,
      BitVec.add_zero, Nat.add_zero]
    rfl


private theorem decEight (h : CbcPre p count s) (c : Cursor p true s i t) (hi : i+8 ≤ count) :
    ∃ w, Runs (cbcDec8 p.n) t w ∧ Cursor p true s (i+8) w ∧
      w.vg.gpr .x4 = t.vg.gpr .x4 - 1 ∧ I.eval (.flags .ne) w = some (!decide (w.vg.gpr .x4 = 0)) ∧
      w.vg.gpr .x5 = t.vg.gpr .x5 := by
  obtain ⟨u, run, k, vals⟩ := decStart h c 8 (by decide) hi
  have regs := c.regs
  simp only [ready, ↓reduceIte] at regs
  have hn := h.rounds
  have mid := midWork _ (decMid p.n (by omega) (by omega))
  have key : u.vg.v (decKey p.n) = p.rk[p.n]! := by
    rw [k.frame.v _ (fun e => mid ((by decide : ∀ v ∈ scratch, v ∈ work) _ e)), regs.2 _ (by omega) le_rfl]
  obtain ⟨v, a, f, mem, chain⟩ := store8 (p := p) (i := i) u p.n hn (by
    intro j hj
    rw [k.frame.gpr _ (by simp), load_congr k.frame.rd k.frame.wr (by rw [k.2])]
    exact c.read h j (by omega)) (by
    intro j hj; rw [k.frame.wr, k.frame.gpr _ (by simp)]; exact c.writable h j (by omega))
    ((k.frame.v _ (by decide)).trans regs.1) (by rw [key]; exact vals)
  have ff := (k.frame.mono (by decide) (by simp)).trans f
  obtain ⟨w, e, q, sub, flag, x5⟩ := finish (r := .x4) (stride := 8) c (by decide) (by decide)
    (run.append a) (ff.mono (by decide) (by simp)) (by
      rw [mem, k.2, k.frame.gpr _ (by simp), c.ptr, c.mem, eight_eq]) (decReady h c ff chain)
  refine ⟨w, ?_, q, sub, flag, x5 .x5 (by decide) (by decide)⟩
  simpa only [cbcDec8, decLoad, decRounds, decOps, List.map_eq_flatMap, List.append_assoc,
    List.cons_append, List.nil_append, Bool.false_eq_true, show ¬ (8:Nat) = 1 by decide,
    Nat.reduceMul, ↓reduceIte] using! e

end cbc

/-- The by-eight loop leaves the last input ciphertext in v31 for the
scalar tail. Together they write exactly the CBC plaintext. -/
theorem cbcDec_correct {p : Cbc} {count : Nat} {s : S} (h : CbcPre p count s) :
    ∃ t tr, Exec I (cbcDec p.n) s tr t ∧ CbcPost true p count s t := by
  have test : I.eval (.vg (.zero .x .x3)) s = some (s.vg.gpr .x3 == 0) := rfl
  have cnt := h.x3
  by_cases zero : count = 0
  · rw [zero]
    exact ⟨s, _, Exec.seq (Exec.block rfl) (Exec.seq
      (Exec.iteT (by rw [test]; simp; bv_omega) (Exec.block rfl)) (Exec.block rfl)),
      rfl, Frame.refl _ _ _⟩
  obtain ⟨u, ⟨_, a⟩, init, x4, x5⟩ := cbc.decSetup h
  obtain ⟨v, _, b, cur, rem⟩ := cbc.loop .x4 (cbcDec8 p.n)
    (fun j t => cbc.Cursor p true s (8*j) t ∧ (t.vg.gpr .x5).toNat = count % 8)
    (count/8) ⟨init, x5⟩ x4 (by
      intro j t ⟨c, tail⟩ hj
      obtain ⟨w, e, q, sub, flag, keep⟩ := cbc.decEight h c (by omega)
      rw [Nat.mul_add, Nat.mul_one]
      exact ⟨w, e, ⟨q, by rw [keep, tail]⟩, sub, flag⟩)
  obtain ⟨w, _, e, post⟩ := cbc.loop .x5 (cbcDecTail p.n)
    (fun j t => cbc.Cursor p true s (8*(count/8)+j) t) (count%8) cur rem
    (fun j t q hj => cbc.decTail (i := 8 * (count / 8) + j) h q (by omega))
  rw [Nat.div_add_mod] at post
  exact ⟨w, _, Exec.seq (Exec.block rfl) (Exec.seq
    (Exec.iteF (by rw [test]; simp; bv_omega) (Exec.seq (Exec.block a) (Exec.seq b e)))
    (Exec.block rfl)), post.toCbcPost⟩

end rind.aarch64.aesBlock
