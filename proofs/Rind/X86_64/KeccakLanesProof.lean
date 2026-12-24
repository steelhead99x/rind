module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.KeccakWordsProof
public import Rind.X86_64.KeccakPermuteProof
public import VerifiedGarbage.Proof.MlKem.X86_64.S4Squeeze
@[expose] public section

/-!
# `permute4`, `permute8` and `absorb8`

Each runs `KeccakLanes.round` 24 times, on four states in YMM registers or eight in ZMM. Its
instructions act on every 64-bit element alike, so `Op.run` follows one state's lanes as terms. The
kernel evaluates the round on them once, for both widths, and compares each register with what θ, ρ,
π, χ and ι leave there (`outT`), which is FIPS 202's round (`outT_eval`). `KeccakWords.run` follows
the loads before the rounds and the stores after.
-/

open VG VG.X86_64 Rind.X86_64.KeccakLanes rind.spec rind.x86_64.asm rind.x86_64.block rind.x86_64.taint
open rind.x86_64.keccakPermute (T parT rotT colC colD laneB parT_eval rotateLeft_zero nextT nextT_eval chiT
  chiT_eval pack pack_lo pack_hi rcs rc_words read_words sub_rax length_keccak map_range_get)
open Rind.X86_64.KeccakPermute (rho src)
open rind.x86_64.keccakWords (Bufs W run Ctx Rel run_sound)
open VG.Proof.Bignum.X86_64.Ifma (qz qz_setVz qz_setVy vi qz_lo qv qword256_cat2 qword_lane256 lane_app0 lane_app1)
open VG.Proof.Sha3.X86_64.X4R (qword_tern96 ternlogD2 qword_ror)

namespace rind.x86_64.keccakLanes

/-! ## The round on terms -/

/-- Lane `x` of row `y` after θ, ρ and π. -/
def rowT (x y : Nat) : T :=
  rotT (.xor (.xor (.lane (src x y)) (parT .lane (((x + 3 * y) % 5 + 4) % 5)))
    (.rotl (parT .lane (((x + 3 * y) % 5 + 1) % 5)) 1)) rho[src x y]!

/-- Lane `k` of the round's output. -/
def outT (k : Nat) : T :=
  let chi := fun x y => T.xor (rowT x y) (.andn (rowT ((x + 1) % 5) y) (rowT ((x + 2) % 5) y))
  if k = 0 then .xor (chi 0 0) .rc else chi (k % 5) (k / 5)

theorem rowT_eval (L : Nat → BitVec 64) (c : BitVec 64) (x y : Nat) : (rowT x y).eval L c = laneB L x y := by
  have e : (T.xor (.xor (.lane (src x y)) (parT .lane (((x + 3 * y) % 5 + 4) % 5)))
      (.rotl (parT .lane (((x + 3 * y) % 5 + 1) % 5)) 1)).eval L c = L (src x y) ^^^ colD L ((x + 3 * y) % 5) := by
    simp only [T.eval, parT_eval, colD, BitVec.xor_assoc]
  unfold rowT rotT laneB
  split
  · rename_i h; rw [e, h, rotateLeft_zero]
  · rw [T.eval, e]

/-- The terms are FIPS 202's round. -/
theorem outT_eval (L : Nat → BitVec 64) (c : BitVec 64) {k : Nat} (hk : k < 25) :
    (outT k).eval L c = (keccakRound c ((List.range 25).map L))[k]! := by
  have e := congrArg (·[k]!) (nextT_eval L c)
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk] at e
  simp only [Option.map_some, Option.getD_some] at e
  rw [← e]
  unfold outT nextT
  split <;> simp only [T.eval, rowT_eval, chiT_eval]

def set (e : Nat → T) (d : Nat) (t : T) (r : Nat) : T := bif Nat.beq r d then t else e r

/-- The register an instruction writes, and what it writes there. -/
def Op.dst : Op → Nat
  | .mov d _ | .xor d _ _ | .xor3 d _ _ | .chi d _ _ | .ror d _ _ | .rc d => d

def Op.term (e : Nat → T) : Op → T
  | .mov _ a => e a
  | .xor _ a b => .xor (e a) (e b)
  | .xor3 d a b => .xor (.xor (e d) (e a)) (e b)
  | .chi d a b => .xor (e d) (.andn (e a) (e b))
  | .ror _ a n => .rotl (e a) (64 - n)
  | .rc _ => .rc

def runT (e : Nat → T) (ops : List Op) : Nat → T := ops.foldl (fun e op => set e (Op.dst op) (Op.term e op)) e

/-- Whether an instruction names registers there are, and rotates by a count there is. -/
def Op.ok : Op → Bool
  | .mov d a => d < 32 && a < 32
  | .xor d a b | .xor3 d a b | .chi d a b => d < 32 && a < 32 && b < 32
  | .ror d a n => d < 32 && a < 32 && 0 < n && n < 64
  | .rc d => d < 32

set_option maxRecDepth 100000 in
theorem round_ok : round.all Op.ok = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem round_run : ((List.range 25).all fun k => runT .lane round k == outT k) = true := by decide +kernel

/-! ## The machine -/

theorem v_inj : ∀ r < 32, ∀ d < 32, v r = v d → r = d := by decide

/-- Lane `i` of register `r`, of the two or four a register has. -/
def lane (w : Width) (g : VG.X86_64.State) (r : Nat) (i : Nat) : BitVec 128 :=
  match w with
  | .y => lane256 (g.vy (v r)) i
  | .z => g.vz (v r) i

/-- Register `d` with lanes `F`. -/
def put (w : Width) (g : VG.X86_64.State) (d : Nat) (F : Nat → BitVec 128) : VG.X86_64.State :=
  match w with
  | .y => g.setVy (v d) (F 1 ++ F 0)
  | .z => g.setVz (v d) (F 0) (F 1) (F 2) (F 3)

/-- State `j`'s lane in register `r`. -/
theorem qz_lane (w : Width) (g : VG.X86_64.State) (r : Nat) {j : Nat} (hj : j < w.states) :
    qz g (v r) j = qword (lane w g r (j / 2)) (j % 2) := by
  cases w with
  | y => rw [qz_lo _ _ hj, qv, ← qword_lane256]; rfl
  | z => rfl

theorem qz_put (w : Width) (g : VG.X86_64.State) {d r : Nat} (hd : d < 32) (hr : r < 32) (F : Nat → BitVec 128)
    {j : Nat} (hj : j < w.states) :
    qz (put w g d F) (v r) j = if r = d then qword (F (j / 2)) (j % 2) else qz g (v r) j := by
  have e : (v r = v d) = (r = d) := propext ⟨v_inj r hr d hd, fun h => h ▸ rfl⟩
  cases w with
  | y =>
    have hj : j < 4 := hj
    rw [put, qz_setVy _ _ _ _ (by omega)]
    simp only [e, hj, ↓reduceIte]
    split
    · rw [qword256_cat2 _ _ hj]
      split
      · rw [show j / 2 = 0 by omega]
      · rw [show j / 2 = 1 by omega]
    · rfl
  | z =>
    have hj : j < 8 := hj
    rw [put, qz_setVz _ _ _ F hj]
    simp only [e]

/-- What a round's vector instructions leave alone. -/
structure Quiet (s t : S) : Prop where
  gpr : t.vg.gpr = s.vg.gpr
  mem : t.vg.mem = s.vg.mem
  other : other t = other s

theorem quiet_put (w : Width) (s : S) (d : Nat) (F : Nat → BitVec 128) :
    Quiet s { s with vg := put w s.vg d F } := by
  cases w <;> simp only [put] <;> cases v d <;> exact ⟨rfl, rfl, rfl⟩

/-- The lanes an instruction writes, `k` being the 256 bits at RSI. -/
def Op.lanes (w : Width) (g : VG.X86_64.State) (k : BitVec 256) : Op → Nat → BitVec 128
  | .mov _ a, i => lane w g a i
  | .xor _ a b, i => XBinOp.eval .pxor (lane w g a i) (lane w g b i)
  | .xor3 d a b, i => ternlog (lane w g d i) (lane w g a i) (lane w g b i) 0x96
  | .chi d a b, i => ternlog (lane w g d i) (lane w g a i) (lane w g b i) 0xD2
  | .ror _ a n, i => rorQwords (lane w g a i) (BitVec.ofNat 8 n)
  | .rc _, i => k.extractLsb' (128 * (i % 2)) 128

theorem ea_rsi (g : VG.X86_64.State) : g.ea (m .rsi 0) = g.gpr .rsi := by
  simp [State.ea, m]

theorem exec_op (w : Width) (op : Op) (s : S) {k : BitVec 256}
    (hk : s.vg.load256 (s.vg.gpr .rsi) = some k) :
    Rind.X86_64.exec (w.op op) s = some { s with vg := put w s.vg (Op.dst op) (Op.lanes w s.vg k op) } := by
  have cat (x : BitVec 256) : lane256 x 1 ++ lane256 x 0 = x := VG.Proof.Bignum.X86_64.Ifma.extract_cat x
  cases op with
  | mov d a =>
    cases w with
    | y =>
      change some { s with vg := s.vg.setVy (v d) (s.vg.vy (v a)) } = _
      simp only [put, Op.lanes, Op.dst, lane, cat]
    | z => rfl
  | rc d =>
    cases w with
    | y =>
      change ((s.vg.load256 (s.vg.ea (m .rsi 0))).map _).map _ = _
      rw [ea_rsi, hk]
      simp only [Option.map_some, put, Op.lanes, Op.dst]
      rw [show k.extractLsb' (128 * (1 % 2)) 128 ++ k.extractLsb' (128 * (0 % 2)) 128 = k from cat k]
    | z =>
      change ((s.vg.load256 (s.vg.ea (m .rsi 0))).map _).map _ = _
      rw [ea_rsi, hk]
      rfl
  | xor d a b => cases w <;> rfl
  | xor3 d a b => cases w <;> rfl
  | chi d a b => cases w <;> rfl
  | ror d a n => cases w <;> rfl

theorem rotateRight_eq (x : BitVec 64) {n : Nat} (h0 : 0 < n) (h : n < 64) : x.rotateRight n = x.rotateLeft (64 - n) := by
  rw [BitVec.rotateRight_def, BitVec.rotateLeft_def, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega),
    show 64 - (64 - n) = n by omega, BitVec.or_comm]

theorem qword_pack (c : BitVec 64) (i : Nat) {q : Nat} (hq : q < 2) :
    qword ((pack fun _ => c).extractLsb' (128 * (i % 2)) 128) q = c := by
  have : (pack fun _ => c).extractLsb' (128 * (i % 2)) 128 = c ++ c := by
    rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with h | h <;> rw [h]
    · exact pack_lo fun _ => c
    · exact pack_hi fun _ => c
  rw [this]
  rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
  · exact VG.Proof.Sha3.X86_64.X4.qword_app0 ..
  · exact VG.Proof.Sha3.X86_64.X4.qword_app1 ..

/-- Each state's lanes are the values of the terms `e`, given `L`'s. -/
def Holds (w : Width) (L : Nat → Nat → BitVec 64) (c : BitVec 64) (e : Nat → T) (s : S) : Prop :=
  ∀ r < 32, ∀ j < w.states, qz s.vg (v r) j = (e r).eval (L j) c

theorem op_val {w : Width} {L : Nat → Nat → BitVec 64} {c : BitVec 64} {e : Nat → T} {s : S}
    (h : Holds w L c e s) {op : Op} (ok : Op.ok op = true) {j : Nat} (hj : j < w.states) :
    qword (Op.lanes w s.vg (pack fun _ => c) op (j / 2)) (j % 2) = (Op.term e op).eval (L j) c := by
  have hq : j % 2 < 2 := Nat.mod_lt _ (by decide)
  have R (r : Nat) (hr : r < 32) : qword (lane w s.vg r (j / 2)) (j % 2) = (e r).eval (L j) c := by
    rw [← qz_lane w s.vg r hj]; exact h r hr j hj
  cases op <;> simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at ok <;>
    simp only [Op.lanes, Op.term, T.eval]
  · exact R _ ok.2
  · rw [XBinOp.eval, VG.Proof.Sha3.X86_64.X4R.qword_xor, R _ ok.1.2, R _ ok.2]
  · rw [qword_tern96, R _ ok.1.1, R _ ok.1.2, R _ ok.2]
  · rw [ternlogD2, VG.Proof.Sha3.X86_64.X4R.qword_xor, R _ ok.1.1, BitVec.xor_comm, ← R _ ok.1.2, ← R _ ok.2]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [qword, hi, show 64 * (j % 2) + i < 128 by omega]
  · rename_i d a n
    rw [qword_ror _ _ hq, R _ ok.1.1.2, show (BitVec.ofNat 8 n).toNat % 64 = n by simp; omega]
    exact rotateRight_eq _ ok.1.2 ok.2
  · exact qword_pack c _ hq

/-- The round's instructions do what their terms say. -/
theorem run_ops {w : Width} {L : Nat → Nat → BitVec 64} {c : BitVec 64} :
    ∀ (ops : List Op) (e : Nat → T) (s : S), ops.all Op.ok = true → Holds w L c e s →
      s.vg.load256 (s.vg.gpr .rsi) = some (pack fun _ => c) →
      ∃ t tr, execBlock I (ops.map w.op) s = some (t, tr) ∧ Quiet s t ∧ Holds w L c (runT e ops) t
  | [], e, s, _, h, _ => ⟨s, [], rfl, ⟨rfl, rfl, rfl⟩, h⟩
  | op :: ops, e, s, ok, h, hk => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    have hx := exec_op w op s hk
    have q := quiet_put w s (Op.dst op) (Op.lanes w s.vg (pack fun _ => c) op)
    have hd : Op.dst op < 32 := by
      have := ok.1
      cases op <;> simp only [Op.ok, Bool.and_eq_true, decide_eq_true_eq] at this <;> simp only [Op.dst] <;> omega
    have h' : Holds w L c (set e (Op.dst op) (Op.term e op))
        { s with vg := put w s.vg (Op.dst op) (Op.lanes w s.vg (pack fun _ => c) op) } := by
      intro r hr j hj
      rw [qz_put w s.vg hd hr _ hj]
      simp only [set, Bool.cond_eq_ite, Nat.beq_eq]
      split
      · exact op_val h ok.1 hj
      · exact h r hr j hj
    have ho := q.other
    simp only [other, Prod.mk.injEq] at ho
    have hg : (put w s.vg (Op.dst op) (Op.lanes w s.vg (pack fun _ => c) op)).gpr = s.vg.gpr := q.gpr
    have hm : (put w s.vg (Op.dst op) (Op.lanes w s.vg (pack fun _ => c) op)).mem = s.vg.mem := q.mem
    obtain ⟨t, tr, ht, q', hh⟩ := run_ops ops _ _ ok.2 h' (by
      rw [← hk]
      simp only [State.load256, hg, hm, ho.1, ho.2.1])
    refine ⟨t, (Rind.X86_64.addrs (w.op op) s).map Leak.addr ++ tr, ?_,
      ⟨q'.gpr.trans q.gpr, q'.mem.trans q.mem, q'.other.trans q.other⟩, hh⟩
    simp only [List.map_cons, execBlock, hx, ht, Option.map_some]

/-! ## 24 rounds -/

/-- State `j`'s lanes, after some rounds, in registers 0 to 24. -/
def InRegs (w : Width) (L : Nat → List (BitVec 64)) (s : S) : Prop :=
  ∀ k < 25, ∀ j < w.states, qz s.vg (v k) j = (L j)[k]!

/-- After `j` rounds on the entry `e`'s states `S0`. -/
structure Inv (w : Width) (e : S) (S0 : Nat → List (BitVec 64)) (j : Nat) (s : S) : Prop where
  gpr : ∀ r, r ∉ [.rax, .rsi] → s.vg.gpr r = e.vg.gpr r
  other : other s = other e
  mem : s.vg.mem = e.vg.mem
  rax : s.vg.gpr .rax = BitVec.ofNat 64 (24 - j)
  rsi : s.vg.gpr .rsi = e.vg.gpr .rsi + BitVec.ofNat 64 (64 + 32 * j)
  regs : InRegs w (fun i => keccak j (S0 i)) s

theorem permute_pass {w : Width} {e s : S} {S0 : Nat → List (BitVec 64)} {dst : Nat} (he : PermutePre dst e)
    (hS : ∀ i, (S0 i).length = 25) {j : Nat} (hj : j < 24) (h : Inv w e S0 j s) :
    ∃ s' tr, Exec I (.block (pass w)) s tr s' ∧
      Rind.X86_64.isa.eval (.vg .ne) s' = some (decide (j + 1 < 24)) ∧ Inv w e S0 (j + 1) s' := by
  have ho := h.other
  simp only [keccakLanes.other, Prod.mk.injEq] at ho
  have hk : s.vg.load256 (s.vg.gpr .rsi) = some (pack fun _ => rcs j) := by
    have hin : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rsi) 32 := by
      rw [h.rsi, ho.1, he.rd]
      exact inRegions_left (inRegions_sub (len := 832) ⟨_, List.mem_singleton_self _, by simp [Region.Contains]⟩ (by omega))
    simp only [State.load256, hin, ↓reduceIte, Option.some.injEq]
    rw [h.rsi, h.mem, show 64 + 32 * j = 8 * (8 + 4 * j) by omega, read_words he.table (by omega)]
    exact rind.x86_64.keccakPermute.pack_congr fun i hi => rc_words j hj i hi
  obtain ⟨t, tr, ht, q, hh⟩ := run_ops (L := fun i k => qz s.vg (v k) i) (c := rcs j) round .lane s round_ok
    (fun r _ i _ => rfl) hk
  obtain ⟨hrax, hzf⟩ := sub_rax j hj
  let x := t.vg.gpr .rsi + (32#32).signExtend 64
  let t₁ : S := { t with vg := (arithFlags t.vg x (2 ^ 64 ≤ (t.vg.gpr .rsi).toNat + ((32#32).signExtend 64).toNat)
    (addOverflow (t.vg.gpr .rsi) ((32#32).signExtend 64) x)).setReg .rsi x }
  let a := (t₁.vg.gpr .rax).setWidth 32
  let y := a - 1#32
  let u : S := { t₁ with vg := (arithFlags t₁.vg y (a.toNat < (1#32).toNat) (subOverflow a 1#32 y)).setReg32 .rax y }
  have hax : t₁.vg.gpr .rax = BitVec.ofNat 64 (24 - j) := by
    show t.vg.gpr .rax = _
    rw [q.gpr]; exact h.rax
  refine ⟨u, tr ++ ([] ++ []), .block ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Rind.X86_64.KeccakLanes.pass, rind.asm.execBlock_append, ht]; rfl
  · rw [eval_ne]
    simp only [u, State.setReg32, State.setReg, arithFlags, State.setFlags, y, a, hax, hzf, Option.map_some,
      Option.some.injEq]
    rw [← decide_not]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [← h.gpr r (by simp [hr]), ← q.gpr]
    simp [u, t₁, State.setReg32, State.setReg, hr]
  · exact q.other.trans h.other
  · exact q.mem.trans h.mem
  · simp only [u, State.setReg32, State.setReg, ↓reduceIte, y, a, hax]
    rw [hrax]; congr 1; omega
  · show x = _
    simp only [x]
    rw [q.gpr, h.rsi, show (32#32).signExtend 64 = BitVec.ofNat 64 32 by decide, add_ofNat]
    congr 2
  · intro k hk' i hi
    have hr := round_run
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hr
    refine (hh k (by omega) i hi).trans ?_
    rw [hr k hk', outT_eval _ _ hk']
    have : (List.range 25).map (fun k => qz s.vg (v k) i) = keccak j (S0 i) := by
      rw [← map_range_get _ (length_keccak j _ (hS i))]
      exact List.map_congr_left fun k hk => h.regs k (List.mem_range.mp hk) i hi
    rw [this]; rfl

/-! ## The loads and stores -/

/-- The buffers of the loads of `i` rows, and of the stores of `o`. -/
def inBufs (w : Width) (i : Nat) : Bufs := ⟨.rdi, .rdi, w.states * i, 0⟩
def outBufs (w : Width) (o : Nat) : Bufs := ⟨.rdi, .rdi, 0, w.states * o⟩

/-- Whether the loads leave row `k` in register `k`, or zero from row `i`. -/
def loaded (w : Width) (i : Nat) : Bool :=
  match run (inBufs w i) keccakWords.init (loads w i) with
  | some σ => (List.range 25).all fun k => (List.range w.states).all fun j =>
      σ.reg (vi (v k)) j == if k < i then .src (w.states * k + j) else .zero
  | none => false

/-- Whether the stores write register `k` to row `k`. -/
def stored (w : Width) (o : Nat) : Bool :=
  match run (outBufs w o) keccakWords.init ((List.range o).map w.store) with
  | some σ => (List.range o).all fun k => (List.range w.states).all fun j =>
      σ.out (w.states * k + j) == some (.reg (vi (v k)) j)
  | none => false

/-- The states at RDI, whose lanes from row `n` are zero. -/
def states (w : Width) (n : Nat) (e : S) (j : Nat) : List (BitVec 64) :=
  state (rows e.vg.mem (e.vg.gpr .rdi) w.states n) j

theorem length_states (w : Width) (n : Nat) (e : S) (j : Nat) : (states w n e j).length = 25 := by
  simp [states, state]

theorem states_get {w : Width} {n : Nat} {e : S} {j k : Nat} (hj : j < w.states) (hk : k < 25) :
    (states w n e j)[k]! = if k < n then
      e.vg.mem.readW (e.vg.gpr .rdi + BitVec.ofNat 64 (8 * (w.states * k + j))) 64 else 0 := by
  have : (states w n e j)[k]! = ((rows e.vg.mem (e.vg.gpr .rdi) w.states n)[k]!)[j]! := by
    simp [states, state, List.getElem!_eq_getElem?_getD, hk]
  rw [this]
  split
  · rename_i h; exact rows_get _ _ h hj
  · rename_i h
    rw [getElem!_neg _ k (by simp [rows]; omega)]
    rfl

theorem small (w : Width) {n : Nat} (hn : n ≤ 25) : w.states * n < 2 ^ 32 := by
  cases w <;> simp only [Width.states] <;> omega

theorem setup {w : Width} {n : Nat} {e : S} (he : PermutePre (8 * (w.states * n)) e) (hn : n ≤ 25)
    (h : loaded w n = true) :
    ∃ s tr, execBlock I (loads w n ++ Rind.X86_64.KeccakLanes.enter) e = some (s, tr) ∧ Inv w e (states w n e) 0 s := by
  unfold loaded at h
  split at h
  · rename_i σ er
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have ctx : Ctx (inBufs w n) e := {
      srcIn := fun _ => inRegions_right ⟨_, by rw [he.wr]; exact List.mem_singleton_self _, by simp [Region.Contains, inBufs]⟩
      dstIn := fun h => absurd h (by simp [inBufs])
      apart := fun x _ hy => by simp [Region.Contains, Bufs.dst, inBufs] at hy
      small := ⟨small w hn, by simp [inBufs]⟩
      notRax := by simp [inBufs] }
    obtain ⟨t, tr, ht, R⟩ := run_sound ctx _ _ σ e (Rel.init _ e) er
    let x := t.vg.gpr .rsi + (64#32).signExtend 64
    let t₁ : S := { t with vg := (arithFlags t.vg x (2 ^ 64 ≤ (t.vg.gpr .rsi).toNat + ((64#32).signExtend 64).toNat)
      (addOverflow (t.vg.gpr .rsi) ((64#32).signExtend 64) x)).setReg .rsi x }
    let u : S := { t₁ with vg := t₁.vg.setReg32 .rax 24#32 }
    have key := R.eq
    refine ⟨u, tr ++ ([] ++ []), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rind.asm.execBlock_append, ht]; rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [← R.gpr hr.1]
      simp [u, t₁, State.setReg32, State.setReg, hr]
    · show keccakLanes.other t = _
      rw [← key]; rfl
    · funext a
      exact R.mem a (by simp [Region.Contains, Bufs.dst, inBufs])
    · simp [u, State.setReg32, State.setReg]
    · show x = _
      simp only [x]
      rw [R.gpr (by decide)]; rfl
    · intro k hk j hj
      show qz t.vg (v k) j = (states w n e j)[k]!
      rw [R.reg _ j (by cases w <;> simp only [Width.states] at hj <;> omega), h k hk j hj, states_get hj hk]
      split <;> rfl
  · cases h

theorem finish {w : Width} {n o : Nat} {e s : S} {S0 : Nat → List (BitVec 64)}
    (he : PermutePre (8 * (w.states * n)) e) (hi : Inv w e S0 24 s) (ho : o ≤ n) (hn : n ≤ 25)
    (h : stored w o = true) :
    ∃ u tr, execBlock I (stores w o) s = some (u, tr) ∧ Frame [.rax, .rsi] (8 * (w.states * n)) e u ∧
      ∀ k < o, (rows u.vg.mem (e.vg.gpr .rdi) w.states n)[k]! =
        (List.range w.states).map fun j => (keccak 24 (S0 j))[k]! := by
  unfold stored at h
  split at h
  · rename_i σ er
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have hdi : s.vg.gpr .rdi = e.vg.gpr .rdi := hi.gpr _ (by decide)
    have hoth := hi.other
    simp only [keccakLanes.other, Prod.mk.injEq] at hoth
    have le : w.states * o ≤ w.states * n := Nat.mul_le_mul_left _ ho
    have ctx : Ctx (outBufs w o) s := {
      srcIn := fun h => absurd h (by simp [outBufs])
      dstIn := fun _ => ⟨_, by rw [hoth.2.1, he.wr]; exact List.mem_singleton_self _, by
        simp only [Region.Contains, outBufs, hdi, BitVec.sub_self]; simp; exact le⟩
      apart := fun x hx _ => by simp [Region.Contains, Bufs.src, outBufs] at hx
      small := ⟨by simp [outBufs], small w (by omega)⟩
      notRax := by simp [outBufs] }
    obtain ⟨t, tr, ht, R⟩ := run_sound ctx _ _ σ s (Rel.init _ s) er
    have key := R.eq
    refine ⟨{ t with vg := { t.vg with ymmHi := fun _ => 0, zmmHi := fun _ => 0 } }, tr ++ [], ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [stores, rind.asm.execBlock_append, ht]; rfl
    · intro r hr
      have := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      exact (R.gpr this.1).trans (hi.gpr r hr)
    · refine Eq.trans ?_ hi.other
      show keccakLanes.other t = _
      rw [← key]; rfl
    · intro x hx
      have hx := hx _ (List.mem_singleton_self _)
      refine (R.mem x fun hc => hx ?_).trans (by rw [hi.mem])
      simp only [Region.Contains, Bufs.dst, outBufs, hdi] at hc ⊢
      omega
    · intro k hk
      rw [rows, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some]
      apply List.map_congr_left
      intro j hj
      have hj := List.mem_range.mp hj
      have hout := (R.out _ _ (h k hk j hj)).2
      rw [show s.vg.gpr (outBufs w o).db = e.vg.gpr .rdi from hdi] at hout
      refine hout.trans ?_
      rw [W.eval, VG.Proof.Bignum.X86_64.Ifma.vreg_vi]
      exact hi.regs k (by omega) j hj
  · cases h

/-! ## The blocks -/

theorem prog_run (w : Width) {n o : Nat} (ho : o ≤ n) (hn : n ≤ 25) (hl : loaded w n = true) (hs : stored w o = true)
    {e : S} (he : PermutePre (8 * (w.states * n)) e) :
    ∃ tr u, Exec I (prog w n o) e tr u ∧ Permuted w.states n o e u := by
  obtain ⟨s, tr₁, e₁, h₀⟩ := setup he hn hl
  obtain ⟨t, tr₂, e₂, h₁⟩ := loop_run (Inv w e (states w n e)) (· < 24) (fun j => decide (j + 1 < 24))
    (fun j s hi hj => permute_pass he (length_states w n e) hj hi) 23 0 s h₀ (fun i hi => by omega)
    (fun i hi => by simp; omega) (by decide)
  obtain ⟨u, tr₃, e₃, hf, hv⟩ := finish he h₁ ho hn hs
  exact ⟨_, u, .seq (.block e₁) (.seq e₂ (.block e₃)), hf, hv⟩

set_option maxRecDepth 100000 in
theorem y_loaded : loaded .y 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem z_loaded : loaded .z 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem z_loaded17 : loaded .z 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem y_stored : stored .y 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem z_stored : stored .z 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem z_stored4 : stored .z 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem permute4_checked : (check [] permute4 entry).isSome = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem permute8_checked : (check [] permute8 entry).isSome = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem absorb8_checked : (check [] absorb8 entry).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem initial_table (dst : Nat) : keccakPermute.words (initial 832 dst).vg.mem ((initial 832 dst).vg.gpr .rsi) =
    keccakPermute.constants := by
  show keccakPermute.words (initial 832 0).vg.mem 0 = _
  decide +kernel

theorem permute4_correct :
    (∀ s, PermutePre 800 s → ∃ tr u, Exec I permute4 s tr u ∧ Permuted 4 25 25 s u) ∧
      ConstantTime I (PermutePre 800) Public permute4 ∧ ∃ s, PermutePre 800 s :=
  ⟨fun _ h => prog_run .y (by decide) (by decide) y_loaded y_stored h, ct permute4_checked _, _,
    initial_pre (by decide) (by decide), initial_table _⟩

theorem permute8_correct :
    (∀ s, PermutePre 1600 s → ∃ tr u, Exec I permute8 s tr u ∧ Permuted 8 25 25 s u) ∧
      ConstantTime I (PermutePre 1600) Public permute8 ∧ ∃ s, PermutePre 1600 s :=
  ⟨fun _ h => prog_run .z (by decide) (by decide) z_loaded z_stored h, ct permute8_checked _, _,
    initial_pre (by decide) (by decide), initial_table _⟩

theorem absorb8_correct :
    (∀ s, PermutePre 1088 s → ∃ tr u, Exec I absorb8 s tr u ∧ Permuted 8 17 4 s u) ∧
      ConstantTime I (PermutePre 1088) Public absorb8 ∧ ∃ s, PermutePre 1088 s :=
  ⟨fun _ h => prog_run .z (by decide) (by decide) z_loaded17 z_stored4 h, ct absorb8_checked _, _,
    initial_pre (by decide) (by decide), initial_table _⟩

/-- info: 'rind.x86_64.keccakLanes.permute8_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms permute8_correct

end rind.x86_64.keccakLanes
