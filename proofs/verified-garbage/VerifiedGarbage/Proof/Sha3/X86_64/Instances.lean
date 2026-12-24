module

public import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
public import VerifiedGarbage.Spec.Zeroize
meta import VerifiedGarbage.Spec.Zeroize
public import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
public import VerifiedGarbage.Impl.Sha3.X86_64.Instances
public import VerifiedGarbage.Spec.Sha3.Instances
import VerifiedGarbage.Proof.Sha3.Arith
import VerifiedGarbage.Proof.Framework.KernelRfl
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.Framework.RelCT
meta import VerifiedGarbage.Proof.Sha3.X86_64.Stream.Pad
meta import VerifiedGarbage.Proof.Framework.X86_64.StackScratch
meta import VerifiedGarbage.Impl.Sha3.X86_64.Instances
meta import VerifiedGarbage.Spec.Sha3.Instances
meta import VerifiedGarbage.Proof.Sha3.Arith
meta import VerifiedGarbage.Proof.Framework.KernelRfl
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Block
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.RelCT

/-!
# SHA-3 and SHAKE on x86-64: the functions of each instance

Each runs the sponge's code after a block that moves its arguments into the
registers that code takes them in and sets the rate (and suffix)
(`Verified.of_prologue`), so its proof is the sponge's, on the state after
that block.
-/

@[expose] public section

namespace VG.Proof.Sha3.X86_64.Instances

open VG VG.X86_64 VG.Impl.Sha3.X86_64.Instances
open VG.Spec.Sha3 (Repr bytesAt rates stateAt XofRepr Xof)

/-! ## `update` -/

/-- `update rate`'s contract on x86-64, with the arguments in registers
(`state = rdi, pos = rsi, data = rdx, len = rcx, scratch = r8`): that of
`absorb` (`Proof.Sha3.absorbX86_64`), with the rate `rate`. -/
def updateX86_64 (rate : Nat) : Contract X86_64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .rdi, 200⟩
    let data : Region := ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩
    let scratch : Region := ⟨s.gpr .r8, 640⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    let stack : Region := ⟨s.gpr .rsp - 8, 8⟩
    s.rd = [data] ∧ s.wr = [state, scratch] ∧
    state.Disjoint scratch ∧ data.Disjoint state ∧ data.Disjoint scratch ∧
    ret.Disjoint state ∧ ret.Disjoint scratch ∧
    stack.Disjoint state ∧ stack.Disjoint data ∧ stack.Disjoint scratch ∧
    (s.gpr .rsi).toNat < rate
  post s s' :=
    (∀ msg, Repr s.mem (s.gpr .rdi) rate msg → (s.gpr .rsi).toNat = msg.length % rate →
      Repr s'.mem (s.gpr .rdi) rate (msg ++ bytesAt s.mem (s.gpr .rdx) (s.gpr .rcx).toNat)) ∧
    (s'.gpr .rax).toNat = ((s.gpr .rsi).toNat + (s.gpr .rcx).toNat) % rate
  pub s₁ s₂ :=
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- The state after `updateArgs rate`. -/
def updateState (rate : Nat) (s : State) : State :=
  ((((s.setReg .r9 (s.gpr .r8)).setReg .r8 (s.gpr .rcx)).setReg .rcx (s.gpr .rdx)).setReg .rdx
    (s.gpr .rsi)).setReg32 .rsi (BitVec.ofNat 32 rate)

theorem updateArgs_run (rate : Nat) (s : State) :
    execBlock isa (updateArgs rate) s = some (updateState rate s, []) := by
  simp [updateArgs, updateState, execBlock, isa, exec, readSrc, readSrc32, addrs, srcAddrs,
    State.setReg]

theorem setWidth_ofNat {rate : Nat} (hr : rate < 2 ^ 32) :
    (BitVec.ofNat 32 rate).setWidth 64 = BitVec.ofNat 64 rate := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega_arith)]

theorem updateState_gpr {rate : Nat} (hr : rate < 2 ^ 32) (s : State) (r : Reg) :
    (updateState rate s).gpr r =
      if r = .rsi then BitVec.ofNat 64 rate else if r = .rdx then s.gpr .rsi
      else if r = .rcx then s.gpr .rdx else if r = .r8 then s.gpr .rcx
      else if r = .r9 then s.gpr .r8 else s.gpr r := by
  simp only [updateState, State.setReg32, State.setReg, setWidth_ofNat hr]

@[simp] theorem updateState_mem (rate : Nat) (s : State) : (updateState rate s).mem = s.mem := rfl
@[simp] theorem updateState_rd (rate : Nat) (s : State) : (updateState rate s).rd = s.rd := rfl
@[simp] theorem updateState_wr (rate : Nat) (s : State) : (updateState rate s).wr = s.wr := rfl
@[simp] theorem updateState_mxcsr (rate : Nat) (s : State) :
    (updateState rate s).mxcsr = s.mxcsr := rfl

/-- A state satisfying `updateX86_64`'s precondition (with no data). -/
def updateSat : State :=
  { Stream.Absorb.sat with
    gpr := fun r => match r with
      | .rdi => 0x1000 | .rdx => 0x2000 | .r8 => 0x3000 | .rsp => 0x4000 | _ => 0 }

theorem absorb_sat : ∃ s, Proof.Sha3.absorbX86_64.pre s := by
  implies_sat [Proof.Sha3.absorbX86_64, rates] [Stream.Absorb.sat] using Stream.Absorb.sat

theorem update_sat {rate : Nat} (hr : rate ∈ rates) : ∃ s, (updateX86_64 rate).pre s := by
  obtain h0 : 0 < rate := by simp [rates] at hr; omega_using [hr]
  exact ⟨updateSat, rfl, rfl, Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide),
    Region.disjoint_of_sep (by decide), Region.disjoint_of_sep (by decide), h0⟩

/-- SHAKE's `finalize`'s contract on x86-64 for `X`, with its working space
passed in `rdx` (`state = rdi, pos = rsi, scratch = rdx`). -/
def xofPadX86_64 (X : Xof) : Contract X86_64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .rdi, 200⟩
    let scratch : Region := ⟨s.gpr .rdx, 640⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    let stack : Region := ⟨s.gpr .rsp - 8, 8⟩
    s.rd = [] ∧ s.wr = [state, scratch] ∧
    state.Disjoint scratch ∧ ret.Disjoint state ∧ ret.Disjoint scratch ∧
    stack.Disjoint state ∧ stack.Disjoint scratch ∧
    (s.gpr .rsi).toNat < X.rate
  post s s' := ∀ msg, Repr s.mem (s.gpr .rdi) X.rate msg →
    (s.gpr .rsi).toNat = msg.length % X.rate → XofRepr s'.mem (s.gpr .rdi) X.rate 0 X.xof msg 0
  pub s₁ s₂ :=
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rsp = s₂.gpr .rsp

/-- The state after `xofPadArgs rate`. -/
def xofPadState (rate : Nat) (s : State) : State :=
  (((s.setReg .r8 (s.gpr .rdx)).setReg .rdx (s.gpr .rsi)).setReg32 .rsi
    (BitVec.ofNat 32 rate)).setReg32 .rcx 0x1f

theorem xofPadArgs_run (rate : Nat) (s : State) :
    execBlock isa (xofPadArgs rate) s = some (xofPadState rate s, []) := by
  simp [xofPadArgs, xofPadState, execBlock, isa, exec, readSrc, readSrc32, addrs, srcAddrs,
    State.setReg]

theorem xofPadState_gpr {rate : Nat} (hr : rate < 2 ^ 32) (s : State) (r : Reg) :
    (xofPadState rate s).gpr r =
      if r = .rcx then 0x1f else if r = .rsi then BitVec.ofNat 64 rate
      else if r = .rdx then s.gpr .rsi else if r = .r8 then s.gpr .rdx else s.gpr r := by
  simp only [xofPadState, State.setReg32, State.setReg, setWidth_ofNat hr]
  split
  · simp
  · rfl

@[simp] theorem xofPadState_mem (rate : Nat) (s : State) : (xofPadState rate s).mem = s.mem := rfl
@[simp] theorem xofPadState_rd (rate : Nat) (s : State) : (xofPadState rate s).rd = s.rd := rfl
@[simp] theorem xofPadState_wr (rate : Nat) (s : State) : (xofPadState rate s).wr = s.wr := rfl
@[simp] theorem xofPadState_mxcsr (rate : Nat) (s : State) :
    (xofPadState rate s).mxcsr = s.mxcsr := rfl

/-- A state satisfying `xofPadX86_64`'s precondition. -/
def xofPadSat : State :=
  { Stream.Absorb.sat with
    gpr := fun r => match r with | .rdi => 0x1000 | .rdx => 0x3000 | .rsp => 0x4000 | _ => 0
    rd := []
    wr := [⟨0x1000, 200⟩, ⟨0x3000, 640⟩] }

theorem pad_sat : ∃ s, Proof.Sha3.padX86_64.pre s := by
  implies_sat [Proof.Sha3.padX86_64, rates] [Stream.Pad.sat] using Stream.Pad.sat

/-- A state satisfying SHAKE's `finalize`'s precondition, with no working space. -/
def xofFinalizeSat : State := { xofPadSat with wr := [⟨0x1000, 200⟩] }

/-- SHAKE's `squeeze`'s contract on x86-64 for `X`, with its working space
passed in `r8` (`state = rdi, pos = rsi, out = rdx, outlen = rcx,
scratch = r8`). -/
def xofSqueezeX86_64 (X : Xof) : Contract X86_64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .rdi, 200⟩
    let out : Region := ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩
    let scratch : Region := ⟨s.gpr .r8, 640⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    let stack : Region := ⟨s.gpr .rsp - 8, 8⟩
    s.rd = [] ∧ s.wr = [state, out, scratch] ∧
    state.Disjoint out ∧ state.Disjoint scratch ∧ out.Disjoint scratch ∧
    ret.Disjoint state ∧ ret.Disjoint out ∧ ret.Disjoint scratch ∧
    stack.Disjoint state ∧ stack.Disjoint out ∧ stack.Disjoint scratch ∧
    (s.gpr .rsi).toNat ≤ X.rate
  post s s' :=
    (∀ msg n, XofRepr s.mem (s.gpr .rdi) X.rate (s.gpr .rsi).toNat X.xof msg n →
      bytesAt s'.mem (s.gpr .rdx) (s.gpr .rcx).toNat = (X.xof msg (n + (s.gpr .rcx).toNat)).drop n ∧
      XofRepr s'.mem (s.gpr .rdi) X.rate (s'.gpr .rax).toNat X.xof msg (n + (s.gpr .rcx).toNat)) ∧
    (s'.gpr .rax).toNat ≤ X.rate
  pub s₁ s₂ :=
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .rsp = s₂.gpr .rsp

/-- A state satisfying `xofSqueezeX86_64`'s precondition (with no output). -/
def xofSqueezeSat : State :=
  { Stream.Absorb.sat with
    gpr := fun r => match r with
      | .rdi => 0x1000 | .rdx => 0x2000 | .r8 => 0x3000 | .rsp => 0x4000 | _ => 0
    rd := []
    wr := [⟨0x1000, 200⟩, ⟨0x2000, 0⟩, ⟨0x3000, 640⟩] }

theorem squeeze_sat : ∃ s, Proof.Sha3.squeezeX86_64.pre s := by
  implies_sat [Proof.Sha3.squeezeX86_64, rates] [Stream.Squeeze.sat] using Stream.Squeeze.sat

/-- A state satisfying SHAKE's `squeeze`'s precondition, with no working space. -/
def xofSqueezeTopSat : State := { xofSqueezeSat with wr := [⟨0x1000, 200⟩, ⟨0x2000, 0⟩] }

/-- SHA-3's `finalize`'s contract on x86-64 for `H`, with its working space
(656 bytes) passed in `rcx` (`state = rdi, pos = rsi, out = rdx,
scratch = rcx`); its calls use the 16 bytes below `rsp`. -/
def finX86_64 (H : Spec.Sha3.HashFn) : Contract X86_64.isa where
  pre s :=
    let state : Region := ⟨s.gpr .rdi, 200⟩
    let out : Region := ⟨s.gpr .rdx, H.len⟩
    let scratch : Region := ⟨s.gpr .rcx, 656⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    let stack : Region := ⟨s.gpr .rsp - 16, 16⟩
    s.rd = [] ∧ s.wr = [state, out, scratch] ∧
    state.Disjoint out ∧ state.Disjoint scratch ∧ out.Disjoint scratch ∧
    ret.Disjoint state ∧ ret.Disjoint out ∧ ret.Disjoint scratch ∧
    stack.Disjoint state ∧ stack.Disjoint out ∧ stack.Disjoint scratch ∧
    (s.gpr .rsi).toNat < H.rate
  post s s' := ∀ msg, Repr s.mem (s.gpr .rdi) H.rate msg →
    (s.gpr .rsi).toNat = msg.length % H.rate → bytesAt s'.mem (s.gpr .rdx) H.len = H.digest msg
  pub s₁ s₂ :=
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .rsp = s₂.gpr .rsp

theorem in_scr {s : State} {d n : Nat} (hd : d + 8 ≤ 656) (hw : s.wr = [⟨s.gpr .rdi, 200⟩, ⟨s.gpr .rdx, n⟩,
      ⟨s.gpr .rcx, 656⟩]) :
    InRegions s.wr (s.gpr .rcx + BitVec.ofNat 64 d) 8 :=
  ⟨⟨s.gpr .rcx, 656⟩, by rw [hw]; simp, Offset.contains_base _ (by omega_using [hd]) (by omega_using [hd])⟩

/-- After `finPadArgs`. -/
theorem finPad_ok {rate n : Nat} (hr : rate < 2 ^ 32) {s : State}
    (hw : s.wr = [⟨s.gpr .rdi, 200⟩, ⟨s.gpr .rdx, n⟩, ⟨s.gpr .rcx, 656⟩]) :
    WP isa (.block (finPadArgs rate)) s fun t =>
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.mxcsr = s.mxcsr ∧
      t.mem = (s.mem.writeW (s.gpr .rcx + BitVec.ofNat 64 640) (s.gpr .r12)).writeW
        (s.gpr .rcx + BitVec.ofNat 64 648) (s.gpr .rbp) ∧
      t.gpr .rdi = s.gpr .rdi ∧ t.gpr .r12 = s.gpr .rcx ∧ t.gpr .rbp = s.gpr .rdx ∧
      t.gpr .rdx = s.gpr .rsi ∧ t.gpr .rsi = BitVec.ofNat 64 rate ∧ t.gpr .rcx = 0x06 ∧
      t.gpr .r8 = s.gpr .rcx ∧
      ∀ r, r ≠ .r12 → r ≠ .rbp → r ≠ .rdx → r ≠ .rsi → r ≠ .rcx → r ≠ .r8 → t.gpr r = s.gpr r := by
  apply WP.of_runBlock
  obtain h1 := in_scr (d := 640) (by omega_using []) hw
  obtain h2 := in_scr (d := 648) (by omega_using []) hw
  simp only [finPadArgs, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, readSrc32,
    State.store64, State.setReg32, ea_at, h1, h2, ite_true, Option.map_some, RegUpd.gpr_setReg,
    RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mxcsr_setReg, reduceCtorEq,
    ite_false, Option.some.injEq, exists_eq_left', setWidth_ofNat hr]
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, by decide,
    trivial, fun r h1 h2 h3 h4 h5 h6 => ?_⟩
  simp only [h1, h2, h3, h4, h5, h6, ite_false]

/-- Where `finalize`'s buffers are, and the 16 bytes of stack below the
return address at `B + 16` (`B` = `rsp - 16`). -/
structure Lay (st op sc B : Addr) (len : Nat) : Prop where
  st_op : Region.Disjoint ⟨st, 200⟩ ⟨op, len⟩
  st_sc : Region.Disjoint ⟨st, 200⟩ ⟨sc, 656⟩
  op_sc : Region.Disjoint ⟨op, len⟩ ⟨sc, 656⟩
  stk_st : Region.Disjoint ⟨B, 16⟩ ⟨st, 200⟩
  stk_op : Region.Disjoint ⟨B, 16⟩ ⟨op, len⟩
  stk_sc : Region.Disjoint ⟨B, 16⟩ ⟨sc, 656⟩
  ret_st : Region.Disjoint ⟨B + BitVec.ofNat 64 16, 8⟩ ⟨st, 200⟩
  ret_op : Region.Disjoint ⟨B + BitVec.ofNat 64 16, 8⟩ ⟨op, len⟩
  ret_sc : Region.Disjoint ⟨B + BitVec.ofNat 64 16, 8⟩ ⟨sc, 656⟩

theorem stateAt_frame {rs : List Region} {m m' : Mem} {p : Addr} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨p, 200⟩ r) : stateAt m' p = stateAt m p :=
  Proof.Sha3.stateAt_congr fun _ hi => hf.bytes (R := ⟨p, 200⟩) hd (by show 200 ≤ 2 ^ 64; decide) hi

theorem sub_prefix (p : Addr) {n k : Nat} (h : n ≤ k) : Region.Sub ⟨p, n⟩ ⟨p, k⟩ :=
  fun _ hx => by simp only [Region.Contains] at hx ⊢; omega_using [h, hx]

theorem gpr_ce (t : State) (rd wr : List Region) {r : Reg} (h : r ≠ .rsp) :
    (t.callEntry.withRegions rd wr).gpr r = t.gpr r := by
  rw [State.withRegions_gpr, State.callEntry_gpr _ h]

theorem b16_8 (B : Addr) : B + BitVec.ofNat 64 16 - 8 = B + BitVec.ofNat 64 8 := by bv_omega
theorem b8_8 (B : Addr) : B + BitVec.ofNat 64 8 - 8 = B := by bv_omega

/-- The 8 bytes at `B + 8` and below them, which a call from `B + 16` uses,
are within the stack. -/
theorem call_disj {B : Addr} {R : Region}
    (h : Region.Disjoint ⟨B, 16⟩ R) :
    Region.Disjoint ⟨B + BitVec.ofNat 64 8, 8⟩ R ∧ Region.Disjoint ⟨B, 8⟩ R :=
  ⟨h.sub_left (Offset.sub_base B (by omega_using [])), h.sub_left (sub_prefix B (by omega_using []))⟩

theorem pad_nosp (P : Permutation) : NoSp (Impl.Sha3.X86_64.Stream.padWith P.callee) := by
  have : (Impl.Sha3.X86_64.Stream.padWith P.callee).allInstrs (fun i => !Taint.clobbers i .rsp) = true :=
    Code.allInstrs_of_fillDeep (Stream.Pad.pad_fill _)
      (by have h := P.nosp; rw [Code.allInstrs_eq, List.all_eq_true]; intro i hi; simp [h i hi])
      (by decide +kernel)
  rw [Code.allInstrs_eq] at this
  intro i hi; simpa using List.all_eq_true.mp this i hi

theorem squeeze_nosp (P : Permutation) : NoSp (Impl.Sha3.X86_64.Stream.squeezeWith P.callee) := by
  have : (Impl.Sha3.X86_64.Stream.squeezeWith P.callee).allInstrs (fun i => !Taint.clobbers i .rsp) = true :=
    Code.allInstrs_of_fillDeep (Stream.Squeeze.squeeze_fill _)
      (by have h := P.nosp; rw [Code.allInstrs_eq, List.all_eq_true]; intro i hi; simp [h i hi])
      (by decide +kernel)
  rw [Code.allInstrs_eq] at this
  intro i hi; simpa using List.all_eq_true.mp this i hi

/-- The sponge functions over `P` load MXCSR only where `P` does: nowhere. -/
theorem sponge_noMx (P : Permutation) :
    (Impl.Sha3.X86_64.Stream.absorbWith P.callee).allInstrs (fun i => !loadsMxcsr i) = true ∧
      (Impl.Sha3.X86_64.Stream.padWith P.callee).allInstrs (fun i => !loadsMxcsr i) = true ∧
      (Impl.Sha3.X86_64.Stream.squeezeWith P.callee).allInstrs (fun i => !loadsMxcsr i) = true :=
  ⟨Code.allInstrs_of_fillDeep (Stream.Absorb.absorb_fill _) P.noMx (by decide +kernel),
    Code.allInstrs_of_fillDeep (Stream.Pad.pad_fill _) P.noMx (by decide +kernel),
    Code.allInstrs_of_fillDeep (Stream.Squeeze.squeeze_fill _) P.noMx (by decide +kernel)⟩

/-- The sponge functions over `P` never write `rsp`. -/
theorem sponge_spSafe (P : Permutation) :
    (Impl.Sha3.X86_64.Stream.absorbWith P.callee).all (fun i => !isa.writesSp i) = true ∧
      (Impl.Sha3.X86_64.Stream.padWith P.callee).all (fun i => !isa.writesSp i) = true ∧
      (Impl.Sha3.X86_64.Stream.squeezeWith P.callee).all (fun i => !isa.writesSp i) = true :=
  ⟨Code.all_of_fillDeep (Stream.Absorb.absorb_fill _) P.spSafe (by decide +kernel),
    Code.all_of_fillDeep (Stream.Pad.pad_fill _) P.spSafe (by decide +kernel),
    Code.all_of_fillDeep (Stream.Squeeze.squeeze_fill _) P.spSafe (by decide +kernel)⟩

theorem pad_depth (P : Permutation) : (Impl.Sha3.X86_64.Stream.padWith P.callee).depth = 1 := by
  simp only [Impl.Sha3.X86_64.Stream.padWith, Code.depth, P.depth]; decide

theorem squeeze_depth (P : Permutation) : (Impl.Sha3.X86_64.Stream.squeezeWith P.callee).depth = 1 := by
  simp only [Impl.Sha3.X86_64.Stream.squeezeWith, Impl.Sha3.X86_64.Stream.squeezeBody,
    Impl.Sha3.X86_64.Stream.permuteAt, Code.depth, P.depth]; decide

theorem pad_rdi (P : Permutation) :
    ∀ i ∈ instrs (Impl.Sha3.X86_64.Stream.padWith P.callee), Taint.clobbers i .rdi = false := by
  have : (Impl.Sha3.X86_64.Stream.padWith P.callee).allInstrs (fun i => !Taint.clobbers i .rdi) = true :=
    Code.allInstrs_of_fillDeep (Stream.Pad.pad_fill _) P.keepsRdi (by decide +kernel)
  rw [Code.allInstrs_eq] at this
  intro i hi; simpa using List.all_eq_true.mp this i hi

/-- `pad`'s precondition at the call, with its permissions narrowed to the
state and the first 640 bytes of `scratch`. -/
theorem finPad_pre {st op sc B : Addr} {len rate : Nat} (hL : Lay st op sc B len) (hr : rate ∈ rates)
    {t : State} (hdi : t.gpr .rdi = st) (hsi : t.gpr .rsi = BitVec.ofNat 64 rate)
    (hdx : (t.gpr .rdx).toNat < rate) (h8 : t.gpr .r8 = sc) (hsp : t.gpr .rsp = B + BitVec.ofNat 64 16) :
    Proof.Sha3.padX86_64.pre (t.callEntry.withRegions [] [⟨st, 200⟩, ⟨sc, 640⟩]) := by
  obtain hr64 : rate < 2 ^ 64 := by simp [rates] at hr; omega_using [hr]
  obtain hsc := hL.st_sc.sub_right (sub_prefix sc (n := 640) (by omega_using []))
  obtain ⟨r1, r2⟩ := call_disj hL.stk_st
  obtain ⟨r3, r4⟩ := call_disj (hL.stk_sc.sub_right (sub_prefix sc (n := 640) (by omega_using [])))
  simp only [Proof.Sha3.padX86_64, gpr_ce _ _ _ (by decide : Reg.rdi ≠ .rsp),
    gpr_ce _ _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.rdx ≠ .rsp),
    gpr_ce _ _ _ (by decide : Reg.r8 ≠ .rsp), State.withRegions_gpr, State.callEntry_rsp,
    State.withRegions_rd, State.withRegions_wr, hdi, hsi, h8, hsp, b16_8, b8_8, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hr64]
  exact ⟨trivial, trivial, hsc, r1, r3, r2, r4, hr, hdx⟩

theorem finPad_cov {st op sc : Addr} {len : Nat} {t : State}
    (hwr : t.wr = [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 656⟩]) :
    Covers ([] ++ [⟨st, 200⟩, ⟨sc, 640⟩]) (t.rd ++ t.wr) ∧ Covers [⟨st, 200⟩, ⟨sc, 640⟩] t.wr := by
  refine ⟨Covers.of_sub fun r hr' => ?_, Covers.of_sub fun r hr' => ?_⟩
  all_goals
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact ⟨⟨st, 200⟩, by simp [hwr], 0, by simp, by simp⟩
    · exact ⟨⟨sc, 656⟩, by simp [hwr], 0, by simp, by simp⟩

/-- The call of `pad`, with SHA-3's suffix. -/
theorem finPadCall (P : Permutation) {st op sc B : Addr} {len rate : Nat} (hL : Lay st op sc B len) (hr : rate ∈ rates)
    {t : State} (hwr : t.wr = [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 656⟩])
    (hdi : t.gpr .rdi = st) (hsi : t.gpr .rsi = BitVec.ofNat 64 rate) (hdx : (t.gpr .rdx).toNat < rate)
    (hcx : t.gpr .rcx = 0x06) (h8 : t.gpr .r8 = sc) (hsp : t.gpr .rsp = B + BitVec.ofNat 64 16) :
    WP isa (Impl.Sha3.X86_64.Stream.padCall P.callee) t fun u =>
      u.rd = t.rd ∧ u.wr = t.wr ∧ (∀ r ∈ calleeSaved, u.gpr r = t.gpr r) ∧ u.gpr .rdi = st ∧
      Frame [⟨st, 200⟩, ⟨sc, 640⟩, below (B + BitVec.ofNat 64 16) 16] t.mem u.mem ∧
      ∀ msg, Repr t.mem st rate msg → (t.gpr .rdx).toNat = msg.length % rate →
        stateAt u.mem st = Spec.Sha3.absorb rate (Spec.Sha3.pad rate Spec.Sha3.sha3Suffix msg) := by
  obtain hr64 : rate < 2 ^ 64 := by simp [rates] at hr; omega_using [hr]
  obtain ⟨r1, -⟩ := call_disj hL.stk_st
  refine WP.call (k := Proof.Sha3.padX86_64) (Stream.Pad.padWith_correct P) (pad_nosp P)
    (by rw [pad_depth P]; decide) (rd := []) (wr := [⟨st, 200⟩, ⟨sc, 640⟩])
    (finPad_pre hL hr hdi hsi hdx h8 hsp) (finPad_cov hwr).1 (finPad_cov hwr).2
    fun u h1 h2 h3 h4 h5 ⟨s₂, hm, _, hpost⟩ => ⟨h1, h2, h3, (h5 .rdi (pad_rdi P)).trans hdi,
      by rw [pad_depth P, hsp] at h4; exact h4, fun msg hm' hp => ?_⟩
  simp only [Proof.Sha3.padX86_64, gpr_ce _ _ _ (by decide : Reg.rdi ≠ .rsp),
    gpr_ce _ _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.rdx ≠ .rsp),
    gpr_ce _ _ _ (by decide : Reg.rcx ≠ .rsp), State.withRegions_mem, hdi, hsi, hcx,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64, hm] at hpost
  obtain hce : stateAt t.callEntry.mem st = stateAt t.mem st := by
    refine stateAt_frame (rs := [⟨B + BitVec.ofNat 64 8, 8⟩]) ?_ (by simpa using r1.symm)
    rw [State.callEntry_mem, hsp, b16_8]
    exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  rw [hpost msg (by unfold Spec.Sha3.Repr; rw [hce]; exact hm') hp]
  rfl

/-- `squeeze`'s precondition at the call, narrowed to the state, `out` and
the first 640 bytes of `scratch`. -/
theorem finSqz_pre {st op sc B : Addr} {len rate : Nat} (hL : Lay st op sc B len) (hr : rate ∈ rates)
    (hl : len < 2 ^ 32) {t : State} (hdi : t.gpr .rdi = st) (hsi : t.gpr .rsi = BitVec.ofNat 64 rate)
    (hdx : t.gpr .rdx = 0) (hcx : t.gpr .rcx = op) (h8 : t.gpr .r8 = BitVec.ofNat 64 len)
    (h9 : t.gpr .r9 = sc) (hsp : t.gpr .rsp = B + BitVec.ofNat 64 16) :
    Proof.Sha3.squeezeX86_64.pre (t.callEntry.withRegions [] [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 640⟩]) := by
  obtain hr64 : rate < 2 ^ 64 := by simp [rates] at hr; omega_using [hr]
  obtain hl64 : len < 2 ^ 64 := by omega_using [hl]
  obtain hsc := hL.st_sc.sub_right (sub_prefix sc (n := 640) (by omega_using []))
  obtain hosc := hL.op_sc.sub_right (sub_prefix sc (n := 640) (by omega_using []))
  obtain ⟨r1, r2⟩ := call_disj hL.stk_st
  obtain ⟨r3, r4⟩ := call_disj hL.stk_op
  obtain ⟨r5, r6⟩ := call_disj (hL.stk_sc.sub_right (sub_prefix sc (n := 640) (by omega_using [])))
  simp only [Proof.Sha3.squeezeX86_64, gpr_ce _ _ _ (by decide : Reg.rdi ≠ .rsp),
    gpr_ce _ _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.rdx ≠ .rsp),
    gpr_ce _ _ _ (by decide : Reg.rcx ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.r8 ≠ .rsp),
    gpr_ce _ _ _ (by decide : Reg.r9 ≠ .rsp), State.withRegions_gpr, State.callEntry_rsp,
    State.withRegions_rd, State.withRegions_wr, hdi, hsi, hdx, hcx, h8, h9, hsp, b16_8, b8_8,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64, Nat.mod_eq_of_lt hl64]
  exact ⟨trivial, trivial, hL.st_op, hsc, hosc, r1, r3, r5, r2, r4, r6, hr, by simp⟩

theorem finSqz_cov {st op sc : Addr} {len : Nat} {t : State}
    (hwr : t.wr = [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 656⟩]) :
    Covers ([] ++ [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 640⟩]) (t.rd ++ t.wr) ∧
      Covers [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 640⟩] t.wr := by
  refine ⟨Covers.of_sub fun r hr' => ?_, Covers.of_sub fun r hr' => ?_⟩
  all_goals
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact ⟨⟨st, 200⟩, by simp [hwr], 0, by simp, by simp⟩
    · exact ⟨⟨op, len⟩, by simp [hwr], 0, by simp, by simp⟩
    · exact ⟨⟨sc, 656⟩, by simp [hwr], 0, by simp, by simp⟩

/-- The call of `squeeze`, from position 0, for `len` bytes into `out`. -/
theorem finSqzCall (P : Permutation) {st op sc B : Addr} {len rate : Nat} (hL : Lay st op sc B len) (hr : rate ∈ rates)
    (hl : len < 2 ^ 32) {t : State} (hwr : t.wr = [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 656⟩])
    (hdi : t.gpr .rdi = st) (hsi : t.gpr .rsi = BitVec.ofNat 64 rate) (hdx : t.gpr .rdx = 0)
    (hcx : t.gpr .rcx = op) (h8 : t.gpr .r8 = BitVec.ofNat 64 len) (h9 : t.gpr .r9 = sc)
    (hsp : t.gpr .rsp = B + BitVec.ofNat 64 16) :
    WP isa (Impl.Sha3.X86_64.Stream.squeezeCall P.callee) t fun u =>
      u.rd = t.rd ∧ u.wr = t.wr ∧ (∀ r ∈ calleeSaved, u.gpr r = t.gpr r) ∧
      Frame [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 640⟩, below (B + BitVec.ofNat 64 16) 16] t.mem u.mem ∧
      bytesAt u.mem op len = Spec.Sha3.squeezeFrom rate (stateAt t.mem st) 0 len := by
  obtain hr64 : rate < 2 ^ 64 := by simp [rates] at hr; omega_using [hr]
  obtain hl64 : len < 2 ^ 64 := by omega_using [hl]
  obtain ⟨r1, -⟩ := call_disj hL.stk_st
  refine WP.call (k := Proof.Sha3.squeezeX86_64) (Stream.Squeeze.squeezeWith_correct P) (squeeze_nosp P)
    (by rw [squeeze_depth P]; decide) (rd := []) (wr := [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 640⟩])
    (finSqz_pre hL hr hl hdi hsi hdx hcx h8 h9 hsp) (finSqz_cov hwr).1 (finSqz_cov hwr).2
    fun u h1 h2 h3 h4 _ ⟨s₂, hm, _, hpost, _⟩ => ⟨h1, h2, h3,
      by rw [squeeze_depth P, hsp] at h4; exact h4, ?_⟩
  simp only [gpr_ce _ _ _ (by decide : Reg.rdi ≠ .rsp),
    gpr_ce _ _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.rdx ≠ .rsp),
    gpr_ce _ _ _ (by decide : Reg.rcx ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.r8 ≠ .rsp),
    State.withRegions_mem, hdi, hsi, hdx, hcx, h8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64,
    Nat.mod_eq_of_lt hl64, hm] at hpost
  obtain hce : stateAt t.callEntry.mem st = stateAt t.mem st := by
    refine stateAt_frame (rs := [⟨B + BitVec.ofNat 64 8, 8⟩]) ?_ (by simpa using r1.symm)
    rw [State.callEntry_mem, hsp, b16_8]
    exact Frame.writeW (Frame.refl _ _) (List.mem_singleton_self _) _ (Region.contains_self _ _)
  rw [hpost, hce]
  simp

/-- After `finSqzArgs`. -/
theorem finSqz_ok {rate len : Nat} (hr : rate < 2 ^ 32) (hl : len < 2 ^ 32) (s : State) :
    WP isa (.block (finSqzArgs rate len)) s fun t =>
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.mxcsr = s.mxcsr ∧ t.mem = s.mem ∧
      t.gpr .rsi = BitVec.ofNat 64 rate ∧ t.gpr .rdx = 0 ∧ t.gpr .rcx = s.gpr .rbp ∧
      t.gpr .r8 = BitVec.ofNat 64 len ∧ t.gpr .r9 = s.gpr .r12 ∧
      ∀ r, r ≠ .rsi → r ≠ .rdx → r ≠ .rcx → r ≠ .r8 → r ≠ .r9 → t.gpr r = s.gpr r := by
  apply WP.of_runBlock
  simp only [finSqzArgs, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, readSrc32, execAlu32,
    BitVec.xor_self, Option.bind_some, RegUpd.gpr_arithFlags, RegUpd.mem_arithFlags, RegUpd.rd_arithFlags,
    RegUpd.wr_arithFlags, State.setReg32, Option.map_some, RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg,
    RegUpd.wr_setReg, RegUpd.mxcsr_setReg, reduceCtorEq, ite_false, ite_true, Option.some.injEq,
    exists_eq_left', setWidth_ofNat hr, setWidth_ofNat hl]
  refine ⟨trivial, trivial, rfl, trivial, trivial, by decide, trivial, trivial, trivial,
    fun r h1 h2 h3 h4 h5 => ?_⟩
  simp only [h1, h2, h3, h4, h5, ite_false]

/-- After `finRestore`, from a state with `rbx` = `sc`. -/
theorem finRestore_ok {sc : Addr} {s : State} (hbx : s.gpr .r12 = sc)
    (h1 : InRegions (s.rd ++ s.wr) (sc + BitVec.ofNat 64 640) 8)
    (h2 : InRegions (s.rd ++ s.wr) (sc + BitVec.ofNat 64 648) 8) :
    WP isa (.block finRestore) s fun t =>
      t.rd = s.rd ∧ t.wr = s.wr ∧ t.mxcsr = s.mxcsr ∧ t.mem = s.mem ∧
      t.gpr .rbp = s.mem.readW (sc + BitVec.ofNat 64 648) 64 ∧
      t.gpr .r12 = s.mem.readW (sc + BitVec.ofNat 64 640) 64 ∧
      ∀ r, r ≠ .rbp → r ≠ .r12 → t.gpr r = s.gpr r := by
  apply WP.of_runBlock
  simp only [finRestore, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, State.load64,
    ea_at, hbx, h1, h2, ite_true, Option.map_some, RegUpd.gpr_setReg, RegUpd.mem_setReg,
    RegUpd.rd_setReg, RegUpd.wr_setReg, RegUpd.mxcsr_setReg, RegUpd.rd_setReg, reduceCtorEq,
    ite_false, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun r h1 h2 => ?_⟩
  simp only [h1, h2, ite_false]

theorem readW_frame {rs : List Region} {m m' : Mem} {a : Addr} (hf : Frame rs m m')
    (hd : ∀ r ∈ rs, Region.Disjoint ⟨a, 8⟩ r) : m'.readW a 64 = m.readW a 64 :=
  hf.readW (r := ⟨a, 8⟩) (Region.contains_self _ _) hd (by decide)

theorem below16 (B : Addr) : below (B + BitVec.ofNat 64 16) 16 = ⟨B, 16⟩ := by
  simp only [below]; congr 1; bv_omega

open VG.Impl.Sha3.X86_64 (at_)

theorem copyWord_step (s : State) (d : Nat)
    (hi : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 d) 8)
    (ho : InRegions s.wr (s.gpr .rbp + BitVec.ofNat 64 d) 8) :
    WP isa (.block [.mov .rax (.mem (at_ .rdi d)), .store (at_ .rbp d) .rax]) s fun t =>
      t.rd = s.rd ∧ t.wr = s.wr ∧ (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧
      t.mem = s.mem.writeW (s.gpr .rbp + BitVec.ofNat 64 d)
        (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 d) 64) := by
  refine wp_movm (by simp [State.ea, at_, BitVec.ofInt_natCast]) hi fun t ht => ?_
  refine wp_store (a := s.gpr .rbp + BitVec.ofNat 64 d) (by simp [State.ea, at_, BitVec.ofInt_natCast, ht.other .rbp (by decide)])
    (by rw [ht.wr]; exact ho) fun u hg hm hr hw => wp_nil ?_
  exact ⟨hr.trans ht.rd, hw.trans ht.wr, fun r h => by rw [hg, ht.other r h],
    by rw [hm, ht.gpr, ht.mem]⟩

theorem copiedWord_byte (m m' : Mem) (src dst : Addr) {d j : Nat} (hj : j < 8) :
    (m'.writeW (dst + BitVec.ofNat 64 d) (m.readW (src + BitVec.ofNat 64 d) 64))
      (dst + BitVec.ofNat 64 (d + j)) = m (src + BitVec.ofNat 64 (d + j)) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, Proof.Sha3.writeW64_byte m' _ _ hj,
    Mem.readW, BitVec.setWidth_eq, Mem.extractLsb'_read m _ (n := 8) hj,
    BitVec.add_assoc, ← BitVec.ofNat_add]

structure CopyState (s : State) (dst : Addr) (n : Nat) (t : State) : Prop where
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  regs : ∀ r, r ≠ .rax → t.gpr r = s.gpr r
  frame : Frame [⟨dst, n⟩] s.mem t.mem
  out : ∀ j < n, t.mem (dst + BitVec.ofNat 64 j) = s.mem (s.gpr .rdi + BitVec.ofNat 64 j)

theorem copyWords_ok (s : State) (n : Nat)
    (hn : 8 * n ≤ 200)
    (hi : Covers [⟨s.gpr .rdi, 200⟩] (s.rd ++ s.wr))
    (ho : Covers [⟨s.gpr .rbp, 8 * n⟩] s.wr)
    (hd : (⟨s.gpr .rdi, 200⟩ : Region).Disjoint ⟨s.gpr .rbp, 8 * n⟩) :
    WP isa (.block (finCopyWords n)) s (CopyState s (s.gpr .rbp) (8 * n)) := by
  induction n with
  | zero => exact WP.block_nil ⟨rfl, rfl, fun _ _ => rfl, Frame.refl _ _, fun j hj => by omega_using [hj]⟩
  | succ n ih =>
    have hs : Region.Sub ⟨s.gpr .rbp, 8 * n⟩ ⟨s.gpr .rbp, 8 * (n + 1)⟩ := Region.sub_prefix (by omega_using [])
    rw [finCopyWords, WP.block_append_iff]
    have hoc : Covers [⟨s.gpr .rbp, 8 * n⟩] s.wr := by
      intro a k h
      apply ho a k
      obtain ⟨r, hr, h⟩ := h
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, by
        simp only [Region.Contains] at h ⊢
        omega_using [h]⟩
    refine WP.mono (ih (by omega_using [hn]) hoc (hd.sub_right hs)) fun t ht => ?_
    have hin : InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofNat 64 (8 * n)) 8 := by
      rw [ht.rd, ht.wr, ht.regs _ (by decide)]
      exact hi _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hn]) (by omega_using [hn])⟩
    have hout : InRegions t.wr (t.gpr .rbp + BitVec.ofNat 64 (8 * n)) 8 := by
      rw [ht.wr, ht.regs _ (by decide)]
      exact ho _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using []) (by omega_using [hn])⟩
    refine WP.mono (copyWord_step t (8 * n) hin hout) fun u ⟨ur, uw, ug, um⟩ => ?_
    have hread : t.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (8 * n)) 64 =
        s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (8 * n)) 64 :=
      ht.frame.readW (r := ⟨s.gpr .rdi, 200⟩)
        (Offset.contains_base _ (by omega_using [hn]) (by omega_using [hn]))
        (by simpa using hd.sub_right hs) (by decide)
    rw [ht.regs .rdi (by decide), ht.regs .rbp (by decide), hread] at um
    refine ⟨ur.trans ht.rd, uw.trans ht.wr, fun r h => (ug r h).trans (ht.regs r h), ?_, fun j hj => ?_⟩
    · rw [um]
      have hf : Frame [⟨s.gpr .rbp, 8 * (n + 1)⟩] s.mem t.mem := ht.frame.sub fun r hr => by
        simp only [List.mem_singleton] at hr; subst hr
        exact ⟨_, List.mem_singleton_self _, hs⟩
      exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using []) (by omega_using [hn]))
    · rw [um]
      by_cases h : j < 8 * n
      · have hf : Frame [⟨s.gpr .rbp + BitVec.ofNat 64 (8 * n), 8⟩] t.mem (t.mem.writeW (s.gpr .rbp + BitVec.ofNat 64 (8 * n)) (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (8 * n)) 64)) :=
          (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
        have hsep : (⟨s.gpr .rbp, 8 * n⟩ : Region).Disjoint
            ⟨s.gpr .rbp + BitVec.ofNat 64 (8 * n), 8⟩ :=
          (Offset.disjoint_base (s.gpr .rbp) (by omega_using []) (by omega_using [hn])).symm
        rw [hf.bytes (R := ⟨s.gpr .rbp, 8 * n⟩) (by simpa using hsep) (by change 8 * n ≤ 2 ^ 64; omega_using [hn]) h]
        exact ht.out j h
      · have hj' : j - 8 * n < 8 := by omega_using [hj, h]
        have he : 8 * n + (j - 8 * n) = j := by omega_using [h]
        simpa only [he] using copiedWord_byte s.mem t.mem (s.gpr .rdi) (s.gpr .rbp) (d := 8 * n) hj'


theorem copyTail_step (s : State) (d : Nat)
    (hi : InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 d) 4)
    (ho : InRegions s.wr (s.gpr .rbp + BitVec.ofNat 64 d) 4) :
    WP isa (.block [.mov32 .rax (.mem (at_ .rdi d)), .store32 (at_ .rbp d) .rax]) s fun t =>
      t.rd = s.rd ∧ t.wr = s.wr ∧ (∀ r, r ≠ .rax → t.gpr r = s.gpr r) ∧
      t.mem = s.mem.writeW (s.gpr .rbp + BitVec.ofNat 64 d)
        (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 d) 32) := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc32, State.load32,
    State.store32, State.setReg32, State.ea, at_, BitVec.ofInt_natCast, hi, ho, ite_true, Option.map_some,
    RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
    reduceCtorEq, ite_false, Option.some.injEq, exists_eq_left', BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  exact ⟨trivial, trivial, fun r h => by simp only [h, ite_false], trivial⟩

theorem copiedTail_byte (m m' : Mem) (src dst : Addr) {d j : Nat} (hj : j < 4) :
    (m'.writeW (dst + BitVec.ofNat 64 d) (m.readW (src + BitVec.ofNat 64 d) 32))
      (dst + BitVec.ofNat 64 (d + j)) = m (src + BitVec.ofNat 64 (d + j)) := by
  have hw (a : Addr) (v : BitVec 32) :
      (m'.writeW a v) (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
    simp only [Mem.writeW, Mem.write]
    rw [Mem.sub_ofNat_toNat a (by omega_using [hj])]
    simp only [show j < 4 from hj, ↓reduceIte]
    rfl
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, hw, Mem.readW, BitVec.setWidth_eq,
    Mem.extractLsb'_read m _ (n := 4) hj, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem copyTail_ok (s t : State) (n : Nat) (ht : CopyState s (s.gpr .rbp) (8 * n) t)
    (hn : 8 * n + 4 ≤ 200)
    (hi : Covers [⟨s.gpr .rdi, 200⟩] (s.rd ++ s.wr))
    (ho : Covers [⟨s.gpr .rbp, 8 * n + 4⟩] s.wr)
    (hd : (⟨s.gpr .rdi, 200⟩ : Region).Disjoint ⟨s.gpr .rbp, 8 * n + 4⟩) :
    WP isa (.block [.mov32 .rax (.mem (at_ .rdi (8 * n))), .store32 (at_ .rbp (8 * n)) .rax])
      t (CopyState s (s.gpr .rbp) (8 * n + 4)) := by
  have hs : Region.Sub ⟨s.gpr .rbp, 8 * n⟩ ⟨s.gpr .rbp, 8 * n + 4⟩ := Region.sub_prefix (by omega_using [])
  have hin : InRegions (t.rd ++ t.wr) (t.gpr .rdi + BitVec.ofNat 64 (8 * n)) 4 := by
    rw [ht.rd, ht.wr, ht.regs _ (by decide)]
    exact hi _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using [hn]) (by omega_using [hn])⟩
  have hout : InRegions t.wr (t.gpr .rbp + BitVec.ofNat 64 (8 * n)) 4 := by
    rw [ht.wr, ht.regs _ (by decide)]
    exact ho _ _ ⟨_, List.mem_singleton_self _, Offset.contains_base _ (by omega_using []) (by omega_using [hn])⟩
  refine WP.mono (copyTail_step t (8 * n) hin hout) fun u ⟨ur, uw, ug, um⟩ => ?_
  have hread : t.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (8 * n)) 32 =
      s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (8 * n)) 32 :=
    ht.frame.readW (r := ⟨s.gpr .rdi, 200⟩)
      (Offset.contains_base _ (by omega_using [hn]) (by omega_using [hn]))
      (by simpa using hd.sub_right hs) (by decide)
  rw [ht.regs .rdi (by decide), ht.regs .rbp (by decide), hread] at um
  refine ⟨ur.trans ht.rd, uw.trans ht.wr, fun r h => (ug r h).trans (ht.regs r h), ?_, fun j hj => ?_⟩
  · rw [um]
    have hf : Frame [⟨s.gpr .rbp, 8 * n + 4⟩] s.mem t.mem := ht.frame.sub fun r hr => by
      simp only [List.mem_singleton] at hr; subst hr
      exact ⟨_, List.mem_singleton_self _, hs⟩
    exact hf.writeW (List.mem_singleton_self _) _ (Offset.contains_base _ (by omega_using []) (by omega_using [hn]))
  · rw [um]
    by_cases h : j < 8 * n
    · have hf : Frame [⟨s.gpr .rbp + BitVec.ofNat 64 (8 * n), 4⟩] t.mem
          (t.mem.writeW (s.gpr .rbp + BitVec.ofNat 64 (8 * n)) (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (8 * n)) 32)) :=
        (Frame.refl _ _).writeW (List.mem_singleton_self _) _ (Region.contains_self _ _)
      have hsep : (⟨s.gpr .rbp, 8 * n⟩ : Region).Disjoint
          ⟨s.gpr .rbp + BitVec.ofNat 64 (8 * n), 4⟩ :=
        (Offset.disjoint_base (s.gpr .rbp) (by omega_using []) (by omega_using [hn])).symm
      rw [hf.bytes (R := ⟨s.gpr .rbp, 8 * n⟩) (by simpa using hsep)
        (by change 8 * n ≤ 2 ^ 64; omega_using [hn]) h]
      exact ht.out j h
    · have hj' : j - 8 * n < 4 := by omega_using [hj, h]
      have he : 8 * n + (j - 8 * n) = j := by omega_using [h]
      simpa only [he] using copiedTail_byte s.mem t.mem (s.gpr .rdi) (s.gpr .rbp) (d := 8 * n) hj'


theorem coversPrefix {p : Addr} {a b : Nat} {rs : List Region} (h : a ≤ b)
    (hc : Covers [⟨p, b⟩] rs) : Covers [⟨p, a⟩] rs := by
  intro x k ⟨r, hr, hx⟩
  simp only [List.mem_singleton] at hr; subst hr
  exact hc x k ⟨_, List.mem_singleton_self _, by
    simp only [Region.Contains] at hx ⊢; omega_using [hx, h]⟩

theorem finCopy_ok (s : State) (len : Nat) (hl : len ≤ 200)
    (hm : len % 8 = 0 ∨ len % 8 = 4)
    (hi : Covers [⟨s.gpr .rdi, 200⟩] (s.rd ++ s.wr))
    (ho : Covers [⟨s.gpr .rbp, len⟩] s.wr)
    (hd : (⟨s.gpr .rdi, 200⟩ : Region).Disjoint ⟨s.gpr .rbp, len⟩) :
    WP isa (.block (finCopy len)) s (CopyState s (s.gpr .rbp) len) := by
  have hdiv := Nat.div_add_mod len 8
  have hle : 8 * (len / 8) ≤ len := by omega_using [hdiv]
  have hw := copyWords_ok s (len / 8) (by omega_using [hl, hle]) hi
    (coversPrefix hle ho) (hd.sub_right (Region.sub_prefix hle))
  rw [finCopy, WP.block_append_iff]
  refine WP.mono hw fun t ht => ?_
  rcases hm with hm | hm
  · rw [ite_eq_right (by omega_using [hm])]
    have he : 8 * (len / 8) = len := by omega_using [hdiv, hm]
    exact WP.block_nil (he ▸ ht)
  · rw [ite_eq_left hm]
    have he : 8 * (len / 8) + 4 = len := by omega_using [hdiv, hm]
    simpa only [he] using copyTail_ok s t (len / 8) ht (by omega_using [hl, he]) hi
      (by simpa only [he] using ho) (by simpa only [he] using hd)

theorem copied_squeeze {s t : State} {len rate : Nat}
    (hc : CopyState s (s.gpr .rbp) len t) (hr : 0 < rate) (hr' : rate ≤ 200) (hl : len ≤ rate) :
    bytesAt t.mem (s.gpr .rbp) len = Spec.Sha3.squeezeFrom rate (stateAt s.mem (s.gpr .rdi)) 0 len := by
  apply List.ext_getElem
  · simp only [bytesAt, List.length_map, List.length_range, Proof.Sha3.length_squeezeFrom hr hr']
  · intro i h1 h2
    have hi : i < len := by simpa only [bytesAt, List.length_map, List.length_range] using h1
    simp only [bytesAt, List.getElem_map, List.getElem_range]
    rw [Proof.Sha3.squeezeFrom_getElem hr hr' _ hi, Nat.zero_add,
      Nat.div_eq_of_lt (by omega_using [hi, hl]), Nat.mod_eq_of_lt (by omega_using [hi, hl])]
    rw [hc.out i hi, Proof.Sha3.iterF, Nat.repeat, Proof.Sha3.byteOf_stateAt _ _ (by omega_using [hi, hl, hr'])]


theorem finCopyCall {st op sc B : Addr} {len rate : Nat}
    (hL : Lay st op sc B len) (hr : rate ∈ Spec.Sha3.rates) (hl : len ≤ rate)
    (hm : len % 8 = 0 ∨ len % 8 = 4) {s : State}
    (hwr : s.wr = [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 656⟩])
    (hdi : s.gpr .rdi = st) (hbp : s.gpr .rbp = op) :
    WP isa (.block (finCopy len)) s fun w =>
      w.rd = s.rd ∧ w.wr = s.wr ∧ (∀ r ∈ calleeSaved, w.gpr r = s.gpr r) ∧
      Frame [⟨st, 200⟩, ⟨op, len⟩, ⟨sc, 640⟩, ⟨B, 16⟩] s.mem w.mem ∧
      bytesAt w.mem op len = Spec.Sha3.squeezeFrom rate (stateAt s.mem st) 0 len := by
  have hr' : 0 < rate ∧ rate ≤ 200 := by simp only [Spec.Sha3.rates, List.mem_cons, List.not_mem_nil, or_false] at hr; omega_using [hr]
  refine WP.mono (finCopy_ok s len (by omega_using [hl, hr']) hm
    (by rw [hdi]; exact Covers.of_mem (by rw [hwr]; simp))
    (by rw [hbp]; exact Covers.of_mem (by rw [hwr]; simp))
    (by rw [hdi, hbp]; exact hL.st_op)) fun w hw => ?_
  refine ⟨hw.rd, hw.wr, fun r hr => hw.regs r ?_, ?_, ?_⟩
  · simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [hbp] at hw
    exact hw.frame.mono (by simp)
  · have hc := copied_squeeze hw hr'.1 hr'.2 hl
    rwa [hbp, hdi] at hc

/-- The initial taint: the arguments and `rsp` are public, and `rdi`, `rdx`
and `rcx` point at the writable regions. -/
def finTaint (len : Nat) : X86_64.Taint.T :=
  { regs := .ofList [.rdi, .rsi, .rdx, .rcx, .rsp], flags := false, lens := [200, len, 656],
    bases := [(.rdi, 0, 0), (.rdx, 1, 0), (.rcx, 2, 0)] }

theorem finAgree {H : Spec.Sha3.HashFn} (hl : H.len < 2 ^ 32) {s₁ s₂ : State} (h₁ : (finX86_64 H).pre s₁)
    (h₂ : (finX86_64 H).pre s₂) (hpub : (finX86_64 H).pub s₁ s₂) :
    X86_64.Taint.Agree (finTaint H.len) s₁ s₂ := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hpub
  obtain wf : ∀ s, (finX86_64 H).pre s → X86_64.Taint.Wf (finTaint H.len) s := by
    intro s hs
    obtain ⟨-, hw, d1, d2, d3, -⟩ := hs
    refine ⟨fun _ => ⟨by simp [hw, finTaint], by simp [hw, d1, d2, d3], by simp [hw]; omega_using [hl]⟩, fun p hp => ?_⟩
    simp only [finTaint, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp [X86_64.Taint.region, hw]
  refine ⟨⟨fun r hr => ?_, fun h => by cases h⟩, fun _ => ?_, wf _ h₁, wf _ h₂, ?_, ?_,
    X86_64.Taint.noLo, X86_64.Taint.noXr⟩
  · simp only [finTaint, RegSet.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption
  · rw [h₁.2.1, h₂.2.1, p1, p3, p4]
  · intro sl h; simp [finTaint] at h
  · intro sl h; simp [finTaint] at h

/-- The layout `finX86_64`'s precondition gives, with `B = rsp - 16`. -/
theorem lay_of_pre {H : Spec.Sha3.HashFn} {s : State} (hp : (finX86_64 H).pre s) :
    Lay (s.gpr .rdi) (s.gpr .rdx) (s.gpr .rcx) (s.gpr .rsp - 16) H.len ∧
      s.gpr .rsp = s.gpr .rsp - 16 + BitVec.ofNat 64 16 := by
  obtain ⟨-, -, p3, p4, p5, p6, p7, p8, p9, p10, p11, -⟩ := hp
  obtain hsp : s.gpr .rsp = s.gpr .rsp - 16 + BitVec.ofNat 64 16 := by bv_omega
  rw [hsp] at p6 p7 p8
  exact ⟨⟨p3, p4, p5, p9, p10, p11, p6, p7, p8⟩, hsp⟩

/-- What the second piece needs of the state after the first. -/
def G1 (rate : Nat) (σ t : State) : Prop :=
  t.rd = σ.rd ∧ t.wr = σ.wr ∧ t.gpr .rdi = σ.gpr .rdi ∧ t.gpr .rsi = BitVec.ofNat 64 rate ∧
    t.gpr .rdx = σ.gpr .rsi ∧ t.gpr .rcx = 0x06 ∧ t.gpr .r8 = σ.gpr .rcx ∧ t.gpr .r12 = σ.gpr .rcx ∧
    t.gpr .rbp = σ.gpr .rdx ∧ t.gpr .rsp = σ.gpr .rsp

def G2 (σ u : State) : Prop :=
  u.rd = σ.rd ∧ u.wr = σ.wr ∧ u.gpr .rdi = σ.gpr .rdi ∧ u.gpr .r12 = σ.gpr .rcx ∧
    u.gpr .rbp = σ.gpr .rdx ∧ u.gpr .rsp = σ.gpr .rsp

def G3 (rate len : Nat) (σ v : State) : Prop :=
  v.rd = σ.rd ∧ v.wr = σ.wr ∧ v.gpr .rdi = σ.gpr .rdi ∧ v.gpr .rsi = BitVec.ofNat 64 rate ∧
    v.gpr .rdx = 0 ∧ v.gpr .rcx = σ.gpr .rdx ∧ v.gpr .r8 = BitVec.ofNat 64 len ∧
    v.gpr .r9 = σ.gpr .rcx ∧ v.gpr .r12 = σ.gpr .rcx ∧ v.gpr .rsp = σ.gpr .rsp

theorem g1_ok {H : Spec.Sha3.HashFn} (hr : H.rate < 2 ^ 32) {σ : State} (hp : (finX86_64 H).pre σ) :
    WP isa (.block (finPadArgs H.rate)) σ (G1 H.rate σ) :=
  WP.mono (finPad_ok hr hp.2.1) fun _ ⟨h1, h2, _, _, h5, h6, h7, h8, h9, h10, h11, h12⟩ =>
    ⟨h1, h2, h5, h9, h8, h10, h11, h6, h7, h12 _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)⟩

theorem g2_ok (P : Permutation) {H : Spec.Sha3.HashFn} (hr : H.rate ∈ rates) {σ t : State} (hp : (finX86_64 H).pre σ)
    (h : G1 H.rate σ t) :
    WP isa (Impl.Sha3.X86_64.Stream.padCall P.callee) t (G2 σ) := by
  obtain ⟨hL, hsp⟩ := lay_of_pre hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine WP.mono (finPadCall P hL hr (by rw [h2, hp.2.1]) h3 h4 (by rw [h5]; exact hp.2.2.2.2.2.2.2.2.2.2.2)
    h6 h7 (by rw [h10, ← hsp])) fun u ⟨u1, u2, u3, u4, _, _⟩ => ⟨by rw [u1, h1], by rw [u2, h2], u4,
      by rw [u3 .r12 (by decide), h8], by rw [u3 .rbp (by decide), h9], by rw [u3 .rsp (by decide), h10]⟩

/-- `finBody`'s constant time, from the taint analysis of its three blocks
(which the instances decide) and the constant time of the calls. -/
theorem finBody_ct (P : Permutation) {H : Spec.Sha3.HashFn} (hr : H.rate ∈ rates) (hl : H.len < 2 ^ 32)
    {h₁ h₂ : VG.Taint.Hint X86_64.Taint.T}
    (hb₁ : (X86_64.taint.check (finTaint H.len) (.block (finPadArgs H.rate)) h₁).isSome = true)
    (hb₂ : (X86_64.taint.check (X86_64.Taint.ofRegs [.rdi, .rbp, .r12])
      (.seq (.block (finCopy H.len)) (.block finRestore)) h₂).isSome = true) :
    ConstantTime isa (finX86_64 H).pre (finX86_64 H).pub (finBody P.callee H.rate H.len) := by
  obtain hr' : H.rate < 2 ^ 32 := by simp [rates] at hr; omega_using [hr]
  intro σ₁ σ₂ t₁ t₂ σ₁' σ₂' p₁ p₂ hp e₁ e₂
  obtain ⟨q1, q2, q3, q4, q5⟩ := hp
  obtain hP : RelCT isa (fun a b => a = σ₁ ∧ b = σ₂) (finBody P.callee H.rate H.len) fun _ _ => True := by
    unfold finBody
    -- The first block.
    refine RelCT.seq (RelCT.wp (F₁ := G1 H.rate σ₁) (F₂ := G1 H.rate σ₂)
      (RelCT.taint (A := X86_64.taint) (finTaint H.len) (fun a b ⟨ea, eb⟩ => by
        subst ea eb; exact finAgree hl p₁ p₂ ⟨q1, q2, q3, q4, q5⟩) hb₁)
      fun a b ⟨ea, eb⟩ => by subst ea eb; exact ⟨g1_ok hr' p₁, g1_ok hr' p₂⟩) ?_
    -- The call of `pad`.
    refine RelCT.seq (RelCT.wp (F₁ := G2 σ₁) (F₂ := G2 σ₂)
      (RelCT.call (Stream.Pad.padWith_correct P) P.padCt [] [⟨σ₁.gpr .rdi, 200⟩, ⟨σ₁.gpr .rcx, 640⟩]
        fun a b ⟨_, ha, hb⟩ => ?_) fun a b ⟨_, ha, hb⟩ => ⟨g2_ok P hr p₁ ha, g2_ok P hr p₂ hb⟩) ?_
    · obtain ⟨hL₁, hs₁⟩ := lay_of_pre p₁
      obtain ⟨hL₂, hs₂⟩ := lay_of_pre p₂
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := ha
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hb
      obtain pb := finPad_pre hL₂ hr b3 b4 (by rw [b5]; exact p₂.2.2.2.2.2.2.2.2.2.2.2) b7
        (by rw [b10, ← hs₂])
      rw [← q1, ← q4] at pb
      refine ⟨finPad_pre hL₁ hr a3 a4 (by rw [a5]; exact p₁.2.2.2.2.2.2.2.2.2.2.2) a7 (by rw [a10, ← hs₁]),
        pb, ?_, (finPad_cov (by rw [a2, p₁.2.1])).1, (finPad_cov (by rw [a2, p₁.2.1])).2,
        (finPad_cov (by rw [b2, p₂.2.1, ← q1, ← q3, ← q4])).1,
        (finPad_cov (by rw [b2, p₂.2.1, ← q1, ← q3, ← q4])).2, by rw [a10, b10, q5]⟩
      simp only [Proof.Sha3.padX86_64, gpr_ce _ _ _ (by decide : Reg.rdi ≠ .rsp),
        gpr_ce _ _ _ (by decide : Reg.rsi ≠ .rsp), gpr_ce _ _ _ (by decide : Reg.rdx ≠ .rsp),
        gpr_ce _ _ _ (by decide : Reg.r8 ≠ .rsp), State.withRegions_gpr, State.callEntry_rsp]
      exact ⟨by rw [a3, b3, q1], by rw [a4, b4], by rw [a5, b5, q2], by rw [a7, b7, q4],
        by rw [a10, b10, q5]⟩
    exact RelCT.taint (A := X86_64.taint) (X86_64.Taint.ofRegs [.rdi, .rbp, .r12])
      (fun a b ⟨_, ha, hb⟩ => X86_64.Taint.agree_ofRegs fun r h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl
        · rw [ha.2.2.1, hb.2.2.1, q1]
        · rw [ha.2.2.2.2.1, hb.2.2.2.2.1, q3]
        · rw [ha.2.2.2.1, hb.2.2.2.1, q4]) hb₂
  exact (hP _ _ _ _ _ _ ⟨rfl, rfl⟩ e₁ e₂).1

/-! ### `Verified` -/

/-! ### The code with any permutation, from the code with a hole -/

theorem update_fill (c : Impl.Sha3.X86_64.Stream.Callee) (rate : Nat) :
    (update c rate).eraseNames = Code.fillDeep c.code.eraseNames (update hole rate).eraseNames := by
  kernel_rfl

theorem absorb_fill (c : Impl.Sha3.X86_64.Stream.Callee) (rate : Nat) :
    (absorb c rate).eraseNames = Code.fillDeep c.code.eraseNames (absorb hole rate).eraseNames := by
  kernel_rfl

theorem xofFinalize_fill (c : Impl.Sha3.X86_64.Stream.Callee) (rate : Nat) :
    (xofFinalize c rate).eraseNames = Code.fillDeep c.code.eraseNames (xofFinalize hole rate).eraseNames := by
  kernel_rfl

theorem xofSqueeze_fill (c : Impl.Sha3.X86_64.Stream.Callee) (rate : Nat) :
    (xofSqueeze c rate).eraseNames = Code.fillDeep c.code.eraseNames (xofSqueeze hole rate).eraseNames := by
  kernel_rfl

theorem finalize_fill (c : Impl.Sha3.X86_64.Stream.Callee) (rate len : Nat) :
    (finalize c rate len).eraseNames = Code.fillDeep c.code.eraseNames (finalize hole rate len).eraseNames := by
  kernel_rfl

theorem finBody_fill (c : Impl.Sha3.X86_64.Stream.Callee) (rate len : Nat) :
    (finBody c rate len).eraseNames = Code.fillDeep c.code.eraseNames (finBody hole rate len).eraseNames := by
  kernel_rfl


/-- A state satisfying `finX86_64`'s precondition. -/
def finSat (len : Nat) : State :=
  { Stream.Absorb.sat with
    gpr := fun r => match r with
      | .rdi => 0x1000 | .rdx => 0x2000 | .rcx => 0x3000 | .rsp => 0x4000 | _ => 0
    rd := []
    wr := [⟨0x1000, 200⟩, ⟨0x2000, len⟩, ⟨0x3000, 656⟩] }

/-- `finalize`'s constant time for an instance, from the taint analysis of
its blocks. -/
macro "fin_ct" p:term:max : term => `(finBody_ct $p (by decide) (by decide)
  (by taint_decide_weak VG.Proof.Sha3.X86_64.dropRC) (by taint_decide_weak VG.Proof.Sha3.X86_64.dropRC))

end VG.Proof.Sha3.X86_64.Instances
