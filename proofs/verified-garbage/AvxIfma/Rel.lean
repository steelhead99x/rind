import AvxIfma.Scalar
import AvxIfma.Vec

/-!
# The relation the checker's state stands for

`Rel F A s t` relates the original's state `s` to the re-encoded code's `t`
as the checker's state `A` says (`AvxIfma.Check`), where `F` is the frame the
re-encoded code adds around the ladder's loop, `planFrame` bytes below the
stack pointer the loop runs with.

Before the frame (`Mode.pre`), the two agree on everything but `F`, which
the original's regions do not overlap, and the unknowns, of which the
re-encoded code has the `planFrame / 4` that the frame's release takes
first. In the frame (`Mode.frame`), the re-encoded code's stack pointer is
`planFrame` lower, and `F` is its first writable region. After it
(`Mode.post`), they agree on everything but the `A.dlen` bytes from `F`'s
base, what the re-encoded code saved in its frame and nothing has written
since, which the original's regions do not overlap, and the stack pointer is
`A.top` bytes above that base. In each, every location `A` knows holds what
it says.
-/

namespace AvxIfma

open VG VG.X86_64

/-- What a `Val` stands for in the original's state. -/
def Val.get (s : State) : Val → BitVec 256
  | .reg r => s.vy r

/-- The memory the two machines may disagree on. -/
def Fof (F : Region) (A : Abs) : Region :=
  match A.mode with
  | .post => ⟨F.base, A.dlen⟩
  | _ => F

def δof : Mode → BitVec 64
  | .frame => BitVec.ofNat 64 planFrame
  | _ => 0

def Wof (F : Region) : Mode → List Region
  | .frame => [F]
  | _ => []

structure Rel (F : Region) (A : Abs) (s t : State) : Prop where
  srel : SRel (Fof F A) (δof A.mode) (Wof F A.mode) s t
  mxcsr : t.mxcsr = s.mxcsr
  syms : t.syms = s.syms
  floc : A.mode ≠ .post →
    F = ⟨s.gpr .rsp - BitVec.ofNat 64 planFrame, planFrame⟩ ∧ planFrame ≤ (s.gpr .rsp).toNat
  stack : A.mode = .post → F.base.toNat + A.top = (s.gpr .rsp).toNat ∧ A.dlen ≤ A.top
  unk : A.mode ≠ .post → ∀ n, s.unknowns n = t.unknowns (n + planFrame / 4)
  unkPost : A.mode = .post → t.unknowns = s.unknowns
  regsLen : A.regs.length = 16
  slotsLen : A.slots.length = if A.mode = .frame then planFrame / 32 else 0
  vreg : ∀ p v, A.reg p = some v → t.ymm p = v.get s
  vslot : ∀ k v, A.slot k = some v → ∀ i < 32,
    t.mem (t.gpr .rsp + BitVec.ofNat 64 (32 * k + i)) = (v.get s).extractLsb' (8 * i) 8

/-! ## The checker's state -/

theorem xidx_lt (p : XReg) : xidx p < 16 := by cases p <;> decide

theorem xidx_inj {p q : XReg} (h : xidx p = xidx q) : p = q := by
  cases p <;> cases q <;> first | rfl | simp [xidx] at h

namespace Abs

theorem reg_setReg (A : Abs) (h : A.regs.length = 16) (p q : XReg) (v : Option Val) :
    (A.setReg p v).reg q = if q = p then v else A.reg q := by
  simp only [reg, setReg, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : q = p
  · subst e; simp [h, xidx_lt]
  · have : xidx p ≠ xidx q := fun h' => e (xidx_inj h').symm
    simp [e, this]

theorem reg_kill (A : Abs) (r : VReg) (q : XReg) :
    (A.kill r).reg q = if A.reg q = some (.reg r) then none else A.reg q := by
  simp only [reg, kill, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases A.regs[xidx q]? <;> simp

theorem slot_kill (A : Abs) (r : VReg) (k : Nat) :
    (A.kill r).slot k = if A.slot k = some (.reg r) then none else A.slot k := by
  simp only [slot, kill, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases A.slots[k]? <;> simp

theorem slot_setSlot (A : Abs) (j k : Nat) (hj : j < A.slots.length) (v : Option Val) :
    (A.setSlot j v).slot k = if k = j then v else A.slot k := by
  simp only [slot, setSlot, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : k = j
  · subst e; simp [hj]
  · simp [e, Ne.symm e]

@[simp] theorem setReg_slot (A : Abs) (p : XReg) (v : Option Val) (k : Nat) :
    (A.setReg p v).slot k = A.slot k := rfl

@[simp] theorem setSlot_reg (A : Abs) (j : Nat) (v : Option Val) (p : XReg) :
    (A.setSlot j v).reg p = A.reg p := rfl

@[simp] theorem kill_mode (A : Abs) (r : VReg) : (A.kill r).mode = A.mode := rfl
@[simp] theorem kill_dlen (A : Abs) (r : VReg) : (A.kill r).dlen = A.dlen := rfl
@[simp] theorem kill_top (A : Abs) (r : VReg) : (A.kill r).top = A.top := rfl
@[simp] theorem setReg_dlen (A : Abs) (p : XReg) (v : Option Val) : (A.setReg p v).dlen = A.dlen := rfl
@[simp] theorem setReg_top (A : Abs) (p : XReg) (v : Option Val) : (A.setReg p v).top = A.top := rfl
@[simp] theorem setSlot_dlen (A : Abs) (j : Nat) (v : Option Val) : (A.setSlot j v).dlen = A.dlen := rfl
@[simp] theorem setSlot_top (A : Abs) (j : Nat) (v : Option Val) : (A.setSlot j v).top = A.top := rfl
@[simp] theorem setReg_mode (A : Abs) (p : XReg) (v : Option Val) : (A.setReg p v).mode = A.mode := rfl
@[simp] theorem setSlot_mode (A : Abs) (j : Nat) (v : Option Val) : (A.setSlot j v).mode = A.mode := rfl
@[simp] theorem kill_regs_length (A : Abs) (r : VReg) : (A.kill r).regs.length = A.regs.length := by
  simp [kill]
@[simp] theorem kill_slots_length (A : Abs) (r : VReg) : (A.kill r).slots.length = A.slots.length := by
  simp [kill]
@[simp] theorem setReg_regs_length (A : Abs) (p : XReg) (v : Option Val) :
    (A.setReg p v).regs.length = A.regs.length := by simp [setReg]
@[simp] theorem setReg_slots_length (A : Abs) (p : XReg) (v : Option Val) :
    (A.setReg p v).slots.length = A.slots.length := rfl
@[simp] theorem setSlot_slots_length (A : Abs) (j : Nat) (v : Option Val) :
    (A.setSlot j v).slots.length = A.slots.length := by simp [setSlot]
@[simp] theorem setSlot_regs_length (A : Abs) (j : Nat) (v : Option Val) :
    (A.setSlot j v).regs.length = A.regs.length := rfl

end Abs

@[simp] theorem Fof_kill (F : Region) (A : Abs) (r : VReg) : Fof F (A.kill r) = Fof F A := rfl
@[simp] theorem Fof_setReg (F : Region) (A : Abs) (p : XReg) (v : Option Val) :
    Fof F (A.setReg p v) = Fof F A := rfl
@[simp] theorem Fof_setSlot (F : Region) (A : Abs) (j : Nat) (v : Option Val) :
    Fof F (A.setSlot j v) = Fof F A := rfl

/-! ## Vector writes -/

/-- `s₁` is `s` but for its vector registers. -/
structure VecOnly (s s₁ : State) : Prop where
  gpr : s₁.gpr = s.gpr
  cf : s₁.cf = s.cf
  zf : s₁.zf = s.zf
  sf : s₁.sf = s.sf
  of : s₁.of = s.of
  mem : s₁.mem = s.mem
  rd : s₁.rd = s.rd
  wr : s₁.wr = s.wr
  unknowns : s₁.unknowns = s.unknowns
  mxcsr : s₁.mxcsr = s.mxcsr
  syms : s₁.syms = s.syms

theorem VecOnly.setVy (s : State) (d : VReg) (v : BitVec 256) : VecOnly s (s.setVy d v) := by
  cases d <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem vy_setVy (s : State) (d r : VReg) (v : BitVec 256) :
    (s.setVy d v).vy r = if r = d then v else s.vy r := by
  cases d <;> cases r <;>
    simp [State.setVy, State.setV, State.vy, State.ymm, VReg.lo.injEq, VReg.hi.injEq]
  all_goals first
    | (split <;> simp_all [join256])
    | (split <;> simp_all)

theorem ymm_setVy (s : State) (p q : XReg) (v : BitVec 256) :
    (s.setVy (.lo p) v).ymm q = if q = p then v else s.ymm q := by
  have := vy_setVy s (.lo p) (.lo q) v
  simpa [State.vy] using this

/-- The original alone writes `d`: `A` forgets it. -/
theorem Rel.vgWrite {F : Region} {A : Abs} {s s₁ t : State} (h : Rel F A s t) (hv : VecOnly s s₁)
    (d : VReg) (hd : ∀ r, r ≠ d → s₁.vy r = s.vy r) : Rel F (A.kill d) s₁ t := by
  have get : ∀ w : Val, w ≠ .reg d → w.get s₁ = w.get s := by
    intro w hw; cases w with
    | reg r => exact hd r fun e => hw (e ▸ rfl)
  obtain ⟨⟨g, rs, cf, zf, sf, of, rd, wr, mem, sep⟩, mx, sy, floc, stk, unk, unkP, rl, sl, vr, vs⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [Abs.kill_mode, Abs.kill_dlen, Abs.kill_top, Fof_kill, hv.gpr, hv.cf, hv.zf, hv.sf, hv.of, hv.mem, hv.rd, hv.wr,
    hv.unknowns, hv.mxcsr, hv.syms, Abs.kill_regs_length, Abs.kill_slots_length]
  all_goals first | assumption | skip
  · intro p w hw; rw [Abs.reg_kill] at hw; split at hw
    · cases hw
    · next hne => rw [get w (fun e => hne (e ▸ hw))]; exact vr p w hw
  · intro k w hw; rw [Abs.slot_kill] at hw; split at hw
    · cases hw
    · next hne => rw [get w (fun e => hne (e ▸ hw))]; exact vs k w hw

/-- The re-encoded code alone writes `ymm p`, with what `v` says of the
original's state, if anything. -/
theorem Rel.vexWrite {F : Region} {A : Abs} {s t t₁ : State} (h : Rel F A s t) (hv : VecOnly t t₁)
    (p : XReg) (hp : ∀ q, q ≠ p → t₁.ymm q = t.ymm q) (v : Option Val)
    (hval : ∀ w, v = some w → t₁.ymm p = w.get s) : Rel F (A.setReg p v) s t₁ := by
  obtain ⟨⟨g, rs, cf, zf, sf, of, rd, wr, mem, sep⟩, mx, sy, floc, stk, unk, unkP, rl, sl, vr, vs⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [Abs.setReg_mode, Abs.setReg_dlen, Abs.setReg_top, Fof_setReg, hv.gpr, hv.cf, hv.zf, hv.sf, hv.of, hv.mem, hv.rd, hv.wr,
    hv.unknowns, hv.mxcsr, hv.syms, Abs.setReg_regs_length, Abs.setReg_slots_length, Abs.setReg_slot]
  all_goals first | assumption | skip
  · intro q w hw; rw [Abs.reg_setReg _ rl] at hw; split at hw
    · next e => subst e; exact hval w hw
    · next e => rw [hp q e]; exact vr q w hw

end AvxIfma
