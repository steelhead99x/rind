module

public import VerifiedGarbage.Proof.Framework.AArch64.ResidueCT
public import VerifiedGarbage.Proof.Framework.AArch64.MemIn
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-!
# What a function leaves in its registers, through calls and frames (AArch64)

`rtaintF W` is `rtaintB` (`ResidueBound.lean`) through the calls, returns and
frames of the code, for code whose frames stay within the `W` bytes below
the stack pointer on entry (the *window*). It does not follow what the
frames hold: a frame the code releases may hold a secret, which is then
below the stack pointer, outside every region. So the two runs agree on
the memory outside the regions only outside the window (`AgreeF`), which
the code clears before it returns (`Impl.Scrub.AArch64.scrubSel`,
`Scrub.lean`).

`rtaintB`'s instructions relate the two runs' states through their
memories outside the regions (`RTaint.Rest`), where they now differ in the
window. They are run instead on the first run's state and on the second
run's with the first run's memory outside its regions (`ghost`), which
runs as the second run's state does (`Residue.exec_in`): code reads and
writes memory only inside its regions.

The analysis knows how deep in the window the code is (`depth`), from its
frames, so that the frames stay within the window and the window is where
the stack pointer on entry says. Where two paths meet at different depths
(which the frames of structured code do not allow), it forgets the depth,
and fails on the next frame.

A call makes the return address (`x30`), `x16`, `x17` and the flags
public: the model takes them from the unknowns, which the two runs share. A
return checks `x30` in each run, and changes nothing. The pop of a register
makes it secret: the analysis does not know what the frame holds.
-/

@[expose] public section

namespace VG.AArch64.RTaintF

open VG.AArch64 VG.AArch64.Residue

/-! ## The ghost state -/

/-- `m₂` inside the regions `rs`, `m₁` outside them. -/
def blend (rs : List Region) (m₂ m₁ : Mem) : Mem :=
  fun x => if rs.any (fun r => decide (r.Contains x 1)) then m₂ x else m₁ x

/-- `s₂`, with `s₁`'s memory outside its regions. -/
def ghost (s₁ s₂ : State) : State := s₂.withM (blend (s₂.rd ++ s₂.wr) s₂.mem s₁.mem)

theorem blend_in {rs : List Region} {m₂ m₁ : Mem} : MemIn rs m₂ (blend rs m₂ m₁) := by
  intro x ⟨r, hr, hc⟩
  have : rs.any (fun r => decide (r.Contains x 1)) = true :=
    List.any_eq_true.mpr ⟨r, hr, decide_eq_true hc⟩
  simp only [blend, this, ↓reduceIte]

theorem blend_off {rs : List Region} {m₂ m₁ : Mem} : MemOff rs m₁ (blend rs m₂ m₁) := by
  intro x hx
  have : rs.any (fun r => decide (r.Contains x 1)) = false := by
    rw [Bool.eq_false_iff]
    intro h
    obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp h
    exact hx r hr (of_decide_eq_true hc)
  simp only [blend, this, Bool.false_eq_true, ↓reduceIte]

theorem ghost_in (s₁ s₂ : State) : MemIn (s₂.rd ++ s₂.wr) s₂.mem (ghost s₁ s₂).mem := blend_in

theorem ghost_off {s₁ s₂ : State} (hrd : s₁.rd = s₂.rd) (hwr : s₁.wr = s₂.wr) :
    MemOff (s₁.rd ++ s₁.wr) s₁.mem (ghost s₁ s₂).mem := by
  rw [hrd, hwr]; exact blend_off

/-- The window: the `W` bytes below `e`, the stack pointer on entry. -/
def window (e : Addr) (W : Nat) : Region := ⟨e - BitVec.ofNat 64 W, W⟩

theorem ghost_sp (s₁ s₂ : State) : (ghost s₁ s₂).sp = s₂.sp := rfl
theorem ghost_rd (s₁ s₂ : State) : (ghost s₁ s₂).rd = s₂.rd := rfl
theorem ghost_wr (s₁ s₂ : State) : (ghost s₁ s₂).wr = s₂.wr := rfl

theorem sp_sub_add {sp : Addr} {b d : Nat} :
    sp - BitVec.ofNat 64 b + BitVec.ofNat 64 (d + b) = sp + BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sp_sub16_add {sp : Addr} {d : Nat} :
    sp - 16 + BitVec.ofNat 64 (d + 16) = sp + BitVec.ofNat 64 d := sp_sub_add (b := 16)

theorem sp_add_sub {sp : Addr} {b d : Nat} (h : b ≤ d) :
    sp + BitVec.ofNat 64 b + BitVec.ofNat 64 (d - b) = sp + BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A byte of the frame at `sp`, of `b ≤ d` bytes, is in the window whose top
is `d` bytes above `sp`. -/
theorem in_window {sp x : Addr} {b d W : Nat} (hx : (x - sp).toNat < b) (hb : b ≤ d)
    (hd : d ≤ W) (hW : W < 2 ^ 64) : (window (sp + BitVec.ofNat 64 d) W).Contains x 1 := by
  unfold window Region.Contains
  simp only
  have hxs := (x - sp).isLt
  have e : x - (sp + BitVec.ofNat 64 d - BitVec.ofNat 64 W) =
      (x - sp) + BitVec.ofNat 64 (W - d) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := Nat.mod_le ((x - sp).toNat + (W - d) % 2 ^ 64) (2 ^ 64)
  have := Nat.mod_le (W - d) (2 ^ 64)
  omega

theorem lose_out {m : Mem} {a x : Addr} {n : Nat} {u : Nat → BitVec 64} (h : ¬ (x - a).toNat < n) :
    lose m a n u x = m x := by
  simp only [lose, h, ↓reduceIte]

/-! ## The analysis as a `TaintCT` -/

end RTaintF

namespace RTaintF

end VG.AArch64.RTaintF
