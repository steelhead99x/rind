module

public import VerifiedGarbage.Proof.AesGcm.Rounds
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Verified
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.CT
import VerifiedGarbage.Proof.Framework.RelSplit
import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Verified
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.CT
meta import VerifiedGarbage.Proof.Framework.RelSplit
meta import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
public import VerifiedGarbage.Proof.AesGcm.AArch64.Verified
public import VerifiedGarbage.Proof.AesGcm.AArch64.CalleePw
public import VerifiedGarbage.Proof.AesGcm.ScratchPowers8
public import VerifiedGarbage.Impl.StackScratch.AArch64
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Verified
meta import VerifiedGarbage.Proof.AesGcm.AArch64.CalleePw
meta import VerifiedGarbage.Proof.AesGcm.ScratchPowers8
import VerifiedGarbage.Proof.AesGcm.ScratchPowers8
meta import VerifiedGarbage.Proof.AesGcm.Rounds

/-!
# AES-GCM on AArch64, interleaved: `vg_aes_gcm_seal_with_powers`

Untrusted: everything here is checked by Lean. As `Fast/SealPw.lean`, for
the code with the interleaved path for TLS records: it writes the table of
keys from the powers in `pw` (`pwTbl`, `pwTbl_for`), whose pointer, loaded
from the stack, is public (`pwTbl_rel`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.AArch64.Fast

open VG VG.AArch64 VG.AArch64.Taint VG.Impl.AesGcm.AArch64
open VG.Proof.AesGcm.AArch64
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)

/-! ## The table from `pw` -/

/-- What follows `pwTbl`'s load of `pw`: the powers loaded and the table written. -/
abbrev pwRest : List Instr :=
  (List.range 8).flatMap (fun k => Impl.Gcm.AArch64.Pmull.loadPw (k + 1)) ++ Impl.AesGcm.AArch64.Stitch.tbl

theorem pwRestDec_rel {u₁ u₂ : State} (hsp : u₁.sp = u₂.sp) (hr : ∀ r ∈ Reg.x5 :: stRegs, u₁.gpr r = u₂.gpr r) :
    RelCT isa (Eq2 u₁ u₂) (.seq (.block pwRest) Impl.Gcm.AArch64.Stitch.dec) TT :=
  rel_taint (.x5 :: stRegs) hsp hr ⟨_, by taint_decide⟩

/-- The table from `pw`, then the interleaved loop out of place, from the
registers it reads. -/
theorem pwRestDecTo_rel {u₁ u₂ : State} (hsp : u₁.sp = u₂.sp)
    (hr : ∀ r ∈ Reg.x5 :: Reg.x15 :: stRegs, u₁.gpr r = u₂.gpr r) :
    RelCT isa (Eq2 u₁ u₂) (.seq (.block pwRest) (Impl.Gcm.AArch64.Stitch.dec true)) TT :=
  rel_taint (.x5 :: .x15 :: stRegs) hsp hr ⟨_, by taint_decide⟩

/-- `pwTbl k` then `l`, in two runs that agree on the registers `rs` and find the
same `pw` at `[sp + k]`. -/
theorem pwTblAligned_relR (rs : List Reg) {k : Nat} (hk : k % 8 = 0 ∧ k < 32768) {l : Prog isa}
    (hl : ∀ {u₁ u₂ : State}, u₁.sp = u₂.sp → (∀ r ∈ Reg.x5 :: rs, u₁.gpr r = u₂.gpr r) →
      RelCT isa (Eq2 u₁ u₂) (.seq (.block pwRest) l) TT)
    {v₁ v₂ : State} (hsp : v₁.sp = v₂.sp) (hr : ∀ r ∈ rs, v₁.gpr r = v₂.gpr r) {P : Addr}
    (hP₁ : v₁.mem.readW (v₁.sp + BitVec.ofNat 64 k) 64 = P) (hsl₁ : InRegions (v₁.rd ++ v₁.wr) (v₁.sp + BitVec.ofNat 64 k) 8)
    (hP₂ : v₂.mem.readW (v₂.sp + BitVec.ofNat 64 k) 64 = P) (hsl₂ : InRegions (v₂.rd ++ v₂.wr) (v₂.sp + BitVec.ofNat 64 k) 8) :
    RelCT isa (Eq2 v₁ v₂) (.seq (.block (Impl.AesGcm.AArch64.Stitch.pwTbl k)) l) TT := by
  have t : ∃ h, (taint.check (Taint.ofRegs []) (.block [.ldrSp .x5 k]) h).isSome = true := by
    exact ⟨.block [] 256,by rfl⟩
  unfold Impl.AesGcm.AArch64.Stitch.pwTbl
  rw [List.append_assoc]
  refine RelCT.seq_block_append ?_
  obtain ⟨s₁, run₁, x5₁, g₁, sp₁, -, -, -⟩ := ldrSp_ok (t := .x5) hk hP₁ hsl₁
  obtain ⟨s₂, run₂, x5₂, g₂, sp₂, -, -, -⟩ := ldrSp_ok (t := .x5) hk hP₂ hsl₂
  refine rel_seq (rel_taint [] hsp (by agree_tac []) t) (F₁ := fun u => u = s₁) (F₂ := fun u => u = s₂)
    (WP.of_runBlock ⟨s₁, run₁, rfl⟩) (WP.of_runBlock ⟨s₂, run₂, rfl⟩) fun _ _ e₁ e₂ => ?_
  subst e₁ e₂
  refine hl (by rw [sp₁, sp₂, hsp]) fun r hr' => ?_
  by_cases h5 : r = .x5
  · subst h5; rw [x5₁, x5₂]
  · rw [g₁ r h5, g₂ r h5]; exact hr r ((List.mem_cons.mp hr').resolve_left h5)

theorem pwTbl_relR (rs : List Reg) {k : Nat} (hk : k = 8 ∨ k = 16 ∨ k = 32) {l : Prog isa}
    (hl : ∀ {u₁ u₂ : State}, u₁.sp = u₂.sp → (∀ r ∈ Reg.x5 :: rs, u₁.gpr r = u₂.gpr r) →
      RelCT isa (Eq2 u₁ u₂) (.seq (.block pwRest) l) TT)
    {v₁ v₂ : State} (hsp : v₁.sp = v₂.sp) (hr : ∀ r ∈ rs, v₁.gpr r = v₂.gpr r) {P : Addr}
    (hP₁ : v₁.mem.readW (v₁.sp + BitVec.ofNat 64 k) 64 = P) (hsl₁ : InRegions (v₁.rd ++ v₁.wr) (v₁.sp + BitVec.ofNat 64 k) 8)
    (hP₂ : v₂.mem.readW (v₂.sp + BitVec.ofNat 64 k) 64 = P) (hsl₂ : InRegions (v₂.rd ++ v₂.wr) (v₂.sp + BitVec.ofNat 64 k) 8) :
    RelCT isa (Eq2 v₁ v₂) (.seq (.block (Impl.AesGcm.AArch64.Stitch.pwTbl k)) l) TT :=
  pwTblAligned_relR rs (by rcases hk with rfl | rfl | rfl <;> decide) hl hsp hr hP₁ hsl₁ hP₂ hsl₂

/-- `pwTbl k` then `l`, in two runs that agree on the arguments and find the
same `pw` at `[sp + k]`. -/
theorem pwTbl_rel {k : Nat} (hk : k = 8 ∨ k = 16 ∨ k = 32) {l : Prog isa}
    (hl : ∀ {u₁ u₂ : State}, u₁.sp = u₂.sp → (∀ r ∈ Reg.x5 :: stRegs, u₁.gpr r = u₂.gpr r) →
      RelCT isa (Eq2 u₁ u₂) (.seq (.block pwRest) l) TT)
    {v₁ v₂ : State} (hsp : v₁.sp = v₂.sp) (hr : ∀ r ∈ stRegs, v₁.gpr r = v₂.gpr r) {P : Addr}
    (hP₁ : v₁.mem.readW (v₁.sp + BitVec.ofNat 64 k) 64 = P) (hsl₁ : InRegions (v₁.rd ++ v₁.wr) (v₁.sp + BitVec.ofNat 64 k) 8)
    (hP₂ : v₂.mem.readW (v₂.sp + BitVec.ofNat 64 k) 64 = P) (hsl₂ : InRegions (v₂.rd ++ v₂.wr) (v₂.sp + BitVec.ofNat 64 k) 8) :
    RelCT isa (Eq2 v₁ v₂) (.seq (.block (Impl.AesGcm.AArch64.Stitch.pwTbl k)) l) TT :=
  pwTbl_relR stRegs hk hl hsp hr hP₁ hsl₁ hP₂ hsl₂

/-! ## `vg_aes_gcm_seal_with_powers` -/

section
variable (v : GcmImpl) (g : GhashWithImpl) (hMK : Proof.Gcm.AArch64.Pmull.MulKey) (gh : Gh8Ok)
include hMK gh

end

/-! ## On the shared contract's regions -/

section
variable (v : GcmImpl) (g : GhashWithImpl) (hMK : Proof.Gcm.AArch64.Pmull.MulKey)
  (gh : Gh8Ok)
include hMK gh

end

end VG.Proof.AesGcm.AArch64.Fast
