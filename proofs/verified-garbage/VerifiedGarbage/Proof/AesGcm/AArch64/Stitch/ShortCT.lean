module

public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.CT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.CT
import VerifiedGarbage.Proof.AesGcm.AArch64.Env
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.AesGcm.AArch64.Callee
import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Mul
import VerifiedGarbage.Proof.AesGcm.AArch64.Fn
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Seal
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortSeal

/-!
# AES-GCM on AArch64, short records: `sealShort` is constant time

Untrusted: everything here is checked by Lean. `sealShort` keeps every length
and pointer it uses after the table in registers (`shortLen`), which both runs
agree on: so its head (`J₀`, the first counter block and `shortLen`) is
checked by the taint analysis, and the table with everything after it
(`shortRestZ`) by the caller's `tb` (`sealShort_rel`), which for `pwTbl` is
the taint analysis too. `sealWithShX_ct`: `sealWithS` with the short path,
the lengths that choose the path being public.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.AArch64.Fast

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Taint VG.Impl.AesGcm.AArch64
open VG.Proof.AesGcm.AArch64
open VG.Proof.Gcm.AArch64.Pmull
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt)
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)

theorem RelCT.assoc' {P Q : State → State → Prop} {a b c : Prog isa}
    (h : RelCT isa P (.seq a (.seq b c)) Q) : RelCT isa P (.seq (.seq a b) c) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | seq e₁ c₁ =>
    cases e₁ with
    | seq a₁ b₁ =>
      cases e₂ with
      | seq e₂ c₂ =>
        cases e₂ with
        | seq a₂ b₂ =>
          obtain ⟨ht, hq⟩ := h _ _ _ _ _ _ hp (.seq a₁ (.seq b₁ c₁)) (.seq a₂ (.seq b₂ c₂))
          simp only [List.append_assoc] at ht ⊢
          exact ⟨ht, hq⟩

/-- The registers `sealShort` reads after the table, which both runs agree on. -/
abbrev shRegs : List Reg := [.x4, .x19, .x20, .x21, .x22, .x24, .x25, .x26, .x27, .x28]

section
variable {Wn : Nat} {Ctx W SP : Addr} (L : Lay Wn Ctx (W + BitVec.ofNat 64 16) W)
include L

/-- `J₀`, the first counter block and `shortLen`. -/
theorem shortHead_ok {k : Reg → BitVec 64} {H : Block} {Np A D : Addr} {al n : Nat} {s : State}
    (hJ : J0In Wn Ctx (W + BitVec.ofNat 64 16) W SP k H Np 12 s) (h4 : s.gpr .x4 = A)
    (h5 : s.gpr .x5 = BitVec.ofNat 64 al) (h6 : s.gpr .x6 = D) (h7 : s.gpr .x7 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 60) :
    WP isa (.block (j012 ++ initState ++ Stitch.shortLen)) s fun t =>
      Env Wn Ctx (W + BitVec.ofNat 64 16) W SP t ∧ t.gpr .x4 = A ∧ t.gpr .x24 = BitVec.ofNat 64 al ∧
      t.gpr .x25 = BitVec.ofNat 64 (16 * ((n + 15) / 16)) ∧ t.gpr .x26 = BitVec.ofNat 64 n ∧ t.gpr .x27 = D ∧
      t.gpr .x22 = s.gpr .x22 ∧ t.gpr .x28 = s.gpr .x28 ∧ Frame (j0Frame (W + BitVec.ofNat 64 16) W) s.mem t.mem ∧
      t.rd = s.rd ∧ t.wr = s.wr := by
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (WP.with_rdwr (WP.block_and (j012_ok L hJ) (j012_others hJ))) fun s₂ ⟨⟨h₂, o₂⟩, rd₂, wr₂⟩ => ?_
  refine WP.mono (WP.with_rdwr (WP.block_and (initState_ok L h₂) (initState_others h₂.env)))
    fun s₃ ⟨⟨h₃, o₃⟩, rd₃, wr₃⟩ => ?_
  obtain o : ∀ r ∉ [Reg.x9, .x10, .x11, .x12], s₃.gpr r = s.gpr r := fun r hr => by rw [o₃ r hr, o₂ r hr]
  refine WP.mono (Stitch.shortLen_ok (D := D) (al := al) s₃ (by rw [o _ (by decide), h7]) (by rw [o _ (by decide), h6])
    (by rw [o _ (by decide), h5]) hn) fun t ⟨x26, x27, x24, x25, g, m, _, sp, rd, wr⟩ => ?_
  refine ⟨h₃.env.keep (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact g _ (by decide) (by decide) (by decide) (by decide)) sp rd wr,
    by rw [g _ (by decide) (by decide) (by decide) (by decide), o _ (by decide), h4], x24, x25, x26, x27,
    by rw [g _ (by decide) (by decide) (by decide) (by decide), o _ (by decide)],
    by rw [g _ (by decide) (by decide) (by decide) (by decide), o _ (by decide)], by rw [m]; exact h₃.frame,
    by rw [rd, rd₃, rd₂], by rw [wr, wr₃, wr₂]⟩

end

end VG.Proof.AesGcm.AArch64.Fast
