module
public import VerifiedGarbage.Impl.AesGcm.AArch64.Fast
public import VerifiedGarbage.Proof.Gcm.AArch64.Pmull.Groups
public import VerifiedGarbage.Proof.AesGcm.AArch64.Seal

import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Run
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec

/-!
# AES-GCM on AArch64: `vg_aes_gcm_seal` with the path for TLS records

Untrusted: everything here is checked by Lean. After the entry
(`fastEntry_ok`), `cond` sets `x10` to 0 exactly for a 12-byte nonce and at
most 16 bytes of additional data (`cond_ok`); then `runWithP`
(`runWithP_ok`) or `sealRest` (`sealRest_ok`) (`sealWithE_wp`, `seal_wp`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.AArch64.Fast

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Proof.AesGcm.AArch64

theorem ofNat_sub_ofNat_eq_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = decide (a = b) := by
  by_cases h : a = b
  · subst h; rw [BitVec.sub_self, decide_eq_true rfl]; rfl
  · have hne : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := fun e => h (by
      have h' := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub] at h'
      omega_using [ha, hb, h'])
    rw [beq_eq_false_iff_ne.mpr hne, decide_eq_false h]

/-- `cond`: `x10 = 0` exactly for at most 16 bytes of additional data and a
12-byte nonce. -/
theorem cond_ok {s : State} {al nl : Nat} (h5 : s.gpr .x5 = BitVec.ofNat 64 al) (hal : al < 2 ^ 64)
    (h24 : s.gpr .x24 = BitVec.ofNat 64 nl) (hnl : nl < 2 ^ 64) :
    WP isa Impl.AesGcm.AArch64.Fast.cond s fun s' =>
      s'.gpr .x10 = BitVec.ofNat 64 (if al ≤ 16 ∧ nl = 12 then 0 else 1) ∧ Regs [.x9, .x10] s s' := by
  unfold Impl.AesGcm.AArch64.Fast.cond
  obtain ⟨s₁, run₁, x10₁, x9₁, r₁⟩ : ∃ s₁, runBlock isa [imm .x10 0, .lsr .x .x9 .x5 4] s = some s₁ ∧
      s₁.gpr .x10 = BitVec.ofNat 64 0 ∧ s₁.gpr .x9 = BitVec.ofNat 64 (al / 2 ^ 4) ∧ Regs [.x9, .x10] s s₁ := by
    refine ⟨_, by arun [], ?_⟩
    exact ⟨by simp [gpr_write], by simp [gpr_write, h5, lsr_ofNat _ _ hal], ⟨by others_tac, rfl, rfl, rfl, rfl⟩⟩
  refine WP.seq (WP.of_runBlock ⟨s₁, run₁, ?_⟩)
  refine WP.seq (WP.mono (Q := fun (s₂ : State) => s₂.gpr .x10 = BitVec.ofNat 64 (if al ≤ 16 then 0 else 1) ∧
      Regs [.x9, .x10] s s₂)
    (WP.ite (decide (al / 2 ^ 4 = 0)) (eval_zero x9₁ (by omega_using [hal])) (fun ht => ?_) (fun hf => ?_))
    fun s₂ ⟨x10₂, r₂⟩ => ?_)
  · have : al < 16 := by have := of_decide_eq_true ht; omega_using [this]
    exact WP.block_nil ⟨by rw [x10₁, ite_eq_left (by omega_using [this])], r₁⟩
  · have h16 : 16 ≤ al := by have := of_decide_eq_false hf; omega_using [this]
    obtain ⟨s₂, run₂, x9₂, r₂⟩ : ∃ s₂, runBlock isa [.subImm .x .x9 .x5 16] s₁ = some s₂ ∧
        s₂.gpr .x9 = BitVec.ofNat 64 (al - 16) ∧ Regs [.x9] s₁ s₂ := by
      refine ⟨_, by arun [], ?_⟩
      exact ⟨by simp [gpr_write, r₁.others .x5 (by decide), h5, ofNat_sub h16 hal], ⟨by others_tac, rfl, rfl, rfl, rfl⟩⟩
    refine WP.seq (WP.of_runBlock ⟨s₂, run₂, ?_⟩)
    refine WP.ite (decide (al - 16 = 0)) (eval_zero x9₂ (by omega_using [hal])) (fun ht => ?_) (fun hf => ?_)
    · have : al = 16 := by have := of_decide_eq_true ht; omega_using [h16, this]
      exact WP.block_nil ⟨by rw [r₂.others _ (by decide), x10₁, ite_eq_left (by omega_using [this])], r₁.trans r₂⟩
    · have : al ≠ 16 := by have := of_decide_eq_false hf; omega_using [this]
      obtain ⟨s₃, run₃, x10₃, r₃⟩ : ∃ s₃, runBlock isa [imm .x10 1] s₂ = some s₃ ∧
          s₃.gpr .x10 = BitVec.ofNat 64 1 ∧ Regs [.x10] s₂ s₃ := by
        refine ⟨_, by arun [], ?_⟩
        exact ⟨by simp [gpr_write], ⟨by others_tac, rfl, rfl, rfl, rfl⟩⟩
      exact WP.of_runBlock ⟨s₃, run₃, by rw [x10₃]; simp [show ¬ al ≤ 16 by omega_using [h16, this]], (r₁.trans r₂).trans r₃⟩
  obtain ⟨s₃, run₃, x9₃, r₃⟩ : ∃ s₃, runBlock isa [.subImm .x .x9 .x24 12] s₂ = some s₃ ∧
      s₃.gpr .x9 = BitVec.ofNat 64 nl - BitVec.ofNat 64 12 ∧ Regs [.x9] s₂ s₃ := by
    refine ⟨_, by arun [], ?_⟩
    exact ⟨by simp [gpr_write, r₂.others .x24 (by decide), h24], ⟨by others_tac, rfl, rfl, rfl, rfl⟩⟩
  refine WP.seq (WP.of_runBlock ⟨s₃, run₃, ?_⟩)
  have ev : isa.eval (.zero .x .x9) s₃ = some (decide (nl = 12)) := by
    show some (s₃.read .x .x9 == 0) = _
    rw [State.read, x9₃, BitVec.setWidth_eq, ofNat_sub_ofNat_eq_zero hnl (by decide)]
  refine WP.ite (decide (nl = 12)) ev (fun ht => ?_) (fun hf => ?_)
  · have : nl = 12 := of_decide_eq_true ht
    exact WP.block_nil ⟨by rw [r₃.others _ (by decide), x10₂]; simp [this], r₂.trans r₃⟩
  · have : nl ≠ 12 := of_decide_eq_false hf
    obtain ⟨s₄, run₄, x10₄, r₄⟩ : ∃ s₄, runBlock isa [imm .x10 1] s₃ = some s₄ ∧
        s₄.gpr .x10 = BitVec.ofNat 64 1 ∧ Regs [.x10] s₃ s₄ := by
      refine ⟨_, by arun [], ?_⟩
      exact ⟨by simp [gpr_write], ⟨by others_tac, rfl, rfl, rfl, rfl⟩⟩
    exact WP.of_runBlock ⟨s₄, run₄, by rw [x10₄]; simp [this], (r₂.trans r₃).trans r₄⟩

/-- `SealEntry` after code that writes only `x9` and `x10`. -/
theorem SealEntry.of_regs {Wn : Nat} {w : Nat} {s s₁ s₂ : State} (h : SealEntry Wn w s s₁) (r : Regs [.x9, .x10] s₁ s₂) :
    SealEntry Wn w s s₂ :=
  ⟨h.env.of_regs r, by rw [r.others _ (by decide), h.x22], by rw [r.others _ (by decide), h.x23],
    by rw [r.others _ (by decide), h.x24], by rw [r.others _ (by decide), h.x26],
    by rw [r.others _ (by decide), h.x27], by rw [r.others _ (by decide), h.x28],
    by rw [r.mem, h.sA], by rw [r.mem, h.sL], by rw [r.mem, h.sD], by rw [r.mem, h.sN], by rw [r.mem, h.sT],
    by rw [r.mem]; exact h.frame, by rw [r.mem]; exact h.saved, by rw [r.rd, h.rd], by rw [r.wr, h.wr]⟩

end VG.Proof.AesGcm.AArch64.Fast
