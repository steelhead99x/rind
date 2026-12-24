module

public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.SealPw
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortOpenCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.OpenSh
public import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.OpenW
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.SealPw
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.ShortOpenCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Verified
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.Verified
import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.OpenCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Stitch.OpenCT
import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.AArch64.StackArgScratch
public import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.OpenPw
public import VerifiedGarbage.Proof.AesGcm.AArch64.OpenToOne
import VerifiedGarbage.Proof.AesGcm.ScratchPowers8
meta import VerifiedGarbage.Proof.AesGcm.Rounds
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.OpenPw

/-!
# AES-GCM on AArch64, interleaved: `vg_aes_gcm_open_with_powers`

Untrusted: everything here is checked by Lean. As `Stitch/SealPw.lean`, for
`open` (`Fast/OpenPw.lean`); and `vg_aes_gcm_open_to_with_powers` in one pass
(`Stitch.openToWithPw`, the same code out of place), as `Fast/OpenTo.lean`
does for `Fast.openToWithPw`.
-/

@[expose] public section

namespace VG.Proof.AesGcm.AArch64.Fast

open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Proof.AesGcm.AArch64
open VG.Proof.Gcm.AArch64.Stitch (Gh8Ok)

/-! ## `vg_aes_gcm_open_with_powers` -/

/-- `pwTbl 16` writes the table, from the powers in `pw`. -/
theorem pwTbl_forO {Wn : Nat} {s : State} (hs : openPwN Wn s) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    TbForOP Wn (Impl.AesGcm.AArch64.Stitch.pwTbl 16) (s.gpr .x0) (stackArg s 3) s.sp (s.gpr .x6) (s.gpr .x7).toNat s :=
  fun u he hrd hwr hf => by
    obtain ⟨hP, hsl, k⟩ := gwCallO_of hs (Y := stackArg s 3 + BitVec.ofNat 64 512)
      (S := stackArg s 3 + BitVec.ofNat 64 512) (Lay.wSub (by omega)) (Lay.wSub (by omega)) hrd hwr he.sp hf
    obtain ⟨ol, -, -⟩ := openLay hs.1
    have hH : Spec.Gcm.blockAt u.mem (s.gpr .x0 + BitVec.ofNat 64 240) = Spec.Gcm.ctxH s.mem (s.gpr .x0) :=
      blockAt_frame hf fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ol.ctx.sub_left (Lay.ctxSub (d := 240) (n := 16) (by decide))
        · exact ol.cd.sub_left (Lay.ctxSub (d := 240) (n := 16) (by decide))
    rw [← hH]
    exact Stitch.pwTbl_ok (by decide) he hP hsl k.reads k.repr

/-- The table from `pw`, then the rest of `openShortA`, from the registers it reads. -/
theorem pwRestOpenShort_rel {u₁ u₂ : State} (hsp : u₁.sp = u₂.sp)
    (hr : ∀ r ∈ Reg.x5 :: shRegs, u₁.gpr r = u₂.gpr r) :
    RelCT isa (Eq2 u₁ u₂) (.seq (.block pwRest) openRestZ) TT :=
  rel_taint (.x5 :: shRegs) hsp hr ⟨_, by taint_decide⟩

section
variable (v : GcmImpl) (g : GhashWithImpl) (hMK : Proof.Gcm.AArch64.Pmull.MulKey) (gh : Gh8Ok)
include hMK gh

theorem openPwS_correctN {Wn : Nat} (s : State) (hs : openPwN Wn s) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) (hWs : 1024 ≤ Wn := by first | with_reducible assumption | decide | omega) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) :
    ∃ t s', Exec isa (Impl.AesGcm.AArch64.Stitch.openWithPw v.callees g.fn) s t s' ∧ abiPreserved s s' ∧
      (openAArch64 Wn).post s s' :=
  WP.withPreservedV (openWithSh_wp (w := 3) v _ hMK gh (.inr rfl) hs.1
      (fun _ _ _ _ _ hc sY sS hrd hwr hsp hf =>
        have q := gwCallO_of hs sY sS hrd hwr hsp hf
        pwSel_call v g (k := 16) (by decide) q.1 q.2.1 hc q.2.2) (pwTbl_forO hs))
    (stitchOpenWithS_keepsV v (.inl ⟨rfl, rfl⟩) (pwTbl_keepsV (.inr (.inl rfl))) (pwSel_keepsV v g (.inr (.inl rfl))))

theorem openPwS_ctN {Wn : Nat} (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) (hWs : 1024 ≤ Wn := by first | with_reducible assumption | decide | omega) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) :
    ConstantTime isa (openPwN Wn) (fun s₁ s₂ => onePub 4 s₁ s₂ ∧ openLeakOf s₁ = openLeakOf s₂)
      (Impl.AesGcm.AArch64.Stitch.openWithPw v.callees g.fn) :=
  openWithSh_ct (w := 3) v _ hMK gh (.inr rfl) (extra := fun s => [pwRO s]) (fun _ h => h.1)
    (fun p hc sY sS hrd hwr hsp hf =>
      have q := gwCallO_of p sY sS hrd hwr hsp hf
      pwSel_call v g (k := 16) (by decide) q.1 q.2.1 hc q.2.2)
    (fun {σ₁ σ₂ s₁ s₂ _ _ _ _} p₁ p₂ hq c₁ c₂ sY sS sp₁ sp₂ r₁ w₁ f₁ r₂ w₂ f₂ => by
      obtain ⟨q0, -, -, -, -, -, q6, q7, qsp, qa⟩ := hq
      have e3 : stackArg σ₁ 3 = stackArg σ₂ 3 := qa 3 (by decide)
      have e2 : stackArg σ₁ 2 = stackArg σ₂ 2 := qa 2 (by decide)
      obtain ⟨hP₁, hs₁, k₁⟩ := gwCallO_of p₁ sY sS r₁ w₁ sp₁ f₁
      obtain ⟨hP₂, hs₂, k₂⟩ := gwCallO_of p₂ (by rw [← e3]; exact sY) (by rw [← e3]; exact sS) r₂ w₂
        (sp₂.trans qsp) (by rw [← e3, ← q6, ← q7]; exact f₂)
      rw [← e2] at hP₂ k₂
      rw [← q0] at k₂
      exact pwSel_rel v g (.inr (.inl rfl)) hP₁ hs₁ hP₂ hs₂ c₁ k₁ c₂ k₂ (sp₁.trans sp₂.symm))
    (fun p => pwTbl_forO p)
    (fun {σ₁ σ₂} p₁ p₂ hq v₁ v₂ sp₁ sp₂ hr r₁ w₁ f₁ r₂ w₂ f₂ => by
      obtain ⟨-, -, -, -, -, -, q6, q7, qsp, qa⟩ := hq
      have e3 : stackArg σ₁ 3 = stackArg σ₂ 3 := qa 3 (by decide)
      have e2 : stackArg σ₁ 2 = stackArg σ₂ 2 := qa 2 (by decide)
      obtain ⟨hP₁, hs₁, -⟩ := gwCallO_of p₁ (Y := stackArg σ₁ 3 + BitVec.ofNat 64 512)
        (S := stackArg σ₁ 3 + BitVec.ofNat 64 512) (Lay.wSub (by omega)) (Lay.wSub (by omega)) r₁ w₁ sp₁ f₁
      obtain ⟨hP₂, hs₂, -⟩ := gwCallO_of p₂ (Y := stackArg σ₂ 3 + BitVec.ofNat 64 512)
        (S := stackArg σ₂ 3 + BitVec.ofNat 64 512) (Lay.wSub (by omega)) (Lay.wSub (by omega)) r₂ w₂
        (sp₂.trans qsp) (by rw [← e3, ← q6, ← q7]; exact f₂)
      rw [← e2] at hP₂
      exact pwTbl_rel (.inr (.inl rfl)) (fun hsp hr => pwRestDec_rel hsp hr) (sp₁.trans sp₂.symm) hr hP₁ hs₁ hP₂ hs₂)
    fun {σ₁ σ₂} p₁ p₂ hq v₁ v₂ sp₁ sp₂ hr r₁ w₁ f₁ r₂ w₂ f₂ => by
      obtain ⟨-, -, -, -, -, -, q6, q7, qsp, qa⟩ := hq
      have e3 : stackArg σ₁ 3 = stackArg σ₂ 3 := qa 3 (by decide)
      have e2 : stackArg σ₁ 2 = stackArg σ₂ 2 := qa 2 (by decide)
      obtain ⟨hP₁, hs₁, -⟩ := gwCallO_of p₁ (Y := stackArg σ₁ 3 + BitVec.ofNat 64 512)
        (S := stackArg σ₁ 3 + BitVec.ofNat 64 512) (Lay.wSub (by omega)) (Lay.wSub (by omega)) r₁ w₁ sp₁ f₁
      obtain ⟨hP₂, hs₂, -⟩ := gwCallO_of p₂ (Y := stackArg σ₂ 3 + BitVec.ofNat 64 512)
        (S := stackArg σ₂ 3 + BitVec.ofNat 64 512) (Lay.wSub (by omega)) (Lay.wSub (by omega)) r₂ w₂
        (sp₂.trans qsp) (by rw [← e3, ← q6, ← q7]; exact f₂)
      rw [← e2] at hP₂
      exact pwTbl_relR shRegs (.inr (.inl rfl)) (fun hsp hr => pwRestOpenShort_rel hsp hr) (sp₁.trans sp₂.symm) hr hP₁ hs₁ hP₂
        hs₂

end

/-! ## On the shared contract's regions -/

section
variable (v : GcmImpl) (g : GhashWithImpl) (hMK : Proof.Gcm.AArch64.Pmull.MulKey)
  (gh : Gh8Ok)
include hMK gh

theorem openPwS_correct {Wn : Nat} (s : State) (hs : (openPwAArch64 Wn).pre s) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) (hWs : 1024 ≤ Wn := by first | with_reducible assumption | decide | omega) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) :
    ∃ t s', Exec isa (Impl.AesGcm.AArch64.Stitch.openWithPw v.callees g.fn) s t s' ∧ abiPreserved s s' ∧
      (openPwAArch64 Wn).post s s' := by
  obtain ⟨t, s₁, he, ha, hp⟩ := openPwS_correctN v g hMK gh _ (narrowPO_pre hs)
  exact ⟨t, _, narrowPO_exec hs he, ha, hp⟩

theorem openPwS_ct {Wn : Nat} (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) (hWs : 1024 ≤ Wn := by first | with_reducible assumption | decide | omega) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) :
    ConstantTime isa (openPwAArch64 Wn).pre (openPwAArch64 Wn).pub (Impl.AesGcm.AArch64.Stitch.openWithPw v.callees g.fn) := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hq e₁ e₂
  obtain ⟨u₁, r₁, f₁, -⟩ := openPwS_correctN v g hMK gh _ (narrowPO_pre h₁)
  obtain ⟨u₂, r₂, f₂, -⟩ := openPwS_correctN v g hMK gh _ (narrowPO_pre h₂)
  rw [(Exec.det e₁ (narrowPO_exec h₁ f₁)).1, (Exec.det e₂ (narrowPO_exec h₂ f₂)).1]
  exact openPwS_ctN v g hMK gh hWn hWs hv _ _ _ _ _ _ (narrowPO_pre h₁) (narrowPO_pre h₂) hq f₁ f₂

theorem openPwS_verifiedW {Wn : Nat} (h : Wn = 1024 ∨ Wn = 2560) (hv : v.ctr.scratch ≤ Wn - 512) :
    Verified AArch64.target (Impl.AesGcm.AArch64.Stitch.openWithPw v.callees g.fn)
      (Proof.AesGcm.openWithPowersScratchContract AArch64.abi (n := Wn / 8)) := by
  have hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by omega
  have hWs : 1024 ≤ Wn := by omega
  exact Verified.of_correct (openPwS_correct v g hMK gh) (openPwS_ct v g hMK gh)
      { pre := by
            rcases h with rfl | rfl <;>
            sig_implies_pre [Proof.AesGcm.openWithPowersScratchContract, Proof.AesGcm.openWithPowersScratchSig,
              Proof.Gcm.openWithPowersPre, Spec.Gcm.openPre, Proof.AesGcm.openWithPowersRoundsPost, Proof.AesGcm.openRoundsPost,
              Proof.Gcm.openWithPowersLeak, Spec.Gcm.openLeak, openPwAArch64, openPwW, pwRO, openAArch64, onePub,
              openRes, openLeakOf, args, rounds, AArch64.abi, AArch64.argRegs, AArch64.stackArg, AArch64.stackArgAddr,
              List.getD, List.range, List.range.loop]
        post := by
            rcases h with rfl | rfl <;>
            sig_implies_post [Proof.AesGcm.openWithPowersScratchContract, Proof.AesGcm.openWithPowersScratchSig,
              Proof.Gcm.openWithPowersPre, Spec.Gcm.openPre, Proof.AesGcm.openWithPowersRoundsPost, Proof.AesGcm.openRoundsPost,
              Proof.Gcm.openWithPowersLeak, Spec.Gcm.openLeak, openPwAArch64, openPwW, pwRO, openAArch64, onePub,
              openRes, openLeakOf, args, rounds, AArch64.abi, AArch64.argRegs, AArch64.stackArg, AArch64.stackArgAddr,
              List.getD, List.range, List.range.loop]
        pub := by
            rcases h with rfl | rfl <;>
            sig_implies_pub [Proof.AesGcm.openWithPowersScratchContract, Proof.AesGcm.openWithPowersScratchSig,
              Proof.Gcm.openWithPowersPre, Spec.Gcm.openPre, Proof.AesGcm.openWithPowersRoundsPost, Proof.AesGcm.openRoundsPost,
              Proof.Gcm.openWithPowersLeak, Spec.Gcm.openLeak, openPwAArch64, openPwW, pwRO, openAArch64, onePub,
              openRes, openLeakOf, args, rounds, AArch64.abi, AArch64.argRegs, AArch64.stackArg, AArch64.stackArgAddr,
              List.getD, List.range, List.range.loop]
        sat := ⟨openSatPwW Wn, by
            rcases h with rfl | rfl <;>
            (sig_pre [Proof.AesGcm.openWithPowersScratchContract, Proof.AesGcm.openWithPowersScratchSig,
              Proof.Gcm.openWithPowersPre, Spec.Gcm.openPre, AArch64.abi, AArch64.argRegs,
              AArch64.stackArg, AArch64.stackArgAddr, List.getD, List.range, List.range.loop, openSatPwW, openSatPw, openSat,
              stackArg, stackArgAddr, Mem.readW, Mem.read]
             sig_and_intros
             all_goals first
               | rfl
               | decide
               | exact Region.disjoint_of_sep (by decide)
               | exact Proof.AesGcm.powers8Repr_of_zeroMem (by decide) openSatPw_zero)⟩ }

end

/-- `openPwS_framed` with `Wn` bytes of working space, in a frame of `Wn + 32`. -/
theorem openPwS_framedW (v : GcmImpl) (g : GhashWithImpl) (hMK : Proof.Gcm.AArch64.Pmull.MulKey) (gh : Gh8Ok)
    {Wn : Nat} (h : Wn = 1024 ∨ Wn = 2560) (hv : v.ctr.scratch ≤ Wn - 512) :
    Verified AArch64.target
      (Impl.StackScratch.AArch64.withStackArgScratch (Wn + 32) 3 (Impl.AesGcm.AArch64.Stitch.openWithPw v.callees g.fn))
      (Proof.AesGcm.openWithPowersRoundsContract AArch64.abi (Wn + 32)) := by
  rw [show Proof.AesGcm.openWithPowersRoundsContract AArch64.abi (Wn + 32) =
    Proof.AesGcm.openWithPowersRoundsContract AArch64.abi (0 + (Wn + 32)) by rw [Nat.zero_add]]
  exact AArch64.Verified.stackArgScratch (sig := Proof.Gcm.openWithPowersSig) (nm := "work") (e := .u64)
    (n := Wn / 8) (pre := Proof.Gcm.openWithPowersPre AArch64.abi.ptrBits)
    (post := Proof.AesGcm.openWithPowersRoundsPost AArch64.abi.ptrBits) (wa := true) (stack := 0) (bytes := Wn + 32)
    (leak := some (Proof.Gcm.openWithPowersLeak AArch64.abi.ptrBits))
    (openPwS_verifiedW v g hMK gh h hv) (by decide) (by rcases h with rfl | rfl <;> decide)
    (Proof.AesGcm.openWithPowersPre_local _) (Proof.AesGcm.openWithPowersPost_local _)
    (fun vs m m₁ m₂ r hl _ => Proof.AesGcm.openWithPowersPostOut_local _ vs m m₁ m₂ r hl) (openFrameSatPw_preW (by omega))
    (hleak := Proof.AesGcm.openWithPowersLeak_local _)

/-! ## `vg_aes_gcm_open_to_with_powers`, in one pass

`Stitch.openToWithPw` is the same code out of place (`openWithSG c true 5`):
`pw` is the stack argument 4, read from `[sp + 32]` by the table and the
call of `vg_ghash_with_powers`, which may come after the loop has written
the first bytes of `dst`. `pw` is readable, and apart from `dst`, which is
writable, as the contract's buffers are. -/

/-- `dst`, of `len` bytes. -/
abbrev dstRT (s : State) : Region := ⟨stackArg s 0, (s.gpr .x7).toNat⟩

end VG.Proof.AesGcm.AArch64.Fast
