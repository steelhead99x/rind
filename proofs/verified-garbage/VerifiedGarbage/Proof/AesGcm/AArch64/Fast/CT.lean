module

import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Seal
public import VerifiedGarbage.Proof.AesGcm.AArch64.SealCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Front
meta import VerifiedGarbage.Proof.AesGcm.AArch64.SealCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Seal
import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Pad
import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Run
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Run
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fast.Pad
import VerifiedGarbage.Proof.AesGcm.AArch64.PieceCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.PieceCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Rel
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Rel
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.AesGcm.AArch64.BodyCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Cmp
import VerifiedGarbage.Proof.AesGcm.AArch64.Fn
import VerifiedGarbage.Proof.AesGcm.AArch64.StreamCryptCT
import VerifiedGarbage.Proof.AesGcm.AArch64.StreamVerify
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Gcm.Bits
meta import VerifiedGarbage.Proof.AesGcm.AArch64.BodyCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Cmp
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fn
meta import VerifiedGarbage.Proof.AesGcm.AArch64.StreamCryptCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.StreamVerify
meta import VerifiedGarbage.Proof.Cmac.Frame
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Gcm.Bits
public import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
public import VerifiedGarbage.Impl.AesGcm.AArch64.Tail
meta import VerifiedGarbage.Impl.AesGcm.AArch64.Tail
public import VerifiedGarbage.Proof.AesGcm.AArch64.Crypt
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Crypt

/-! ### `AesGcm.AArch64.Tail.CT`, which this module and modules that import it used -/

section

/-!
# AES-GCM on AArch64: `Tail.cryptAlT` is constant time

Untrusted: everything here is checked by Lean. As `cryptAl_rel`: the code
between the calls by the taint analysis, from the registers the correctness
proofs pin, `x26` (the length of the text) among them for `crTailT`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64 VG.Impl.AesGcm.AArch64.Tail
open VG.Spec.Gcm (Block)

section
variable {Wn : Nat} {Ctx St W SP : Addr} (L : Lay Wn Ctx St W)
include L

/-- `cryptAlT`: `cryptAl_rel`, with the same length of the text in `x26`. -/
theorem cryptAlT_rel (v : GcmImpl) {k₁ k₂ : Reg → BitVec 64} {R P : Nat} {D : Addr} {n : Nat} {σ₁ σ₂ : State}
    (h₁ : CrIn Wn Ctx St W SP k₁ R P D n σ₁) (h₂ : CrIn Wn Ctx St W SP k₂ R P D n σ₂) (hP : P % 16 = 0)
    (h26 : k₁ .x26 = k₂ .x26) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) :
    RelCT isa (Eq2 σ₁ σ₂) (cryptAlT v.callees) TT := by
  have hc : ∀ {σ : State} {k : Reg → BitVec 64} (h : CrIn Wn Ctx St W SP k R P D n σ) {m' : Mem},
      Frame (crFrame Wn St W D n) σ.mem m' → ciphOf m' Ctx R = ciphOf σ.mem Ctx R :=
    fun h _ hf => ciph_frame hf (ctx_crFrame L h.data) h.rounds
  have m₁ := h₁.mid (icb := 0) hP
  have m₂ := h₂.mid (icb := 0) hP
  refine rel_seq (rel_taint [.x19, .x20, .x21, .x22, .x23, .x24] (by rw [h₁.env.sp, h₂.env.sp])
      (by agree_tac [h₁.env.x19, h₂.env.x19, h₁.env.x20, h₂.env.x20, h₁.env.x21, h₂.env.x21, h₁.x22, h₂.x22,
        h₁.x23, h₂.x23, h₁.x24, h₂.x24]) ⟨_, by taint_decide⟩)
    (crArgs_ok L m₁) (crArgs_ok L m₂) fun τ₁ τ₂ a₁ a₂ => ?_
  refine rel_seq (rel_ctrLe v.ctr hv a₁.call a₂.call (by rw [a₁.env.sp, a₂.env.sp]))
    (ctrCall1_ok L v a₁ (hc h₁ a₁.frame)) (ctrCall1_ok L v a₂ (hc h₂ a₂.frame)) fun τ₁ τ₂ b₁ b₂ => ?_
  refine rel_seq (rel_taint [.x19, .x20, .x21, .x22, .x23, .x24, .x25] (by rw [b₁.1.env.sp, b₂.1.env.sp])
      (by agree_tac [b₁.1.env.x19, b₂.1.env.x19, b₁.1.env.x20, b₂.1.env.x20, b₁.1.env.x21, b₂.1.env.x21,
        b₁.1.x22, b₂.1.x22, b₁.1.x23, b₂.1.x23, b₁.1.x24, b₂.1.x24, b₁.1.x25, b₂.1.x25]) ⟨_, by taint_decide⟩)
    (crSeg2T_ok L b₁.1 b₁.2) (crSeg2T_ok L b₂.1 b₂.2) fun τ₁ τ₂ c₁ c₂ => ?_
  refine rel_seq (rel_ctrLe v.ctr hv c₁.call c₂.call (by rw [c₁.env.sp, c₂.env.sp]))
    (ctrCall2_ok L v c₁ (hc h₁ c₁.frame)) (ctrCall2_ok L v c₂ (hc h₂ c₂.frame)) fun τ₁ τ₂ d₁ d₂ => ?_
  have e₁ := d₁.kept .x26 (by decide)
  have e₂ := d₂.kept .x26 (by decide)
  exact rel_taint [.x20, .x23, .x24, .x26] (by rw [d₁.env.sp, d₂.env.sp])
    (by agree_tac [d₁.env.x20, d₂.env.x20, d₁.x23, d₂.x23, d₁.x24, d₂.x24, e₁, e₂, h26]) ⟨_, by taint_decide⟩

end

end VG.Proof.AesGcm.AArch64

end

end

/-!
# AES-GCM on AArch64: `vg_aes_gcm_seal` with the path for TLS records is constant time

Untrusted: everything here is checked by Lean. The entry by `entryStash_rel`,
`cond` and the code of `run` between its calls by the taint analysis, from the
registers that hold the pointers and lengths (public in both runs), the calls
by `cryptAl_rel`, `rel_gh` and `rel_ctr`, and `sealRest` by `sealRest_rel`.
At each call, the correctness lemmas give both runs' states (`Mid`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.AArch64.Fast

open VG VG.AArch64 VG.AArch64.RegUpd VG.AArch64.Taint VG.Impl.AesGcm.AArch64
open VG.Proof.AesGcm.AArch64
open VG.Proof.Gcm.AArch64.Pmull
open VG.Impl.Gcm.AArch64.Pmull (LO MID HI A T C Y tReg sReg poly)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt)

/-- Reassociating a sequence, in two runs. -/
theorem RelCT.seq_assoc {a b c : Prog isa} {P Q : State → State → Prop}
    (h : RelCT isa P (.seq (.seq a b) c) Q) : RelCT isa P (.seq a (.seq b c)) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | seq ea e₁' => cases e₁' with
    | seq eb ec => cases e₂ with
      | seq fa e₂' => cases e₂' with
        | seq fb fc =>
          have := h _ _ _ _ _ _ hp (.seq (.seq ea eb) ec) (.seq (.seq fa fb) fc)
          simpa [List.append_assoc] using this

/-- Reassociating three pieces before the rest, in two runs. -/
theorem RelCT.seq_assoc3 {a b c r : Prog isa} {P Q : State → State → Prop}
    (h : RelCT isa P (.seq (.seq a (.seq b c)) r) Q) : RelCT isa P (.seq a (.seq b (.seq c r))) Q := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂
  cases e₁ with
  | seq ea e₁' => cases e₁' with
    | seq eb e₁'' => cases e₁'' with
      | seq ec er => cases e₂ with
        | seq fa e₂' => cases e₂' with
          | seq fb e₂'' => cases e₂'' with
            | seq fc fr =>
              have := h _ _ _ _ _ _ hp (.seq (.seq ea (.seq eb ec)) er) (.seq (.seq fa (.seq fb fc)) fr)
              simpa [List.append_assoc] using this

/-- A frame of the absorption of the whole blocks is one of the working
space and the text. -/
theorem absFrame_wd {Wn : Nat} {W D : Addr} {n : Nat} {m m' : Mem} (h : Frame (absFrame (W + BitVec.ofNat 64 16) W 16) m m') (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    Frame [workR Wn W, ⟨D, n⟩] m m' := by
  refine h.sub fun r hr => ?_
  simp only [absFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self .., stW (by decide)⟩
  · exact ⟨_, List.mem_cons_self .., stW (by decide)⟩
  · exact ⟨_, List.mem_cons_self .., Lay.wSub (by omega)⟩

/-- What `absFrame` writes is in the working space. -/
theorem absFrame_w {Wn : Nat} {W : Addr} {m m' : Mem} (h : Frame (absFrame (W + BitVec.ofNat 64 16) W 16) m m') (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    Frame [workR Wn W] m m' := by
  refine h.sub fun r hr => ?_
  simp only [absFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_self .., stW (by decide)⟩
  · exact ⟨_, List.mem_cons_self .., stW (by decide)⟩
  · exact ⟨_, List.mem_cons_self .., Lay.wSub (by omega)⟩

/-- Between the calls of `run`: where everything is, the pointers and lengths
in their registers, `H'` kept, and memory changed since `ρ` only in the
working space and the text, which out of place (`to`, for `open_to`) is
only read. `Mid` is the case in place. -/
structure MidG (Wn : Nat) (to : Bool) (Ctx W SP : Addr) (H : Block) (R n : Nat) (D Tg X : Addr) (ρ s : State) : Prop where
  env : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s
  x22 : s.gpr .x22 = BitVec.ofNat 64 R
  rounds : R = 10 ∨ R = 12 ∨ R = 14
  x26 : s.gpr .x26 = BitVec.ofNat 64 n
  x27 : s.gpr .x27 = X
  x28 : s.gpr .x28 = Tg
  hH : blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H
  key : KeyAt H s.mem W
  data : cond to (DataOk Wn (W + BitVec.ofNat 64 16) W s D n) (DataW Wn Ctx (W + BitVec.ofNat 64 16) W s D n)
  fr : Frame [workR Wn W, ⟨D, n⟩] ρ.mem s.mem
  rd : s.rd = ρ.rd
  wr : s.wr = ρ.wr

/-- `MidG` in place. -/
abbrev Mid (Wn : Nat) (Ctx W SP : Addr) (H : Block) (R n : Nat) (D Tg X : Addr) (ρ s : State) : Prop :=
  MidG Wn false Ctx W SP H R n D Tg X ρ s

section
variable {Wn : Nat} {Ctx W SP : Addr} (L : Lay Wn Ctx (W + BitVec.ofNat 64 16) W)
include L

/-- `Mid` after `cryptAl`. -/
theorem Mid.crypt {H : Block} {R n : Nat} {D Tg X : Addr} {ρ s s' : State} {icb : Block}
    (h : Mid Wn Ctx W SP H R n D Tg X ρ s) (o : CrOut Wn Ctx (W + BitVec.ofNat 64 16) W SP s.gpr R icb 0 D n s.mem s')
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) : Mid Wn Ctx W SP H R n D Tg X ρ s' := by
  obtain dWK : ∀ r ∈ crFrame Wn (W + BitVec.ofNat 64 16) W D n, (keyR W).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (h.data.ok.w.sub_right (Lay.wSub (by have := L.hWn; have : Impl.AesGcm.AArch64.Fast.hO = 288 := rfl; omega))).symm
    · exact (L.st_w (a := 48) (n := 32) (by decide) (.inr ⟨by decide, by decide⟩)).symm
    · exact Offset.disjoint W (.inl (by decide)) (by decide) (by have := L.hWn; omega)
  refine ⟨o.env, by rw [o.kept .x22 (by decide), h.x22], h.rounds, by rw [o.kept .x26 (by decide), h.x26],
    by rw [o.kept .x27 (by decide), h.x27], by rw [o.kept .x28 (by decide), h.x28],
    by rw [hH_crFrame L h.data o.frame, h.hH], h.key.frame o.frame dWK, h.data.of_eq hrd hwr,
    h.fr.trans (o.frame.sub fun r hr => ?_), hrd.trans h.rd, hwr.trans h.wr⟩
  simp only [crFrame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), fun _ h => h⟩
  · exact ⟨_, List.mem_cons_self .., stW (by decide)⟩
  · exact ⟨_, List.mem_cons_self .., Lay.wSub (by have := L.hWn; omega)⟩

/-- `Mid` after a call on the whole blocks that may also write `ex`, apart
from where `H'` is kept: from the state after the call. -/
theorem MidG.absorbX {to : Bool} {H : Block} {R n : Nat} {D Tg X : Addr} {ρ s s' : State} {x : List Byte}
    {j : Nat} {ex : List Region} (h : MidG Wn to Ctx W SP H R n D Tg X ρ s)
    (o : AbsMid Wn Ctx (W + BitVec.ofNat 64 16) W SP s.gpr 16 H x D n 0 s.mem j s' ex)
    (hrd : s'.rd = s.rd) (hwr : s'.wr = s.wr) (hexK : ∀ r ∈ ex, (keyR W).Disjoint r) :
    MidG Wn to Ctx W SP H R n D Tg X s' s' := by
  refine ⟨o.env, by rw [o.kept .x22 (by decide), h.x22], h.rounds, by rw [o.kept .x26 (by decide), h.x26],
    by rw [o.kept .x27 (by decide), h.x27], by rw [o.kept .x28 (by decide), h.x28], o.hH,
    h.key.frame o.frame fun r hr => ?_, data_of_eq h.data hrd hwr, Frame.refl _ _, rfl, rfl⟩
  simp only [List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | hr
  · exact (L.st_w (a := 16) (n := 16) (by decide) (.inr ⟨by decide, by decide⟩)).symm
  · exact (L.st_w (a := 32) (n := 16) (by decide) (.inr ⟨by decide, by decide⟩)).symm
  · exact Offset.disjoint W (.inl (by decide)) (by decide) (by decide)
  · exact hexK r hr

/-- `front` and the moves after it: `Mid`, and the arguments of `cryptAl`. -/
theorem ctA_ok (hMK : MulKey) {k : Reg → BitVec 64} {H : Block} {Np A D Tg : Addr} {al n R : Nat} {ρ s₁ : State}
    (hJ : J0In Wn Ctx (W + BitVec.ofNat 64 16) W SP k H Np 12 s₁) (haad : DataOk Wn (W + BitVec.ofNat 64 16) W s₁ A al)
    (hal : al ≤ 16) (h4 : s₁.gpr .x4 = A) (h5 : s₁.gpr .x5 = BitVec.ofNat 64 al) (h6 : s₁.gpr .x6 = D)
    (h7 : s₁.gpr .x7 = BitVec.ofNat 64 n) (hdat : DataW Wn Ctx (W + BitVec.ofNat 64 16) W s₁ D n)
    (h22 : s₁.gpr .x22 = BitVec.ofNat 64 R) (hR : R = 10 ∨ R = 12 ∨ R = 14) (h28 : s₁.gpr .x28 = Tg)
    (hf : Frame [workR Wn W, ⟨D, n⟩] ρ.mem s₁.mem) (hrd : s₁.rd = ρ.rd) (hwr : s₁.wr = ρ.wr) :
    WP isa (.seq Impl.AesGcm.AArch64.Fast.front (.block [mov .x27 .x23, mov .x24 .x26, imm .x25 0])) s₁
      fun s₃ => Mid Wn Ctx W SP H R n D Tg D ρ s₃ ∧ CrIn Wn Ctx (W + BitVec.ofNat 64 16) W SP s₃.gpr R 0 D n s₃ := by
  refine WP.seq (WP.mono (front_ok L hMK hJ haad hal h4 h5 h6 h7) fun s₂ h₂ => ?_)
  obtain ⟨s₃, run₃, x27₃, x24₃, x25₃, r₃⟩ : ∃ s₃, runBlock isa [mov .x27 .x23, mov .x24 .x26, imm .x25 0] s₂ =
      some s₃ ∧ s₃.gpr .x27 = D ∧ s₃.gpr .x24 = BitVec.ofNat 64 n ∧
      s₃.gpr .x25 = BitVec.ofNat 64 (0 % 16) ∧ Regs [.x27, .x24, .x25] s₂ s₃ := by
    refine ⟨_, by arun [], ?_⟩
    exact ⟨by simp [gpr_write, h₂.x23], by simp [gpr_write, h₂.x26], by simp [gpr_write],
      ⟨by others_tac, rfl, rfl, rfl, rfl⟩⟩
  refine WP.of_runBlock ⟨s₃, run₃, ?_⟩
  obtain he₃ := h₂.env.of_regs r₃
  obtain hd₃ : DataW Wn Ctx (W + BitVec.ofNat 64 16) W s₃ D n := hdat.of_eq (by rw [r₃.rd, h₂.rd]) (by rw [r₃.wr, h₂.wr])
  obtain x22₃ : s₃.gpr .x22 = BitVec.ofNat 64 R := by rw [r₃.others _ (by decide), h₂.x22, h22]
  obtain fr₃ : Frame [workR Wn W, ⟨D, n⟩] ρ.mem s₃.mem := by
    rw [r₃.mem]
    refine hf.trans (h₂.frame.sub fun r hr => ⟨_, List.mem_cons_self .., ?_⟩)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | rfl | rfl) | rfl <;> exact Lay.wSub (by have := L.hWn; have : Impl.AesGcm.AArch64.Fast.hO = 288 := rfl; omega)
  exact ⟨⟨he₃, x22₃, hR, by rw [r₃.others _ (by decide), h₂.x26], x27₃, by rw [r₃.others _ (by decide), h₂.x28, h28],
    by rw [r₃.mem]; exact h₂.hH, by rw [r₃.mem]; exact h₂.key, hd₃, fr₃, by rw [r₃.rd, h₂.rd, hrd],
    by rw [r₃.wr, h₂.wr, hwr]⟩, ⟨he₃, fun _ _ => rfl, x22₃, hR,
    by rw [r₃.others _ (by decide), h₂.x23], x24₃, x25₃, hd₃, rfl⟩⟩

/-- The arguments of the call on the whole blocks of the ciphertext. -/
theorem ctC_ok {H : Block} {R n : Nat} {D Tg : Addr} {ρ s₄ : State} (h : Mid Wn Ctx W SP H R n D Tg D ρ s₄)
    (h25 : s₄.gpr .x25 = BitVec.ofNat 64 0) :
    WP isa (.block ([mov .x23 .x27, mov .x24 .x26] ++ absSeg2 16)) s₄
      (Abs3 Wn Ctx (W + BitVec.ofNat 64 16) W SP s₄.gpr 16 H [] D n 0 s₄.mem 0) := by
  rw [WP.block_append_iff]
  obtain ⟨s₅, run₅, x23₅, x24₅, r₅⟩ : ∃ s₅, runBlock isa [mov .x23 .x27, mov .x24 .x26] s₄ =
      some s₅ ∧ s₅.gpr .x23 = D ∧ s₅.gpr .x24 = BitVec.ofNat 64 n ∧ Regs [.x23, .x24] s₄ s₅ := by
    refine ⟨_, by arun [], ?_⟩
    exact ⟨by simp [gpr_write, h.x27], by simp [gpr_write, h.x26], ⟨by others_tac, rfl, rfl, rfl, rfl⟩⟩
  refine WP.of_runBlock ⟨s₅, run₅, ?_⟩
  obtain hM : AbsMid Wn Ctx (W + BitVec.ofNat 64 16) W SP s₄.gpr 16 H [] D n 0 s₄.mem 0 s₅ :=
    ⟨h.env.of_regs r₅, fun r hr => r₅.others r (by
        simp only [keptRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> decide), Nat.zero_le _, by rw [x23₅]; simp,
      by rw [x24₅, Nat.sub_zero], by rw [r₅.others _ (by decide), h25],
      h.data.ok.of_eq r₅.rd r₅.wr, by rw [r₅.mem]; exact h.hH, fun ha => by rw [r₅.mem]; simpa [bytesAt] using ha,
      .inr rfl, by rw [r₅.mem]; exact Frame.refl _ _⟩
  exact absSeg2_ok L (.inr rfl) hM

/-- From the call on the whole blocks to the call of the tag: `H'` and `Y`
reloaded, the last bytes and the lengths absorbed, and the arguments of the
call. -/
theorem ctE_ok (hMK : MulKey) {o : Nat} (ho : o = 0 ∨ o = 112) {to : Bool} {H : Block} {R n : Nat} {D Tg X : Addr}
    {ρ s₄ s₇ : State} {x : List Byte} {j : Nat} {ex : List Region}
    (h : MidG Wn to Ctx W SP H R n D Tg X ρ s₇)
    (hm : AbsMid Wn Ctx (W + BitVec.ofNat 64 16) W SP s₄.gpr 16 H x D n 0 s₄.mem j s₇ ex)
    (hlt : n - j < 16) :
    WP isa (.seq (.block (Impl.AesGcm.AArch64.Fast.hReload ++ Impl.Gcm.AArch64.Pmull.loadRev Y .x20 16 ++
        [mov .x13 .x24, mov .x12 .x23])) (.seq Impl.AesGcm.AArch64.Fast.padMulT (.block (Impl.AesGcm.AArch64.Fast.lensTagAt o)))) s₇
      fun s => ∃ k Yv J m, Tag1 Wn Ctx (W + BitVec.ofNat 64 16) W SP k o R Yv J m s ∧ k .x28 = Tg := by
  have he₇ := h.env
  have hjn := hm.le
  refine WP.seq ?_
  rw [WP.block_append_iff, WP.block_append_iff]
  refine WP.mono (reload_ok (H := H) (by rw [he₇.x19]; exact he₇.perm.wR (by decide))
    (by rw [he₇.x19]; exact he₇.perm.wR (by decide)) (by rw [he₇.x19]) (by rw [he₇.x19]; exact h.key.2)
    h.key.1) fun s₈ ⟨hk₈, g₈, v₈, m₈, rd₈, wr₈, sp₈⟩ => ?_
  obtain he₈ : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s₈ := he₇.keep (fun r hr => g₈ r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide)) sp₈ rd₈ wr₈
  refine WP.mono (loadRev_ok Y .x20 16 s₈ (by decide) (by decide) (by rw [he₈.x20]; exact he₈.perm.stR (by decide)))
    fun s₉ ⟨l₉, o₉⟩ => ?_
  obtain he₉ : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s₉ := he₈.keep (fun r _ => by rw [o₉.gpr]) o₉.sp o₉.rd o₉.wr
  obtain ⟨s₁₀, run₁₀, x13₁₀, x12₁₀, r₁₀, v₁₀⟩ : ∃ s₁₀, runBlock isa [mov .x13 .x24, mov .x12 .x23] s₉ = some s₁₀ ∧
      s₁₀.gpr .x13 = BitVec.ofNat 64 (n - j) ∧ s₁₀.gpr .x12 = D + BitVec.ofNat 64 j ∧
      Regs [.x13, .x12] s₉ s₁₀ ∧ s₁₀.v = s₉.v := by
    refine ⟨_, by arun [], ?_⟩
    refine ⟨?_, ?_, ⟨by others_tac, rfl, rfl, rfl, rfl⟩, rfl⟩
    · simp [gpr_write, o₉.gpr, g₈ .x24 (by decide), hm.x24]
    · simp [gpr_write, o₉.gpr, g₈ .x23 (by decide), hm.x23]
  refine WP.of_runBlock ⟨s₁₀, run₁₀, ?_⟩
  obtain he₁₀ := he₉.of_regs r₁₀
  obtain hk₁₀ : HKey H s₁₀ :=
    hk₈.of_v (by rw [v₁₀, o₉.v C (by decide)]) (by rw [v₁₀, o₉.v _ (by decide)]) (by rw [v₁₀, o₉.v _ (by decide)])
  obtain hdj : DataOk Wn (W + BitVec.ofNat 64 16) W s₁₀ (D + BitVec.ofNat 64 j) (n - j) :=
    ((dataOk_of h.data).drop hjn).of_eq (by rw [r₁₀.rd, o₉.rd, rd₈]) (by rw [r₁₀.wr, o₉.wr, wr₈])
  obtain x26₁₀ : s₁₀.gpr .x26 = BitVec.ofNat 64 n := by
    rw [r₁₀.others _ (by decide), o₉.gpr, g₈ _ (by decide), h.x26]
  refine WP.seq (WP.mono (WP.with_rdwr (padMulT_ok hMK (y := blockAt s₈.mem (s₈.gpr .x20 + BitVec.ofNat 64 16)) he₁₀ hk₁₀
    (by rw [v₁₀, l₉, rev64b_read]) x12₁₀ x13₁₀ (by omega_using [hlt]) hdj.rd
    (hdj.w.sub_right (Lay.wSub (by have := L.hWn; omega))) x26₁₀ (dataOk_of h.data).lt
    (pad_big ((dataOk_of h.data).of_eq (by rw [r₁₀.rd, o₉.rd, rd₈]) (by rw [r₁₀.wr, o₉.wr, wr₈])).rd (dataOk_of h.data).lt
      (by congr 2; omega_using [hjn]) (by omega_using [hlt]))))
    fun s₁₁ ⟨⟨y₁₁, hk₁₁, he₁₁, og₁₁, f₁₁, v₁₁⟩, rd₁₁, wr₁₁⟩ => ?_)
  unfold Impl.AesGcm.AArch64.Fast.lensTagAt
  simp only [List.append_assoc]
  rw [WP.block_append_iff]
  obtain w₁ := he₁₁.perm.wW (show 96 + 8 ≤ 512 by decide)
  obtain w₂ := he₁₁.perm.wW (show 104 + 8 ≤ 512 by decide)
  obtain q₁ := he₁₁.perm.wR (show 224 + 8 ≤ 512 by decide)
  obtain ⟨s₁₂, run₁₂, og₁₂, sp₁₂, rd₁₂, wr₁₂, v₁₂⟩ : ∃ s₁₂, runBlock isa
      [.ldr .x .x10 .x19 alenO, .lsl .x .x9 .x10 3, .rev .x9 .x9, .str .x .x9 .x19 tO, .lsl .x .x9 .x26 3,
        .rev .x9 .x9, .str .x .x9 .x19 (tO + 8)] s₁₁ = some s₁₂ ∧
      Others [.x9, .x10] s₁₁ s₁₂ ∧ s₁₂.sp = s₁₁.sp ∧ s₁₂.rd = s₁₁.rd ∧ s₁₂.wr = s₁₁.wr ∧ s₁₂.v = s₁₁.v := by
    refine ⟨_, by arun [he₁₁.x19, q₁, w₁, w₂], ?_⟩
    exact ⟨by others_tac, rfl, rfl, rfl, rfl⟩
  refine WP.of_runBlock ⟨s₁₂, run₁₂, ?_⟩
  obtain he₁₂ : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s₁₂ := he₁₁.keep (fun r hr => og₁₂ r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide)) sp₁₂ rd₁₂ wr₁₂
  obtain hk₁₂ : HKey H s₁₂ := hk₁₁.of_v (by rw [v₁₂]) (by rw [v₁₂]) (by rw [v₁₂])
  rw [WP.block_append_iff]
  refine WP.mono (mulT_ok hMK (y := padStep H (blockAt s₈.mem (s₈.gpr .x20 + BitVec.ofNat 64 16))
      (bytesAt s₁₀.mem (D + BitVec.ofNat 64 j) (n - j))) hk₁₂ (by rw [v₁₂]; exact y₁₁)
      (by rw [he₁₂.x19]; exact he₁₂.perm.wR (by decide)))
    fun s₁₃ ⟨y₁₃, _, o₁₃⟩ => ?_
  rw [WP.block_append_iff]
  refine WP.mono (storeY_ok y₁₃ (by rw [o₁₃.gpr, o₁₃.wr, he₁₂.x20]; exact he₁₂.perm.stW (by decide)))
    fun s₁₄ ⟨_, _, o₁₄⟩ => ?_
  obtain g₁₄ : s₁₄.gpr = s₁₂.gpr := by rw [o₁₄.gpr]; exact o₁₃.gpr
  obtain he₁₄ : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s₁₄ :=
    he₁₂.keep (fun r _ => by rw [g₁₄]) (by rw [o₁₄.sp, o₁₃.sp]) (by rw [o₁₄.rd, o₁₃.rd]) (by rw [o₁₄.wr, o₁₃.wr])
  obtain x22₁₄ : s₁₄.gpr .x22 = BitVec.ofNat 64 R := by
    rw [g₁₄, og₁₂ _ (by decide), og₁₁ _ (by decide), r₁₀.others _ (by decide), o₉.gpr, g₈ _ (by decide), h.x22]
  obtain x28₁₄ : s₁₄.gpr .x28 = Tg := by
    rw [g₁₄, og₁₂ _ (by decide), og₁₁ _ (by decide), r₁₀.others _ (by decide), o₉.gpr, g₈ _ (by decide), h.x28]
  exact WP.mono (tagSeg_ok L (o := o) ho he₁₄ (fun _ _ => rfl : Kept s₁₄.gpr s₁₄) x22₁₄ h.rounds)
    fun s' h' => ⟨_, _, _, _, h', x28₁₄⟩

/-- `runWith gh` in two runs, from the same public pointers and lengths,
for a `gh` that hashes as `vg_ghash` in each run and leaks the same in both,
from the states `ρ₁` and `ρ₂` whose memory changed since only in the working
space and the text. -/
theorem runWithPX_rel (v : GcmImpl) (cl : Prog isa) (hMK : MulKey) {k₁ k₂ : Reg → BitVec 64} {H₁ H₂ : Block}
    {Np A D Tg : Addr} {al n R : Nat} {ρ₁ ρ₂ σ₁ σ₂ : State} {ex : List Region}
    (hexW : ∀ r ∈ ex, (workR Wn W).Disjoint r) (hexC : ∀ r ∈ ex, (⟨Ctx, 256⟩ : Region).Disjoint r)
    (hJ₁ : J0In Wn Ctx (W + BitVec.ofNat 64 16) W SP k₁ H₁ Np 12 σ₁)
    (hJ₂ : J0In Wn Ctx (W + BitVec.ofNat 64 16) W SP k₂ H₂ Np 12 σ₂)
    (ha₁ : DataOk Wn (W + BitVec.ofNat 64 16) W σ₁ A al) (ha₂ : DataOk Wn (W + BitVec.ofNat 64 16) W σ₂ A al)
    (hal : al ≤ 16)
    (hx₁ : σ₁.gpr .x4 = A ∧ σ₁.gpr .x5 = BitVec.ofNat 64 al ∧ σ₁.gpr .x6 = D ∧ σ₁.gpr .x7 = BitVec.ofNat 64 n)
    (hx₂ : σ₂.gpr .x4 = A ∧ σ₂.gpr .x5 = BitVec.ofNat 64 al ∧ σ₂.gpr .x6 = D ∧ σ₂.gpr .x7 = BitVec.ofNat 64 n)
    (hd₁ : DataW Wn Ctx (W + BitVec.ofNat 64 16) W σ₁ D n) (hd₂ : DataW Wn Ctx (W + BitVec.ofNat 64 16) W σ₂ D n)
    (h22₁ : σ₁.gpr .x22 = BitVec.ofNat 64 R) (h22₂ : σ₂.gpr .x22 = BitVec.ofNat 64 R) (hR : R = 10 ∨ R = 12 ∨ R = 14)
    (h28₁ : σ₁.gpr .x28 = Tg) (h28₂ : σ₂.gpr .x28 = Tg)
    (hf₁ : Frame [workR Wn W, ⟨D, n⟩] ρ₁.mem σ₁.mem) (hrd₁ : σ₁.rd = ρ₁.rd) (hwr₁ : σ₁.wr = ρ₁.wr)
    (hf₂ : Frame [workR Wn W, ⟨D, n⟩] ρ₂.mem σ₂.mem) (hrd₂ : σ₂.rd = ρ₂.rd) (hwr₂ : σ₂.wr = ρ₂.wr)
    (hgh₁ : ∀ {s : State} {Y Dd S : Addr} {nb : Nat}, GhCall s (Ctx + BitVec.ofNat 64 240) Y Dd S nb →
      Region.Sub ⟨Y, 16⟩ (workR Wn W) → Region.Sub ⟨S, 256⟩ (workR Wn W) →
      s.rd = ρ₁.rd → s.wr = ρ₁.wr → s.sp = SP → Frame [workR Wn W, ⟨D, n⟩] ρ₁.mem s.mem →
      Region.Sub ⟨Dd, 16 * nb⟩ (⟨D, n⟩ : Region) →
      WP isa cl s fun u => GhPost s (Ctx + BitVec.ofNat 64 240) Y Dd S nb u ex)
    (hgh₂ : ∀ {s : State} {Y Dd S : Addr} {nb : Nat}, GhCall s (Ctx + BitVec.ofNat 64 240) Y Dd S nb →
      Region.Sub ⟨Y, 16⟩ (workR Wn W) → Region.Sub ⟨S, 256⟩ (workR Wn W) →
      s.rd = ρ₂.rd → s.wr = ρ₂.wr → s.sp = SP → Frame [workR Wn W, ⟨D, n⟩] ρ₂.mem s.mem →
      Region.Sub ⟨Dd, 16 * nb⟩ (⟨D, n⟩ : Region) →
      WP isa cl s fun u => GhPost s (Ctx + BitVec.ofNat 64 240) Y Dd S nb u ex)
    (hrel : ∀ {s₁ s₂ : State} {Y Dd S : Addr} {nb : Nat}, GhCall s₁ (Ctx + BitVec.ofNat 64 240) Y Dd S nb →
      GhCall s₂ (Ctx + BitVec.ofNat 64 240) Y Dd S nb → Region.Sub ⟨Y, 16⟩ (workR Wn W) → Region.Sub ⟨S, 256⟩ (workR Wn W) →
      s₁.sp = SP → s₂.sp = SP →
      s₁.rd = ρ₁.rd → s₁.wr = ρ₁.wr → Frame [workR Wn W, ⟨D, n⟩] ρ₁.mem s₁.mem →
      s₂.rd = ρ₂.rd → s₂.wr = ρ₂.wr → Frame [workR Wn W, ⟨D, n⟩] ρ₂.mem s₂.mem →
      Region.Sub ⟨Dd, 16 * nb⟩ (⟨D, n⟩ : Region) →
      RelCT isa (Eq2 s₁ s₂) cl TT) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    RelCT isa (Eq2 σ₁ σ₂) (Impl.AesGcm.AArch64.Fast.runWithP v.callees cl) TT := by
  obtain ⟨x4₁, x5₁, x6₁, x7₁⟩ := hx₁
  obtain ⟨x4₂, x5₂, x6₂, x7₂⟩ := hx₂
  unfold Impl.AesGcm.AArch64.Fast.runWithP
  refine RelCT.seq_assoc (rel_seq (rel_taint [.x4, .x5, .x6, .x7, .x19, .x20, .x21, .x23]
      (by rw [hJ₁.env.sp, hJ₂.env.sp])
      (by agree_tac [x4₁, x4₂, x5₁, x5₂, x6₁, x6₂, x7₁, x7₂, hJ₁.env.x19, hJ₂.env.x19, hJ₁.env.x20, hJ₂.env.x20,
        hJ₁.env.x21, hJ₂.env.x21, hJ₁.x23, hJ₂.x23]) ⟨_, by taint_decide⟩)
    (ctA_ok L hMK hJ₁ ha₁ hal x4₁ x5₁ x6₁ x7₁ hd₁ h22₁ hR h28₁ hf₁ hrd₁ hwr₁)
    (ctA_ok L hMK hJ₂ ha₂ hal x4₂ x5₂ x6₂ x7₂ hd₂ h22₂ hR h28₂ hf₂ hrd₂ hwr₂)
    fun s₃ t₃ ⟨m₁, c₁⟩ ⟨m₂, c₂⟩ => ?_)
  refine rel_seq (cryptAlT_rel L v c₁ c₂ (by decide) (by rw [m₁.x26, m₂.x26]))
    (WP.with_rdwr (cryptAlT_ok L v (icb := 0) c₁ (by decide) m₁.x26 m₁.data.ok.lt
      (tail_big m₁.data.wr m₁.data.ok.lt (by simp) (Nat.zero_add n))))
    (WP.with_rdwr (cryptAlT_ok L v (icb := 0) c₂ (by decide) m₂.x26 m₂.data.ok.lt
      (tail_big m₂.data.wr m₂.data.ok.lt (by simp) (Nat.zero_add n))))
    fun s₄ t₄ ⟨o₁, rd₁, wr₁⟩ ⟨o₂, rd₂, wr₂⟩ => ?_
  obtain M₁ := Mid.crypt L m₁ o₁ rd₁ wr₁
  obtain M₂ := Mid.crypt L m₂ o₂ rd₂ wr₂
  refine rel_seq (rel_taint [.x19, .x20, .x21, .x26, .x27] (by rw [M₁.env.sp, M₂.env.sp])
      (by agree_tac [M₁.env.x19, M₂.env.x19, M₁.env.x20, M₂.env.x20, M₁.env.x21, M₂.env.x21, M₁.x26, M₂.x26,
        M₁.x27, M₂.x27]) ⟨_, by taint_decide⟩)
    (WP.with_rdwr (ctC_ok L M₁ o₁.x25)) (WP.with_rdwr (ctC_ok L M₂ o₂.x25)) fun s₅ t₅ ⟨a₁, rd₅, wr₅⟩ ⟨a₂, rd₅', wr₅'⟩ => ?_
  obtain fr₁ : Frame [workR Wn W, ⟨D, n⟩] ρ₁.mem s₅.mem := M₁.fr.trans (absFrame_wd a₁.frame)
  obtain fr₂ : Frame [workR Wn W, ⟨D, n⟩] ρ₂.mem t₅.mem := M₂.fr.trans (absFrame_wd a₂.frame)
  obtain r₁ : s₅.rd = ρ₁.rd := rd₅.trans M₁.rd
  obtain w₁ : s₅.wr = ρ₁.wr := wr₅.trans M₁.wr
  obtain r₂ : t₅.rd = ρ₂.rd := rd₅'.trans M₂.rd
  obtain w₂ : t₅.wr = ρ₂.wr := wr₅'.trans M₂.wr
  obtain sY : Region.Sub ⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16, 16⟩ (workR Wn W) := stW (by decide)
  obtain sS : Region.Sub ⟨W + BitVec.ofNat 64 512, 256⟩ (workR Wn W) := Lay.wSub (by have := L.hWn; omega)
  obtain hexH : ∀ r ∈ ex, (⟨Ctx + BitVec.ofNat 64 240, 16⟩ : Region).Disjoint r := fun r hr =>
    (hexC r hr).sub_left (Lay.ctxSub (d := 240) (n := 16) (by decide))
  obtain hexB : ∀ r ∈ ex, (⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32, 16⟩ : Region).Disjoint r := fun r hr =>
    (hexW r hr).sub_left (stW (by decide))
  obtain hexK : ∀ r ∈ ex, (keyR W).Disjoint r := fun r hr => (hexW r hr).sub_left (Lay.wSub (by have := L.hWn; have : Impl.AesGcm.AArch64.Fast.hO = 288 := rfl; omega))
  obtain hDd : Region.Sub ⟨D + BitVec.ofNat 64 0, 16 * ((n - 0) / 16)⟩ ⟨D, n⟩ := Offset.sub_base D (by omega_using [])
  refine rel_seq (hrel a₁.call a₂.call sY sS a₁.env.sp a₂.env.sp r₁ w₁ fr₁ r₂ w₂ fr₂ hDd)
    (WP.with_rdwr (absCall2WithX_ok L (.inr rfl) (Q := fun _ => True) hexH hexB a₁
      (WP.mono (hgh₁ a₁.call sY sS r₁ w₁ a₁.env.sp fr₁ hDd) fun _ g => ⟨g, trivial⟩)))
    (WP.with_rdwr (absCall2WithX_ok L (.inr rfl) (Q := fun _ => True) hexH hexB a₂
      (WP.mono (hgh₂ a₂.call sY sS r₂ w₂ a₂.env.sp fr₂ hDd) fun _ g => ⟨g, trivial⟩)))
    fun s₇ t₇ ⟨⟨⟨b₁, l₁⟩, _⟩, rd₇, wr₇⟩ ⟨⟨⟨b₂, l₂⟩, _⟩, rd₇', wr₇'⟩ => ?_
  obtain N₁ := MidG.absorbX L M₁ b₁ (by rw [rd₇, rd₅]) (by rw [wr₇, wr₅]) hexK
  obtain N₂ := MidG.absorbX L M₂ b₂ (by rw [rd₇', rd₅']) (by rw [wr₇', wr₅']) hexK
  refine RelCT.seq_assoc3 (rel_seq (rel_taint [.x19, .x20, .x21, .x23, .x24, .x26] (by rw [N₁.env.sp, N₂.env.sp])
      (by agree_tac [N₁.env.x19, N₂.env.x19, N₁.env.x20, N₂.env.x20, N₁.env.x21, N₂.env.x21, b₁.x23, b₂.x23,
        b₁.x24, b₂.x24, N₁.x26, N₂.x26]) ⟨_, by taint_decide⟩)
    (ctE_ok L hMK (.inl rfl) N₁ b₁ l₁) (ctE_ok L hMK (.inl rfl) N₂ b₂ l₂) fun s₁₆ t₁₆ ⟨_, _, _, _, T₁, k28₁⟩ ⟨_, _, _, _, T₂, k28₂⟩ => ?_)
  refine rel_seq (rel_ctrLe v.ctr hv T₁.call T₂.call (by rw [T₁.env.sp, T₂.env.sp]))
    (tagCall_ok L v (.inl rfl) T₁) (tagCall_ok L v (.inl rfl) T₂) fun s₁₇ t₁₇ O₁ O₂ => ?_
  exact rel_taint [.x19, .x28] (by rw [O₁.env.sp, O₂.env.sp])
    (by agree_tac [O₁.env.x19, O₂.env.x19, O₁.kept .x28 (by decide), O₂.kept .x28 (by decide), k28₁, k28₂])
    ⟨_, by taint_decide⟩

end

/-- `SealEntered` after code that writes only `x9` and `x10`. -/
theorem SealEntered.of_regs {Wn : Nat} {w : Nat} {σ σ₀ τ τ' : State} (h : SealEntered Wn w σ σ₀ τ)
    (r : Regs [.x9, .x10] τ τ') : SealEntered Wn w σ σ₀ τ' := by
  obtain ⟨he, x22, x23, x24, x26, x27, x28, sA, sL, sD, sN, sT, f, sv, rd, wr⟩ := h
  exact ⟨he.of_regs r, by rw [r.others _ (by decide), x22], by rw [r.others _ (by decide), x23],
    by rw [r.others _ (by decide), x24], by rw [r.others _ (by decide), x26], by rw [r.others _ (by decide), x27],
    by rw [r.others _ (by decide), x28], by rw [r.mem, sA], by rw [r.mem, sL], by rw [r.mem, sD], by rw [r.mem, sN],
    by rw [r.mem, sT], by rw [r.mem]; exact f, by rw [r.mem]; exact sv, by rw [r.rd, rd], by rw [r.wr, wr]⟩

end VG.Proof.AesGcm.AArch64.Fast
