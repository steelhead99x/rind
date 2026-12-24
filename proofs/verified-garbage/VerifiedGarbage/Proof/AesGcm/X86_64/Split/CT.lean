module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Body
import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.SealCT
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.FinTagCT
import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.CT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.SealCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.FinTagCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.CT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.CT
import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Body
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Short.CT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Split.Body

/-! ### `AesGcm.X86_64.Split.FinCT`, which this module and modules that import it used -/

section

/-!
# AES-GCM `seal_split` on x86-64: the end, in two runs

Untrusted: everything here is checked by Lean. `FinRel` states what
constant time needs of the end of `seal_split`: two runs from states that
hold the same public slots of `W`, the total length `N` in its slot, leak the
same trace. `Short.finish_rel` proves it of `Short.finishWith`
(`finRel_finishWith`), `oneCrypt_rel` and `oneTag_rel` of
`SealSplit.finCalls` (`finRel_calls`). Before it, `oneBlocks` keeps the
total length kept at `auxO` (`oneBlocks_aux`), and `fixTlen` puts it back
(`fixTlen_oneS`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.Short (ShortFacts KsOk KsRel FinI finish_rel)

/-- What constant time needs of the end `fin` of `seal_split`. -/
def FinRel (M : CtxMode) (fin : Prog isa) : Prop :=
  ∀ {Ctx W SP A D : Addr} {R al n N : Nat}, Lay Ctx (W + BitVec.ofNat 64 16) W SP → (R = 10 ∨ R = 12 ∨ R = 14) →
    n < 2 ^ 64 → (⟨D, n⟩ : Region).Disjoint ⟨W, 2560⟩ →
    RelCT isa (OneS₂ M Ctx W SP R A al D n (some N)) fin fun _ _ => True

/-- The end without calls, with the keystream of `ks`. -/
theorem finRel_finishWith {M : CtxMode} (hF : ShortFacts) {ks : Prog isa} (hks : KsOk ks) (hkr : KsRel ks) :
    FinRel M (Short.finishWith ks) := by
  intro Ctx W SP A D R al n N _ hR hn _
  exact (finish_rel hF hks hkr (Ctx := Ctx) (W := W) (SP := SP) (D := D) hR hn).mono
    (fun _ _ g => ⟨⟨g.1.env, g.1.rounds.1, g.1.dat, g.1.len⟩, ⟨g.2.env, g.2.rounds.1, g.2.dat, g.2.len⟩⟩)
    fun _ _ g => g

section
variable {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP) {M : CtxMode}
include L

/-- `oneBlocks`, keeping what is at `auxO`. -/
theorem oneBlocks_aux (B : BlkFn M) {R : Nat} {A : Addr} {al : Nat} {D : Addr} {n N : Nat} {T : Option Nat}
    (t_c : (below SP 24).Disjoint ⟨Ctx, 256⟩) (t_w : (below SP 24).Disjoint ⟨W, 2560⟩)
    (t_d : (below SP 24).Disjoint ⟨D, n⟩) (sp24 : 24 ≤ SP.toNat) {s : State}
    (h : OneS M Ctx W SP R A al D n T s) (haux : s.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N) :
    WP isa (oneBlocks B.enc) s fun s' =>
      OneS M Ctx W SP R A al (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) (some n) s' ∧
      s'.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N := by
  have hD := h.dD.ok.w
  refine WP.mono (oneBlocks_core L B.enc (Out := fun _ _ => True) ⟨h.env, h.rounds, h.dat, h.len, h.dD, t_c, t_w, t_d, sp24,
    h.ext⟩ (fun s₂ hi => WP.mono (obFrameE_ok L B hi) fun _ o => ⟨o.1, o.2.1, o.2.2.1, o.2.2.2.1, trivial⟩)
    (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)) fun s' ⟨P, _⟩ => ⟨ObPost.oneS L t_w h P, ?_⟩
  have d216 : ∀ r ∈ (⟨W + BitVec.ofNat 64 192, 24⟩ :: obFrame (W + BitVec.ofNat 64 16) W SP D (n / 16)),
      (⟨W + BitVec.ofNat 64 216, 8⟩ : Region).Disjoint r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Offset.disjoint W (.inr (by decide)) (by have := L.ww; omega_using []) (by have := L.ww; omega_using [])
    · exact ob_slots L hD (by have := h.dD.ok.lt; omega_using []) t_w (by decide) (by decide) r hr
  rw [P.frame.readW (Region.contains_self _ _) d216 (by decide), haux]

end

end VG.Proof.AesGcm.X86_64.Split

end

end

/-!
# AES-GCM `seal_split` on x86-64: constant time

Untrusted: everything here is checked by Lean. Two runs from states with the
same public arguments go through the same pieces: `prefix`'s blocks are
checked by the taint analysis from `W` (and the pointers they address), its
branches are on the number of whole blocks and of bytes left of `src_len`,
which is public, and its call gets the same public arguments in both runs
(`prefix_ct`); `body` runs `oneBlocks` and the end as `seal` does, a word
lower (`body_ct`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.StreamTo (BlkToFn step skip_rel copy_check)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

section
variable {M : CtxMode} {Ctx W SP D S : Addr} {R n sl : Nat} {σ : State} (h : PP M Ctx W SP D S R n sl σ)
include h

/-- After `preTest`. -/
def G₁ (Ctx W SP : Addr) (sl : Nat) (σ s : State) : Prop :=
  Env Ctx (W + BitVec.ofNat 64 16) W SP s ∧ s.gpr .rax = BitVec.ofNat 64 (sl / 16) ∧
    s.zf = some (decide (sl / 16 = 0)) ∧ s.mem = σ.mem ∧ s.rd = σ.rd ∧ s.wr = σ.wr

/-- `G₁` but for the flags: what the call needs. -/
def G₀ (Ctx W SP : Addr) (sl : Nat) (σ s : State) : Prop :=
  Env Ctx (W + BitVec.ofNat 64 16) W SP s ∧ s.gpr .rax = BitVec.ofNat 64 (sl / 16) ∧
    s.mem = σ.mem ∧ s.rd = σ.rd ∧ s.wr = σ.wr

/-- After `preArgs`. -/
def G₂ (Ctx W SP D S : Addr) (R sl : Nat) (σ s : State) : Prop :=
  Env Ctx (W + BitVec.ofNat 64 16) W SP s ∧ s.gpr .rdi = Ctx ∧ s.gpr .rsi = BitVec.ofNat 64 R ∧
    s.gpr .rdx = W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48 ∧
    s.gpr .rcx = W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 ∧ s.gpr .r8 = S ∧
    s.gpr .r9 = BitVec.ofNat 64 (sl / 16) ∧ s.gpr .r10 = BitVec.ofNat 64 (sl / 16) ∧ s.gpr .r11 = D ∧
    s.gpr .rax = W + BitVec.ofNat 64 448 ∧ s.mem = σ.mem ∧ s.rd = σ.rd ∧ s.wr = σ.wr

/-- After `copyArgs`. -/
def G₃ (Ctx W SP D S : Addr) (R sl : Nat) (σ s : State) : Prop :=
  Mid2 Ctx W SP D S R sl σ s ∧ s.gpr .rcx = BitVec.ofNat 64 (sl % 16) ∧
    s.gpr .rsi = S + BitVec.ofNat 64 (16 * (sl / 16)) ∧ s.gpr .rdi = D + BitVec.ofNat 64 (16 * (sl / 16)) ∧
    s.zf = some (decide (sl % 16 = 0))

/-- After the bytes left copied: what the end needs. -/
def G₄ (Ctx W SP : Addr) (σ s : State) : Prop :=
  Env Ctx (W + BitVec.ofNat 64 16) W SP s ∧ s.rd = σ.rd ∧ s.wr = σ.wr

omit h in
theorem mid2_zero {s : State} (g : G₁ Ctx W SP sl σ s) (h0 : sl / 16 = 0) : Mid2 Ctx W SP D S R sl σ s := by
  obtain ⟨he, -, -, m, rd, wr⟩ := g
  refine ⟨he, rd, wr, by rw [m]; exact Frame.refl _ _, ?_, ?_, ?_⟩
  · rw [h0, m]; rfl
  · rw [h0, m]; rfl
  · rw [h0, m]; rfl

omit h in
theorem mid2_call_wp (h : CallRegions M Ctx W SP D S R n sl σ) (T : BlkToFn M) {s : State} (g : G₂ Ctx W SP D S R sl σ s) :
    WP isa (.frame (.push [.rax, .r10, .r11]) (.call T.fn.name T.fn.code) (.pop .rax 3)) s
      (Mid2 Ctx W SP D S R sl σ) := by
  obtain ⟨he, di, si, dx, cx, r8, r9, r10, r11, ax, m, rd, wr⟩ := g
  refine WP.mono (preCall_ok h T (q := sl / 16) (by omega_arith) he.rsp rd wr m di si dx cx r8 r9 r10 r11 ax)
    fun s₃ ⟨cs₃, rd₃, wr₃, fr₃, bl₃, ct₃, y₃⟩ => ⟨he.keep (fun r hr => cs₃ r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [calleeSaved])) rd₃ wr₃,
      rd₃.trans rd, wr₃.trans wr, by rw [m] at fr₃; exact fr₃, bl₃, ct₃, y₃⟩

theorem g₄_copy_wp (h0 : sl % 16 ≠ 0) {s : State} (g : G₃ Ctx W SP D S R sl σ s) :
    WP isa copyLoop s (G₄ Ctx W SP σ) := by
  obtain ⟨H, cx₃, si₃, di₃, -⟩ := g
  have hn := h.data.ok.lt
  have hsl := h.sl_le
  have e1 : 16 * (sl / 16) + sl % 16 ≤ sl := by omega_arith
  have e2 : 16 * (sl / 16) + sl % 16 ≤ n := by omega_arith
  have sl64 : sl < 2 ^ 64 := by omega_arith
  have c1 : Covers [⟨S + BitVec.ofNat 64 (16 * (sl / 16)), sl % 16⟩] (s.rd ++ s.wr) := by
    rw [H.rd, H.wr]; exact covers_off' h.srcCov e1 sl64
  have c2 : Covers [⟨D + BitVec.ofNat 64 (16 * (sl / 16)), sl % 16⟩] s.wr := by
    rw [H.wr]; exact covers_off' h.data.wr e2 hn
  have hlp : LoopPre s (S + BitVec.ofNat 64 (16 * (sl / 16))) (D + BitVec.ofNat 64 (16 * (sl / 16))) (sl % 16) :=
    ⟨si₃, di₃, cx₃, by omega_arith, by omega_arith, c1, c2,
      (h.sD.sub_left (Offset.sub_base S (by omega_arith))).sub_right (Offset.sub_base D (by omega_arith))⟩
  refine WP.mono (copyLoop_ok s hlp) fun s₄ ⟨_, g₄, rd₄, wr₄⟩ => ⟨H.env.keep (fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact g₄ _ (by decide) (by decide)) rd₄ wr₄,
    rd₄.trans H.rd, wr₄.trans H.wr⟩

end

/-! ## `prefix`, in two runs -/

section
variable {M : CtxMode} {Ctx W SP D S : Addr} {R n sl : Nat} {σ σ' : State}
  (h : PP M Ctx W SP D S R n sl σ) (h' : PP M Ctx W SP D S R n sl σ')
include h h'

omit h h' in
/-- The call of `vg_aes_gcm_encrypt_blocks_to`, in two runs: the same public
arguments. -/
theorem call_rel (h : CallRegions M Ctx W SP D S R n sl σ) (h' : CallRegions M Ctx W SP D S R n sl σ') (T : BlkToFn M) :
    RelCT isa (fun s₁ s₂ => G₂ Ctx W SP D S R sl σ s₁ ∧ G₂ Ctx W SP D S R sl σ' s₂)
      (.frame (.push [.rax, .r10, .r11]) (.call T.fn.name T.fn.code) (.pop .rax 3)) fun _ _ => True := by
  have hq : 16 * (sl / 16) ≤ sl := Nat.mul_div_le _ _
  refine RelCT.frame (fun _ _ g => by rw [g.1.1.rsp, g.2.1.rsp])
    (RelCT.callEx (k := Proof.AesGcm.encryptBlocksToX86_64M M) T.ok T.ct fun _ _ hab => ?_)
  obtain ⟨s₁, s₂, ⟨g₁, g₂⟩, rfl, rfl⟩ := hab
  obtain ⟨he₁, di₁, si₁, dx₁, cx₁, r8₁, r9₁, r10₁, r11₁, ax₁, m₁, rd₁, wr₁⟩ := g₁
  obtain ⟨he₂, di₂, si₂, dx₂, cx₂, r8₂, r9₂, r10₂, r11₂, ax₂, m₂, rd₂, wr₂⟩ := g₂
  obtain ⟨p₁, cr₁, cw₁, gU₁, hU₁, a0₁, a1₁, a2₁⟩ :=
    callIn h hq he₁.rsp rd₁ wr₁ m₁ di₁ si₁ dx₁ cx₁ r8₁ r9₁ r10₁ r11₁ ax₁
  obtain ⟨p₂, cr₂, cw₂, gU₂, hU₂, a0₂, a1₂, a2₂⟩ :=
    callIn h' hq he₂.rsp rd₂ wr₂ m₂ di₂ si₂ dx₂ cx₂ r8₂ r9₂ r10₂ r11₂ ax₂
  refine ⟨_, _, _, _, p₁, p₂, ?_, cr₁, cw₁, cr₂, cw₂, by rw [pushed_rsp, pushed_rsp, he₁.rsp, he₂.rsp]⟩
  simp only [Proof.AesGcm.encryptBlocksToX86_64M, Proof.AesGcm.blocksToPub, Proof.AesGcm.arg, callU] at *
  simp only [gU₁ _ (by decide : Reg.rdi ≠ .rsp), gU₁ _ (by decide : Reg.rsi ≠ .rsp),
    gU₁ _ (by decide : Reg.rdx ≠ .rsp), gU₁ _ (by decide : Reg.rcx ≠ .rsp), gU₁ _ (by decide : Reg.r8 ≠ .rsp),
    gU₁ _ (by decide : Reg.r9 ≠ .rsp), gU₂ _ (by decide : Reg.rdi ≠ .rsp), gU₂ _ (by decide : Reg.rsi ≠ .rsp),
    gU₂ _ (by decide : Reg.rdx ≠ .rsp), gU₂ _ (by decide : Reg.rcx ≠ .rsp), gU₂ _ (by decide : Reg.r8 ≠ .rsp),
    gU₂ _ (by decide : Reg.r9 ≠ .rsp), di₁, di₂, si₁, si₂, dx₁, dx₂, cx₁, cx₂, r8₁, r8₂, r9₁, r9₂, hU₁, hU₂,
    a0₁, a0₂, a1₁, a1₂, a2₁, a2₂, and_self]

end

/-! ## `body`, in two runs -/

section
variable {M : CtxMode} {Ctx W SP A D : Addr} {R al n : Nat} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
  (kw : (below SP 56).Disjoint ⟨W, 2560⟩) (kd : (below SP 56).Disjoint ⟨D, n⟩)
  (kM : (below SP 56).Disjoint ⟨Ctx, M.len⟩) (ka : (below SP 56).Disjoint ⟨A, al⟩) (sp : 56 ≤ SP.toNat)
include L kw kd kM ka sp

omit L in
/-- What `oneBlocks` needs, a word lower. -/
theorem oneS_pushed {T : Option Nat} {s : State} (h : OneS M Ctx W SP R A al D n T s) :
    OneS M Ctx W (SP - BitVec.ofNat 64 8) R A al D n T (pushed [Reg.rax] s) := by
  obtain ⟨f₀, -⟩ := push_frame h.env (by omega_arith)
  have b8 : Region.Sub (below SP 8) (below SP 56) := below_sub (by decide) (by decide)
  have one : ∀ {r : Region}, (below SP 56).Disjoint r → ∀ r' ∈ [below SP 8], r.Disjoint r' := fun hd r' hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact (hd.sub_left b8).symm
  have rW : ∀ d, d + 8 ≤ 2560 →
      (pushed [Reg.rax] s).mem.readW (W + BitVec.ofNat 64 d) 64 = s.mem.readW (W + BitVec.ofNat 64 d) 64 :=
    fun d hd => f₀.readW (r := ⟨W + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _)
      (one (kw.sub_right (Lay.wSub hd))) (by decide)
  have b := below8_sub (SP := SP) (k := 8) (by decide)
  exact ⟨env_pushed h.env, ⟨by rw [rW 176 (by decide)]; exact h.rounds.1, h.rounds.2⟩,
    by rw [rW 232 (by decide)]; exact h.aad, by rw [rW 184 (by decide)]; exact h.alen,
    by rw [rW 200 (by decide)]; exact h.dat, by rw [rW 208 (by decide)]; exact h.len,
    ⟨by rw [pushed_rd, pushed_wr]; exact covers_ins h.dA.rd, h.dA.lt, h.dA.wrap, h.dA.st, h.dA.w, ka.sub_left b⟩,
    ⟨⟨by rw [pushed_rd, pushed_wr]; exact covers_ins h.dD.ok.rd, h.dD.ok.lt, h.dD.ok.wrap, h.dD.ok.st, h.dD.ok.w,
      kd.sub_left b⟩, by rw [pushed_wr]; exact covers_tail h.dD.wr, h.dD.ctx⟩,
    fun N hN => by rw [rW 192 (by decide)]; exact h.tlen N hN,
    ⟨h.ext.w, h.ext.cs, h.ext.cw, h.ext.cd, kM.sub_left (below8_sub (by decide)),
      by rw [pushed_rd, pushed_wr]; exact covers_ins h.ext.cov, M.frame f₀ (one kM) h.ext.w h.ext.ok⟩⟩

omit L kd kM ka sp in
/-- What is at `auxO`, after the push. -/
theorem aux_pushed {N : Nat} {s : State} (he : Env Ctx (W + BitVec.ofNat 64 16) W SP s) (sp8 : 8 ≤ SP.toNat)
    (h : s.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N) :
    (pushed [Reg.rax] s).mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N := by
  obtain ⟨f₀, -⟩ := push_frame he sp8
  have b8 : Region.Sub (below SP 8) (below SP 56) := below_sub (by decide) (by decide)
  rw [f₀.readW (r := ⟨W + BitVec.ofNat 64 216, 8⟩) (Region.contains_self _ _) (fun r hr => by
    simp only [List.mem_singleton] at hr; subst hr
    exact ((kw.sub_left b8).sub_right (Lay.wSub (by decide))).symm) (by decide), h]

end

/-- What constant time needs of `seal_split`'s code after `prefix`: what
`body_ct` says of `SealSplit.body`. -/
def BodyRel (M : CtxMode) (body : Prog isa) : Prop :=
  ∀ {Ctx W SP A D : Addr} {R al n : Nat}, Lay Ctx (W + BitVec.ofNat 64 16) W SP →
    (below SP 56).Disjoint ⟨W, 2560⟩ → (below SP 56).Disjoint ⟨D, n⟩ → (below SP 56).Disjoint ⟨Ctx, M.len⟩ →
    (below SP 56).Disjoint ⟨A, al⟩ → 56 ≤ SP.toNat → ∀ {N : Nat},
    RelCT isa (fun s₁ s₂ =>
        (OneS M Ctx W SP R A al D n none s₁ ∧ s₁.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N) ∧
        (OneS M Ctx W SP R A al D n none s₂ ∧ s₂.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N))
      body fun _ _ => True

/-- Related pairs of states, one pair at a time. -/
theorem rel_each {P Q : State → State → Prop} {c : Prog isa}
    (h : ∀ a b, P a b → RelCT isa (fun x y => x = a ∧ y = b) c Q) : RelCT isa P c Q :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' hp e₁ e₂ => h s₁ s₂ hp s₁ s₂ t₁ t₂ s₁' s₂' ⟨rfl, rfl⟩ e₁ e₂

/-- What constant time needs of the code before `body`: from states `prefix`
could start from, with the same public values, the same pieces. -/
def PreRel (M : CtxMode) (pre : Prog isa) : Prop :=
  ∀ {Ctx W SP D S : Addr} {R n sl : Nat} {σ σ' : State}, PP M Ctx W SP D S R n sl σ → PP M Ctx W SP D S R n sl σ' →
    RelCT isa (fun a b => a = σ ∧ b = σ') pre fun _ _ => True

/-- `e; (m; (t; r))`, related as `e; ((m; t); r)`. -/
theorem rel_reassoc_split {P Q : State → State → Prop} {e m t r : Prog isa}
    (h : RelCT isa P (.seq e (.seq (.seq m t) r)) Q) : RelCT isa P (.seq e (.seq m (.seq t r))) Q := by
  intro s₁ s₂ u₁ u₂ s₁' s₂' hp e₁ e₂
  cases e₁ with | seq x₁ e₁ => cases e₁ with | seq m₁ e₁ => cases e₁ with | seq t₁ r₁ =>
  cases e₂ with | seq x₂ e₂ => cases e₂ with | seq m₂ e₂ => cases e₂ with | seq t₂ r₂ =>
  obtain ⟨ht, hq⟩ := h _ _ _ _ _ _ hp (.seq x₁ (.seq (.seq m₁ t₁) r₁)) (.seq x₂ (.seq (.seq m₂ t₂) r₂))
  simp only [List.append_assoc] at ht ⊢
  exact ⟨ht, hq⟩

end VG.Proof.AesGcm.X86_64.Split
