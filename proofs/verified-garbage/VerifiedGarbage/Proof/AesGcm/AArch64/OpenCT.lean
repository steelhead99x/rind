module

public import VerifiedGarbage.Proof.AesGcm.AArch64.SealCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.SealCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.Open
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Open
import VerifiedGarbage.Proof.AesGcm.AArch64.Cmp
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Cmp
import VerifiedGarbage.Proof.AesGcm.AArch64.StreamCryptCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.StreamCryptCT
import VerifiedGarbage.Proof.AesGcm.AArch64.BodyCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.BodyCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Seal
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Seal
import VerifiedGarbage.Proof.AesGcm.AArch64.StreamVerify
meta import VerifiedGarbage.Proof.AesGcm.AArch64.StreamVerify
import VerifiedGarbage.Proof.AesGcm.AArch64.PieceCT
meta import VerifiedGarbage.Proof.AesGcm.AArch64.PieceCT
import VerifiedGarbage.Proof.AesGcm.AArch64.Fn
import VerifiedGarbage.Proof.AesGcm.AArch64.Rel
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.Lit
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.RelCT
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.Range
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Gcm.Bits
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Fn
meta import VerifiedGarbage.Proof.AesGcm.AArch64.Rel
meta import VerifiedGarbage.Proof.Cmac.Frame
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.Framework.AArch64.Exec
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit
meta import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
meta import VerifiedGarbage.Proof.Framework.AArch64.RelCT
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Gcm.Bits

/-!
# AES-GCM on AArch64: `vg_aes_gcm_open` leaks only whether the tag is right

Untrusted: everything here is checked by Lean. As for `seal` (`SealCT.lean`),
with the received tag copied in and compared, and the text decrypted, by
`decAbs_rel` and the taint analysis. The branches on the tag length and on the comparison are public:
the tag length is an argument, and whether the tag is right is what
`openAArch64.pub` leaks.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.AArch64

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt ctxH ctxCiph)

/-- The bit `openMain` computes, after `tagIn`, is whether `open` succeeds. -/
theorem tagBit {Wn : Nat} {to : Bool} {Ctx W SP Np A D O Tg : Addr} {R nl al n tl : Nat} {s₀ t : State}
    (o : OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl s₀ t) (rt : bytesAt t.mem W tl = bytesAt s₀.mem Tg tl)
    (hok : Spec.Gcm.tagLenOk tl = true) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    decide ((Spec.Gcm.fullTag (ciphOf t.mem Ctx R) (blockAt t.mem (Ctx + BitVec.ofNat 64 240))
      (bytesAt t.mem Np nl) (bytesAt t.mem A al) (bytesAt t.mem D n)).take tl = bytesAt t.mem W tl) =
    (Spec.Gcm.openResult (ctxCiph s₀.mem Ctx R) (ctxH s₀.mem Ctx) tl (bytesAt s₀.mem Np nl)
      (bytesAt s₀.mem D n) (bytesAt s₀.mem A al) (bytesAt s₀.mem Tg tl)).isSome := by
  obtain ⟨hc₃, hH₃, hN₃, hA₃, hD₃⟩ := o.vals
  rw [hc₃, hH₃, hN₃, hA₃, hD₃, rt, Spec.Gcm.openResult, ite_eq_left hok, Spec.Gcm.decryptWith]
  by_cases hc : (Spec.Gcm.fullTag (ctxCiph s₀.mem Ctx R) (ctxH s₀.mem Ctx) (bytesAt s₀.mem Np nl)
      (bytesAt s₀.mem A al) (bytesAt s₀.mem D n)).take tl = bytesAt s₀.mem Tg tl
  · rw [ite_eq_left hc]; simp [hc]
  · rw [ite_eq_right hc]; simp [hc]

/-- `FrontIn` from `OpenInG`. -/
theorem OpenInG.front {Wn : Nat} {to : Bool} {Ctx W SP Np A D O Tg : Addr} {R nl al n tl : Nat} {s₀ t : State}
    (o : OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl s₀ t) :
    FrontIn Wn Ctx (W + BitVec.ofNat 64 16) W SP t.gpr Np A D nl al n t :=
  ⟨o.env, fun _ _ => rfl, o.x23, o.x24, o.x26, o.x27, o.non, o.aad, o.sA, o.sL, o.sD, o.sN⟩

/-- `openMain` (`openMainG to`) up to the branch on the tag, in two runs. -/
theorem omA_rel {Wn : Nat} (v : GcmImpl) {to : Bool} {Ctx W SP Np A D O Tg : Addr} {R nl al n tl : Nat} {s₁ s₂ t₁ t₂ : State}
    (o₁ : OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl s₁ t₁)
    (o₂ : OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl s₂ t₂) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    RelCT isa (Eq2 t₁ t₂) (omA v.callees) TT := by
  have L := o₁.lay
  have hal := o₁.aad.lt
  obtain hn := (dataOk_of o₁.dat).lt
  obtain sl := slots_omFrame L o₁.ddW
  obtain mF : ∀ {rs : List Region}, (∀ r ∈ rs, r ∈ omFrame Wn W) → ∀ {m m' : Mem}, Frame rs m m' →
      Frame (omFrame Wn W) m m' := fun hs _ _ hf => hf.mono hs
  unfold omA
  refine front_rel L v o₁.front o₂.front fun u₁ u₂ p₁ p₂ => ?_
  obtain mkB : ∀ {s t u : State}, OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl s t →
      FrontOut Wn Ctx (W + BitVec.ofNat 64 16) W SP t.gpr D al n t u →
      BodyInG Wn to Ctx (W + BitVec.ofNat 64 16) W SP u.gpr R n 0 D (Spec.Gcm.zeros al) []
        (blockAt u.mem (Ctx + BitVec.ofNat 64 240)) u := fun o p =>
    ⟨p.env, fun _ _ => rfl, by rw [p.x22, o.x22], o.rounds, by rw [p.x25, Proof.Gcm.length_zeros],
      p.x26, p.x27, p.x28, rfl, by decide, data_of_eq o.dat (by rw [p.rd]) (by rw [p.wr]), rfl⟩
  obtain B₁ := mkB o₁ p₁
  obtain B₂ := mkB o₂ p₂
  refine rel_seq (decAbs_relG L v B₁ B₂ rfl) (decAbs_ok L v B₁) (decAbs_ok L v B₂)
    fun w₁ w₂ ⟨e₁, kk₁, _, fr₁, _, _, _⟩ ⟨e₂, kk₂, _, fr₂, _, _, _⟩ => ?_
  obtain F₁ : Frame (omFrame Wn W) t₁.mem w₁.mem :=
    (mF (fun r hr => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))) p₁.frame).trans
      (mF (fun r hr => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))) fr₁)
  obtain F₂ : Frame (omFrame Wn W) t₂.mem w₂.mem :=
    (mF (fun r hr => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))) p₂.frame).trans
      (mF (fun r hr => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))) fr₂)
  refine rel_seq (rel_taint [.x19] (by rw [e₁.sp, e₂.sp]) (by agree_tac [e₁.x19, e₂.x19]) ⟨_, by taint_decide⟩)
    (finPrep_ok (al := al) (n := n) e₁.x19 (covers_left e₁.perm.w)
      (by rw [slot_kept F₁ sl (by decide) (by decide), o₁.sL]) (by rw [slot_kept F₁ sl (by decide) (by decide), o₁.sN]))
    (finPrep_ok (al := al) (n := n) e₂.x19 (covers_left e₂.perm.w)
      (by rw [slot_kept F₂ sl (by decide) (by decide), o₂.sL]) (by rw [slot_kept F₂ sl (by decide) (by decide), o₂.sN]))
    fun z₁ z₂ ⟨x26₁, x27₁, r₁⟩ ⟨x26₂, x27₂, r₂⟩ => ?_
  obtain y22₁ : z₁.gpr .x22 = BitVec.ofNat 64 R := by
    rw [r₁.others _ (by decide), kk₁ .x22 (by decide), p₁.x22, o₁.x22]
  obtain y22₂ : z₂.gpr .x22 = BitVec.ofNat 64 R := by
    rw [r₂.others _ (by decide), kk₂ .x22 (by decide), p₂.x22, o₂.x22]
  refine rel_seq (finBody_rel L v (.inr rfl) (e₁.of_regs r₁) (e₂.of_regs r₂) (fun _ _ => rfl)
      (fun _ _ => rfl) y22₁ y22₂ o₁.rounds x26₁ x26₂ x27₁ x27₂ hal hn)
    (finBody_env v L (.inr rfl) (e₁.of_regs r₁) (fun _ _ => rfl) y22₁ o₁.rounds x26₁ x27₁ hn)
    (finBody_env v L (.inr rfl) (e₂.of_regs r₂) (fun _ _ => rfl) y22₂ o₂.rounds x26₂ x27₂ hn)
    fun g₁ g₂ ⟨ge₁, _, gf₁⟩ ⟨ge₂, _, gf₂⟩ => ?_
  obtain G₁ : Frame (omFrame Wn W) t₁.mem g₁.mem :=
    F₁.trans (by rw [r₁.mem] at gf₁; exact mF (fun r hr => List.mem_append_left _ (List.mem_append_right _ hr)) gf₁)
  obtain G₂ : Frame (omFrame Wn W) t₂.mem g₂.mem :=
    F₂.trans (by rw [r₂.mem] at gf₂; exact mF (fun r hr => List.mem_append_left _ (List.mem_append_right _ hr)) gf₂)
  refine rel_seq (rel_taint [.x19] (by rw [ge₁.sp, ge₂.sp]) (by agree_tac [ge₁.x19, ge₂.x19]) ⟨_, by taint_decide⟩)
    (ldr28_ok (V := BitVec.ofNat 64 tl) ge₁ (by rw [slot_kept G₁ sl (by decide) (by decide), o₁.sT]))
    (ldr28_ok (V := BitVec.ofNat 64 tl) ge₂ (by rw [slot_kept G₂ sl (by decide) (by decide), o₂.sT]))
    fun h₁ h₂ ⟨x28₁, q₁⟩ ⟨x28₂, q₂⟩ => ?_
  exact rel_taint [.x19, .x28] (by rw [q₁.sp, q₂.sp, ge₁.sp, ge₂.sp])
    (by agree_tac [x28₁, x28₂, q₁.others .x19 (by decide), q₂.others .x19 (by decide), ge₁.x19, ge₂.x19])
    ⟨_, by taint_decide⟩

/-- The loads of `wipeG true`: the output and its length. -/
theorem wipeLd_ok {Wn : Nat} {Ctx W SP O : Addr} {n : Nat} {s : State} (he : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP s)
    (sO : s.mem.readW (W + BitVec.ofNat 64 320) 64 = O)
    (sN : s.mem.readW (W + BitVec.ofNat 64 240) 64 = BitVec.ofNat 64 n) :
    WP isa (.block [.ldr .x .x9 .x19 dstO, .ldr .x .x10 .x19 lenO, imm .x11 0]) s fun s' =>
      s'.gpr .x9 = O ∧ s'.gpr .x10 = BitVec.ofNat 64 n ∧ s'.sp = s.sp := by
  obtain hWn := he.perm.hWn
  obtain q₁ := he.perm.wR (show 320 + 8 ≤ 512 by decide)
  obtain q₂ := he.perm.wR (show 240 + 8 ≤ 512 by decide)
  refine WP.run ⟨_, by arun [he.x19, q₁, q₂, dstO], rfl⟩ fun s' hs' => ?_
  subst hs'
  refine ⟨?_, ?_, rfl⟩
  · simp only [gpr_write, ite_true, ite_false, reduceCtorEq]
    rw [show s.mem.read (W + 320#64) 8 = s.mem.readW (W + BitVec.ofNat 64 320) 64 from rfl, sO]; rfl
  · simp only [gpr_write, ite_true, ite_false, reduceCtorEq]
    rw [show s.mem.read (W + 240#64) 8 = s.mem.readW (W + BitVec.ofNat 64 240) 64 from rfl, sN]; rfl

/-- `wipeG true` in two runs: the `n` bytes at `O` zeroed, a byte at a time. -/
theorem wipeTo_rel {Wn : Nat} {Ctx W SP O : Addr} {n : Nat} {σ₁ σ₂ : State}
    (he₁ : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP σ₁) (he₂ : Env Wn Ctx (W + BitVec.ofNat 64 16) W SP σ₂)
    (sO₁ : σ₁.mem.readW (W + BitVec.ofNat 64 320) 64 = O) (sO₂ : σ₂.mem.readW (W + BitVec.ofNat 64 320) 64 = O)
    (sN₁ : σ₁.mem.readW (W + BitVec.ofNat 64 240) 64 = BitVec.ofNat 64 n)
    (sN₂ : σ₂.mem.readW (W + BitVec.ofNat 64 240) 64 = BitVec.ofNat 64 n) :
    RelCT isa (Eq2 σ₁ σ₂) (wipeG true) TT := by
  obtain hWn := he₁.perm.hWn
  obtain tw : ∃ h, (taint.check (Taint.ofRegs [.x9, .x10]) wipeLoop h).isSome = true := ⟨_, by taint_decide⟩
  exact rel_seq (rel_taint [.x19] (by rw [he₁.sp, he₂.sp]) (by agree_tac [he₁.x19, he₂.x19]) ⟨_, by taint_decide⟩)
    (wipeLd_ok he₁ sO₁ sN₁) (wipeLd_ok he₂ sO₂ sN₂) fun _ _ ⟨x9₁, x10₁, sp₁⟩ ⟨x9₂, x10₂, sp₂⟩ =>
      rel_taint [.x9, .x10] (by rw [sp₁, sp₂, he₁.sp, he₂.sp]) (by agree_tac [x9₁, x9₂, x10₁, x10₂]) tw

/-- The rest of `openMainG to`, in two runs that agree on the tag: out of
place the output zeroed if the tag is wrong (`wipeTo_rel`), and decrypted
into if it is right (`cryptAlG_rel`). -/
theorem omBG_rel {Wn : Nat} (v : GcmImpl) (to : Bool) {Ctx W SP D O Np A : Addr} {R nl al n tl : Nat}
    (L : Lay Wn Ctx (W + BitVec.ofNat 64 16) W) {fr : List Region} {s s' m₁ m₂ : State}
    (hR : R = 10 ∨ R = 12 ∨ R = 14)
    (mo₁ : MidOG Wn to fr Ctx W SP D O Np A R nl al n tl s m₁) (mo₂ : MidOG Wn to fr Ctx W SP D O Np A R nl al n tl s' m₂)
    (dD : ∀ r ∈ fr, (⟨D, n⟩ : Region).Disjoint r) (dC : ∀ r ∈ fr, (⟨Ctx, 256⟩ : Region).Disjoint r)
    (hx : m₁.gpr .x27 = m₂.gpr .x27) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) :
    RelCT isa (Eq2 m₁ m₂) (omBG v.callees to) TT := by
  obtain hWn := L.hWn
  unfold omBG
  obtain tm : ∃ h, (taint.check (Taint.ofRegs [.x27]) (.block [mov .x0 .x27]) h).isSome = true :=
    ⟨_, by taint_decide⟩
  obtain cr : ∀ {s₈ : State}, CrInG Wn to Ctx (W + BitVec.ofNat 64 16) W SP s₈.gpr R 0 D O n s₈ →
      (to = false → s₈.gpr .x26 = m₁.gpr .x26) → s₈.wr = m₁.wr → ∀ icb, WP isa (cryptAlG v.callees to) s₈
        (CrOutG Wn to Ctx (W + BitVec.ofNat 64 16) W SP s₈.gpr R icb 0 D O n s₈.mem) :=
    fun h _ _ icb => cryptAlG_ok L v to (icb := icb) h rfl
  obtain cr₂ : ∀ {s₈ : State}, CrInG Wn to Ctx (W + BitVec.ofNat 64 16) W SP s₈.gpr R 0 D O n s₈ →
      (to = false → s₈.gpr .x26 = m₂.gpr .x26) → s₈.wr = m₂.wr → ∀ icb, WP isa (cryptAlG v.callees to) s₈
        (CrOutG Wn to Ctx (W + BitVec.ofNat 64 16) W SP s₈.gpr R icb 0 D O n s₈.mem) :=
    fun h _ _ icb => cryptAlG_ok L v to (icb := icb) h rfl
  refine rel_seq ?_ (omIteWithG_ok to (cryptAlG v.callees to) hR mo₁ dD dC cr)
    (omIteWithG_ok to (cryptAlG v.callees to) hR mo₂ dD dC cr₂)
    fun a b ⟨ea, xa, _, _⟩ ⟨eb, xb, _, _⟩ =>
      rel_taint [.x27] (by rw [ea.sp, eb.sp]) (by agree_tac [xa, xb, hx]) tm
  have x27₁ := mo₁.x27
  obtain x27₂ : m₂.gpr .x27 = _ := hx ▸ x27₁
  obtain hlt : ∀ B : Bool, (if B then 1 else 0 : Nat) < 2 ^ 64 := fun B => by cases B <;> decide
  obtain tld : ∃ h, (taint.check (Taint.ofRegs [.x19]) (.block (([.ldr .x .x23 .x19 dataO, .ldr .x .x24 .x19 lenO,
      imm .x25 0] : List Instr) ++ cond to ([.ldr .x .x26 .x19 dstO] : List Instr) [])) h).isSome = true := by
    cases to <;> exact ⟨_, by taint_decide⟩
  obtain sO : ∀ {s₀ m : State}, MidOG Wn to fr Ctx W SP D O Np A R nl al n tl s₀ m →
      cond to (m.mem.readW (W + BitVec.ofNat 64 320) 64 = O) True := fun mo => by
    cases to
    · trivial
    · exact OutIn.sO mo.out
  refine rel_ite (eval_zero x27₁ (hlt _)) (eval_zero x27₂ (hlt _)) (fun _ => ?_) (fun _ => ?_)
  · have o₁ := mo₁.out
    have o₂ := mo₂.out
    cases to
    · exact rel_taint [] (by rw [mo₁.env.sp, mo₂.env.sp]) (by agree_tac []) ⟨_, by taint_decide⟩
    · exact wipeTo_rel mo₁.env mo₂.env (OutIn.sO o₁) (OutIn.sO o₂) mo₁.sN mo₂.sN
  · refine rel_seq (rel_taint [.x19] (by rw [mo₁.env.sp, mo₂.env.sp]) (by agree_tac [mo₁.env.x19, mo₂.env.x19]) tld)
      (ocLdrG_ok to mo₁.env mo₁.sD mo₁.sN (sO mo₁)) (ocLdrG_ok to mo₂.env mo₂.sD mo₂.sN (sO mo₂))
      fun c₁ c₂ h₁ h₂ => ?_
    exact cryptAlG_rel L v to (ocInG to hR mo₁ h₁) (ocInG to hR mo₂ h₂) rfl

/-- `open` (or `open_to`: `to`) after its entry, in two runs from the same
public arguments, with `fl` if the tag length is not allowed (in each run,
`hfl₁` and `hfl₂`, and in two runs, `hflr`) and `m` once the received tag is
at `W`: `m` in each run (`hm₁`, `hm₂`, for the ciphertext `C₁`, `C₂` and
`F₁`, `F₂` of the memory, as `openRestWithFl_wp`), and in two runs (`hm`). -/
theorem openRestWithFl_rel {Wn : Nat} {fl m : Prog isa} {to : Bool} {Ctx W SP Np A D O Tg : Addr} {R nl al n tl : Nat}
    {σ₁ σ₂ s₁ s₂ : State} {C₁ C₂ : List Byte} {F₁ F₂ : Mem → Prop}
    (o₁ : OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₁ s₁) (o₂ : OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₂ s₂)
    (x12₁ : s₁.gpr .x12 = Tg) (x12₂ : s₂.gpr .x12 = Tg)
    (hfl₁ : ∀ {t : State}, OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₁ t → Others [.x9, .x10] s₁ t →
      t.mem = s₁.mem → Spec.Gcm.tagLenOk tl = false →
      WP isa fl t (OpenPostG Wn Ctx W SP Np A O Tg R nl al n tl C₁ F₁ σ₁))
    (hfl₂ : ∀ {t : State}, OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₂ t → Others [.x9, .x10] s₂ t →
      t.mem = s₂.mem → Spec.Gcm.tagLenOk tl = false →
      WP isa fl t (OpenPostG Wn Ctx W SP Np A O Tg R nl al n tl C₂ F₂ σ₂))
    (hflr : ∀ {t₁ t₂ : State}, OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₁ t₁ →
      OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₂ t₂ → Spec.Gcm.tagLenOk tl = false →
      RelCT isa (Eq2 t₁ t₂) fl TT)
    (hm₁ : ∀ {t : State}, OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₁ t →
      bytesAt t.mem W tl = bytesAt σ₁.mem Tg tl → Spec.Gcm.tagLenOk tl = true →
      (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t.gpr r = s₁.gpr r) →
      WP isa m t (OpenPostG Wn Ctx W SP Np A O Tg R nl al n tl C₁ F₁ σ₁))
    (hm₂ : ∀ {t : State}, OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₂ t →
      bytesAt t.mem W tl = bytesAt σ₂.mem Tg tl → Spec.Gcm.tagLenOk tl = true →
      (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t.gpr r = s₂.gpr r) →
      WP isa m t (OpenPostG Wn Ctx W SP Np A O Tg R nl al n tl C₂ F₂ σ₂))
    (hm : ∀ {t₁ t₂ : State}, OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₁ t₁ →
      OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₂ t₂ →
      bytesAt t₁.mem W tl = bytesAt σ₁.mem Tg tl → bytesAt t₂.mem W tl = bytesAt σ₂.mem Tg tl →
      Spec.Gcm.tagLenOk tl = true →
      (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t₁.gpr r = s₁.gpr r) → (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t₂.gpr r = s₂.gpr r) →
      RelCT isa (Eq2 t₁ t₂) m TT) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    RelCT isa (Eq2 s₁ s₂) (.seq tagLenOk (.seq (.ite (.zero .x .x9) fl (.seq tagIn m)) (.block restore))) TT := by
  refine rel_seq (rel_taint [.x28] (by rw [o₁.env.sp, o₂.env.sp]) (by agree_tac [o₁.x28, o₂.x28])
      ⟨_, by taint_decide⟩)
    (tagLenOk_ok s₁ o₁.x28 o₁.tlt) (tagLenOk_ok s₂ o₂.x28 o₂.tlt) fun u₁ u₂ ⟨x9₁, r₁⟩ ⟨x9₂, r₂⟩ => ?_
  obtain tr : ∃ h, (taint.check (Taint.ofRegs [.x19]) (.block restore) h).isSome = true := ⟨_, by taint_decide⟩
  obtain p₁ := o₁.of_regs r₁
  obtain p₂ := o₂.of_regs r₂
  obtain y12₁ : u₁.gpr .x12 = Tg := by rw [r₁.others _ (by decide), x12₁]
  obtain y12₂ : u₂.gpr .x12 = Tg := by rw [r₂.others _ (by decide), x12₂]
  obtain hlt : ((if Spec.Gcm.tagLenOk tl then 1 else 0 : Nat)) < 2 ^ 64 := by split <;> decide
  obtain kx : ∀ {s u t : State}, Regs [.x9, .x10] s u → Others loopRegs u t →
      ∀ r ∈ [Reg.x4, .x5, .x6, .x7], t.gpr r = s.gpr r := fun r og q hq => by
    rw [og q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> decide),
      r.others q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> decide)]
  refine rel_seq (rel_ite (eval_zero x9₁ hlt) (eval_zero x9₂ hlt) (fun ht => ?_) (fun hf => ?_))
    (oiteWithFl_ok (C := C₁) (F := F₁) p₁ y12₁ x9₁ (hfl₁ p₁ r₁.others r₁.mem)
      fun o' hT hok og => hm₁ o' hT hok (kx r₁ og))
    (oiteWithFl_ok (C := C₂) (F := F₂) p₂ y12₂ x9₂ (hfl₂ p₂ r₂.others r₂.mem)
      fun o' hT hok og => hm₂ o' hT hok (kx r₂ og)) fun w₁ w₂ e₁ e₂ =>
      rel_taint [.x19] (by rw [e₁.1.sp, e₂.1.sp]) (by agree_tac [e₁.1.x19, e₂.1.x19]) tr
  · exact hflr p₁ p₂ (by revert ht; cases Spec.Gcm.tagLenOk tl <;> simp)
  obtain hok : Spec.Gcm.tagLenOk tl = true := by
    revert hf; cases Spec.Gcm.tagLenOk tl <;> simp
  obtain hle := tagLenOk_le hok
  refine rel_seq (rel_taint [.x19, .x28, .x12] (by rw [p₁.env.sp, p₂.env.sp])
      (by agree_tac [p₁.env.x19, p₂.env.x19, p₁.x28, p₂.x28, y12₁, y12₂]) ⟨_, by taint_decide⟩)
    (tagIn_ok p₁.env.x19 y12₁ p₁.x28 hle p₁.tagR p₁.env.perm.w (p₁.dtW.sub_right (Region.sub_prefix (by omega))))
    (tagIn_ok p₂.env.x19 y12₂ p₂.x28 hle p₂.tagR p₂.env.perm.w (p₂.dtW.sub_right (Region.sub_prefix (by omega))))
    fun t₁ t₂ ⟨rt₁, g₁, og₁, sp₁, rd₁, wr₁⟩ ⟨rt₂, g₂, og₂, sp₂, rd₂, wr₂⟩ => ?_
  exact hm (p₁.tagIn g₁ og₁ sp₁ rd₁ wr₁) (p₂.tagIn g₂ og₂ sp₂ rd₂ wr₂) (by rw [rt₁, p₁.tag]) (by rw [rt₂, p₂.tag]) hok
    (kx r₁ og₁) (kx r₂ og₂)

/-- `open` after its entry, in two runs from the same public arguments, with
(of any ciphertext `C₁`, `C₂`, as `openRestWithG_wp`) `m` once the received tag is at `W`: `m` in each run (`hm₁`, `hm₂`), and in
two runs (`hm`). -/
theorem openRestWithG_rel {Wn : Nat} {m : Prog isa} {w : Nat} {σ₁ σ₂ s₁ s₂ : State} {C₁ C₂ : List Byte}
    {F₁ F₂ : Mem → Prop}
    (o₁ : OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6) (stackArg σ₁ 0)
      (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat (stackArg σ₁ 1).toNat σ₁ s₁)
    (o₂ : OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6) (stackArg σ₁ 0)
      (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat (stackArg σ₁ 1).toNat σ₂ s₂)
    (x12₁ : s₁.gpr .x12 = stackArg σ₁ 0) (x12₂ : s₂.gpr .x12 = stackArg σ₁ 0) (hF₁ : F₁ s₁.mem) (hF₂ : F₂ s₂.mem)
    (hm₁ : ∀ {t : State}, OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat σ₁ t →
      bytesAt t.mem (stackArg σ₁ w) (stackArg σ₁ 1).toNat = bytesAt σ₁.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat →
      Spec.Gcm.tagLenOk (stackArg σ₁ 1).toNat = true → (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t.gpr r = s₁.gpr r) →
      WP isa m t (OpenPostG Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat C₁ F₁ σ₁))
    (hm₂ : ∀ {t : State}, OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat σ₂ t →
      bytesAt t.mem (stackArg σ₁ w) (stackArg σ₁ 1).toNat = bytesAt σ₂.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat →
      Spec.Gcm.tagLenOk (stackArg σ₁ 1).toNat = true → (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t.gpr r = s₂.gpr r) →
      WP isa m t (OpenPostG Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat C₂ F₂ σ₂))
    (hm : ∀ {t₁ t₂ : State}, OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat σ₁ t₁ →
      OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat σ₂ t₂ →
      bytesAt t₁.mem (stackArg σ₁ w) (stackArg σ₁ 1).toNat = bytesAt σ₁.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat →
      bytesAt t₂.mem (stackArg σ₁ w) (stackArg σ₁ 1).toNat = bytesAt σ₂.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat →
      Spec.Gcm.tagLenOk (stackArg σ₁ 1).toNat = true →
      (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t₁.gpr r = s₁.gpr r) → (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t₂.gpr r = s₂.gpr r) →
      RelCT isa (Eq2 t₁ t₂) m TT) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    RelCT isa (Eq2 s₁ s₂) (.seq tagLenOk (.seq (.ite (.zero .x .x9) (.block [imm .x0 0]) (.seq tagIn m))
      (.block restore))) TT := by
  obtain t0 : ∃ h, (taint.check (Taint.ofRegs []) (.block [imm .x0 0]) h).isSome = true := ⟨_, by taint_decide⟩
  exact openRestWithFl_rel o₁ o₂ x12₁ x12₂ (fun o' _ hmem hok => failZero_ok o' (by rw [hmem]; exact hF₁) hok)
    (fun o' _ hmem hok => failZero_ok o' (by rw [hmem]; exact hF₂) hok)
    (fun p₁ p₂ _ => rel_taint [] (by rw [p₁.env.sp, p₂.env.sp]) (by agree_tac []) t0) hm₁ hm₂ hm

/-- `openRestWithG_rel`, in place. -/
theorem openRestWith_rel {Wn : Nat} {m : Prog isa} {w : Nat} {σ₁ σ₂ s₁ s₂ : State}
    (o₁ : OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6) (stackArg σ₁ 0)
      (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat (stackArg σ₁ 1).toNat σ₁ s₁)
    (o₂ : OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6) (stackArg σ₁ 0)
      (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat (stackArg σ₁ 1).toNat σ₂ s₂)
    (x12₁ : s₁.gpr .x12 = stackArg σ₁ 0) (x12₂ : s₂.gpr .x12 = stackArg σ₁ 0)
    (hm₁ : ∀ {t : State}, OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat σ₁ t →
      bytesAt t.mem (stackArg σ₁ w) (stackArg σ₁ 1).toNat = bytesAt σ₁.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat →
      Spec.Gcm.tagLenOk (stackArg σ₁ 1).toNat = true → (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t.gpr r = s₁.gpr r) →
      WP isa m t (OpenPost Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat σ₁))
    (hm₂ : ∀ {t : State}, OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat σ₂ t →
      bytesAt t.mem (stackArg σ₁ w) (stackArg σ₁ 1).toNat = bytesAt σ₂.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat →
      Spec.Gcm.tagLenOk (stackArg σ₁ 1).toNat = true → (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t.gpr r = s₂.gpr r) →
      WP isa m t (OpenPost Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat σ₂))
    (hm : ∀ {t₁ t₂ : State}, OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat σ₁ t₁ →
      OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6)
        (stackArg σ₁ 0) (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat
        (stackArg σ₁ 1).toNat σ₂ t₂ →
      bytesAt t₁.mem (stackArg σ₁ w) (stackArg σ₁ 1).toNat = bytesAt σ₁.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat →
      bytesAt t₂.mem (stackArg σ₁ w) (stackArg σ₁ 1).toNat = bytesAt σ₂.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat →
      Spec.Gcm.tagLenOk (stackArg σ₁ 1).toNat = true →
      (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t₁.gpr r = s₁.gpr r) → (∀ r ∈ [Reg.x4, .x5, .x6, .x7], t₂.gpr r = s₂.gpr r) →
      RelCT isa (Eq2 t₁ t₂) m TT) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    RelCT isa (Eq2 s₁ s₂) (.seq tagLenOk (.seq (.ite (.zero .x .x9) (.block [imm .x0 0]) (.seq tagIn m))
      (.block restore))) TT :=
  openRestWithG_rel (C₁ := bytesAt σ₁.mem (σ₁.gpr .x6) (σ₁.gpr .x7).toNat)
    (F₁ := fun m => bytesAt m (σ₁.gpr .x6) (σ₁.gpr .x7).toNat = bytesAt σ₁.mem (σ₁.gpr .x6) (σ₁.gpr .x7).toNat)
    (C₂ := bytesAt σ₂.mem (σ₁.gpr .x6) (σ₁.gpr .x7).toNat)
    (F₂ := fun m => bytesAt m (σ₁.gpr .x6) (σ₁.gpr .x7).toNat = bytesAt σ₂.mem (σ₁.gpr .x6) (σ₁.gpr .x7).toNat)
    o₁ o₂ x12₁ x12₂ o₁.vals.2.2.2.2 o₂.vals.2.2.2.2 hm₁ hm₂ hm

/-- `openMainG to` in two runs, after `tagIn`, whose tags compare alike. -/
theorem openMainG_rel {Wn : Nat} (v : GcmImpl) (to : Bool) {Ctx W SP Np A D O Tg : Addr} {R nl al n tl : Nat}
    {σ₁ σ₂ t₁ t₂ : State}
    (p₁ : OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₁ t₁) (p₂ : OpenInG Wn to Ctx W SP Np A D O Tg R nl al n tl σ₂ t₂)
    (rt₁ : bytesAt t₁.mem W tl = bytesAt σ₁.mem Tg tl) (rt₂ : bytesAt t₂.mem W tl = bytesAt σ₂.mem Tg tl)
    (hok : Spec.Gcm.tagLenOk tl = true)
    (hb : (Spec.Gcm.openResult (ctxCiph σ₁.mem Ctx R) (ctxH σ₁.mem Ctx) tl (bytesAt σ₁.mem Np nl)
        (bytesAt σ₁.mem D n) (bytesAt σ₁.mem A al) (bytesAt σ₁.mem Tg tl)).isSome =
      (Spec.Gcm.openResult (ctxCiph σ₂.mem Ctx R) (ctxH σ₂.mem Ctx) tl (bytesAt σ₂.mem Np nl)
        (bytesAt σ₂.mem D n) (bytesAt σ₂.mem A al) (bytesAt σ₂.mem Tg tl)).isSome) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    RelCT isa (Eq2 t₁ t₂) (openMainG v.callees to) TT := by
  have L := p₁.lay
  refine (openMainG_split v.callees to).symm.rel (rel_seq (omA_rel v p₁ p₂)
    (openMainAG_ok v to L p₁.env p₁.x22 p₁.rounds p₁.x23 p₁.x24 p₁.x26 p₁.x27 p₁.non p₁.aad p₁.dat p₁.out
      p₁.ddW p₁.dcW p₁.sA p₁.sL p₁.sD p₁.sN p₁.sT hok)
    (openMainAG_ok v to L p₂.env p₂.x22 p₂.rounds p₂.x23 p₂.x24 p₂.x26 p₂.x27 p₂.non p₂.aad p₂.dat p₂.out
      p₂.ddW p₂.dcW p₂.sA p₂.sL p₂.sD p₂.sN p₂.sT hok) fun m₁ m₂ mo₁ mo₂ => ?_)
  refine omBG_rel v to L p₁.rounds mo₁ mo₂ (keep_of_sub (omFrame_work W) p₁.ddW)
    (keep_of_sub (omFrame_work W) p₁.dcW) ?_
  rw [mo₁.x27, mo₂.x27, tagBit p₁ rt₁ hok, tagBit p₂ rt₂ hok, hb]

/-- `openMain` in two runs, after `tagIn`, whose tags compare alike. -/
theorem openMain_rel {Wn : Nat} (v : GcmImpl) {Ctx W SP Np A D Tg : Addr} {R nl al n tl : Nat} {σ₁ σ₂ t₁ t₂ : State}
    (p₁ : OpenIn Wn Ctx W SP Np A D Tg R nl al n tl σ₁ t₁) (p₂ : OpenIn Wn Ctx W SP Np A D Tg R nl al n tl σ₂ t₂)
    (rt₁ : bytesAt t₁.mem W tl = bytesAt σ₁.mem Tg tl) (rt₂ : bytesAt t₂.mem W tl = bytesAt σ₂.mem Tg tl)
    (hok : Spec.Gcm.tagLenOk tl = true)
    (hb : (Spec.Gcm.openResult (ctxCiph σ₁.mem Ctx R) (ctxH σ₁.mem Ctx) tl (bytesAt σ₁.mem Np nl)
        (bytesAt σ₁.mem D n) (bytesAt σ₁.mem A al) (bytesAt σ₁.mem Tg tl)).isSome =
      (Spec.Gcm.openResult (ctxCiph σ₂.mem Ctx R) (ctxH σ₂.mem Ctx) tl (bytesAt σ₂.mem Np nl)
        (bytesAt σ₂.mem D n) (bytesAt σ₂.mem A al) (bytesAt σ₂.mem Tg tl)).isSome) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    RelCT isa (Eq2 t₁ t₂) (openMain v.callees) TT := by
  rw [← openMainG_false]
  exact openMainG_rel v false p₁ p₂ rt₁ rt₂ hok hb

/-- Code that is `open`'s entry and then `X` is constant time if `X` is in two
runs from what the entry leaves (`OpenIn`, with the values of the first run),
whose tags compare alike. -/
theorem open_ct_ofW {Wn : Nat} {X : Prog isa} {w : Nat} (hw : w = 2 ∨ w = 3) {pre : State → Prop}
    {extra extraW : State → List Region} (hpre : ∀ s, pre s → openPreXW (Wn := Wn) w (extra s) s (extraW s))
    (hX : ∀ {σ₁ σ₂ s₁ s₂ : State}, pre σ₁ → pre σ₂ → onePub (w + 1) σ₁ σ₂ →
      OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6) (stackArg σ₁ 0)
        (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat (stackArg σ₁ 1).toNat σ₁ s₁ →
      OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ w) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6) (stackArg σ₁ 0)
        (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat (stackArg σ₁ 1).toNat σ₂ s₂ →
      s₁.gpr .x12 = stackArg σ₁ 0 → s₂.gpr .x12 = stackArg σ₁ 0 →
      (∀ r ∈ [Reg.x4, .x5, .x6, .x7], s₁.gpr r = σ₁.gpr r) → (∀ r ∈ [Reg.x4, .x5, .x6, .x7], s₂.gpr r = σ₁.gpr r) →
      (Spec.Gcm.openResult (ctxCiph σ₁.mem (σ₁.gpr .x0) (σ₁.gpr .x1).toNat) (ctxH σ₁.mem (σ₁.gpr .x0))
          (stackArg σ₁ 1).toNat (bytesAt σ₁.mem (σ₁.gpr .x2) (σ₁.gpr .x3).toNat)
          (bytesAt σ₁.mem (σ₁.gpr .x6) (σ₁.gpr .x7).toNat) (bytesAt σ₁.mem (σ₁.gpr .x4) (σ₁.gpr .x5).toNat)
          (bytesAt σ₁.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat)).isSome =
        (Spec.Gcm.openResult (ctxCiph σ₂.mem (σ₁.gpr .x0) (σ₁.gpr .x1).toNat) (ctxH σ₂.mem (σ₁.gpr .x0))
          (stackArg σ₁ 1).toNat (bytesAt σ₂.mem (σ₁.gpr .x2) (σ₁.gpr .x3).toNat)
          (bytesAt σ₂.mem (σ₁.gpr .x6) (σ₁.gpr .x7).toNat) (bytesAt σ₂.mem (σ₁.gpr .x4) (σ₁.gpr .x5).toNat)
          (bytesAt σ₂.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat)).isSome →
      RelCT isa (Eq2 s₁ s₂) X TT) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    ConstantTime isa pre (fun s₁ s₂ => onePub (w + 1) s₁ s₂ ∧ openLeakOf s₁ = openLeakOf s₂)
      (.seq (.block (oneEntry (8 * w) ++ stashArg 8 ++ ([.ldrSp .x12 0] : List Instr))) X) := by
  refine ct_of fun σ₁ σ₂ p₁ p₂ hq => ?_
  obtain h₁ := hpre _ p₁
  obtain h₂ := hpre _ p₂
  have hq₀ := hq.1
  obtain ⟨hq, hres⟩ := hq
  obtain hR₁ : rounds (σ₁.gpr .x1) := (openLay h₁).1.rounds
  obtain hR₂ : rounds (σ₂.gpr .x1) := (openLay h₂).1.rounds
  obtain ⟨f₁, f₂⟩ := oneFacts (by omega_arith : w < w + 1) (openCore h₁) (openCore h₂) hq
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, qsp, qa⟩ := hq
  obtain qt : stackArg σ₁ 1 = stackArg σ₂ 1 := qa 1 (by omega_arith)
  obtain qg : stackArg σ₁ 0 = stackArg σ₂ 0 := qa 0 (by omega_arith)
  have hW₁ : σ₁.mem.readW (σ₁.sp + BitVec.ofNat 64 (8 * w)) 64 = stackArg σ₁ w := rfl
  have hW₂ : σ₂.mem.readW (σ₂.sp + BitVec.ofNat 64 (8 * w)) 64 = stackArg σ₁ w := f₂.hW
  obtain hk : 8 * w % 8 = 0 ∧ 8 * w < 32768 := by omega_arith
  have hT₁ : σ₁.mem.readW (σ₁.sp + BitVec.ofNat 64 8) 64 = stackArg σ₁ 1 := rfl
  have hT₂ : σ₂.mem.readW (σ₂.sp + BitVec.ofNat 64 8) 64 = stackArg σ₁ 1 := qt.symm
  obtain t₁ : ∃ h, (taint.check (Taint.ofRegs []) (.block [.ldrSp .x12 0]) h).isSome = true := ⟨_, by taint_decide⟩
  obtain ka : (Code.block (oneEntry (8 * w) ++ stashArg 8 ++ ([.ldrSp .x12 0] : List Instr)) : Prog isa).allInstrs
      (fun i => [Reg.x4, .x5, .x6, .x7].all fun r => !clobbers i r) = true := by
    rcases hw with rfl | rfl <;> decide
  obtain kc : (Code.block (oneEntry (8 * w) ++ stashArg 8 ++ ([.ldrSp .x12 0] : List Instr)) : Prog isa).noCalls =
      true := by
    rcases hw with rfl | rfl <;> decide
  refine rel_seq (RelCT.block_split (rel_seq (entryStash_rel (k := 8 * w) (j := 8) (by omega_arith) rfl (.inr rfl) f₁ f₂
      (by omega_arith) qsp (by agree_tac [q0, q1, q2, q3, q4, q5, q6, q7]))
      (entryStash_ok (V := stackArg σ₁ 1) hk (by decide) hW₁ (f₁.hsp w (by omega_arith)) (f₁.hsp 1 (by omega_arith))
        hT₁ (f₁.argW (by omega_arith)) rfl f₁.perm)
      (entryStash_ok (V := stackArg σ₁ 1) hk (by decide) hW₂ (f₂.hsp w (by omega_arith)) (f₂.hsp 1 (by omega_arith))
        hT₂ (f₂.argW (by omega_arith)) q0.symm f₂.perm)
      fun τ₁ τ₂ a₁ a₂ => rel_taint [] (by rw [a₁.1.sp, a₂.1.sp, qsp]) (by agree_tac []) t₁))
    (WP.gprs (rs := [.x4, .x5, .x6, .x7]) (openEntry_ok hw h₁) ka kc)
    (WP.gprs (rs := [.x4, .x5, .x6, .x7]) (openEntry_ok hw h₂) ka kc)
    fun s₁ s₂ ⟨⟨o₁, x12₁⟩, k₁⟩ ⟨⟨o₂, x12₂⟩, k₂⟩ => ?_
  rw [f₂.hW, ← q0, ← q1, ← q2, ← q3, ← q4, ← q5, ← q6, ← q7, ← qsp, ← qt, ← qg] at o₂
  rw [← qg] at x12₂
  obtain hb : (openRes σ₁).isSome = (openRes σ₂).isSome := by
    rw [openLeakOf, openLeakOf, ite_eq_right_of_eq_false _ _ (eq_false (not_not_intro hR₁)),
      ite_eq_right_of_eq_false _ _ (eq_false (not_not_intro hR₂))] at hres
    revert hres; cases (openRes σ₁).isSome <;> cases (openRes σ₂).isSome <;> simp
  obtain hr₂ : openRes σ₂ = Spec.Gcm.openResult (ctxCiph σ₂.mem (σ₁.gpr .x0) (σ₁.gpr .x1).toNat)
      (ctxH σ₂.mem (σ₁.gpr .x0)) (stackArg σ₁ 1).toNat
      (bytesAt σ₂.mem (σ₁.gpr .x2) (σ₁.gpr .x3).toNat) (bytesAt σ₂.mem (σ₁.gpr .x6) (σ₁.gpr .x7).toNat)
      (bytesAt σ₂.mem (σ₁.gpr .x4) (σ₁.gpr .x5).toNat) (bytesAt σ₂.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat) := by
    unfold openRes; rw [← q0, ← q1, ← q2, ← q3, ← q4, ← q5, ← q6, ← q7, ← qt, ← qg]
  rw [hr₂] at hb
  simp only [openRes] at hb
  refine hX p₁ p₂ hq₀ o₁ o₂ x12₁ x12₂ k₁ (fun r hr => ?_) hb
  rw [k₂ r hr]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact q4.symm
  · exact q5.symm
  · exact q6.symm
  · exact q7.symm

theorem open_ct_of {Wn : Nat} {X : Prog isa} {pre : State → Prop} {extra : State → List Region}
    (hpre : ∀ s, pre s → openPreX (Wn := Wn) (extra s) s)
    (hX : ∀ {σ₁ σ₂ s₁ s₂ : State}, pre σ₁ → pre σ₂ → onePub 3 σ₁ σ₂ →
      OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ 2) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6) (stackArg σ₁ 0)
        (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat (stackArg σ₁ 1).toNat σ₁ s₁ →
      OpenIn Wn (σ₁.gpr .x0) (stackArg σ₁ 2) σ₁.sp (σ₁.gpr .x2) (σ₁.gpr .x4) (σ₁.gpr .x6) (stackArg σ₁ 0)
        (σ₁.gpr .x1).toNat (σ₁.gpr .x3).toNat (σ₁.gpr .x5).toNat (σ₁.gpr .x7).toNat (stackArg σ₁ 1).toNat σ₂ s₂ →
      s₁.gpr .x12 = stackArg σ₁ 0 → s₂.gpr .x12 = stackArg σ₁ 0 →
      (∀ r ∈ [Reg.x4, .x5, .x6, .x7], s₁.gpr r = σ₁.gpr r) → (∀ r ∈ [Reg.x4, .x5, .x6, .x7], s₂.gpr r = σ₁.gpr r) →
      (Spec.Gcm.openResult (ctxCiph σ₁.mem (σ₁.gpr .x0) (σ₁.gpr .x1).toNat) (ctxH σ₁.mem (σ₁.gpr .x0))
          (stackArg σ₁ 1).toNat (bytesAt σ₁.mem (σ₁.gpr .x2) (σ₁.gpr .x3).toNat)
          (bytesAt σ₁.mem (σ₁.gpr .x6) (σ₁.gpr .x7).toNat) (bytesAt σ₁.mem (σ₁.gpr .x4) (σ₁.gpr .x5).toNat)
          (bytesAt σ₁.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat)).isSome =
        (Spec.Gcm.openResult (ctxCiph σ₂.mem (σ₁.gpr .x0) (σ₁.gpr .x1).toNat) (ctxH σ₂.mem (σ₁.gpr .x0))
          (stackArg σ₁ 1).toNat (bytesAt σ₂.mem (σ₁.gpr .x2) (σ₁.gpr .x3).toNat)
          (bytesAt σ₂.mem (σ₁.gpr .x6) (σ₁.gpr .x7).toNat) (bytesAt σ₂.mem (σ₁.gpr .x4) (σ₁.gpr .x5).toNat)
          (bytesAt σ₂.mem (stackArg σ₁ 0) (stackArg σ₁ 1).toNat)).isSome →
      RelCT isa (Eq2 s₁ s₂) X TT) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) :
    ConstantTime isa pre (openAArch64 Wn).pub (.seq (.block openEntry) X) :=
  open_ct_ofW (w := 2) (.inl rfl) (fun s h => openPreX_W (hpre s h)) hX

theorem open_ct {Wn : Nat} (v : GcmImpl) (hWn : 768 ≤ Wn ∧ Wn ≤ 2560 := by first | with_reducible assumption | decide) (hv : v.ctr.scratch ≤ Wn - 512 := by first | with_reducible assumption | exact v.ctr.scratch_le) : ConstantTime isa (openAArch64 Wn).pre (openAArch64 Wn).pub («open» v.callees) :=
  open_ct_of (extra := fun _ => []) (fun _ h => h) fun _ _ _ o₁ o₂ x12₁ x12₂ _ _ hb =>
    openRestWith_rel o₁ o₂ x12₁ x12₂ (fun o' hT hok _ => openMain_post v o' hT hok)
      (fun o' hT hok _ => openMain_post v o' hT hok) fun p₁' p₂' rt₁' rt₂' hok _ _ =>
        openMain_rel v p₁' p₂' rt₁' rt₂' hok hb

end VG.Proof.AesGcm.AArch64
