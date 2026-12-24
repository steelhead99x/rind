module

public import VerifiedGarbage.Proof.AesGcm.X86_64.Split.PrefixOk
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Gcm.X86_64.Stitch.Enc
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
public import VerifiedGarbage.Proof.AesGcm.X86_64.Short.Finish
import VerifiedGarbage.Proof.AesGcm.X86_64.SealBody

/-! ### `AesGcm.X86_64.Split.Fin`, which this module and modules that import it used -/

section

/-!
# AES-GCM `seal_split` on x86-64: the end

Untrusted: everything here is checked by Lean. After `oneBlocks` and the
total length `N` put back where it keeps the length of what it encrypted,
`seal_split` ends as its instance's `seal` does: `FinOk` states what that
end must do, as `Short.finishF_ok` proves of `Short.finishWith` (the
instances ending without calls), and `finCalls_ok` of `oneCrypt` and
`oneTag 0` (`SealSplit.finCalls`, the others), as `sealBody_ok` uses them.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.Short (ShortFacts KsOk finishF_ok)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom ghash blocks inc32 zeros padLen toBytes ofBytes)
open VG.Proof.Gcm (Absorbed xorKs lensBlock padded)

/-- What the end `fin` of `seal_split` does after `oneBlocks` (from `s` to
`s₃`) and the total length `N` put back. -/
def FinOk (M : CtxMode) (fin : Prog isa) : Prop :=
  ∀ {Ctx W SP : Addr}, Lay Ctx (W + BitVec.ofNat 64 16) W SP →
    ∀ {R : Nat} {D : Addr} {n al N : Nat} {H icb : Block} {a : List Byte} {s s₃ : State},
    ObPre M Ctx W SP R D n s → Env Ctx (W + BitVec.ofNat 64 16) W SP s₃ → s₃.rd = s.rd → s₃.wr = s.wr →
    Frame (⟨W + BitVec.ofNat 64 192, 24⟩ :: obFrame (W + BitVec.ofNat 64 16) W SP D (n / 16)) s.mem s₃.mem →
    s₃.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 N → N < 2 ^ 64 →
    s₃.mem.readW (W + BitVec.ofNat 64 200) 64 = D + BitVec.ofNat 64 (16 * (n / 16)) →
    s₃.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 (n % 16) →
    OutE Ctx W R D (n / 16) s s₃ → blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H →
    blockAt s.mem (cbA W) = icb → s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al →
    Absorbed s.mem (yA W) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H (a ++ zeros (padLen a.length)) →
    WP isa fin s₃ fun s' =>
      Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Frame (oneFrameB W D SP n) s.mem s'.mem ∧
      bytesAt s'.mem D n = xorKs (ciphOf s.mem Ctx R) icb 0 (bytesAt s.mem D n) ∧
      bytesAt s'.mem W 16 = toBytes (ghashFrom H (ghash H (blocks (padded a (bytesAt s'.mem D n))))
        [ofBytes (lensBlock al N)] ^^^ ciphOf s.mem Ctx R (blockAt s.mem (W + BitVec.ofNat 64 16)))

/-- The end with calls: `oneCrypt` and `oneTag 0`. -/
theorem finCallsFrom_ok (v : GcmImpl) {M : CtxMode} {Ctx W SP S D : Addr} (L : Lay Ctx (W+16#64) W SP)
    {R n al N : Nat} {H icb : Block} {a : List Byte} {s s₃ : State} {cipher : Prog isa}
    (h : ObPre M Ctx W SP R D n s) (rd₃ : s₃.rd=s.rd) (wr₃ : s₃.wr=s.wr)
    (sw : (⟨S,n⟩ : Region).Disjoint ⟨W,2560⟩) (st : (below SP 24).Disjoint ⟨S,n⟩)
    (alias : S=D ∨ (⟨S,n⟩ : Region).Disjoint ⟨D,n⟩)
    (fr₃ : Frame (⟨W+192#64,24⟩ :: obFrame (W+16#64) W SP D (n/16)) s.mem s₃.mem)
    (tl₃ : s₃.mem.readW (W+192#64) 64=BitVec.ofNat 64 N) (hN : N<2^64)
    (dat₃ : s₃.mem.readW (W+200#64) 64=D+BitVec.ofNat 64 (16*(n/16)))
    (len₃ : s₃.mem.readW (W+208#64) 64=BitVec.ofNat 64 (n%16))
    (o₁ : blocksAt s₃.mem D (n/16)=Spec.Gcm.ctr32 (ciphOf s.mem Ctx R) (blockAt s.mem (cbA W)) (blocksAt s.mem S (n/16)))
    (o₂ : blockAt s₃.mem (cbA W) = Nat.repeat inc32 (n/16) (blockAt s.mem (cbA W)))
    (o₃ : blockAt s₃.mem (yA W) = ghashFrom (Spec.Gcm.ctxH s.mem Ctx) (blockAt s.mem (yA W)) (blocksAt s₃.mem D (n/16)))
    (hH : blockAt s.mem (Ctx+240#64)=H) (hcb : blockAt s.mem (cbA W)=icb)
    (hal : s.mem.readW (W+184#64) 64=BitVec.ofNat 64 al)
    (habs : Absorbed s.mem (yA W) (W+16#64+32#64) H (a++zeros (padLen a.length)))
    (crypt : RoundsAt s₃.mem W R → s₃.mem.readW (W+208#64) 64=BitVec.ofNat 64 (n-16*(n/16)) →
      DataW Ctx (W+16#64) W SP s₃ (D+BitVec.ofNat 64 (16*(n/16))) (n-16*(n/16)) →
      WP isa cipher s₃ fun t => CrOutQ Ctx (W+16#64) W SP R icb (16*(n/16)) (D+BitVec.ofNat 64 (16*(n/16)))
        (n-16*(n/16)) s₃.mem (S+BitVec.ofNat 64 (16*(n/16))) 0 t ∧ t.rd=s₃.rd ∧ t.wr=s₃.wr) :
    WP isa (.seq cipher (oneTag v.callees 0)) s₃ fun t =>
      Env Ctx (W+16#64) W SP t ∧ t.rd=s.rd ∧ t.wr=s.wr ∧ Frame (oneFrameB W D SP n) s.mem t.mem ∧
      bytesAt t.mem D n=xorKs (ciphOf s.mem Ctx R) icb 0 (bytesAt s.mem S n) ∧
      bytesAt t.mem W 16=toBytes (ghashFrom H (ghash H (blocks (padded a (bytesAt t.mem D n))))
        [ofBytes (lensBlock al N)] ^^^ ciphOf s.mem Ctx R (blockAt s.mem (W+16#64))) := by
  have hD := h.data.ok.w
  have hlt := h.data.ok.lt
  have hR := h.rounds.2
  have hxa : (a ++ zeros (padLen a.length)).length % 16 = 0 := by
    simp only [List.length_append, Proof.Gcm.length_zeros]; exact Proof.Gcm.length_pad_mod _

  obtain ⟨f₃, hR₃, hH₃, hc₃, hJ₃, hw₃, ct₃, ab₃, ht₃⟩ := ob_factsFrom L h sw st alias fr₃ hH hcb habs hxa o₁ o₂
    (Z := bytesAt s₃.mem D (16 * (n / 16))) (by rw [length_bytesAt]; omega_using [])
    (by rw [o₃]; change ghashFrom (blockAt s.mem (Ctx+240#64)) _ _ = _; rw [hH,Proof.Gcm.blocksAt_eq])
  have hdw : DataW Ctx (W + BitVec.ofNat 64 16) W SP s₃ (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) :=
    (h.data.of_eq rd₃ wr₃).drop (by omega_using [])
  have hlen₃ : s₃.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 (n - 16 * (n / 16)) := by
    rw [len₃]; congr 1; omega_using []
  have hal₃ : s₃.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al := by
    rw [f₃.readW (r := ⟨W + BitVec.ofNat 64 184, 8⟩) (Region.contains_self _ _)
      (kept_oneFrameB L hD h.t_w (.inl ⟨by decide, by decide⟩)) (by decide), hal]
  refine WP.seq (WP.mono (crypt hR₃ hlen₃ hdw) fun s₄ ⟨co, rd₄, wr₄⟩ => ?_)
  have out₄ := co.out ct₃
  simp only [Nat.sub_zero, show bytesAt s₃.mem (D+BitVec.ofNat 64 (16*(n/16))) 0 = [] from rfl, List.nil_append] at out₄
  have g₄ := crFrame_one co.frame
  have hDW' := hdw.ok.w
  have kp : ∀ d, (128 ≤ d ∧ d + 8 ≤ 216) ∨ (224 ≤ d ∧ d + 8 ≤ 240) →
      s₄.mem.readW (W + BitVec.ofNat 64 d) 64 = s₃.mem.readW (W + BitVec.ofNat 64 d) 64 :=
    fun d hd => g₄.readW (r := ⟨W + BitVec.ofNat 64 d, 8⟩) (Region.contains_self _ _) (kept_oneFrame L hDW' hd)
      (by decide)
  have hH₄ : blockAt s₄.mem (Ctx + BitVec.ofNat 64 240) = H := by
    rw [blockAt_frame co.frame (fun r hr => (ctx_crFrame L hdw r hr).sub_left (Lay.ctxSub (by decide))), hH₃]
  have abs₄ : Absorbed s₄.mem (yA W) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H
      (a ++ zeros (padLen a.length) ++ bytesAt s₃.mem D (16 * (n / 16))) := by
    have hl := Nat.mod_lt (a ++ zeros (padLen a.length) ++ bytesAt s₃.mem D (16 * (n / 16))).length
      (show 16 > 0 by decide)
    exact ab₃.congr (blockAt_frame co.frame (st_crFrame L hdw.ok (d := 16) (k := 16) (by decide)))
      (bytesAt_frame co.frame (st_crFrame L hdw.ok (d := 32) (by omega_using [])) (by omega_using []))
  have hX : (a ++ zeros (padLen a.length) ++ bytesAt s₃.mem D (16 * (n / 16))).length % 16 = 0 := by
    rw [List.length_append, length_bytesAt]; omega_using [hxa]
  refine WP.mono (oneTag_ok v L (o := 0) (al := al) (.inl rfl) hX co.env hH₄ co.rounds
    (by rw [kp 200 (.inl ⟨by decide, by decide⟩)]; exact dat₃)
    (by rw [kp 208 (.inl ⟨by decide, by decide⟩)]; exact hlen₃)
    (by rw [kp 192 (.inl ⟨by decide, by decide⟩)]; exact tl₃) hN
    (by rw [kp 184 (.inl ⟨by decide, by decide⟩)]; exact hal₃) (hdw.ok.of_eq rd₄ wr₄) hDW')
    fun s₅ ⟨he₅, f₅, rd₅, wr₅, _, _, hq⟩ => ?_
  have T := hq abs₄
  have split : ∀ m : Mem, bytesAt m D n =
      bytesAt m D (16 * (n / 16)) ++ bytesAt m (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) :=
    fun m => by rw [← bytesAt_add, Nat.add_sub_cancel' (by omega_using [])]
  have dDw : ∀ r ∈ (⟨W + BitVec.ofNat 64 0, 16⟩ :: wFrame W SP), (⟨D, n⟩ : Region).Disjoint r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hD.sub_right (Lay.wSub (by decide))
    · exact hD.sub_right (Lay.wSub (by decide))
    · exact hD.sub_right (Lay.wSub (by decide))
    · exact hD.sub_right (Lay.wSub (by decide))
    · exact h.data.ok.stk.symm
  have hd₅ : bytesAt s₅.mem D n = bytesAt s₄.mem D n := bytesAt_frame f₅ dDw (by omega_using [hlt])
  have hp₄ : bytesAt s₄.mem D (16 * (n / 16)) = bytesAt s₃.mem D (16 * (n / 16)) :=
    bytesAt_frame co.frame (pre_crFrame (h.data.ok.of_eq rd₃ wr₃) (by omega_using [])) (by omega_using [hlt])
  have hc₄ : ciphOf s₄.mem Ctx R = ciphOf s.mem Ctx R := by rw [ciph_frame co.frame (ctx_crFrame L hdw) hR, hc₃]
  have hJ₄ : blockAt s₄.mem (W + BitVec.ofNat 64 16) = blockAt s.mem (W + BitVec.ofNat 64 16) := by
    rw [← hJ₃]; simpa using blockAt_frame co.frame (st_crFrame L hdw.ok (d := 0) (k := 16) (by decide))
  have splitS : bytesAt s.mem S n = bytesAt s.mem S (16*(n/16)) ++ bytesAt s.mem (S+BitVec.ofNat 64 (16*(n/16))) (n-16*(n/16)) := by
    rw [← bytesAt_add, Nat.add_sub_cancel' (by omega_using [])]
  have hC : bytesAt s₅.mem D n = xorKs (ciphOf s.mem Ctx R) icb 0 (bytesAt s.mem S n) := by
    rw [hd₅, split, splitS, hp₄, out₄, hw₃, hc₃, ht₃, Proof.Gcm.xorKs_append, length_bytesAt, Nat.zero_add]
  have eX : a ++ zeros (padLen a.length) ++ bytesAt s₃.mem D (16 * (n / 16)) ++
      bytesAt s₄.mem (D + BitVec.ofNat 64 (16 * (n / 16))) (n - 16 * (n / 16)) =
      a ++ zeros (padLen a.length) ++ bytesAt s₅.mem D n := by
    rw [hd₅, split, hp₄, List.append_assoc]
  rw [eX, padded_eq, hc₄, hJ₄, show W + BitVec.ofNat 64 0 = W from BitVec.add_zero W] at T
  exact ⟨he₅, rd₅.trans (rd₄.trans rd₃), wr₅.trans (wr₄.trans wr₃),
    oneB_trans f₃ (oneB_trans (oneFrame_B (by omega_using []) g₄)
      (oneFrame_B (k := 16 * (n / 16)) (by omega_using []) (wFrame_one (o := 0) (.inl rfl) f₅))), hC, T⟩

end VG.Proof.AesGcm.X86_64.Split

end

end

/-!
# AES-GCM `seal_split` on x86-64: the whole blocks at `dst` and the end

Untrusted: everything here is checked by Lean. In the frame of one word,
`seal`'s whole blocks (`oneBlocks`), the total length put back (`fixTlen`)
and its end (any `fin` doing what `FinOk` says) encrypt the data
left, from the counter block and the accumulator `prefix` left, and write the
tag of everything absorbed with the lengths block of the total length
(`inner_ok`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32 ghash blocks ofBytes toBytes zeros
  padLen)
open VG.Proof.Gcm (Absorbed xorKs lensBlock padded)

/-- The stack below `SP - 8`, in the 56 bytes below `SP`. -/
theorem below8_sub {SP : Addr} {k : Nat} (hk : k + 8 ≤ 56) :
    Region.Sub (below (SP - BitVec.ofNat 64 8) k) (below SP 56) :=
  fun a h => below_sub (by omega_arith) (by decide) a (below_below SP 8 k a h)

/-- What a state may access, after a push. -/
theorem perm_pushed {Ctx St W : Addr} {s : State} (P : Perm Ctx St W s) : Perm Ctx St W (pushed [.rax] s) :=
  ⟨by rw [pushed_rd, pushed_wr]; exact covers_ins P.ctx, by rw [pushed_wr]; exact covers_tail P.st,
    by rw [pushed_wr]; exact covers_tail P.w⟩

/-- The push of one word: the word below `SP` written, and `rsp` a word lower. -/
theorem push_frame {Ctx St W SP : Addr} {s : State} (he : Env Ctx St W SP s) (sp : 8 ≤ SP.toNat) :
    Frame [below SP 8] s.mem (pushed [.rax] s).mem ∧ (pushed [.rax] s).gpr .rsp = SP - BitVec.ofNat 64 8 := by
  obtain hn8 : 8 * [Reg.rax].length ≤ (s.gpr .rsp).toNat := by rw [he.rsp]; simpa using sp
  obtain ⟨hf, -⟩ := pushRegs_mem s [.rax] (by decide) hn8
  exact ⟨by have := hf; rw [he.rsp] at this; exact this, by rw [pushed_rsp, he.rsp]; rfl⟩

/-- The environment, a word lower. -/
theorem env_pushed {Ctx St W SP : Addr} {s : State} (he : Env Ctx St W SP s) :
    Env Ctx St W (SP - BitVec.ofNat 64 8) (pushed [.rax] s) :=
  ⟨by rw [pushed_gpr _ _ (by decide)]; exact he.r13, by rw [pushed_gpr _ _ (by decide)]; exact he.r14,
    by rw [pushed_gpr _ _ (by decide)]; exact he.r15, by rw [pushed_rsp, he.rsp]; rfl, perm_pushed he.perm⟩

/-- The layout, a word lower. -/
theorem lay_pushed {Ctx W SP : Addr} (L : Lay Ctx (W + BitVec.ofNat 64 16) W SP)
    (kc : (below SP 56).Disjoint ⟨Ctx, 256⟩) (kw : (below SP 56).Disjoint ⟨W, 2560⟩) :
    Lay Ctx (W + BitVec.ofNat 64 16) W (SP - BitVec.ofNat 64 8) :=
  ⟨L.cw, L.sw, L.ww, L.cs, L.cw', L.sa, L.sb, kc.sub_left (below8_sub (by decide)),
    (kw.sub_right (Lay.wSub (by decide))).sub_left (below8_sub (by decide)), kw.sub_left (below8_sub (by decide)), L.big, L.nlt⟩

/-- What `seal_split` writes after `prefix`: `W` but its saved registers,
the data, and the 56 bytes below `SP`. -/
abbrev splitFrame (W D SP : Addr) (n : Nat) : List Region :=
  [⟨W, 128⟩, ⟨W + BitVec.ofNat 64 192, 32⟩, ⟨W + BitVec.ofNat 64 240, 2320⟩, ⟨D, n⟩, below SP 56]

/-- What `seal_split` needs of its code after `prefix`, with the data left
at `D`: what `SealSplit.body` does (`body_ok`). -/
def BodyOk (M : CtxMode) (body : Prog isa) : Prop :=
  ∀ {Ctx W SP : Addr}, Lay Ctx (W + BitVec.ofNat 64 16) W SP →
    ∀ {R : Nat} {D : Addr} {n al N : Nat} {H icb : Block} {a : List Byte} {s : State},
    Env Ctx (W + BitVec.ofNat 64 16) W SP s → RoundsAt s.mem W R →
    s.mem.readW (W + BitVec.ofNat 64 200) 64 = D → s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n →
    DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n →
    (below SP 56).Disjoint ⟨W, 2560⟩ → (below SP 56).Disjoint ⟨D, n⟩ → (below SP 56).Disjoint ⟨Ctx, M.len⟩ →
    56 ≤ SP.toNat → CtxExt M Ctx (W + BitVec.ofNat 64 16) W SP D n s →
    blockAt s.mem (Ctx + BitVec.ofNat 64 240) = H → blockAt s.mem (cbA W) = icb →
    s.mem.readW (W + BitVec.ofNat 64 184) 64 = BitVec.ofNat 64 al →
    Absorbed s.mem (yA W) (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 32) H (a ++ zeros (padLen a.length)) →
    s.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 N → N < 2 ^ 64 →
    WP isa body s fun s' =>
      Env Ctx (W + BitVec.ofNat 64 16) W SP s' ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      Frame (splitFrame W D SP n) s.mem s'.mem ∧
      bytesAt s'.mem D n = xorKs (ciphOf s.mem Ctx R) icb 0 (bytesAt s.mem D n) ∧
      bytesAt s'.mem W 16 = toBytes (ghashFrom H (ghash H (blocks (padded a (bytesAt s'.mem D n))))
        [ofBytes (lensBlock al N)] ^^^ ciphOf s.mem Ctx R (blockAt s.mem (W + BitVec.ofNat 64 16)))

end VG.Proof.AesGcm.X86_64.Split
