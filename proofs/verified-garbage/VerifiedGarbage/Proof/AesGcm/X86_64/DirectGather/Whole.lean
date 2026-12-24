module
public import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
public import VerifiedGarbage.Proof.AesGcm.X86_64.Crypt
public import VerifiedGarbage.Impl.AesGcm.X86_64.Fast
public import VerifiedGarbage.Impl.Scrub.X86_64.Fn
public import VerifiedGarbage.Impl.Gcm.X86_64.Flag
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Gcm.StreamTo

/-! Direct counter-mode call for the full blocks in one gather fragment. -/
@[expose] public section
set_option linter.unusedSimpArgs false
namespace VG.Proof.AesGcm.X86_64.DirectGather
open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64
open VG.Spec.Gcm (Block)
open VG.Proof.Gcm (Ctr)
variable {Ctx St W SP Q D : Addr} {R n : Nat} {s : State}

theorem ctrCallArgs {offset : Nat} (fits : 96 ≤ offset ∧ offset+2048 ≤ 2560) (L : Lay Ctx St W SP) (e : Env Ctx St W SP s)
    (q : DataOk St W SP s Q (16*n)) (d : DataW Ctx St W SP s D (16*n))
    (layout : Q = D ∨ (⟨Q,16*n⟩ : Region).Disjoint ⟨D,16*n⟩) (rounds : R = 10 ∨ R = 12 ∨ R = 14)
    (di : s.gpr .rdi = Ctx) (si : s.gpr .rsi = BitVec.ofNat 64 R)
    (dx : s.gpr .rdx = St+48#64) (cx : s.gpr .rcx = Q) (o : s.gpr .r11 = D)
    (nb : s.gpr .r8 = BitVec.ofNat 64 n) (scr : s.gpr .r9 = W+BitVec.ofNat 64 offset) :
    CtrToCall s Ctx (St+48#64) Q D (W+BitVec.ofNat 64 offset) R n := by
  have ks : Region.Sub ⟨Ctx,240⟩ ⟨Ctx,256⟩ := Region.sub_prefix (by decide)
  have cs : Region.Sub ⟨St+48#64,16⟩ ⟨St,80⟩ := Lay.stSub (by decide)
  have ws : Region.Sub ⟨W+BitVec.ofNat 64 offset,2048⟩ ⟨W,2560⟩ := Lay.wSub fits.2
  refine ⟨di, si, dx, cx, nb, scr, o, rounds, q.wrap, d.ok.wrap, (L.cs.sub_left ks).sub_right cs,
    d.ctx.sub_left ks, (L.cw'.sub_left ks).sub_right ws, (q.st.sub_right cs).symm,
    (d.ok.st.sub_right cs).symm, L.st_w (by decide) (.inr fits), layout,
    q.w.sub_right ws, d.ok.w.sub_right ws, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e.rsp]; exact L.kc.sub_right ks
  · rw [e.rsp]; exact L.ks.sub_right cs
  · rw [e.rsp]; exact q.stk
  · rw [e.rsp]; exact d.ok.stk
  · rw [e.rsp]; exact L.kw.sub_right ws
  · refine covers_cons ?_ (covers_cons q.rd (covers_cons (covers_left (e.perm.stC (by decide)))
      (covers_cons (covers_left d.wr) (covers_left (e.perm.wC fits.2)))))
    exact fun a m ⟨_, hr, hc⟩ => by
      simp only [List.mem_singleton] at hr
      subst hr
      exact e.perm.ctx a m ⟨_, List.mem_singleton_self _, by
        simp only [Region.Contains] at hc ⊢; omega⟩
  · exact covers_cons (e.perm.stC (by decide)) (covers_cons d.wr (e.perm.wC fits.2))

structure ArgsOut (Ctx St W SP Q D : Addr) (R n : Nat) (s t : State) : Prop where
  env : Env Ctx St W SP t
  src : t.gpr .rbx = Q + BitVec.ofNat 64 (16*(n/16))
  dst : t.gpr .r12 = D + BitVec.ofNat 64 (16*(n/16))
  left : t.gpr .rbp = BitVec.ofNat 64 (n%16)
  call : CtrToCall t Ctx (St+48#64) Q D (W+512#64) R (n/16)
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr

abbrev wholeTest : List Instr :=
  [.mov .r8 (.reg .rbp),.shift .shr .r8 4,.alu .test .r8 (.reg .r8)]

end VG.Proof.AesGcm.X86_64.DirectGather
