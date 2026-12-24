module

public import VerifiedGarbage.Proof.Framework.Contract
public import VerifiedGarbage.Proof.AesGcm.X86_64.BlocksContract
public import VerifiedGarbage.Proof.AesGcm.X86_64.Callee
public import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Full
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Stitch
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Full
meta import VerifiedGarbage.Proof.AesGcm.X86_64.FnCT
meta import VerifiedGarbage.Proof.AesGcm.X86_64.CTBase
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Blocks.Stitch
meta import VerifiedGarbage.Impl.AesGcm.X86_64.Blocks
meta import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
meta import VerifiedGarbage.TCB.X86_64.Isa
meta import VerifiedGarbage.TCB.X86_64.State
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Frame
import VerifiedGarbage.Proof.Framework.X86_64.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Gcm.Be64
meta import VerifiedGarbage.Impl.Gcm.X86_64
meta import VerifiedGarbage.Impl.Gcm.X86_64.Pclmul
meta import VerifiedGarbage.Proof.Aes.X86_64.Vaes.Rounds
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Cmp
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Fn
meta import VerifiedGarbage.Proof.AesGcm.X86_64.Loops
meta import VerifiedGarbage.Proof.Cmac.Frame
meta import VerifiedGarbage.Proof.Cmac.Spec
meta import VerifiedGarbage.Proof.Framework.AddrArith
meta import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.Framework.Range
meta import VerifiedGarbage.Proof.Framework.RegSetOrder
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.X86_64.Avx
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Framework.X86_64.Frame
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Masked
meta import VerifiedGarbage.Proof.Framework.X86_64.RelCT
meta import VerifiedGarbage.Proof.Framework.X86_64.Sse
meta import VerifiedGarbage.Proof.Gcm.Be64
meta import VerifiedGarbage.Proof.Gcm.Bits
meta import VerifiedGarbage.Proof.Gcm.Spec
import VerifiedGarbage.Proof.AesGcm.X86_64.Run

/-! ### `AesGcm.X86_64.Blocks.CT`, which this module and modules that import it used -/

section

/-!
# AES-GCM on whole blocks, x86-64: constant time

Untrusted: everything here is checked by Lean. Two runs from states with the
same public arguments go through the same pieces: each load of `scratch`
from the stack gives both the same pointer (`rel_r11`), after which the taint
analysis checks the piece from it and `rsp`; the interleaved loops are checked
from the arguments in their registers; the branch on the blocks left agrees
(`tailHead_ok`); and the calls get the same public arguments (`ctr_rel`,
`gh_rel`), from what correctness says of each run (`rel_wp`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Blocks

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Blocks
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (Block blockAt blocksAt ctr32)
open VG.Proof.Aes.X86_64 (Ctr32Impl)

/-- `scratch`, loaded from the stack into `r11`. -/
theorem loadR11_ok {s : State} (hr : InRegions (s.rd ++ s.wr) (s.gpr .rsp + BitVec.ofNat 64 8) 8) :
    WP isa (.block [.mov .r11 (.mem (at_ .rsp 8))]) s fun s' =>
      s'.gpr .r11 = s.mem.readW (s.gpr .rsp + BitVec.ofNat 64 8) 64 ∧ ∀ r, r ≠ .r11 → s'.gpr r = s.gpr r := by
  refine WP.of_runBlock ⟨_, by xrun [hr], ?_, ?_⟩
  · simp [gpr_setReg]
  · intro r a; simp [gpr_setReg, a]

theorem loadR11_check : ∃ hc, (taint.check (Taint.ofRegs [.rsp]) (.block [.mov .r11 (.mem (at_ .rsp 8))]) hc).isSome =
    true := ⟨_, by taint_decide⟩

/-- A block that first loads `scratch` into `r11`, from states that agree on
`rs` (with `rsp`) and hold the same pointer there, checked from `r11` and
`rs`. -/
theorem rel_r11 {P : State → State → Prop} {l₀ l : List Instr}
    (hl : l₀ = ([.mov .r11 (.mem (at_ .rsp 8))] : List Instr) ++ l) (rs rs' : List Reg) (hrs : .rsp ∈ rs)
    (hag : ∀ s₁ s₂, P s₁ s₂ → ∀ r ∈ rs, s₁.gpr r = s₂.gpr r)
    (hS : ∀ s₁ s₂, P s₁ s₂ → s₁.mem.readW (s₁.gpr .rsp + BitVec.ofNat 64 8) 64 =
      s₂.mem.readW (s₂.gpr .rsp + BitVec.ofNat 64 8) 64 ∧
      InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .rsp + BitVec.ofNat 64 8) 8 ∧
      InRegions (s₂.rd ++ s₂.wr) (s₂.gpr .rsp + BitVec.ofNat 64 8) 8)
    (hc : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: rs)) (.block l) hc).map fun τ' =>
      (RegSet.ofList rs').subset τ'.regs && (!false || τ'.flags)) = some true) :
    RelCT isa P (.block l₀) fun s₁ s₂ => ∀ r ∈ rs', s₁.gpr r = s₂.gpr r := by
  subst hl
  have l₁ := RelCT.wpDep (rel_taint (P := P) [.rsp] (fun s₁ s₂ h r hr => by
      simp only [List.mem_singleton] at hr; subst hr; exact hag _ _ h _ hrs) loadR11_check)
    (F := fun (σ s' : State) => s'.gpr .r11 = σ.mem.readW (σ.gpr .rsp + BitVec.ofNat 64 8) 64 ∧
      ∀ r, r ≠ .r11 → s'.gpr r = σ.gpr r)
    fun s₁ s₂ h => ⟨loadR11_ok (hS _ _ h).2.1, loadR11_ok (hS _ _ h).2.2⟩
  refine rel_block_split (RelCT.seq l₁ ((rel_regs (.r11 :: rs) rs' false (fun s₁ s₂ h r hr => ?_) hc).mono
    (fun _ _ h => h) fun _ _ h => h.1))
  obtain ⟨-, σ₁, σ₂, hσ, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ := h
  rcases List.mem_cons.mp hr with rfl | hr
  · rw [a₁, a₂]; exact (hS _ _ hσ).1
  · by_cases hx : r = .r11
    · subst hx; rw [a₁, a₂]; exact (hS _ _ hσ).1
    · rw [b₁ r hx, b₂ r hx]; exact hag _ _ hσ r hr

section
variable {M : CtxMode} {s : State} (hp : BP M s)
include hp

/-- `Ready` after `ctrCall`. -/
theorem ctrCallWith_ready (leaf : Prog isa)
    (ok : ∀ {t K C D W R n}, CtrCall t K C D W R n → WP isa leaf t (CtrPost t K C D W R n)) {q : Nat} {st : State} (h : Ready s q st) (hq : q < n s) :
    WP isa (.seq (.block ctrArgs) leaf) st (Ready s q) :=
  WP.seq (WP.mono (ctrArgs_ok hp h hq) fun st₂ ⟨hc, R₂, _, _⟩ => WP.mono (ok hc) fun st₃ g => by
    have f₃ := g.frame
    rw [R₂.rsp] at f₃
    exact R₂.frame f₃ (fun r hr => (apart_kR' hp (q := q) (by omega_using [hq])).ctr r hr) (fun r hr => (apart_a hp (q := q) (by omega_using [hq])).ctr r hr)
      (g.saved _ (by decide)) g.rd g.wr)

theorem ctrCall_ready (c : Ctr32Impl) {q : Nat} {st : State} (h : Ready s q st) (hq : q < n s) :
    WP isa (ctrCall ⟨c.callee.name, c.callee.code⟩) st (Ready s q) :=
  ctrCallWith_ready hp _ (ctr_call c) h hq

/-- `Ready` after `ghCall`. -/
theorem ghCall_ready (g : GhashImpl) {q : Nat} {st : State} (h : Ready s q st) (hq : q < n s) :
    WP isa (ghCall g.fn) st (Ready s q) :=
  WP.seq (WP.mono (ghArgs_ok hp h hq) fun st₂ ⟨hc, R₂, _, _⟩ => WP.mono (gh_call g hc) fun st₃ g' => by
    have f₃ := g'.frame
    rw [R₂.rsp] at f₃
    exact R₂.frame f₃ (fun r hr => (apart_kR' hp (q := q) (by omega_using [hq])).gh r hr) (fun r hr => (apart_a hp (q := q) (by omega_using [hq])).gh r hr)
      (g'.saved _ (by decide)) g'.rd g'.wr)

end

/-! ## Two runs -/

/-- What two entry states with the same public arguments share. -/
structure Pub (s₀ s₀' : State) : Prop where
  k : K s₀' = K s₀
  rsi : s₀'.gpr .rsi = s₀.gpr .rsi
  c : C s₀' = C s₀
  y : Y s₀' = Y s₀
  d : D s₀' = D s₀
  r9 : s₀'.gpr .r9 = s₀.gpr .r9
  sp : SP s₀' = SP s₀
  sc : S s₀' = S s₀

theorem Pub.of {s₀ s₀' : State} (h : Proof.AesGcm.blocksPub s₀ s₀') : Pub s₀ s₀' :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.symm⟩

theorem Pub.en {s₀ s₀' : State} (pb : Pub s₀ s₀') : n s₀' = n s₀ := by simp only [n, pb.r9]
theorem Pub.eR {s₀ s₀' : State} (pb : Pub s₀ s₀') : R s₀' = R s₀ := by simp only [R, pb.rsi]
theorem Pub.edq {s₀ s₀' : State} (pb : Pub s₀ s₀') (q : Nat) : dq s₀' q = dq s₀ q := by simp only [dq, pb.d]
theorem Pub.es5 {s₀ s₀' : State} (pb : Pub s₀ s₀') : S5 s₀' = S5 s₀ := by simp only [S5, pb.sc]

theorem tailHead_check : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rsp])
    (.block [.mov .r8 (.mem (at_ .r11 argN)), .alu .test .r8 (.reg .r8)]) hc).map fun τ' =>
      (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

/-- The registers of the arguments, which the entry keeps. -/
def args : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp]

theorem entry_check : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (.block entry.tail) hc).map fun τ' =>
    (RegSet.ofList (.r11 :: args)).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem rest_check : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rsp]) (.block rest.tail) hc).map fun τ' =>
    (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem cmp_check : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (.block [.alu .cmp .r9 (imm 16)]) hc).map
    fun τ' => (RegSet.ofList (.r11 :: args)).subset τ'.regs && (!false || τ'.flags)) = some true :=
  ⟨_, by taint_decide⟩

theorem cmp2_check : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (.block [.alu .cmp .r9 (imm 2)]) hc).map
    fun τ' => (RegSet.ofList (.r11 :: args)).subset τ'.regs && (!false || τ'.flags)) = some true :=
  ⟨_, by taint_decide⟩

theorem cmp5_check : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (.block [.alu .cmp .r9 (imm 5)]) hc).map
    fun τ' => (RegSet.ofList (.r11 :: args)).subset τ'.regs && (!false || τ'.flags)) = some true :=
  ⟨_, by taint_decide⟩

theorem test3_check : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (.block [.alu .test .r9 (imm 3)]) hc).map
    fun τ' => (RegSet.ofList (.r11 :: args)).subset τ'.regs && (!false || τ'.flags)) = some true :=
  ⟨_, by taint_decide⟩

theorem cmpMin_check (small4 : Bool) : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args))
    (.block [.alu .cmp .r9 (imm (smallMin small4))]) hc).map
    fun τ' => (RegSet.ofList (.r11 :: args)).subset τ'.regs && (!false || τ'.flags)) = some true := by
  cases small4
  · exact cmp2_check
  · exact cmp5_check

theorem nil_check : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (.block []) hc).map
    fun τ' => (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem ctrArgs_check : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rsp]) (.block ctrArgs.tail) hc).map fun τ' =>
    (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

theorem ghArgs_check : ∃ hc, ((taint.check (Taint.ofRegs [.r11, .rsp]) (.block ghArgs.tail) hc).map fun τ' =>
    (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true := ⟨_, by taint_decide⟩

section
variable {M : CtxMode} {s₀ s₀' : State} (hp : BP M s₀) (hp' : BP M s₀') (pb : Pub s₀ s₀')
include hp hp' pb

/-- Loading `scratch` from the stack, in two runs that are `Ready`. -/
theorem ready_hS {q q' : Nat} {s₁ s₂ : State} (h₁ : Ready s₀ q s₁) (h₂ : Ready s₀' q' s₂) :
    s₁.mem.readW (s₁.gpr .rsp + BitVec.ofNat 64 8) 64 = s₂.mem.readW (s₂.gpr .rsp + BitVec.ofNat 64 8) 64 ∧
      InRegions (s₁.rd ++ s₁.wr) (s₁.gpr .rsp + BitVec.ofNat 64 8) 8 ∧
      InRegions (s₂.rd ++ s₂.wr) (s₂.gpr .rsp + BitVec.ofNat 64 8) 8 := by
  refine ⟨by rw [h₁.rsp, h₂.rsp, h₁.arg, h₂.arg, pb.sc], ?_, ?_⟩
  · rw [h₁.rd, h₁.wr, h₁.rsp]; exact a_in hp
  · rw [h₂.rd, h₂.wr, h₂.rsp]; exact a_in hp'

omit hp hp' in
theorem ready_rsp {q q' : Nat} {s₁ s₂ : State} (h₁ : Ready s₀ q s₁) (h₂ : Ready s₀' q' s₂) :
    ∀ r ∈ [Reg.rsp], s₁.gpr r = s₂.gpr r := by
  intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [h₁.rsp, h₂.rsp, pb.sp]

/-- `ctrCall`, in two runs `Ready` for the same blocks left. -/
theorem ctrCallWith_rel (leaf : Prog isa)
    (ok : ∀ {t K C D W R n}, CtrCall t K C D W R n → WP isa leaf t (CtrPost t K C D W R n))
    (ct : ∀ {P : State → State → Prop}, (∀ a b, P a b → ∃ K C D W : Addr, ∃ R n : Nat,
      CtrCall a K C D W R n ∧ CtrCall b K C D W R n ∧ a.gpr .rsp = b.gpr .rsp) →
      RelCT isa P leaf fun _ _ => True) {q : Nat} (hq : q < n s₀) :
    RelCT isa (fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂) (.seq (.block ctrArgs) leaf)
      fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂ := by
  have hq' : q < n s₀' := by rw [pb.en]; exact hq
  have a := rel_wp (rel_r11 (l₀ := ctrArgs) (l := ctrArgs.tail) rfl (P := fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂) [.rsp] [.rsp]
      (by simp) (fun _ _ h => ready_rsp pb h.1 h.2) (fun _ _ h => ready_hS hp hp' pb h.1 h.2) ctrArgs_check)
    (fun _ _ h => h) (G₁ := fun st' => CtrCall st' (K s₀) (C s₀) (dq s₀ q) (S5 s₀) (R s₀) (n s₀ - q) ∧ Ready s₀ q st')
    (G₂ := fun st' => CtrCall st' (K s₀') (C s₀') (dq s₀' q) (S5 s₀') (R s₀') (n s₀' - q) ∧ Ready s₀' q st')
    (fun _ h => WP.mono (ctrArgs_ok hp h hq) fun _ h => ⟨h.1, h.2.1⟩)
    (fun _ h => WP.mono (ctrArgs_ok hp' h hq') fun _ h => ⟨h.1, h.2.1⟩)
  refine (rel_wp (RelCT.seq a (ct fun s₁ s₂ h => ?_)) (fun _ _ h => h) (fun _ h => ctrCallWith_ready hp leaf ok h hq)
    (fun _ h => ctrCallWith_ready hp' leaf ok h hq')).mono (fun _ _ h => h) fun _ _ h => h.2
  obtain ⟨hr, ⟨c₁, -⟩, ⟨c₂, -⟩⟩ := h
  rw [pb.k, pb.c, pb.edq, pb.es5, pb.eR, pb.en] at c₂
  exact ⟨_, _, _, _, _, _, c₁, c₂, hr _ (List.mem_singleton_self _)⟩

theorem ctrCall_rel (c : Ctr32Impl) {q : Nat} (hq : q < n s₀) :
    RelCT isa (fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂) (ctrCall ⟨c.callee.name, c.callee.code⟩)
      fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂ :=
  ctrCallWith_rel hp hp' pb _ (ctr_call c) (ctr_rel c) hq

/-- `ghCall`, in two runs `Ready` for the same blocks left. -/
theorem ghCall_rel (g : GhashImpl) {q : Nat} (hq : q < n s₀) :
    RelCT isa (fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂) (ghCall g.fn)
      fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂ := by
  have hq' : q < n s₀' := by rw [pb.en]; exact hq
  have a := rel_wp (rel_r11 (l₀ := ghArgs) (l := ghArgs.tail) rfl (P := fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂) [.rsp] [.rsp]
      (by simp) (fun _ _ h => ready_rsp pb h.1 h.2) (fun _ _ h => ready_hS hp hp' pb h.1 h.2) ghArgs_check)
    (fun _ _ h => h) (G₁ := fun st' => GhCall st' (K s₀ + BitVec.ofNat 64 240) (Y s₀) (dq s₀ q) (S5 s₀) (n s₀ - q) ∧ Ready s₀ q st')
    (G₂ := fun st' => GhCall st' (K s₀' + BitVec.ofNat 64 240) (Y s₀') (dq s₀' q) (S5 s₀') (n s₀' - q) ∧
      Ready s₀' q st')
    (fun _ h => WP.mono (ghArgs_ok hp h hq) fun _ h => ⟨h.1, h.2.1⟩)
    (fun _ h => WP.mono (ghArgs_ok hp' h hq') fun _ h => ⟨h.1, h.2.1⟩)
  refine (rel_wp (RelCT.seq a (gh_rel g fun s₁ s₂ h => ?_)) (fun _ _ h => h) (fun _ h => ghCall_ready hp g h hq)
    (fun _ h => ghCall_ready hp' g h hq')).mono (fun _ _ h => h) fun _ _ h => h.2
  obtain ⟨hr, ⟨c₁, -⟩, ⟨c₂, -⟩⟩ := h
  rw [pb.k, pb.y, pb.edq, pb.es5, pb.en] at c₂
  exact ⟨_, _, _, _, _, c₁, c₂, hr _ (List.mem_singleton_self _)⟩

/-- `tail`, from two runs at the same point. -/
theorem tail_rel {first second : Prog isa}
    (h₁ : ∀ q, q < n s₀ → RelCT isa (fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂) first
      fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂)
    (h₂ : ∀ q, q < n s₀ → RelCT isa (fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂) second
      fun s₁ s₂ => Ready s₀ q s₁ ∧ Ready s₀' q s₂)
    {q : Nat} {ys ys' : List Block} :
    RelCT isa (fun s₁ s₂ => Mid s₀ q q ys s₁ ∧ Mid s₀' q q ys' s₂) (tail first second) fun _ _ => True := by
  have a := rel_wp (rel_r11 (l₀ := [.mov .r11 (.mem (at_ .rsp 8)), .mov .r8 (.mem (at_ .r11 argN)),
      .alu .test .r8 (.reg .r8)]) (l := [.mov .r8 (.mem (at_ .r11 argN)), .alu .test .r8 (.reg .r8)]) rfl
      (P := fun s₁ s₂ => Mid s₀ q q ys s₁ ∧ Mid s₀' q q ys' s₂) [.rsp] [.rsp] (by simp)
      (fun _ _ h => ready_rsp pb (h.1.ready hp) (h.2.ready hp'))
      (fun _ _ h => ready_hS hp hp' pb (h.1.ready hp) (h.2.ready hp')) tailHead_check)
    (fun _ _ h => h) (fun _ h => tailHead_ok hp h) (fun _ h => tailHead_ok hp' h)
  refine RelCT.seq a (rel_ite_e (fun _ _ h => by rw [h.2.1.2, h.2.2.2, pb.en]) ?_ ?_)
  · exact (rel_taint [] (fun _ _ _ r hr => by cases hr) ⟨_, by taint_decide⟩).mono (fun _ _ h => h) fun _ _ h => h
  · by_cases hlt : q < n s₀
    · exact (RelCT.seq (h₁ q hlt) (h₂ q hlt)).mono (fun _ _ h => ⟨h.1.2.1.1.ready hp, h.1.2.2.1.ready hp'⟩)
        fun _ _ _ => trivial
    · intro s₁ s₂ _ _ _ _ h
      have e := h.1.2.1.2
      rw [h.2] at e
      simp only [Option.some.injEq, Bool.false_eq, decide_eq_false_iff_not] at e
      exact absurd (by omega_using [hlt]) e

/-- What the entry leaves. -/
def EntryPost (s₀ s₁ : State) : Prop :=
  s₁.gpr .r11 = S s₀ ∧ (∀ r, r ≠ .r11 → s₁.gpr r = s₀.gpr r) ∧ Kept s₀ 0 s₁.mem ∧ Frame [kR' s₀] s₀.mem s₁.mem ∧
    s₁.rd = s₀.rd ∧ s₁.wr = s₀.wr

/-- The entry, in two runs. -/
theorem entry_rel : RelCT isa (fun s₁ s₂ => s₁ = s₀ ∧ s₂ = s₀') (.block entry) fun s₁ s₂ =>
    (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ EntryPost s₀ s₁ ∧ EntryPost s₀' s₂ := by
  have ea : ∀ r ∈ args, s₀.gpr r = s₀'.gpr r := by
    intro r hr
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [pb.k.symm, pb.rsi.symm, pb.c.symm, pb.y.symm, pb.d.symm, pb.r9.symm, pb.sp.symm]
  refine rel_wp (rel_r11 (l₀ := entry) (l := entry.tail) rfl args (.r11 :: args) (by simp [args])
    (fun _ _ h => by obtain ⟨rfl, rfl⟩ := h; exact ea) (fun _ _ h => by
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by rw [arg_eq, arg_eq, pb.sc], a_in hp, a_in hp'⟩) entry_check)
    (fun _ _ h => h) (fun s h => by subst h; exact entry_ok hp) (fun s h => by subst h; exact entry_ok hp')

/-- The interleaved part (or nothing) and `rest`, in two runs. -/
theorem part_rel (aligned : Bool) (piece : Option (Prog isa)) {ys : State → Nat → List Block}
    (hys : ∀ s, ys s 0 = [])
    (hc : ∀ p, piece = some p → ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (stitchPart p aligned) hc).map
      fun τ' => (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true)
    (hw : ∀ p, piece = some p → ∀ {s : State}, BP M s → ∀ {s₁ : State}, EntryPost s s₁ →
      WP isa (stitchPart p aligned) s₁ (Mid s (n s - n s % 16) 0 (ys s (n s - n s % 16)))) :
    RelCT isa (fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ EntryPost s₀ s₁ ∧ EntryPost s₀' s₂)
      (head piece aligned)
      fun s₁ s₂ => ∃ q, Mid s₀ q q (ys s₀ q) s₁ ∧ Mid s₀' q q (ys s₀' q) s₂ := by
  cases piece with
  | none =>
    refine ((rel_regs (.r11 :: args) [.rsp] false (fun _ _ h => h.1) nil_check).wp
      (F₁ := Mid s₀ 0 0 (ys s₀ 0)) (F₂ := Mid s₀' 0 0 (ys s₀' 0)) fun s₁ s₂ h => ⟨WP.block_nil ?_,
        WP.block_nil ?_⟩).mono (fun _ _ h => h) fun _ _ h => ⟨0, h.2.1, h.2.2⟩
    · obtain ⟨-, ⟨-, b, c, d, e, f⟩, -⟩ := h; rw [hys]; exact mid_entry hp b c d e f
    · obtain ⟨-, -, ⟨-, b, c, d, e, f⟩⟩ := h; rw [hys]; exact mid_entry hp' b c d e f
  | some p =>
    have a := rel_wp (P := fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ EntryPost s₀ s₁ ∧
        EntryPost s₀' s₂) (rel_regs (.r11 :: args) [.rsp] false (fun _ _ h => h.1) (hc p rfl)) (fun _ _ h => h.2)
      (fun _ h => hw p rfl hp h) (fun _ h => hw p rfl hp' h)
    have b := rel_wp (rel_r11 (l₀ := rest) (l := rest.tail) rfl
      (P := fun s₁ s₂ => (∀ r ∈ [Reg.rsp], s₁.gpr r = s₂.gpr r) ∧
        Mid s₀ (n s₀ - n s₀ % 16) 0 (ys s₀ (n s₀ - n s₀ % 16)) s₁ ∧
        Mid s₀' (n s₀' - n s₀' % 16) 0 (ys s₀' (n s₀' - n s₀' % 16)) s₂) [.rsp] [.rsp] (by simp)
      (fun _ _ h => h.1) (fun _ _ h => ready_hS hp hp' pb (h.2.1.ready hp) (h.2.2.ready hp')) rest_check)
      (fun _ _ h => h.2) (fun _ h => rest_ok hp rfl h) (fun _ h => rest_ok hp' rfl h)
    refine (RelCT.seq (a.mono (fun _ _ h => h) fun _ _ h => ⟨h.1.1, h.2⟩) b).mono (fun _ _ h => h)
      fun _ _ h => ⟨n s₀ - n s₀ % 16, h.2.1, ?_⟩
    rw [← pb.en]; exact h.2.2

/-- With a `piece` that takes all the blocks (from 2 on if `small`): the
comparison, then `piece`, or `rest` and the calls, in two runs. -/
theorem fullBody_rel (aligned small small4 dec : Bool) (p first second : Prog isa) (pS : Option (Prog isa))
    {ys : State → Nat → List Block}
    (hys : ∀ s, ys s 0 = [])
    (hc : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (stitchPart p aligned true) hc).map
      fun τ' => (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true)
    (hcS : ∃ hc, ((taint.check (Taint.ofRegs (.r11 :: args)) (stitchPart (pS.getD p) aligned true) hc).map
      fun τ' => (RegSet.ofList [Reg.rsp]).subset τ'.regs && (!false || τ'.flags)) = some true)
    (htail : RelCT isa (fun s₁ s₂ => Mid s₀ 0 0 (ys s₀ 0) s₁ ∧ Mid s₀' 0 0 (ys s₀' 0) s₂) (tail first second)
      fun _ _ => True) :
    RelCT isa (fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ EntryPost s₀ s₁ ∧ EntryPost s₀' s₂)
      (fullBody p first second aligned small small4 pS dec) fun _ _ => True := by
  have keep : ∀ {s s₁ s₂ : State}, EntryPost s s₁ → s₂.gpr = s₁.gpr → s₂.mem = s₁.mem → s₂.rd = s₁.rd →
      s₂.wr = s₁.wr → EntryPost s s₂ := fun ⟨h11, hg, hk, hf, hrd, hwr⟩ g₂ m₂ rd₂ wr₂ =>
    ⟨by rw [g₂]; exact h11, fun r h => by rw [g₂]; exact hg r h, by rw [m₂]; exact hk, by rw [m₂]; exact hf,
      rd₂.trans hrd, wr₂.trans hwr⟩
  have post : ∀ {s : State}, BP M s → ∀ {s₁ : State}, EntryPost s s₁ →
      WP isa (.block [.alu .cmp .r9 (imm 16)]) s₁ fun s₂ => EntryPost s s₂ ∧ s₂.cf = some (decide (n s < 16)) :=
    fun {s} _ {s₁} h => WP.mono (cmp16_ok (s := s) (h.2.1 _ (by decide)))
      fun s₂ ⟨g₂, m₂, rd₂, wr₂, cf₂⟩ => ⟨keep h g₂ m₂ rd₂ wr₂, cf₂⟩
  have postT : ∀ {s : State}, BP M s → ∀ {s₁ : State}, EntryPost s s₁ →
      WP isa (.block [.alu .cmp .r9 (imm (smallMin small4))]) s₁ fun s₂ =>
        EntryPost s s₂ ∧ s₂.cf = some (decide (n s < smallMin small4)) :=
    fun {s} _ {s₁} h => WP.mono (cmpMin_ok (s := s) small4 (h.2.1 _ (by decide)))
      fun s₂ ⟨g₂, m₂, rd₂, wr₂, cf₂⟩ => ⟨keep h g₂ m₂ rd₂ wr₂, cf₂⟩
  have post8 : ∀ {s : State}, BP M s → ∀ {s₁ : State}, EntryPost s s₁ →
      WP isa (.block [.alu .test .r9 (imm 3)]) s₁ fun s₂ => EntryPost s s₂ ∧ s₂.zf = some (decide (n s % 4 = 0)) :=
    fun {s} _ {s₁} h => WP.mono (test3_ok (s := s) (h.2.1 _ (by decide)))
      fun s₂ ⟨g₂, m₂, rd₂, wr₂, zf₂⟩ => ⟨keep h g₂ m₂ rd₂ wr₂, zf₂⟩
  have a := rel_wp (P := fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ EntryPost s₀ s₁ ∧
      EntryPost s₀' s₂) (rel_regs (.r11 :: args) (.r11 :: args) false (fun _ _ h => h.1) cmp_check) (fun _ _ h => h.2)
    (fun _ h => post hp h) (fun _ h => post hp' h)
  -- Fewer than 16 blocks: `rest`, then the calls.
  have lt : RelCT isa (fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ n s₀ < 16 ∧ EntryPost s₀ s₁ ∧
      EntryPost s₀' s₂) (.seq (.block rest) (tail first second)) fun _ _ => True := by
    have b := rel_wp (rel_r11 (l₀ := rest) (l := rest.tail) rfl
      (P := fun s₁ s₂ => (∀ r ∈ [Reg.rsp], s₁.gpr r = s₂.gpr r) ∧ n s₀ < 16 ∧
        Mid s₀ 0 0 (ys s₀ 0) s₁ ∧ Mid s₀' 0 0 (ys s₀' 0) s₂) [.rsp] [.rsp] (by simp) (fun _ _ h => h.1)
      (fun _ _ h => ready_hS hp hp' pb (h.2.2.1.ready hp) (h.2.2.2.ready hp')) rest_check)
      (F₁ := fun t => n s₀ < 16 ∧ Mid s₀ 0 0 (ys s₀ 0) t) (F₂ := fun t => n s₀' < 16 ∧ Mid s₀' 0 0 (ys s₀' 0) t)
      (fun _ _ h => ⟨⟨h.2.1, h.2.2.1⟩, by rw [pb.en]; exact h.2.1, h.2.2.2⟩)
      (fun _ h => rest_ok hp (by have := h.1; omega_using [this]) h.2) (fun _ h => rest_ok hp' (by have := h.1; omega_using [this]) h.2)
    refine (RelCT.seq b (htail.mono (fun _ _ h => ⟨h.2.1, h.2.2⟩) fun _ _ h => h)).mono (fun s₁ s₂ h => ?_)
      fun _ _ h => h
    obtain ⟨hr, h16, ⟨-, b₁, c₁, d₁, e₁, f₁⟩, ⟨-, b₂, c₂, d₂, e₂, f₂⟩⟩ := h
    refine ⟨fun r hr' => hr r (by simp only [List.mem_singleton] at hr'; subst hr'; simp [args]), h16, ?_, ?_⟩
    · rw [hys]; exact mid_entry hp b₁ c₁ d₁ e₁ f₁
    · rw [hys]; exact mid_entry hp' b₂ c₂ d₂ e₂ f₂
  -- `piece` takes them all.
  have pc : RelCT isa (fun s₁ s₂ => ∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) (stitchPart p aligned true)
      fun _ _ => True := (rel_regs (.r11 :: args) [.rsp] false (fun _ _ h => h) hc).mono (fun _ _ h => h)
    fun _ _ _ => trivial
  have pcS : RelCT isa (fun s₁ s₂ => ∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) (stitchPart (pS.getD p) aligned true)
      fun _ _ => True := (rel_regs (.r11 :: args) [.rsp] false (fun _ _ h => h) hcS).mono (fun _ _ h => h)
    fun _ _ _ => trivial
  -- From `smallMin small4` blocks on: `pieceS`, or, with `skip4`, the calls on a multiple of 4.
  have sp : RelCT isa (fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ n s₀ < 16 ∧ EntryPost s₀ s₁ ∧
      EntryPost s₀' s₂) (smallPart (pS.getD p) (.seq (.block rest) (tail first second)) aligned (skip4 small4 dec))
      fun _ _ => True := by
    cases hsk : skip4 small4 dec <;> simp only [smallPart, hsk, Bool.false_eq_true, ↓reduceIte]
    · exact pcS.mono (fun _ _ h => h.1) fun _ _ h => h
    · have d := rel_wp (P := fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ n s₀ < 16 ∧
          EntryPost s₀ s₁ ∧ EntryPost s₀' s₂)
        (rel_regs (.r11 :: args) (.r11 :: args) false (fun _ _ h => h.1) test3_check)
        (F₁ := fun t => n s₀ < 16 ∧ EntryPost s₀ t) (F₂ := EntryPost s₀')
        (G₁ := fun t => n s₀ < 16 ∧ EntryPost s₀ t ∧ t.zf = some (decide (n s₀ % 4 = 0)))
        (fun _ _ h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩)
        (fun _ h => WP.mono (post8 hp h.2) fun _ h' => ⟨h.1, h'⟩) (fun _ h => post8 hp' h)
      exact RelCT.seq d (RelCT.ite (fun s₁ s₂ h => by simp only [isa, eval, h.2.1.2.2, h.2.2.2, pb.en])
        (lt.mono (fun _ _ h => ⟨h.1.1.1, h.1.2.1.1, h.1.2.1.2.1, h.1.2.2.1⟩) fun _ _ h => h)
        (pcS.mono (fun _ _ h => h.1.1.1) fun _ _ h => h))
  refine RelCT.seq a (RelCT.ite (fun s₁ s₂ h => by
    simp only [isa, eval, h.2.1.2, h.2.2.2, pb.en]) ?_ (pc.mono (fun _ _ h => h.1.1.1) fun _ _ h => h))
  have h16 : ∀ {s₁ : State}, s₁.cf = some (decide (n s₀ < 16)) → isa.eval .b s₁ = some true → n s₀ < 16 :=
    fun cf₁ ht => by simp only [isa, eval, cf₁, Option.some.injEq, decide_eq_true_eq] at ht; exact ht
  cases small with
  | false => exact lt.mono (fun _ _ h => ⟨h.1.1.1, h16 h.1.2.1.2 h.2, h.1.2.1.1, h.1.2.2.1⟩) fun _ _ h => h
  | true =>
    have c := rel_wp (P := fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ n s₀ < 16 ∧
        EntryPost s₀ s₁ ∧ EntryPost s₀' s₂)
      (rel_regs (.r11 :: args) (.r11 :: args) false (fun _ _ h => h.1) (cmpMin_check small4))
      (F₁ := fun t => n s₀ < 16 ∧ EntryPost s₀ t) (F₂ := EntryPost s₀')
      (G₁ := fun t => n s₀ < 16 ∧ EntryPost s₀ t ∧ t.cf = some (decide (n s₀ < smallMin small4)))
      (fun _ _ h => ⟨⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩)
      (fun _ h => WP.mono (postT hp h.2) fun _ h' => ⟨h.1, h'⟩) (fun _ h => postT hp' h)
    refine (RelCT.seq c (RelCT.ite (fun s₁ s₂ h => by
      simp only [isa, eval, h.2.1.2.2, h.2.2.2, pb.en])
        (lt.mono (fun _ _ h => ⟨h.1.1.1, h.1.2.1.1, h.1.2.1.2.1, h.1.2.2.1⟩) fun _ _ h => h)
        (sp.mono (fun _ _ h => ⟨h.1.1.1, h.1.2.1.1, h.1.2.1.2.1, h.1.2.2.1⟩) fun _ _ h => h))).mono
      (fun _ _ h => ⟨h.1.1.1, h16 h.1.2.1.2 h.2, h.1.2.1.1, h.1.2.2.1⟩) fun _ _ h => h

end

theorem encrypt_ct (v : GcmImpl) {M : CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned)) :
    ConstantTime isa (Proof.AesGcm.encryptBlocksX86_64M M).pre Proof.AesGcm.blocksPub
      (encrypt v.callees.ctr v.callees.gh (st.map (·.enc)) aligned (encFull st) (encSmall st) (encSmall4 st) (st.map (·.encS))) := by
  refine ct_of_rel fun s₀ s₀' h h' hq => ?_
  have hp := BP.ofM h
  have hp' := BP.ofM h'
  have pb := Pub.of hq
  have tl : ∀ q ys ys', RelCT isa (fun s₁ s₂ => Mid s₀ q q ys s₁ ∧ Mid s₀' q q ys' s₂) (tail (ctrCall v.callees.ctr) (ghCall v.callees.gh))
      fun _ _ => True := fun _ _ _ => tail_rel hp hp' pb (fun q hq => ctrCall_rel hp hp' pb v.ctr hq) (fun q hq => ghCall_rel hp hp' pb v.gh hq)
  refine RelCT.seq (entry_rel hp hp' pb) ?_
  -- The first blocks by the loops (none, `16 ⌊n / 16⌋` or all), then the rest by the calls.
  have part : ∀ (pc : Option (Prog isa)), RelCT isa (fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧
      EntryPost s₀ s₁ ∧ EntryPost s₀' s₂) (head pc aligned) (fun s₁ s₂ => ∃ q,
        Mid s₀ q q (ctr32 (ciph s₀) (cb s₀) (blocksAt s₀.mem (D s₀) q)) s₁ ∧
          Mid s₀' q q (ctr32 (ciph s₀') (cb s₀') (blocksAt s₀'.mem (D s₀') q)) s₂) →
      RelCT isa (fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ EntryPost s₀ s₁ ∧ EntryPost s₀' s₂)
        (.seq (head pc aligned) (tail _ _)) fun _ _ => True := fun _ hh =>
    RelCT.seq hh fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨q, M₁, M₂⟩ e₁ e₂ => tl q _ _ _ _ _ _ _ _ ⟨M₁, M₂⟩ e₁ e₂
  rcases st with _ | ⟨enc, dec, full, fullD, small, smallD, small4, encS, decS, ok, okS, encP, decP, encPS, decPS⟩
  · exact part none (part_rel hp hp' pb aligned none (ys := fun s q => ctr32 (ciph s) (cb s) (blocksAt s.mem (D s) q))
      (fun _ => rfl) (fun _ e => by cases e) fun _ e => by cases e)
  · cases full with
    | false =>
      exact part (some enc) (part_rel hp hp' pb aligned (some enc) (ys := fun s q => ctr32 (ciph s) (cb s) (blocksAt s.mem (D s) q))
        (fun _ => rfl) (fun _ e => by cases e; exact encP.ct)
        fun _ e {_} hp {_} h => by
          cases e
          obtain ⟨a, b, c, d, e, f⟩ := h; exact stitchE_ok hp ok a b c d e f)
    | true =>
      exact fullBody_rel hp hp' pb aligned small small4 false enc _ _ (some encS) (ys := fun s q => ctr32 (ciph s) (cb s) (blocksAt s.mem (D s) q)) (fun _ => rfl) encP.ct encPS.ct
        (tl 0 _ _)

theorem decrypt_ct (v : GcmImpl) {M : CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned)) :
    ConstantTime isa (Proof.AesGcm.decryptBlocksX86_64M M).pre Proof.AesGcm.blocksPub
      (decrypt v.callees.ctr v.callees.gh (st.map (·.dec)) aligned (decFull st) (decSmall st) (decSmall4 st) (st.map (·.decS))) := by
  refine ct_of_rel fun s₀ s₀' h h' hq => ?_
  have hp := BP.ofM h
  have hp' := BP.ofM h'
  have pb := Pub.of hq
  have tl : ∀ q ys ys', RelCT isa (fun s₁ s₂ => Mid s₀ q q ys s₁ ∧ Mid s₀' q q ys' s₂) (tail (ghCall v.callees.gh) (ctrCall v.callees.ctr))
      fun _ _ => True := fun _ _ _ => tail_rel hp hp' pb (fun q hq => ghCall_rel hp hp' pb v.gh hq) (fun q hq => ctrCall_rel hp hp' pb v.ctr hq)
  refine RelCT.seq (entry_rel hp hp' pb) ?_
  -- The first blocks by the loops (none, `16 ⌊n / 16⌋` or all), then the rest by the calls.
  have part : ∀ (pc : Option (Prog isa)), RelCT isa (fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧
      EntryPost s₀ s₁ ∧ EntryPost s₀' s₂) (head pc aligned) (fun s₁ s₂ => ∃ q,
        Mid s₀ q q (blocksAt s₀.mem (D s₀) q) s₁ ∧ Mid s₀' q q (blocksAt s₀'.mem (D s₀') q) s₂) →
      RelCT isa (fun s₁ s₂ => (∀ r ∈ .r11 :: args, s₁.gpr r = s₂.gpr r) ∧ EntryPost s₀ s₁ ∧ EntryPost s₀' s₂)
        (.seq (head pc aligned) (tail _ _)) fun _ _ => True := fun _ hh =>
    RelCT.seq hh fun s₁ s₂ t₁ t₂ s₁' s₂' ⟨q, M₁, M₂⟩ e₁ e₂ => tl q _ _ _ _ _ _ _ _ ⟨M₁, M₂⟩ e₁ e₂
  rcases st with _ | ⟨enc, dec, full, fullD, small, smallD, small4, encS, decS, ok, okS, encP, decP, encPS, decPS⟩
  · exact part none (part_rel hp hp' pb aligned none (ys := fun s q => blocksAt s.mem (D s) q)
      (fun _ => rfl) (fun _ e => by cases e) fun _ e => by cases e)
  · cases fullD with
    | false =>
      exact part (some dec) (part_rel hp hp' pb aligned (some dec) (ys := fun s q => blocksAt s.mem (D s) q)
        (fun _ => rfl) (fun _ e => by cases e; exact decP.ct)
        fun _ e {_} hp {_} h => by
          cases e
          obtain ⟨a, b, c, d, e, f⟩ := h; exact stitchD_ok hp ok a b c d e f)
    | true =>
      exact fullBody_rel hp hp' pb aligned smallD small4 true dec _ _ (some decS) (ys := fun s q => blocksAt s.mem (D s) q) (fun _ => rfl) decP.ct decPS.ct
        (tl 0 _ _)

end VG.Proof.AesGcm.X86_64.Blocks

end

end

/-! ### `AesGcm.X86_64.Blocks.Fn`, which only this module used -/

section

/-!
# AES-GCM on whole blocks, x86-64: correctness

Untrusted: everything here is checked by Lean. The entry, the first
`16 ⌊n / 16⌋` blocks in one pass (with `stitch`), and the rest
(`encrypt_wp`, `decrypt_wp`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Blocks

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.Impl.AesGcm.X86_64.Blocks
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

section
variable {M : CtxMode} {s : State} (hp : BP M s)
include hp

/-- With nothing left, `Mid` is the end, when encrypting. -/
theorem encDone_of {q k : Nat} {st : State} (M : Mid s q k (ctr32 (ciph s) (cb s) (blocksAt s.mem (D s) q)) st)
    (h0 : n s - q = 0) : EncDone s st := by
  have hq : q = n s := by have := M.q_le; omega_using [h0, this]
  subst hq
  exact ⟨⟨M.saved, keep_r hp M.frame⟩, M.data, M.ctr, M.y⟩

/-- With nothing left, `Mid` is the end, when decrypting. -/
theorem decDone_of {q k : Nat} {st : State} (M : Mid s q k (blocksAt s.mem (D s) q) st) (h0 : n s - q = 0) :
    DecDone s st := by
  have hq : q = n s := by have := M.q_le; omega_using [h0, this]
  subst hq
  exact ⟨⟨M.saved, keep_r hp M.frame⟩, M.data, M.ctr, M.y⟩

end

theorem encrypt_wp (v : GcmImpl) {M : CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned)) {s : State}
    (hpre : Proof.AesGcm.blocksPreM M s) :
    WP isa (encrypt v.callees.ctr v.callees.gh (st.map (·.enc)) aligned (encFull st) (encSmall st) (encSmall4 st) (st.map (·.encS))) s (EncDone s) := by
  have hp := BP.ofM hpre
  refine WP.seq (WP.mono (entry_ok hp) fun s₁ ⟨h11, hg, hk, hf, hrd, hwr⟩ => ?_)
  have tl : ∀ q st, Mid s q q (ctr32 (ciph s) (cb s) (blocksAt s.mem (D s) q)) st →
      WP isa (tail (ctrCall v.callees.ctr) (ghCall v.callees.gh)) st (EncDone s) := fun q st M =>
    tail_calls hp _ _ M (fun _ M' h0 => encDone_of hp M' h0) fun _ M' hlt => encCalls_ok hp v M' hlt
  cases st with
  | none => exact WP.seq (WP.block_nil (tl 0 s₁ (mid_entry hp hg hk hf hrd hwr)))
  | some p =>
    rcases p with ⟨enc, dec, full, fullD, small, smallD, small4, encS, decS, ok, okS, encP, decP, encPS, decPS⟩
    cases full with
    | false => exact WP.seq (WP.seq (WP.mono (stitchE_ok hp ok h11 hg hk hf hrd hwr) fun st M =>
        WP.mono (rest_ok hp rfl M) fun st' M' => tl _ st' M'))
    | true =>
      exact fullBody_ok hp (aligned := aligned) (small := small) (small4 := small4) (pieceS := some encS) (fun _ h => ok.1 _ h (Nat.mod_one _))
        (fun _ h hl => okS.1 _ h hl)
        (fun _ _ h9 ga gc g11 rd₃ wr₃ hk₃ hf₃ hP =>
          encDone_of hp (stitchEFull_ok hp h9 ga gc g11 rd₃ wr₃ hk₃ hf₃ hP) (Nat.sub_self _))
        (fun h16 _ M => WP.seq (WP.mono (rest_ok hp (by omega_using [h16]) M) fun st' M' => tl _ st' M'))
        h11 hg hk hf hrd hwr

/-- The non-interleaved whole-block seal uses the two-pointer CTR at equal addresses. -/
theorem encryptSeparateWP (v : GcmImpl) {M : CtxMode} {s : State} (pre : Proof.AesGcm.blocksPreM M s) :
    WP isa (encryptSeparate ⟨v.ctr.ctrTo.callee.name, v.ctr.ctrTo.callee.code⟩ v.gh.fn) s (EncDone s) := by
  have hp := BP.ofM pre
  refine WP.seq (WP.mono (entry_ok hp) fun t ⟨_, hg, hk, hf, hrd, hwr⟩ => WP.seq (WP.block_nil ?_))
  exact tail_calls hp _ _ (mid_entry hp hg hk hf hrd hwr)
    (fun _ mid zero => encDone_of hp mid zero) (fun _ mid lt => encCalls_with hp v _ (ctrAlias_call v.ctr) mid lt)

/-- The shared leaf and its equal-pointer setup preserve the whole-block timing contract. -/
theorem encryptSeparateCT (v : GcmImpl) {M : CtxMode} :
    ConstantTime isa (Proof.AesGcm.encryptBlocksX86_64M M).pre Proof.AesGcm.blocksPub
      (encryptSeparate ⟨v.ctr.ctrTo.callee.name, v.ctr.ctrTo.callee.code⟩ v.gh.fn) := by
  refine ct_of_rel fun s₀ s₀' h h' hq => ?_
  have hp := BP.ofM h
  have hp' := BP.ofM h'
  have pb := Pub.of hq
  refine RelCT.seq (entry_rel hp hp' pb) ?_
  refine RelCT.seq (part_rel hp hp' pb false none (ys := fun s q => ctr32 (ciph s) (cb s) (blocksAt s.mem (D s) q))
      (fun _ => rfl) (fun _ e => by cases e) fun _ e {_} _ {_} _ => by cases e) ?_
  intro a b ta tb au bu ⟨q, ma, mb⟩ ea eb
  exact tail_rel hp hp' pb (fun q hq => ctrCallWith_rel hp hp' pb _ (ctrAlias_call v.ctr) (ctrAlias_rel v.ctr) hq)
      (fun q hq => ghCall_rel hp hp' pb v.gh hq) _ _ _ _ _ _ ⟨ma,mb⟩ ea eb

theorem decrypt_wp (v : GcmImpl) {M : CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned)) {s : State}
    (hpre : Proof.AesGcm.blocksPreM M s) :
    WP isa (decrypt v.callees.ctr v.callees.gh (st.map (·.dec)) aligned (decFull st) (decSmall st) (decSmall4 st) (st.map (·.decS))) s (DecDone s) := by
  have hp := BP.ofM hpre
  refine WP.seq (WP.mono (entry_ok hp) fun s₁ ⟨h11, hg, hk, hf, hrd, hwr⟩ => ?_)
  have tl : ∀ q st, Mid s q q (blocksAt s.mem (D s) q) st →
      WP isa (tail (ghCall v.callees.gh) (ctrCall v.callees.ctr)) st (DecDone s) := fun q st M =>
    tail_calls hp _ _ M (fun _ M' h0 => decDone_of hp M' h0) fun _ M' hlt => decCalls_ok hp v M' hlt
  cases st with
  | none => exact WP.seq (WP.block_nil (tl 0 s₁ (mid_entry hp hg hk hf hrd hwr)))
  | some p =>
    rcases p with ⟨enc, dec, full, fullD, small, smallD, small4, encS, decS, ok, okS, encP, decP, encPS, decPS⟩
    cases fullD with
    | false => exact WP.seq (WP.seq (WP.mono (stitchD_ok hp ok h11 hg hk hf hrd hwr) fun st M =>
        WP.mono (rest_ok hp rfl M) fun st' M' => tl _ st' M'))
    | true =>
      exact fullBody_ok hp (aligned := aligned) (small := smallD) (small4 := small4) (pieceS := some decS) (dec := true) (fun _ h => ok.2 _ h (Nat.mod_one _))
        (fun _ h hl => okS.2 _ h hl)
        (fun _ _ h9 ga gc g11 rd₃ wr₃ hk₃ hf₃ hP =>
          decDone_of hp (stitchDFull_ok hp h9 ga gc g11 rd₃ wr₃ hk₃ hf₃ hP) (Nat.sub_self _))
        (fun h16 _ M => WP.seq (WP.mono (rest_ok hp (by omega_using [h16]) M) fun st' M' => tl _ st' M'))
        h11 hg hk hf hrd hwr

end VG.Proof.AesGcm.X86_64.Blocks

end

end


/-!
# AES-GCM on whole blocks, x86-64: `Verified`

Untrusted: everything here is checked by Lean. Correctness and constant time
of `vg_aes_gcm_encrypt_blocks` and `vg_aes_gcm_decrypt_blocks` (for any
implementations `v` of `vg_aes_ctr32` and `vg_ghash`, with or without the
interleaved loops), a state satisfying their precondition, and the shared
contracts of `Spec/Gcm/Contract.lean` (with 8 bytes of stack, for the return
address of a call: the functions called make no calls).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64

open VG VG.X86_64 VG.Impl.AesGcm.X86_64

open Gcm.X86_64.Stitch (CtxMode)

/-- The loops `st` for any kind of key context are the same code. -/
theorem map_code_enc (st : Option StitchImpl) (M : CtxMode) : (st.map (·.code M)).map (·.enc) = st.map (·.enc) := by
  cases st <;> rfl

theorem map_code_dec (st : Option StitchImpl) (M : CtxMode) : (st.map (·.code M)).map (·.dec) = st.map (·.dec) := by
  cases st <;> rfl

section
variable (v : GcmImpl) {M : CtxMode} {aligned : Bool} (st : Option (StitchCode M aligned))

theorem encryptBlocks_mx :
    (Blocks.encrypt v.callees.ctr v.callees.gh (st.map (·.enc)) aligned (encFull st) (encSmall st) (encSmall4 st) (st.map (·.encS))).allInstrs (fun i => !loadsMxcsr i) = true := by
  unfold Blocks.encrypt encFull encSmall encSmall4
  refine StitchImpl.blocks_cases st (·.enc) (·.encS) (·.full) (·.small) (·.small4) aligned _ _ (fun c => c.allInstrs (fun i => !loadsMxcsr i) = true) ?_ (fun i b c _ => ?_) (fun i b c _ => ?_)
  · cases aligned <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.allInstrs, GcmImpl.callees, v.ctr.mxcsr, v.gh.mxcsr, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel
  all_goals cases aligned <;> cases b <;> cases c <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.allInstrs, GcmImpl.callees, i.encP.mxcsr, i.encPS.mxcsr, Option.getD_some, v.ctr.mxcsr, v.gh.mxcsr, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel

theorem decryptBlocks_mx :
    (Blocks.decrypt v.callees.ctr v.callees.gh (st.map (·.dec)) aligned (decFull st) (decSmall st) (decSmall4 st) (st.map (·.decS))).allInstrs (fun i => !loadsMxcsr i) = true := by
  unfold Blocks.decrypt decFull decSmall decSmall4
  refine StitchImpl.blocks_cases st (·.dec) (·.decS) (·.fullD) (·.smallD) (·.small4) aligned _ _ (fun c => c.allInstrs (fun i => !loadsMxcsr i) = true) ?_ (fun i b c _ => ?_) (fun i b c _ => ?_)
  · cases aligned <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.allInstrs, GcmImpl.callees, v.ctr.mxcsr, v.gh.mxcsr, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel
  all_goals cases aligned <;> cases b <;> cases c <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.allInstrs, GcmImpl.callees, i.decP.mxcsr, i.decPS.mxcsr, Option.getD_some, v.ctr.mxcsr, v.gh.mxcsr, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel

theorem encryptBlocks_spSafe :
    (Blocks.encrypt v.callees.ctr v.callees.gh (st.map (·.enc)) aligned (encFull st) (encSmall st) (encSmall4 st) (st.map (·.encS))).all (fun i => !X86_64.isa.writesSp i) = true := by
  unfold Blocks.encrypt encFull encSmall encSmall4
  refine StitchImpl.blocks_cases st (·.enc) (·.encS) (·.full) (·.small) (·.small4) aligned _ _ (fun c => c.all (fun i => !X86_64.isa.writesSp i) = true) ?_ (fun i b c _ => ?_) (fun i b c _ => ?_)
  · cases aligned <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.all, GcmImpl.callees, v.ctr.spSafe, v.gh.spSafe, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel
  all_goals cases aligned <;> cases b <;> cases c <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.all, GcmImpl.callees, i.encP.spSafe, i.encPS.spSafe, Option.getD_some, v.ctr.spSafe, v.gh.spSafe, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel

theorem decryptBlocks_spSafe :
    (Blocks.decrypt v.callees.ctr v.callees.gh (st.map (·.dec)) aligned (decFull st) (decSmall st) (decSmall4 st) (st.map (·.decS))).all (fun i => !X86_64.isa.writesSp i) = true := by
  unfold Blocks.decrypt decFull decSmall decSmall4
  refine StitchImpl.blocks_cases st (·.dec) (·.decS) (·.fullD) (·.smallD) (·.small4) aligned _ _ (fun c => c.all (fun i => !X86_64.isa.writesSp i) = true) ?_ (fun i b c _ => ?_) (fun i b c _ => ?_)
  · cases aligned <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.all, GcmImpl.callees, v.ctr.spSafe, v.gh.spSafe, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel
  all_goals cases aligned <;> cases b <;> cases c <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.all, GcmImpl.callees, i.decP.spSafe, i.decPS.spSafe, Option.getD_some, v.ctr.spSafe, v.gh.spSafe, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel

theorem encryptBlocks_xdepth :
    (Blocks.encrypt v.callees.ctr v.callees.gh (st.map (·.enc)) aligned (encFull st) (encSmall st) (encSmall4 st) (st.map (·.encS))).x86_64Depth ≤ 8 := by
  unfold Blocks.encrypt encFull encSmall encSmall4
  refine StitchImpl.blocks_cases st (·.enc) (·.encS) (·.full) (·.small) (·.small4) aligned _ _ (fun c => c.x86_64Depth ≤ 8) ?_ (fun i b c _ => ?_) (fun i b c _ => ?_)
  · cases aligned <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.x86_64Depth, GcmImpl.callees, v.ctr.noStack, v.gh.noStack, Nat.max_le, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel
  all_goals cases aligned <;> cases b <;> cases c <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.x86_64Depth, GcmImpl.callees, i.encP.xdepth, i.encPS.xdepth, Option.getD_some, v.ctr.noStack, v.gh.noStack, Nat.max_le, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel

theorem decryptBlocks_xdepth :
    (Blocks.decrypt v.callees.ctr v.callees.gh (st.map (·.dec)) aligned (decFull st) (decSmall st) (decSmall4 st) (st.map (·.decS))).x86_64Depth ≤ 8 := by
  unfold Blocks.decrypt decFull decSmall decSmall4
  refine StitchImpl.blocks_cases st (·.dec) (·.decS) (·.fullD) (·.smallD) (·.small4) aligned _ _ (fun c => c.x86_64Depth ≤ 8) ?_ (fun i b c _ => ?_) (fun i b c _ => ?_)
  · cases aligned <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.x86_64Depth, GcmImpl.callees, v.ctr.noStack, v.gh.noStack, Nat.max_le, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel
  all_goals cases aligned <;> cases b <;> cases c <;>
    simp only [Blocks.blocks, Blocks.body, Blocks.head, Blocks.fullBody, Blocks.smallMin, Blocks.skip4, Blocks.smallPart, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_and, Bool.and_self, Blocks.stitchPart, Blocks.scratchSetup,
      Blocks.tail, Blocks.ctrCall, Blocks.ghCall, Code.x86_64Depth, GcmImpl.callees, i.decP.xdepth, i.decPS.xdepth, Option.getD_some, v.ctr.noStack, v.gh.noStack, Nat.max_le, Bool.true_and,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte] <;> decide +kernel

theorem encryptBlocksM_correct (s : State) (hs : (Proof.AesGcm.encryptBlocksX86_64M M).pre s) :
    ∃ t s', Exec isa (Blocks.encrypt v.callees.ctr v.callees.gh (st.map (·.enc)) aligned (encFull st) (encSmall st) (encSmall4 st) (st.map (·.encS))) s t s' ∧ abiPreserved s s' ∧
      Proof.AesGcm.encryptBlocksX86_64.post s s' := by
  obtain ⟨t, s', he, hg, hp⟩ := Blocks.encrypt_wp v st hs
  exact ⟨t, s', he, abiPreserved_of_exec (encryptBlocks_mx v st) he hg, hp⟩

theorem decryptBlocksM_correct (s : State) (hs : (Proof.AesGcm.decryptBlocksX86_64M M).pre s) :
    ∃ t s', Exec isa (Blocks.decrypt v.callees.ctr v.callees.gh (st.map (·.dec)) aligned (decFull st) (decSmall st) (decSmall4 st) (st.map (·.decS))) s t s' ∧ abiPreserved s s' ∧
      Proof.AesGcm.decryptBlocksX86_64.post s s' := by
  obtain ⟨t, s', he, hg, hp⟩ := Blocks.decrypt_wp v st hs
  exact ⟨t, s', he, abiPreserved_of_exec (decryptBlocks_mx v st) he hg, hp⟩

end

section
variable (v : GcmImpl) (st : Option StitchImpl)

/-! The key context of `vg_aes_gcm_init` (`CtxMode.base`). -/

theorem encryptBlocks_mxB :
    (v.encryptBase st).allInstrs (fun i => !loadsMxcsr i) = true := by
  cases st with
  | none =>
    simp only [GcmImpl.encryptBase, Blocks.encryptSeparate, Blocks.blocks, Blocks.body, Blocks.head, Blocks.tail,
      Blocks.ctrAlias, Blocks.aliasLeaf, Blocks.ghCall,
      Code.allInstrs, v.ctr.ctrTo.mxcsr, v.gh.mxcsr, Nat.max_le, Bool.true_and, Bool.and_true] <;> decide +kernel
  | some p =>
    have h := encryptBlocks_mx v ((some p).map (·.code CtxMode.base)); rwa [map_code_enc, StitchImpl.encFull_code, StitchImpl.encSmall_code] at h

theorem encryptBlocks_xdepthB :
    (v.encryptBase st).x86_64Depth ≤ 8 := by
  cases st with
  | none =>
    simp only [GcmImpl.encryptBase, Blocks.encryptSeparate, Blocks.blocks, Blocks.body, Blocks.head, Blocks.tail,
      Blocks.ctrAlias, Blocks.aliasLeaf, Blocks.ghCall,
      Code.x86_64Depth, v.ctr.ctrTo.noStack, v.gh.noStack, Nat.max_le, Bool.true_and, Bool.and_true] <;> decide +kernel
  | some p =>
    have h := encryptBlocks_xdepth v ((some p).map (·.code CtxMode.base)); rwa [map_code_enc, StitchImpl.encFull_code, StitchImpl.encSmall_code] at h

theorem decryptBlocks_xdepthB :
    (Blocks.decrypt v.callees.ctr v.callees.gh (st.map (·.dec))).x86_64Depth ≤ 8 := by
  have h := decryptBlocks_xdepth v (st.map (·.code CtxMode.base)); rwa [map_code_dec, StitchImpl.decFull_code, StitchImpl.decSmall_code] at h

theorem decryptBlocks_mxB :
    (Blocks.decrypt v.callees.ctr v.callees.gh (st.map (·.dec))).allInstrs (fun i => !loadsMxcsr i) = true := by
  have h := decryptBlocks_mx v (st.map (·.code CtxMode.base)); rwa [map_code_dec, StitchImpl.decFull_code, StitchImpl.decSmall_code] at h

theorem encryptBlocks_spSafeB :
    (v.encryptBase st).all (fun i => !X86_64.isa.writesSp i) = true := by
  cases st with
  | none =>
    simp only [GcmImpl.encryptBase, Blocks.encryptSeparate, Blocks.blocks, Blocks.body, Blocks.head, Blocks.tail,
      Blocks.ctrAlias, Blocks.aliasLeaf, Blocks.ghCall,
      Code.all, v.ctr.ctrTo.spSafe, v.gh.spSafe, Nat.max_le, Bool.true_and, Bool.and_true] <;> decide +kernel
  | some p =>
    have h := encryptBlocks_spSafe v ((some p).map (·.code CtxMode.base)); rwa [map_code_enc, StitchImpl.encFull_code, StitchImpl.encSmall_code] at h

theorem decryptBlocks_spSafeB :
    (Blocks.decrypt v.callees.ctr v.callees.gh (st.map (·.dec))).all (fun i => !X86_64.isa.writesSp i) = true := by
  have h := decryptBlocks_spSafe v (st.map (·.code CtxMode.base)); rwa [map_code_dec, StitchImpl.decFull_code, StitchImpl.decSmall_code] at h

end

end VG.Proof.AesGcm.X86_64
