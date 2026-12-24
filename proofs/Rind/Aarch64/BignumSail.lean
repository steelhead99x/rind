module
public import Rind.Aarch64.RindPlacement
public import Rind.Aarch64.RindSail
public import Rind.Aarch64.SailRun
public import Rind.Aarch64.BignumCompare
public import Rind.Aarch64.BignumMod
public import Rind.Aarch64.BignumMont
public import Rind.Aarch64.BignumModinv
public import Rind.Aarch64.BignumEqCt
public import Rind.Aarch64.BignumCmpLtCt
public import Rind.Aarch64.BignumMuxCt
public import Rind.Aarch64.BignumModAddCt
public import Rind.Aarch64.BignumModSubCt
public import Rind.Aarch64.BignumDemontCt
public import Rind.Aarch64.BignumMontmulCt
public import Rind.Aarch64.BignumModinvCt
import all ArmPilot.Scope

/-! The eight inline bignum blocks end before RET. Each WP proof
supplies two terminating runs from concrete entry conditions. The taint
and placement proofs lift them to equal Sail traces through the last word. -/

@[expose] public section
namespace ArmPilot.Routine.Bignum
open VG Rind.AArch64 rind.aarch64 rind.aarch64.taint

def Contract (c : Prog isa) (start : Taint) (Pre : State → Prop) : Prop :=
  ∀ {im : Image} {s u : State} {a b : Machine}, LoadedCode im (inlineObject c) a.pc →
    b.pc = a.pc → Pre s → Pre u → Agree [] start s u →
    RindRelated s a → RindRelated u b → s.vg.syms = im.symbols → u.vg.syms = im.symbols →
    ∃ t s' u' ws pcs data x y, Exec isa c s t s' ∧ Exec isa c u t u' ∧
      Rind.AArch64.layout c 0 = some (ws, []) ∧
      im.Runs a pcs x ∧ im.Runs b pcs y ∧ RindRelated s' x ∧ RindRelated u' y ∧
      x.pc = wordPc a.pc ws.length ∧ y.pc = x.pc ∧
      x.trace = a.trace ++ data ∧ y.trace = b.trace ++ data

private theorem compose {c : Prog isa} {start : Taint} {Pre : State → Prop}
    (wp : ∀ s, Pre s → WP isa c s (fun _ => True))
    (ct : ConstantTime isa (fun _ => True) (Agree [] start) c)
    (ok : supportedCode c && callFree c)
    (place : InlinePlaced c) :
    Contract c start Pre := by
  intro im s u a b loaded pc hs hu pub rel rel' sym sym'
  obtain ⟨t, s', e, _⟩ := wp s hs
  obtain ⟨t', u', f, _⟩ := wp u hu
  obtain rfl := ct _ _ _ _ _ _ trivial trivial pub e f
  have direct : LoadedCode im.direct (inlineObject c) a.pc := ⟨loaded.plain, loaded.address⟩
  obtain ⟨ws, enc, lay⟩ := place direct
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_, _, _, _, left, right, rx, ry, px, py, tx, ty⟩ :=
    (lay.lifted ok.1 ok.2).constant ct trivial trivial pub e f rel rel' sym sym' rfl pc
  exact ⟨_, _, _, ws, _, _, _, _, e, f, enc, left.run, right.run, rx, ry, px, py.trans px.symm, tx, ty⟩

private theorem standard {c : Prog isa} {start : Taint} {Pre : State → Prop}
    (wp : ∀ s, Pre s → WP isa c s (fun _ => True))
    (ct : ConstantTime isa (fun _ => True) (Agree [] start) c)
    (ok : supportedCode c && callFree c) (checked : placedInline c) : Contract c start Pre :=
  compose wp ct ok (inlinePlaced checked)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem eq : Contract BignumEq.prog bignumEq.start bignumEq.Pre := by
  apply compose bignumEq.wp bignumEq.constant_time (by decide +kernel)
  intro im p h
  refine ⟨_, rfl, ?_⟩
  change Layout im BignumEq.prog (wordPc p 0) (wordPc p 23)
  unfold BignumEq.prog
  refine .seq (h.place (j := 2) (by decide +kernel)) (.seq ?_ (h.place (i := 14) (by decide +kernel)))
  exact .branch (h.test _ 2 13 (by decide) (by decide +kernel))
    (.enterNe (h.test _ 13 9 (by decide) (by decide +kernel))
      (h.place (i := 9) (j := 13) (by decide +kernel)))
    (.exit (h.place (i := 3) (j := 8) (by decide +kernel))
      (h.edge 8 14 (by decide) (by decide +kernel)))

theorem cmpLt : Contract BignumCmpLt.prog bignumCmpLt.start bignumCmpLt.Pre :=
  standard bignumCmpLt.wp bignumCmpLt.constant_time (by decide +kernel) (by decide +kernel)

theorem mux : Contract BignumMux.prog bignumMux.start bignumMux.Pre :=
  standard bignumMux.wp bignumMux.constant_time (by decide +kernel) (by decide +kernel)

theorem modAdd : Contract BignumModAdd.prog bignumModAdd.start bignumModAdd.Pre :=
  standard bignumModAdd.wp bignumModAdd.constant_time (by decide +kernel) (by decide +kernel)

theorem modSub : Contract BignumModSub.prog bignumModSub.start bignumModSub.Pre :=
  standard bignumModSub.wp bignumModSub.constant_time (by decide +kernel) (by decide +kernel)

theorem demont : Contract BignumDemont.prog bignumDemont.start bignumDemont.Pre :=
  standard bignumDemont.wp bignumDemont.constant_time (by decide +kernel) (by decide +kernel)

theorem montmul : Contract BignumMontmul.prog bignumMontmul.start bignumMontmul.Pre :=
  standard bignumMontmul.wp bignumMontmul.constant_time (by decide +kernel) (by decide +kernel)

theorem modinv : Contract BignumModinv.prog bignumModinv.start bignumModinv.Pre :=
  standard bignumModinv.wp bignumModinv.constant_time (by decide +kernel) (by decide +kernel)

end ArmPilot.Routine.Bignum
