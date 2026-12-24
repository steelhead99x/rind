module
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import Rind.Leakage
import Rind.Program
public import Rind.VgEd25519
public import VerifiedGarbage.Spec.Ed25519.Contract
public import VerifiedGarbage.Spec.Ed25519.KeyPair
public import VerifiedGarbage.Spec.Ed25519.ExpandedSign
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.X25519.X86_64
import all Rind.VgAudit.Artifacts.Ed25519.X86_64
import all VgOwned.Artifacts.X25519.X86_64
import all VgOwned.Artifacts.Ed25519.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
Every input of Ed25519 verification is public.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG rind.leakage rind.spec
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- Keep the actual static table data, specializing away VG's field and point types.
@[expose] noncomputable def combAbi :=
  X86_64.abi.withConsts (specialize_program% Impl.Ed25519.X86_64.combConsts)

-- Verification stores the odd multiples in cached coordinates. Use
-- Rind's curve parameter here and check it against the registration below.
@[expose] noncomputable def oddAbi (d : Fin (2 ^ 255 - 19)) :=
  let points := specialize_program% Impl.Ed25519.X86_64.baseOddAffine
  let words := specialize_program% Impl.Ed25519.X86_64.feWords
  X86_64.abi.withConsts [(Impl.Ed25519.X86_64.baseOddSym, points.flatMap fun q =>
    words (q.2 - (0 - q.1)) ++ words (q.2 + (0 - q.1)) ++
    words ((0 - q.1 * q.2) * 2 * d) ++ words (1 * 2))]

@[expose] noncomputable def xBaseInputs : Inputs X86_64.isa :=
  inputs combAbi 8 { params := [("out", .array true .u8 32), ("scalar", .array false .u8 32),
    ("scratch", .array true .u64 1024)] } (writeArgs := false)

@[expose] noncomputable def edKeyInputs : Inputs X86_64.isa :=
  inputs combAbi 1632 { params := [("out", .array true .u8 32), ("expanded", .array true .u8 64),
    ("seed", .array false .u8 32), ("scratch", .array true .u64 1024)] }

@[expose] noncomputable def edSignInputs
    (digest := fun seed : List VG.Byte => bvs (sha512 (seed.map (@Aeneas.Std.UScalar.mk .U8))))
    (derive := fun seed : List VG.Byte => bvs (ed25519PublicKey (seed.map (@Aeneas.Std.UScalar.mk .U8)))) :
    Inputs X86_64.isa :=
  inputs combAbi 264 { params := [("out", .array true .u8 64), ("expanded", .array false .u8 64),
    ("pk", .array false .u8 32), ("message", .slice false .u8 "len"),
    ("scratch", .array true .u64 1024)] }
    (fun _ expanded pk _ _ _ m => ∃ seed : List VG.Byte, seed.length = 32 ∧
      bytes m expanded 64 = digest seed ∧ bytes m pk 32 = derive seed)

private theorem sign_eq :
    edSignInputs = edSignInputs Spec.Sha512.sha512 Spec.Ed25519.publicKey := by
  have h (seed : List VG.Byte) : bvs (seed.map (@Aeneas.Std.UScalar.mk .U8)) = seed := by
    simp [bvs, List.map_map, Function.comp_def]
  have hd : (fun seed : List VG.Byte => bvs (sha512 (seed.map (@Aeneas.Std.UScalar.mk .U8)))) =
      Spec.Sha512.sha512 := by
    funext seed
    exact (vg.sha512_eq _).symm.trans (congrArg Spec.Sha512.sha512 (h seed))
  have hp : (fun seed : List VG.Byte => bvs (ed25519PublicKey (seed.map (@Aeneas.Std.UScalar.mk .U8)))) =
      Spec.Ed25519.publicKey := by
    funext seed
    exact (vgEd.publicKey_eq _).symm.trans (congrArg Spec.Ed25519.publicKey (h seed))
  rw [hd, hp]

@[expose] noncomputable def edVerifyInputs (d : Fin (2 ^ 255 - 19) := ⟨d25519, by decide⟩) : Inputs X86_64.isa :=
  inputs (oddAbi d) 184 { params := [("pk", .array false .u8 32), ("message", .slice false .u8 "len"),
    ("signature", .array false .u8 64), ("scratch", .array true .u64 1024)], ret := some .u32 }
    (leak := some fun pk msg len sig _ m =>
      (bytes m pk 32 ++ bytes m msg len.toNat ++ bytes m sig 64).map (·.toNat))

@[expose] def xExchangeInputs : Inputs X86_64.isa :=
  inputs X86_64.abi 24 { params := [("out", .array true .u8 32), ("scalar", .array false .u8 32),
    ("point", .array false .u8 32), ("scratch", .array true .u64 512)], ret := some .u32 }
    (writeArgs := false)

theorem vg_x25519_exchange_ifma_ct :
    ConstantTime X86_64.isa xExchangeInputs.pre xExchangeInputs.pub
      Cosim.ProgsX86_64.exchangeIfma :=
  rind.vg.x86_64.vg_x25519_exchange_ifma.ct

theorem vg_x25519_exchange_ifma_ct.witness : hypotheses_of% vg_x25519_exchange_ifma_ct :=
  rind.vg.paired rind.vg.x86_64.vg_x25519_exchange_ifma.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

-- The kernel reduces the closed inverse defining Ed25519's d directly.
-- Leave the conversion check to it instead of unfolding it in the elaborator.
local macro "program_rfl" : tactic => `(tactic| run_tac
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, lhs, _) := (← g.getType).eq? | throwError "expected program equality"
  g.assign (← Lean.Meta.mkEqRefl lhs))

@[expose] noncomputable def xBaseProgram :=
  specialize_program% whnf Impl.X25519.X86_64.Base.Fn.x25519BaseIfma

private theorem xBaseProgram_eq : xBaseProgram = Impl.X25519.X86_64.Base.Fn.x25519BaseIfma := by
  program_rfl

theorem vg_x25519_base_ifma_ct :
    ConstantTime X86_64.isa xBaseInputs.pre xBaseInputs.pub
      xBaseProgram := by
  rw [xBaseProgram_eq]
  exact rind.vg.x86_64.vg_x25519_base_ifma.ct

theorem vg_x25519_base_ifma_ct.witness : hypotheses_of% vg_x25519_base_ifma_ct := by
  rw [xBaseProgram_eq]
  exact rind.vg.paired rind.vg.x86_64.vg_x25519_base_ifma.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def edKeyProgram :=
  specialize_program% whnf Cosim.ProgsX86_64.keyPair

private theorem edKeyProgram_eq : edKeyProgram = Cosim.ProgsX86_64.keyPair := by
  program_rfl

theorem vg_ed25519_key_pair_avx2_ifma_ct :
    ConstantTime X86_64.isa edKeyInputs.pre edKeyInputs.pub
      edKeyProgram := by
  rw [edKeyProgram_eq]
  exact rind.vg.x86_64.vg_ed25519_key_pair_avx2_ifma.ct

theorem vg_ed25519_key_pair_avx2_ifma_ct.witness : hypotheses_of% vg_ed25519_key_pair_avx2_ifma_ct := by
  rw [edKeyProgram_eq]
  exact rind.vg.paired rind.vg.x86_64.vg_ed25519_key_pair_avx2_ifma.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

@[expose] noncomputable def edSignProgram :=
  specialize_program% whnf (Impl.Ed25519.X86_64.SignCached.Fn.signExpanded .avx Impl.Ed25519.X86_64.scalarBase_ifma
        "_ifma" .avx2 "_avx2")

private theorem edSignProgram_eq : edSignProgram = (Impl.Ed25519.X86_64.SignCached.Fn.signExpanded .avx Impl.Ed25519.X86_64.scalarBase_ifma
        "_ifma" .avx2 "_avx2") := by
  program_rfl

theorem vg_ed25519_sign_expanded_avx2_ifma_ct :
    ConstantTime X86_64.isa edSignInputs.pre edSignInputs.pub
      edSignProgram := by
  rw [edSignProgram_eq]
  rw [sign_eq]
  exact rind.vg.x86_64.vg_ed25519_sign_expanded_avx2_ifma.ct

theorem vg_ed25519_sign_expanded_avx2_ifma_ct.witness : hypotheses_of% vg_ed25519_sign_expanded_avx2_ifma_ct := by
  rw [edSignProgram_eq]
  rw [sign_eq]
  exact rind.vg.paired rind.vg.x86_64.vg_ed25519_sign_expanded_avx2_ifma.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

private theorem verify_eq : edVerifyInputs = edVerifyInputs Spec.Ed25519.d :=
  congrArg (fun d : Fin p25519 => edVerifyInputs d) (show (⟨d25519, by decide⟩ : Fin p25519) = Spec.Ed25519.d by
    apply Fin.ext
    change d25519 = Spec.Ed25519.d.val
    decide +kernel)

@[expose] noncomputable def edVerifyProgram :=
  specialize_program% whnf Cosim.ProgsX86_64.verifyAvx2Ifma

private theorem edVerifyProgram_eq : edVerifyProgram = Cosim.ProgsX86_64.verifyAvx2Ifma := by
  program_rfl

theorem vg_ed25519_verify_avx2_ifma_ct :
    ConstantTime X86_64.isa edVerifyInputs.pre edVerifyInputs.pub
      edVerifyProgram := by
  rw [edVerifyProgram_eq]
  rw [verify_eq]
  exact rind.vg.x86_64.vg_ed25519_verify_avx2_ifma.ct

theorem vg_ed25519_verify_avx2_ifma_ct.witness : hypotheses_of% vg_ed25519_verify_avx2_ifma_ct := by
  rw [edVerifyProgram_eq]
  rw [verify_eq]
  exact rind.vg.paired rind.vg.x86_64.vg_ed25519_verify_avx2_ifma.artifact
    (fun _ => ⟨⟨⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
