module
public import Rind.HypothesisWitness
public import Rind.Aarch64.RsaLoad
import Rind.Aarch64.VgCallSail
import Rind.Aarch64.VgReady
import all Rind.VgAudit.Artifacts.Rsa.AArch64
public section

open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.aarch64.rsa
namespace rind.aarch64

theorem rsaPrecomputeInputs_eq :
    rsaPrecomputeInputs = ⟨(VG.Spec.Rsa.publicPrecomputeContract VG.AArch64.abi 0).pre,
      (VG.Spec.Rsa.publicPrecomputeContract VG.AArch64.abi 0).pub⟩ := rfl

theorem rsaPrecomputePost_eq :
    rsaPrecomputePost = (VG.Spec.Rsa.publicPrecomputeContract VG.AArch64.abi 0).post := by
  funext s u
  unfold rsaPrecomputePost
  rw [rsaPrecompute_eq]
  rfl

theorem rsaPrecomputeRuns : RsaPrecomputeExec := by
  have contract : rind.vg.aarch64.vg_rsa_public_precompute.contract =
      VG.Spec.Rsa.publicPrecomputeContract VG.AArch64.abi 0 := by
    change rind.vg.aarch64.vg_rsa_public_precompute.artifact.contract = _
    rw [rind.vg.aarch64.vg_rsa_public_precompute.artifact.ofApi]
    rfl
  unfold RsaPrecomputeExec
  rw [rsaPrecomputeInputs_eq, rsaPrecomputePost_eq, ← contract]
  exact ArmPilot.Routine.vgRuns rind.vg.aarch64.vg_rsa_public_precompute
    (ArmPilot.Routine.Linked.artifactInputs rind.vg.aarch64.vg_rsa_public_precompute.artifact rfl)
    rfl (by decide) rsa_ready

theorem rsaPrecomputeClosed
    (self : low.aarch64.rsa_vg.Precompute) (pre : Slice U64) (n : Slice U8)
    (hk : 64 ≤ n.length ∧ n.length ≤ 1024) (hpre : pre.length = 2 * ((n.length + 7) / 8)) :
    low.aarch64.rsa_vg.Precompute.precompute self pre n ⦃ r => r.2.length = pre.length ∧
      match rsaPrecompute (n.val.map (·.bv)) with
      | some ws => r.1 = true ∧ r.2.val.map (·.bv) = ws
      | none => r.1 = false ∧ r.2.val.map (·.bv) = List.replicate pre.length 0 ⦄ :=
  rsa_vg_precompute_spec rsaPrecomputeRuns self pre n hk hpre

theorem pubPrecomputeClosed (hrun : Runs) (pre : Slice U64) (n : Slice U8) (bits : Usize)
    (hn : 0 < n.length) (h0 : n.val[0]! ≠ 0#u8) (hbits : (beNat n.val).size = bits.val)
    (hodd : beNat n.val % 2 = 1) (hsz1 : 1017 ≤ bits.val) (hsz2 : bits.val ≤ 8192)
    (hpre : pre.length = 2 * ((bits.val + 63) / 64)) :
    mid.rsa_pub.RsaPublicKey.precompute pre n bits ⦃ r => r.1 = .Ok () ∧ r.2.length = pre.length ∧
      wordsNat (r.2.val.take ((bits.val + 63) / 64)) = beNat n.val ∧
      wordsNat (r.2.val.drop ((bits.val + 63) / 64)) =
        2 ^ (128 * ((bits.val + 63) / 64)) % beNat n.val ⦄ :=
  pub_precompute_spec hrun rsaPrecomputeRuns pre n bits hn h0 hbits hodd hsz1 hsz2 hpre

/-! ## The key loaders, assuming only the entry guard -/

theorem rsa_signature_from_pkcs1_closed (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) :
    high.signature.rsa.PublicKey.from_pkcs1 der ⦃ r => rsaLoadDer rind.der.pkcs1Components der.val r ⦄ :=
  rsa_signature_from_pkcs1_load_spec h ⟨hheld, rsaPrecomputeRuns⟩ der

theorem rsa_signature_from_spki_closed (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) :
    high.signature.rsa.PublicKey.from_spki der ⦃ r => rsaLoadDer rind.der.spkiComponents der.val r ⦄ :=
  rsa_signature_from_spki_load_spec h ⟨hheld, rsaPrecomputeRuns⟩ der

theorem rsa_key_pair_from_pkcs1_closed (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) :
    high.signature.rsa.KeyPair.from_pkcs1 der ⦃ r => KeyPairLoad rind.der.privateComponents der.val r ⦄ :=
  rsa_key_pair_from_pkcs1_spec h ⟨hheld, rsaPrecomputeRuns⟩ der

theorem rsa_key_pair_from_pkcs8_closed (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) :
    high.signature.rsa.KeyPair.from_pkcs8 der ⦃ r =>
      KeyPairLoad rind.der.pkcs8PrivateComponents der.val r ⦄ :=
  rsa_key_pair_from_pkcs8_spec h ⟨hheld, rsaPrecomputeRuns⟩ der

namespace witness

private def modulusBytes := (Array.make 128#usize
  ([1#u8] ++ List.replicate 126 0#u8 ++ [1#u8]) (by decide)).to_slice

theorem rsaPrecompute : hypotheses_of% rsaPrecomputeClosed :=
  ⟨(), (Array.repeat 32#usize 0#u64).to_slice, modulusBytes, by decide, by decide, trivial⟩

theorem pubPrecompute (h : Runs) : hypotheses_of% pubPrecomputeClosed := by
  refine ⟨h, (Array.repeat 32#usize 0#u64).to_slice, modulusBytes, 1017#usize, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, trivial⟩ <;> decide +kernel

theorem rsaLoadClosed (h : Runs) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% rsa_signature_from_pkcs1_closed :=
  ⟨h, held, modulusBytes, trivial⟩

end witness
end rind.aarch64
