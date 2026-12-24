module
public import Rind.HypothesisWitness
public import Rind.X86_64.AgreementKeyWitnesses
public import Rind.X86_64.P521Agreement
public import Rind.X86_64.Ed25519
public import Rind.X86_64.X25519Agreement
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.vale
namespace rind.x86_64.witness
open rind.x86_64.nist rind.x86_64.curves rind.x86_64.curve25519

private abbrev peer := (Array.repeat 0#usize 0#u8).to_slice

open agreementKeys

theorem p256Agree (h : Runs) (hc : RunsP256) : hypotheses_of% p256_agree :=
  ⟨h, hc, ⟨.P256 p256k, pk256⟩, p256k, rfl, by decide, peer, trivial⟩

theorem p384Agree (h : Runs) : hypotheses_of% p384_agree :=
  ⟨h, ⟨.P384 p384k, pk384⟩, p384k, rfl, peer, trivial⟩

private abbrev p521k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey :=
  ⟨⟨scalarOne 9#usize⟩, ()⟩

private abbrev pk521 : high.agreement.PublicKey :=
  ⟨high.agreement.ECDH_P521, Array.from (encode 66 p521G) (by decide), 133#usize⟩

theorem p521Public : hypotheses_of% p521_public_key := by
  refine ⟨⟨.P521 p521k, pk521⟩, 1, ⟨p521k, rfl, by decide, ?_⟩, trivial⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  rw [hout]
  refine ⟨by decide, by decide, ?_⟩
  rw [show p521Pow p521G 1 = p521G from rfl]
  decide

theorem p521Agree (h : Runs) : hypotheses_of% p521_agree :=
  ⟨h, ⟨.P521 p521k, pk521⟩, p521k, rfl, peer, trivial⟩

theorem p521Secret : hypotheses_of% p521_shared_secret :=
  ⟨Array.repeat 66#usize 0#u8, trivial⟩

-- BEGIN x86_64
private abbrev scalar := Array.repeat 4#usize 0#u64
private abbrev privateKey : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey :=
  ⟨scalar, ()⟩

theorem x25519Agree (h : Runs) (hc : NoCurveIfma) (ha : NoAvxIfma) : hypotheses_of% x25519_agree := by
  let pk : high.agreement.PublicKey := ⟨high.agreement.X25519, Array.repeat 133#usize 0#u8, 32#usize⟩
  exact ⟨none, h, ⟨hc, fun _ => ⟨none, ha⟩⟩, ⟨.X25519 privateKey, pk⟩, privateKey, rfl,
    (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem x25519Public (hc : ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok (some t)) :
    hypotheses_of% x25519_public_key := by
  obtain ⟨t, -⟩ := hc
  let d := wordsNat scalar.val
  let enc := VG.Spec.X25519.x25519 (VG.Spec.Ed25519.encodeLE 32 d) (VG.Spec.Ed25519.encodeLE 32 9)
  let b := enc.map (fun x => (⟨x⟩ : U8))
  have hb : b.length = 32 := by simp [b, enc, VG.Spec.X25519.x25519, VG.Spec.X25519.encodeUCoordinate]
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.from (b ++ List.replicate 101 0#u8) (by simp [hb]), 32#usize⟩
  refine ⟨some t, ⟨.X25519 privateKey, pk⟩, d, ⟨privateKey, rfl, rfl, ?_⟩, trivial⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hv : out.val = b := by
    simpa [pk, Array.from_val, List.slice, List.take_append_of_le_length, hb] using hout
  refine ⟨by simpa [Slice.length, hv] using hb, ?_⟩
  rw [hv, ← decodeLE_bvs]
  simp [b, spec.bvs, cpuX25519Base, ← vgX25519_eq_rfcx25519, vgX25519, enc, List.map_map, Function.comp_def]
-- END x86_64

/- BEGIN aarch64
theorem x25519Agree (h : Runs) (hc : NoCurveIfma) : hypotheses_of% x25519_agree := by
  let k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey :=
    ⟨Array.repeat 4#usize 0#u64, ()⟩
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.repeat 133#usize 0#u8, 32#usize⟩
  exact ⟨none, h, hc, ⟨.X25519 k, pk⟩, k, rfl, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem x25519Public : hypotheses_of% x25519_public_key := by
  let scalar := Array.repeat 4#usize 0#u64
  let k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey := ⟨scalar, ()⟩
  let d := wordsNat scalar.val
  obtain ⟨w, hw⟩ := WP.spec_exists (curve25519_x25519base_spec scalar scalar)
  obtain ⟨b, hb⟩ := WP.spec_exists (u64x4_to_le_spec w)
  let pk : high.agreement.PublicKey :=
    ⟨high.agreement.X25519, Array.from (b.val ++ List.replicate 101 0#u8) (by simp), 32#usize⟩
  refine ⟨none, ⟨.X25519 k, pk⟩, d, ⟨k, rfl, rfl, ?_⟩, trivial⟩
  unfold high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref
  step as ⟨out, hout⟩
  have hv : out.val = b.val := by
    simpa [pk, Array.from_val, List.slice, List.take_append_of_le_length] using hout
  exact ⟨by simp [Slice.length, hv], by rw [hv, hb, hw]; rfl⟩
END aarch64 -/

end rind.x86_64.witness
