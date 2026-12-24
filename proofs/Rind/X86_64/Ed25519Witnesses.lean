module
public import Aeneas
public import Rind.Vale
public import Rind.HypothesisWitness
public import Rind.X86_64.Ed25519Keys
public import Rind.X86_64.X25519Bytes
public import Rind.VgCurve25519
-- BEGIN x86_64
public import Rind.X86_64.Ed25519Ifma
public import Rind.X86_64.Ed25519AvxIfma
-- END x86_64
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec rind.vale
namespace rind.x86_64.witness
open rind.x86_64.curve25519

private abbrev seed := Array.repeat 32#usize 0#u8
private abbrev message := (Array.repeat 0#usize 0#u8).to_slice

private theorem shaLength : (sha512 seed.val).length = 64 :=
  sha512Words_length sha512Iv (by decide) seed.val

private def expanded : Std.Array U8 64#usize := Array.from (sha512 seed.val) shaLength

private theorem coordinate (x : Int) : ∃ w : Std.Array U64 4#usize, wordsNat w.val = edModEncode x := by
  let b := VG.Spec.Ed25519.encodeLE 32 (edModEncode x)
  let a : Std.Array U8 32#usize := Array.from (b.map (fun t => (⟨t⟩ : U8))) (by simp [b, VG.Spec.Ed25519.encodeLE])
  obtain ⟨w, hw⟩ := WP.spec_exists (le_to_u64x4_spec a)
  refine ⟨w, ?_⟩
  rw [hw, ← decodeLE_bvs]
  have ha : bvs a.val = b := by simp [a, Array.from_val, bvs, List.map_map, Function.comp_def]
  rw [ha, decodeLE_encodeLE, Nat.mod_eq_of_lt]
  exact lt_trans (edModEncode_lt_pow x) (by decide)

private theorem pair : ∃ kp, KeyPairOf kp seed.val := by
  let P := edPow edB (ed25519Scalar seed.val)
  obtain ⟨x, hx⟩ := coordinate P.1
  obtain ⟨y, hy⟩ := coordinate P.2
  let pt : Std.Array U64 8#usize := Array.from (x.val ++ y.val) (by simp)
  have hl : (ed25519PublicKey seed.val).length = (32#usize : Usize).val := length_leBytesOf ..
  let pk : mid.ed25519.VerifyingKey := ⟨Array.from (ed25519PublicKey seed.val) hl, .Rind pt⟩
  refine ⟨⟨⟨seed, expanded, pk⟩, pk⟩,
    ⟨rfl, Array.from_val (h := shaLength), Array.from_val (h := hl), pt, rfl, ?_⟩, rfl⟩
  change pairNat pt.val = (edModEncode P.1, edModEncode P.2)
  have htake : y.val.length ≤ 4 := y.property.le
  simp [pt, pairNat, Array.from_val, List.take_of_length_le htake, hx, hy]

theorem edSign (h : Runs) (hs : RunsSha512) : hypotheses_of% ed25519_sign := by
  obtain ⟨kp, hk⟩ := pair
  exact ⟨h, hs, kp, seed.val, hk, message, by decide, trivial⟩

theorem edPublic : hypotheses_of% ed25519_key_pair_public_key := by
  obtain ⟨kp, hk⟩ := pair
  exact ⟨kp, seed.val, hk, trivial⟩

-- BEGIN x86_64
private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
abbrev Ifma := ∃ t, low.x86_64.curve25519_ifma.Curve25519Ifma.check = ok (some t)

theorem ed25519Parse (h : Runs) (hs : RunsSha512) (hc : NoCurveIfma) (ha : NoAvxIfma) :
    hypotheses_of% ed25519_public_key_new :=
  ⟨h, hs, hc, ha, bytes 32#usize, trivial⟩

theorem ed25519LoadIfma (h : Runs) (hc : Ifma) : hypotheses_of% ed25519_from_seed_and_public_key_ifma := by
  obtain ⟨t, ht⟩ := hc
  exact ⟨h, t, ht, bytes 32#usize, bytes 32#usize, trivial⟩

theorem ed25519Pkcs8Ifma (h : Runs) (hc : Ifma) : hypotheses_of% ed25519_pkcs8_ifma_panic_free := by
  obtain ⟨t, ht⟩ := hc
  exact ⟨h, t, ht, bytes 32#usize, trivial⟩

theorem ed25519ParseIfma (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hc : Ifma) :
    hypotheses_of% ed25519_public_key_new_ifma := by
  obtain ⟨t, ht⟩ := hc
  exact ⟨h, held, t, ht, bytes 32#usize, trivial⟩

theorem edVerify (h : Runs) (hs : RunsSha512) :
    hypotheses_of% ed25519_key_pair_verify := by
  obtain ⟨kp, hk⟩ := pair
  exact ⟨h, hs, kp, seed.val, hk, message, (Array.repeat 64#usize 0#u8).to_slice, by decide, trivial⟩

private theorem keyPair (hc : Ifma) : ∃ kp, VgKeyPairOf kp seed.val := by
  obtain ⟨t, _⟩ := hc
  have hl : (ed25519PublicKey seed.val).length = (32#usize : Usize).val := length_leBytesOf ..
  let pk : mid.ed25519.VerifyingKey := ⟨Array.from (ed25519PublicKey seed.val) hl, .Ifma t⟩
  exact ⟨⟨⟨seed, expanded, pk⟩, pk⟩,
    ⟨rfl, Array.from_val (h := shaLength), Array.from_val (h := hl), t, rfl⟩, rfl⟩

theorem edSignIfma (h : Runs) (hc : Ifma) : hypotheses_of% ed25519_sign_ifma := by
  obtain ⟨kp, hk⟩ := keyPair hc
  exact ⟨h, kp, seed.val, hk, message, trivial⟩

theorem edPublicIfma (hc : Ifma) : hypotheses_of% ed25519_key_pair_public_key_ifma := by
  obtain ⟨kp, hk⟩ := keyPair hc
  exact ⟨kp, seed.val, hk, trivial⟩

theorem ed25519ParseAvxIfma (h : Runs) (held : low.entry.Entry.assert_held = ok ())
    (hc : NoCurveIfma) (ha : ∃ t, low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check = ok (some t)) :
    hypotheses_of% ed25519_public_key_new_avx_ifma := by
  obtain ⟨t, ht⟩ := ha
  exact ⟨h, held, hc, t, ht, bytes 32#usize, trivial⟩

theorem edVerifyIfma (h : Runs) (hc : Ifma) : hypotheses_of% ed25519_key_pair_verify_ifma := by
  obtain ⟨kp, hk⟩ := keyPair hc
  exact ⟨h, kp, seed.val, hk, message, (Array.repeat 64#usize 0#u8).to_slice, trivial⟩
-- END x86_64

/- BEGIN aarch64
theorem ed25519Parse (h : Runs) (hs : RunsSha512) (hc : NoCurveIfma) (ha : NoAvxIfma) :
    hypotheses_of% ed25519_public_key_new :=
  ⟨h, hs, hc, ha, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem edVerify (h : Runs) (hs : RunsSha512) :
    hypotheses_of% ed25519_key_pair_verify := by
  obtain ⟨kp, hk⟩ := pair
  exact ⟨h, hs, kp, seed.val, hk, message, (Array.repeat 64#usize 0#u8).to_slice, by decide, trivial⟩
END aarch64 -/

end rind.x86_64.witness
