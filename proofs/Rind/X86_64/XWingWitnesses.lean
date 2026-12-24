module
public import Rind.HypothesisWitness
-- BEGIN x86_64
public import Rind.X86_64.XWingApi
-- END x86_64
/- BEGIN aarch64
public import Rind.Aarch64.XWingDispatch
END aarch64 -/
public import Rind.X86_64.MlKemApiWitnesses
public import Rind.X86_64.PanicFree
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM
open scoped Spec.Notations
namespace rind.x86_64.witness
open rind.x86_64.mlkem rind.x86_64.curve25519
open XWing

private def asArray (n : Usize) (v : 𝔹 n.val) : Std.Array U8 n :=
  Std.Array.from (v.toList.map (@UScalar.mk UScalarTy.U8)) (by simp)

private theorem arr_asArray (n : Usize) (v : 𝔹 n.val) : arr (asArray n v) = v := by
  apply vec_eq
  simp [arr_toList, asArray, bv, List.map_map, Function.comp_def]

/-- Instantiate X-Wing's abstract operations with the FIPS 203 functions. -/
private def mlkem : mid.xwing.MlKem768 where
  DecapKey := 𝔹 1184 × 𝔹 2400
  EncapKey := 𝔹 1184
  Ciphertext := 𝔹 1088
  keygen_internal s := ok (KeyGen_internal .ML_KEM_768 (slice (arr s) 0 32) (slice (arr s) 32 32))
  encapsulation_key dk := ok dk.1
  decaps dk c := ok (asArray 32#usize (Decaps_internal .ML_KEM_768 dk.2 c))
  from_bytes b := ok (if Encaps.KeyCheck .ML_KEM_768 (arr b) then .Ok (arr b) else .Err (.KeyRejected .WrongLength))
  as_bytes ek := ok (asArray 1184#usize ek)
  encaps_internal ek m :=
    let (ss, ct) := Encaps_internal .ML_KEM_768 ek (arr (n := 32#usize) m)
    ok (asArray 32#usize ss, ct)
  ciphertext_from_slice s := ok (if h : s.length = 1088 then some (MlKemCoding.toVec 1088 s.val h) else none)
  ciphertext_as_ref c := ok (asArray 1088#usize c).to_slice
  free_decoded ek := ok ek
  clone ek := ok ek

private def holds (dk : mlkem.DecapKey) (e : 𝔹 1184) (d : 𝔹 2400) : Prop := dk = (e, d)

private theorem keygen (s : Std.Array U8 64#usize) : KeygenHolds mlkem holds s :=
  (WP.spec_ok _).2 (Prod.ext rfl rfl)

theorem xwingGenerate (h : Runs) (h3 : RunsSha3) (hc : ∃ o, CurveIfma o) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% xwing_generate := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, mlkem, h, h3, ho, holds, r, out, hr, fun _ _ s _ => keygen s, trivial⟩

theorem xwingFromSeed (h : Runs) (h3 : RunsSha3) (hc : ∃ o, CurveIfma o) :
    hypotheses_of% xwing_from_seed := by
  obtain ⟨o, ho⟩ := hc
  exact ⟨o, mlkem, h, h3, ho, holds, Std.Array.repeat 32#usize 0#u8, fun s _ => keygen s, trivial⟩

theorem xwingExpand (h : RunsSha3) : hypotheses_of% expand_spec :=
  ⟨h, Std.Array.repeat 32#usize 0#u8, trivial⟩

theorem xwingCombiner (h : RunsSha3) : hypotheses_of% combiner_spec := by
  let b := Std.Array.repeat 32#usize 0#u8
  exact ⟨h, b, b, b, b, trivial⟩

private def bytes : Std.Array U8 1216#usize := Std.Array.repeat 1216#usize 0#u8
private def ek : mid.xwing.EncapKey mlkem :=
  ⟨bytes, mid.xwing.copy 32#usize bytes 1184 (by decide), slice (arr bytes) 0 1184⟩

private theorem keyBytes : EncapsAs mlkem Eq ek (arr bytes) :=
  ⟨rfl, copy_arr 32#usize bytes 1184 (by decide), rfl⟩

theorem xwingKeyBytes : hypotheses_of% xwing_encapsulation_key_bytes :=
  ⟨mlkem, Eq, ek, arr bytes, keyBytes, trivial⟩

theorem xwingCiphertext : hypotheses_of% XWing.ciphertext_new :=
  ⟨mlkem, (Array.repeat 1120#usize 0#u8).to_slice, trivial⟩

theorem xwingParseKey (h : Runs) : hypotheses_of% xwing_parse_encapsulation_key := by
  refine ⟨mlkem, h, Eq, bytes.to_slice, fun _ b _ => ?_, trivial⟩
  cases hc : Encaps.KeyCheck .ML_KEM_768 (arr b) <;> simp [FromBytesHolds, mlkem, hc, WP.spec_ok]

private theorem encaps (e : 𝔹 1184) (m : mid.mlkem.Message) : EncapsHolds mlkem Eq e m := by
  rintro k rfl
  apply (WP.spec_ok _).2
  refine ⟨arr_asArray _ _, (WP.spec_ok _).2 ?_⟩
  rw [Std.Array.val_to_slice, ← arr_toList]
  exact congrArg Vector.toList (arr_asArray 1088#usize _)

theorem xwingEncapsulateOf {o} (h : Runs) (h3 : RunsSha3) (hc : CurveIfma o) (hl : CurveIfmaLadder o)
    (hf : getrandom.Returns 64#usize) : hypotheses_of% xwing_encapsulate := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, mlkem, h, h3, hc, hl, Eq, ek, arr bytes, keyBytes, r, out, hr, fun m _ => encaps _ m, trivial⟩

private abbrev seed := arr (Std.Array.repeat 32#usize 0#u8)

private theorem decapKey (X : Nat → Nat) :
    ∃ k, Expands mlkem X holds k seed := by
  let e := rind.spec.xwing.expandDecapsulationKey X seed
  let b := asArray 32#usize e.skX
  obtain ⟨limbs, hlimbs⟩ := WP.spec_exists (le_to_u64x4_spec b)
  have hb : leNat b.val = rind.spec.xwing.numLE (arr b) := by
    simp [rind.spec.xwing.numLE, leNat, arr_toList, bv, List.map_map, Function.comp_def]
  exact ⟨⟨limbs, asArray 32#usize e.pkX, (e.pkM, e.skM)⟩, rfl,
    by rw [hlimbs, hb, arr_asArray], arr_asArray _ _⟩

theorem xwingPublicKey (h : Runs) : hypotheses_of% xwing_public_key := by
  let X := cpuX25519Base none
  obtain ⟨k, hk⟩ := decapKey X
  have hp : PublicHolds mlkem holds Eq := by
    constructor
    · rintro dk ek d rfl
      exact (WP.spec_ok _).2 rfl
    · rintro ek E rfl
      exact (WP.spec_ok _).2 (arr_asArray _ _)
  exact ⟨mlkem, h, X, holds, Eq, hp, k, seed, hk, trivial⟩

private theorem xwingDecapsulateOf {o} (h : Runs) (h3 : RunsSha3) (hl : CurveIfmaLadder o) :
    hypotheses_of% xwing_decapsulate := by
  obtain ⟨k, hk⟩ := decapKey (cpuX25519Base o)
  have hc : CiphertextHolds mlkem Eq := by
    intro s hs
    change ok (if h : s.length = 1088 then some (MlKemCoding.toVec 1088 s.val h) else none) ⦃ _ => _ ⦄
    rw [dite_eq_left hs]
    exact (WP.spec_ok _).2 ⟨_, rfl, rfl⟩
  have hd : DecapsHolds mlkem holds Eq := by
    rintro dk E D c C rfl rfl
    exact (WP.spec_ok _).2 (arr_asArray _ _)
  exact ⟨o, mlkem, h, h3, hl, holds, Eq, hc, hd, k, seed, hk,
    ⟨Std.Array.repeat 1120#usize 0#u8⟩, trivial⟩

-- BEGIN x86_64
theorem xwingDecapsulate (h : Runs) (h3 : RunsSha3) (hc : NoCurveIfma) (ha : NoAvxIfma) :
    hypotheses_of% xwing_decapsulate :=
  xwingDecapsulateOf (o := none) h h3 ⟨hc, fun _ => ⟨none, ha⟩⟩
-- END x86_64

/- BEGIN aarch64
theorem xwingDecapsulate (h : Runs) (h3 : RunsSha3) (hc : NoCurveIfma) :
    hypotheses_of% xwing_decapsulate :=
  xwingDecapsulateOf (o := none) h h3 hc
END aarch64 -/

namespace xwingApi

-- BEGIN x86_64
abbrev KeyProbe := ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = ok o
abbrev EncapsProbe := ∃ o, low.x86_64.mlkem768_vg.Encaps.check = ok o

private theorem checks (hk : KeyProbe) : MlKemApi.VgKeyPairChecks .ML_KEM_768 := fun _ => hk

private theorem encapsChecks (he : EncapsProbe) : MlKemKem.VgEncapsChecks .ML_KEM_768 := fun _ => he
-- END x86_64

/- BEGIN aarch64
theorem vgKeyChecks : hypotheses_of% XWingApi.vgKeyPairChecks := trivial

theorem vgChecks (h : RunsSha3) : hypotheses_of% XWingApi.vgEncapsChecks := ⟨h, rfl, trivial⟩
END aarch64 -/

theorem generate (h : Runs) (h3 : RunsSha3) (hc : ∃ o, CurveIfma o)
    -- BEGIN x86_64
    (hk : KeyProbe) (he : EncapsProbe)
    -- END x86_64
    (hf : getrandom.Returns 32#usize) : hypotheses_of% XWingApi.keygen := by
  obtain ⟨o, ho⟩ := hc
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨o, h, h3,
    -- BEGIN x86_64
    checks hk, encapsChecks he,
    -- END x86_64
    /- BEGIN aarch64
    XWingApi.vgKeyPairChecks, XWingApi.vgEncapsChecks h3,
    END aarch64 -/
    ho, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem fromSeed (h : Runs) (h3 : RunsSha3) (hc : ∃ o, CurveIfma o)
    -- BEGIN x86_64
    (hk : KeyProbe) (he : EncapsProbe)
    -- END x86_64
    : hypotheses_of% XWingApi.from_seed := by
  obtain ⟨o, ho⟩ := hc
  exact ⟨o, h, h3,
    -- BEGIN x86_64
    checks hk, encapsChecks he,
    -- END x86_64
    /- BEGIN aarch64
    XWingApi.vgKeyPairChecks, XWingApi.vgEncapsChecks h3,
    END aarch64 -/
    ho, (Array.repeat 32#usize 0#u8).to_slice, trivial⟩

theorem parse (h : Runs) (h3 : RunsSha3)
    -- BEGIN x86_64
    (he : EncapsProbe)
    -- END x86_64
    : hypotheses_of% XWingApi.parse_encapsulation_key :=
  ⟨h, h3,
    -- BEGIN x86_64
    encapsChecks he,
    -- END x86_64
    /- BEGIN aarch64
    XWingApi.vgEncapsChecks h3,
    END aarch64 -/
    bytes.to_slice, trivial⟩


private abbrev input := (Array.repeat 32#usize 0#u8).to_slice

private theorem derived (h : Runs) (h3 : RunsSha3) (hc : NoCurveIfma)
    (hkc : MlKemApi.VgKeyPairChecks .ML_KEM_768) (hvg : MlKemKem.VgEncapsChecks .ML_KEM_768) :
    ∃ key seed, KeyAs XWingApi.mlkem XWingApi.DecapAs XWingApi.EkAs (cpuX25519Base none) key seed := by
  have hh (hl : input.length = 32) :
      XWingApi.KeygenHalts (slice (xwing.expanded (MlKemCoding.toVec 32 input.val hl)) 0 32) := by
    have hz : MlKemCoding.toVec 32 input.val hl = Vector.replicate _ 0 := kem.zeros _ 32#usize _
    rw [hz]
    exact rind.witness.mlKem.expandedHalts
  obtain ⟨_, hr⟩ := WP.spec_exists ((XWingApi.from_seed h h3 hkc hvg hc input).1 hh)
  rw [ite_eq_left (show input.length = 32 by decide)] at hr
  obtain ⟨key, seed, _, _, hk⟩ := hr
  exact ⟨key, seed, hk⟩

theorem encapsulate (h : Runs) (h3 : RunsSha3) (hc : NoCurveIfma)
    -- BEGIN x86_64
    (ha : NoAvxIfma) (hk : KeyProbe) (he : EncapsProbe)
    -- END x86_64
    (hf : getrandom.Returns 64#usize) : hypotheses_of% XWingApi.encapsulate := by
  -- BEGIN x86_64
  have hl : CurveIfmaLadder none := ⟨hc, fun _ => ⟨none, ha⟩⟩
  have hkc := checks hk
  have hvg := encapsChecks he
  -- END x86_64
  /- BEGIN aarch64
  have hl : CurveIfmaLadder none := hc
  have hkc := XWingApi.vgKeyPairChecks
  have hvg := XWingApi.vgEncapsChecks h3
  END aarch64 -/
  obtain ⟨key, seed, hd⟩ := derived h h3 hc hkc hvg
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨none, h, h3, hl, hvg, key.public, _, hd.cached, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem decapsulate (h : Runs) (h3 : RunsSha3) (hc : NoCurveIfma)
    -- BEGIN x86_64
    (ha : NoAvxIfma) (hk : KeyProbe) (he : EncapsProbe)
    -- END x86_64
    : hypotheses_of% XWingApi.decapsulate := by
  -- BEGIN x86_64
  have hl : CurveIfmaLadder none := ⟨hc, fun _ => ⟨none, ha⟩⟩
  have hkc := checks hk
  have hvg := encapsChecks he
  -- END x86_64
  /- BEGIN aarch64
  have hl : CurveIfmaLadder none := hc
  have hkc := XWingApi.vgKeyPairChecks
  have hvg := XWingApi.vgEncapsChecks h3
  END aarch64 -/
  obtain ⟨key, seed, hd⟩ := derived h h3 hc hkc hvg
  exact ⟨none, h, h3, hkc, hl, key, seed, hd, ⟨Array.repeat 1120#usize 0#u8⟩, trivial⟩

end xwingApi

theorem mlkemDecapPanicFree (h : Runs) (h3 : RunsSha3) : hypotheses_of% mlkem_decapsulate_panic_free := by
  -- BEGIN x86_64
  obtain ⟨_, hs, _, ps, sk, hkc, h8x, d, hk, c, _⟩ := kem.decapsulate h h3
  exact ⟨h, hs, h3, ps, sk, d, hk, fun he hp => ⟨hkc he hp, h8x he hp⟩, c, trivial⟩
  -- END x86_64
  /- BEGIN aarch64
  obtain ⟨_, hs, _, ps, sk, hkc, d, hk, c, _⟩ := kem.decapsulate h h3
  exact ⟨h, hs, h3, ps, sk, d, hk, hkc, c, trivial⟩
  END aarch64 -/

end rind.x86_64.witness
