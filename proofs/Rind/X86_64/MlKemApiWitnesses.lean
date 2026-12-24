module
public import Rind.HypothesisWitness
public import Rind.MlKemSampleWitnesses
public import Rind.X86_64.MlKemApi
-- portable: public import Rind.X86_64.MlKem
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem
namespace rind.x86_64.witness.kem
open rind.x86_64.mlkem MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemSample MlKemKeygen MlKemKem MlKemDecapKey MlKemApi

/-! ML-KEM-512 exercises the two-way parameter set without a VG or eight-way probe.
The stored hash is the FIPS 203 hash of the encoded public key. The decoded cache
can be empty, as it is when the API receives an undecoded key. -/

open rind.witness.mlKem

private abbrev ps : ParameterSet := .ML_KEM_512
private abbrev X := Marker ps
private theorem hP : IsSet ps (base ps) := base_set ps
theorem hkc : VgKeyPairChecks .ML_KEM_512 := keyPairProbe_of_ne (by decide)
theorem hvc : VgEncapsChecks .ML_KEM_512 := encapsProbe_of_ne (by decide)
-- BEGIN x86_64
private theorem h8x : Probes8x (k ps) := fun h => by cases h
-- END x86_64

private abbrev ekBytes : EkBytes ps := Array.repeat 800#usize 0#u8
private abbrev ctBytes : CtBytes ps := Array.repeat 768#usize 0#u8
private abbrev bytes32 := Array.repeat 32#usize 0#u8
private abbrev seed := Array.repeat 64#usize 0#u8
private abbrev E := toVec _ ekBytes.val (ek_length ps ekBytes)
private def packed (v : 𝔹 32) : Array U8 32#usize := Array.from (v.toList.map (@UScalar.mk UScalarTy.U8)) (by simp)
private abbrev hash := packed (H E)
theorem zeros (m : ℕ) (n : Usize) (h : (Array.repeat n 0#u8).val.length = m) :
    toVec m (Array.repeat n 0#u8).val h = Vector.replicate m (0 : Byte) := by
  apply Vector.ext
  intro i hi
  have hn : i < n.val := by simp at h; omega
  rw [toVec_getElem, Array.repeat_val, List.getElem!_replicate _ hn]
  simp

private theorem hashEq (v : 𝔹 32) : toVec 32 (packed v).val (packed v).property = v := by
  apply Vector.toList_inj.mp
  simp [MlKemCbd.toVec_toList, packed, bv, List.map_map, Function.comp_def]

private def ek : EncapKey ps X := ⟨ekBytes, hash, true, none⟩
private theorem has : EkHas ps ek E := ⟨rfl, fun _ => hashEq _, fun _ hd => by cases hd⟩
private def dk : DecapKey ps X := ⟨ek, Array.repeat 2#usize (Array.repeat 384#usize 0#u8), bytes32⟩
private def D := dkBytes ps dk.dk_pke ekBytes hash bytes32
private noncomputable def sk : high.kem.Impl.DecapsulationKey (alg ps) := ⟨dk, ⟨ek⟩, ⟨seed, 0#u64⟩⟩

-- Keep the key symbolic while slicing its encoding. Otherwise kernel replay
-- can reduce the entire FIPS hash of the concrete 800-byte public key.
private theorem keyHoldsOf (key : DecapKey ps X) {e : 𝔹 (384 * k ps + 32)}
    (he : EkHas ps key.ek_pke e) (hh : key.ek_pke.hashed = true) :
    KeyHolds ps ⟨key, ⟨key.ek_pke⟩, ⟨seed, 0#u64⟩⟩
      (dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z) := by
  let d := dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z
  have hf := enc_flat_length ps key.dk_pke
  have hekl := ek_length ps key.ek_pke.bytes
  have hhl : key.ek_pke.h_ek.val.length = 32 := key.ek_pke.h_ek.property
  have hE : dkEk ps d = e := by
    rw [← he.bytes]
    unfold dkEk d dkBytes
    rw [slice_toVec]
    apply toVec_congr
    simp [sub, hf, hekl]
  have hH : slice d (768 * k ps + 32) 32 = H e := by
    rw [← he.h_ek hh]
    unfold d dkBytes
    rw [slice_toVec]
    apply toVec_congr
    simp [sub, List.drop_append, hf, hekl, hhl]
  have hk : EkHas ps key.ek_pke (dkEk ps d) := hE.symm ▸ he
  exact ⟨⟨rfl, hk⟩, (decapsKeyCheck_iff ps d).2 (by rw [hH, hE]), hk⟩

private theorem keyHolds : KeyHolds ps sk D := keyHoldsOf dk has rfl

/-- The same ML-KEM-512 key for both HPKE directions. Its public seed is
zero, so all four matrix entries finish rejection sampling. -/
theorem key512 : ∃ key : high.kem.Impl.DecapsulationKey (alg .ML_KEM_512),
    ∃ d, KeyHolds .ML_KEM_512 key d ∧ ∀ i : ℕ, i < 2 → ∀ j : ℕ, j < 2 →
      Halts (Vector.append (Vector.append (slice (dkEk .ML_KEM_512 d) 768 32)
        #v[(i : Byte)]) #v[(j : Byte)]).toList := by
  refine ⟨sk, D, keyHolds, ?_⟩
  have he : dkEk ps D = E := keyHolds.public.bytes.symm
  rw [he, show E = Vector.replicate _ 0 from zeros _ _ _, sliceZeros]
  intro i hi j hj
  exact zeroHalts i (by omega) j (by omega)

theorem simd (h : RunsSha3) : Simd := by
  unfold RunsSha3 at h
  unfold Simd
  tauto

theorem fromSeed (h : Runs) (h3 : RunsSha3) : hypotheses_of% from_seed_fips :=
  ⟨h, simd h3, h3, ps, h8x, hkc, hvc, seed.to_slice, trivial⟩

theorem generate (h : Runs) (h3 : RunsSha3) (hf : getrandom.Returns 64#usize) :
    hypotheses_of% generate_fips := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, simd h3, h3, ps, h8x, hkc, hvc, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem newKey (h : Runs) (h3 : RunsSha3) : hypotheses_of% new_fips :=
  ⟨h, simd h3, h3, ps, h8x, hvc, ekBytes.to_slice, trivial⟩

theorem encapsulate (h : Runs) (h3 : RunsSha3) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% encapsulate_fips := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  exact ⟨h, simd h3, h3, ps, h8x, hvc, ⟨ek⟩, E, has, r, out, getrandom.fill_length hr, hr, trivial⟩

theorem message (h : Runs) (h3 : RunsSha3) : hypotheses_of% message_encapsulate_fips :=
  ⟨h, simd h3, h3, ps, h8x, hvc, bytes32, ⟨ek⟩, E, has, trivial⟩

theorem decapsulate (h : Runs) (h3 : RunsSha3) : hypotheses_of% decapsulate_fips :=
  ⟨h, simd h3, h3, ps, sk, fun _ _ => hkc,
    -- BEGIN x86_64
    fun _ _ => h8x,
    -- END x86_64
    D, keyHolds, ctBytes, trivial⟩

theorem ciphertextNew : hypotheses_of% ciphertext_new_spec := ⟨ps, ctBytes.to_slice, trivial⟩

theorem encode : hypotheses_of% MlKemDecapKey.encode_spec := ⟨ps, X, base ps, hP, dk, trivial⟩

theorem undecoded (h3 : RunsSha3) : hypotheses_of% decaps_undecoded_fips :=
  ⟨simd h3, h3, ps, h8x, X, base ps, hP, vg_key_pair_checks ps hkc, dk, ek, rfl, rfl, ctBytes, trivial⟩

-- BEGIN x86_64
theorem decrypt (hs : Simd) : hypotheses_of% kpke_decrypt_fips :=
  ⟨hs, ps, X, base ps, hP, dk, ctBytes, trivial⟩

theorem decoded (h : RunsSha3) : hypotheses_of% decoded_new_spec :=
  ⟨simd h, h, ps, h8x, X, base ps, hP, ekBytes, trivial⟩

theorem parse (h : RunsSha3) : hypotheses_of% MlKemKem.parse_mitigated_fips :=
  ⟨simd h, h, ps, h8x, hvc, X, base ps, hP, ekBytes, trivial⟩

private abbrev dkBytesZero : DkBytes ps := Array.repeat 1632#usize 0#u8

theorem load (h : RunsSha3) : hypotheses_of% from_bytes_mitigated_fips :=
  ⟨simd h, h, ps, h8x, X, base ps, hP, dkBytesZero, trivial⟩

theorem parseDk (h : RunsSha3) : hypotheses_of% MlKemDecapKey.parse_mitigated_fips :=
  ⟨simd h, h, ps, h8x, X, base ps, hP, dkBytesZero, trivial⟩

theorem kpke (h : RunsSha3) : hypotheses_of% kpke_keygen_fips :=
  ⟨simd h, h, ps, h8x, X, base ps, hP, bytes32, trivial⟩

theorem keygen (h : RunsSha3) : hypotheses_of% keygen_mitigated_fips :=
  ⟨simd h, h, ps, h8x, X, base ps, hP, vg_key_pair_checks ps hkc, seed, trivial⟩

theorem encap (h : RunsSha3) : hypotheses_of% encaps_mitigated_fips :=
  ⟨simd h, h, ps, h8x, hvc, X, base ps, hP, ek, E, has, bytes32, trivial⟩

theorem parsed (h : RunsSha3) : hypotheses_of% decaps_parsed_fips :=
  ⟨simd h, h, ps, X, base ps, hP, dk, fun _ => vg_key_pair_checks ps hkc, fun _ => h8x,
    D, keyHolds.check, keyHolds.key, ctBytes, trivial⟩

private theorem decodedZero (h : RunsSha3) : ∃ d : Decoded ps X, EkDecoded ps d E := by
  apply WP.spec_exists
  apply (decoded_new_spec (simd h) h ps h8x (base ps) hP ekBytes).1
  intro i hi j hj
  have hE : E = Vector.replicate _ 0 := zeros _ _ _
  change i < 2 at hi
  change j < 2 at hj
  unfold E at hE
  rw [hE, sliceZeros]
  exact zeroHalts i (by omega) j (by omega)

theorem encrypt (h : RunsSha3) : hypotheses_of% MlKemEncrypt.kpke_encrypt_fips := by
  obtain ⟨d, hd⟩ := decodedZero h
  exact ⟨simd h, h, ps, X, base ps, hP, d, E, hd, bytes32, bytes32, trivial⟩

theorem encapsRind (h : RunsSha3) : hypotheses_of% encaps_rind_fips := by
  obtain ⟨d, hd⟩ := decodedZero h
  exact ⟨simd h, h, ps, X, base ps, hP, ek, E, hashEq _, d, hd, bytes32, trivial⟩

theorem decapsRind (h : RunsSha3) : hypotheses_of% decaps_rind_fips := by
  obtain ⟨d, hd⟩ := decodedZero h
  exact ⟨simd h, h, ps, X, base ps, hP, dk, d, hd, ctBytes, trivial⟩

theorem decaps (h : RunsSha3) : hypotheses_of% decaps_mitigated_fips := by
  obtain ⟨d, hd⟩ := decodedZero h
  exact ⟨simd h, h, ps, X, base ps, hP, dk, { ek with decoded := some d }, d,
    Or.inr ⟨rfl, rfl⟩, hd, ctBytes, trivial⟩
-- END x86_64

-- portable: theorem dispatch : hypotheses_of% portable_dispatch := ⟨ps, trivial⟩

-- portable: theorem loadSafe (h : Runs) (h3 : RunsSha3) : hypotheses_of% mlkem_encapsulation_key_new_panic_free :=
-- portable:   ⟨h, h3, ps, ekBytes.to_slice, trivial⟩
-- portable: theorem decapsulateSafe (h : Runs) (h3 : RunsSha3) : hypotheses_of% mlkem_decapsulate_panic_free :=
-- portable:   ⟨h, h3, ps, sk, D, keyHolds, ctBytes, trivial⟩

theorem toSeed (h : Runs) (held : low.entry.Entry.assert_secret_held = ok ()) :
    hypotheses_of% to_seed_spec := ⟨h, held, ps, sk, trivial⟩

theorem toBytes (h : Runs) : hypotheses_of% MlKemApi.to_bytes_spec := ⟨h, ps, sk, D, keyHolds, trivial⟩

theorem publicKey : hypotheses_of% public_key_spec := ⟨ps, sk, trivial⟩

theorem keyRef : hypotheses_of% encapsulation_key_as_ref_spec := ⟨ps, ⟨ek⟩, E, has, trivial⟩

theorem cipherRef : hypotheses_of% ciphertext_as_ref_spec := ⟨ps, ctBytes, trivial⟩

theorem secretRef : hypotheses_of% shared_secret_as_ref_spec := ⟨ps, bytes32, trivial⟩

end rind.x86_64.witness.kem
