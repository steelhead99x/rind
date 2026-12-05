import Rind.X86_64.MlKemApi
import Rind.X86_64.MlKemVgSpec
import Rind.X86_64.VgMlKem
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.vgMlKem

/-!
# ML-KEM-768 on pyca/verified-garbage's routines on x86_64

`mid::mlkem` runs VG's routines where `low::x86_64::mlkem768_vg` offers them:
encapsulation and its key check on every x86_64 CPU (`VgEncapsRuns`), and key
generation and decapsulation with AVX-512, where `KeyPair::check` finds a
token. `Rind/X86_64/VgMlKem.lean`'s axioms state what each routine returns
over VG's FIPS 203 spec, and `Rind/X86_64/MlKemVgSpec.lean` that VG's spec is
SymCrypt's, so here the glue around them is FIPS 203's, as
`Rind/X86_64/MlKemKem.lean` proves it where rind's arithmetic runs:

* `parse_mitigated_vg_fips`: `EncapKey::parse_mitigated` accepts a key exactly
  when FIPS 203's encapsulation key check does, through VG's check, and keeps
  its bytes alone (`EkVg`), with no hash, which VG's encapsulation computes;
* `encaps_mitigated_vg_fips`: `EncapKey::encaps_mitigated` is
  `ML-KEM.Encaps_internal` for such a key, through VG's encapsulation, given
  `H(ek)` where the key holds it;
* `keygen_mitigated_vg_fips`: `DecapKey::keygen_mitigated` is
  `ML-KEM.KeyGen_internal` whichever routine runs, encoding VG's key as
  FIPS 203's `dk` without the decoded form rind's arithmetic reads (`DkVg`);
* `decaps_mitigated_vg_fips`: `DecapKey::decaps_mitigated` of such a key is
  `ML-KEM.Decaps_internal`, through VG's decapsulation of the key's encoding
  where it runs.

Each falls back to rind's arithmetic where a routine reports that a
`SampleNTT` reached VG's bound, and that fallback assumes `SampleNTT`
finishes on the matrix's inputs (`Halts`), as every theorem that runs rind's
sampling does; a key VG generated carries that fact from VG's own key
generation, which sampled the same matrix.
-/

namespace rind.x86_64

namespace MlKemVg

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample MlKemKeygen MlKemKem MlKemDecapKey
open MlKemApi MlKemVgSpec
open MlKemCbd (toVec_toList)
open MlKemSample (toVec_congr)
open scoped Spec.Notations

/-- VG's encapsulation runs: `Encaps::check`, which reads only the CPU, finds
a token, as it does on every x86_64 CPU. -/
def VgEncapsRuns : Prop := ∃ e, low.x86_64.mlkem768_vg.Encaps.check = ok (some e)

/-- `KeyPair::check`, which reads only the CPU, returns. -/
def VgKeyPairChecks : Prop := ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = ok o

theorem vgBytes_toVec {n : Usize} (a : Std.Array U8 n) (m : ℕ) (h : a.val.length = m) :
    vgBytes a = (toVec m a.val h).toList := by
  rw [toVec_toList]; rfl

theorem vg_array_eq {L : Usize} (s : Slice U8) (a : Std.Array U8 L) (h : s.val = a.val) :
    mid.mlkem.vg_array L s = ok a := by
  unfold mid.mlkem.vg_array
  rw [try_from_ok L s (by rw [Slice.length, h]; exact a.property)]
  simp only [core.result.Result.expect, bind_ok]
  congr 1
  apply Std.Array.ext
  simp [h]

theorem vg_encaps_some (hc : VgEncapsRuns) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) :
    ∃ e, mid.mlkem.vg_encaps P = ok (some e) := by
  obtain ⟨e, he⟩ := hc
  refine ⟨e, ?_⟩
  unfold mid.mlkem.vg_encaps
  simp only [hP.K, bind_ok]
  exact he

theorem vg_key_pair_eq (hc : VgKeyPairChecks) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) :
    ∃ o, mid.mlkem.vg_key_pair P = ok o := by
  obtain ⟨o, ho⟩ := hc
  refine ⟨o, ?_⟩
  unfold mid.mlkem.vg_key_pair
  simp only [hP.K, bind_ok]
  exact ho

/-! ## Encapsulation keys -/

/-- The encapsulation key `ek` holds `E`: its bytes, their hash where it
holds one, and the decoded form rind's encryption reads where it holds one,
with the hash. A key VG's check accepted holds neither. -/
structure EkVg {X : Type} (ek : mid.mlkem.EncapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc)
    (E : 𝔹 1184) : Prop where
  bytes : toVec 1184 ek.bytes.val ek.bytes.property = E
  h_ek : ek.hashed = true → toVec 32 ek.h_ek.val ek.h_ek.property = H E
  decoded : ∀ D, ek.decoded = some D → EkDecoded D E ∧ ek.hashed = true

theorem EkHas.vg {X : Type} {ek : mid.mlkem.EncapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc}
    {E : 𝔹 1184} (h : EkHas ek E) : EkVg ek E :=
  ⟨h.bytes, fun _ => h.h_ek, fun D hD => ⟨h.decoded D hD, h.hashed⟩⟩

/-- `EncapKey::parse_mitigated`, which `Params::parse` runs, where VG's
encapsulation runs: it accepts the key exactly when FIPS 203's encapsulation
key check does (`Encaps.KeyCheck`, section 7.2), through VG's check, and the
key it returns holds its bytes, with neither a hash nor a decoded form. -/
theorem parse_mitigated_vg_fips (hc : VgEncapsRuns) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) (input : EkBytes) :
    mid.mlkem.EncapKey.parse_mitigated P input ⦃ r => match r with
      | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = true ∧
          EkVg ek (toVec 1184 input.val input.property) ∧ ek.decoded = none
      | .Err _ => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = false ⦄ := by
  obtain ⟨e, he⟩ := vg_encaps_some hc P hP
  unfold mid.mlkem.EncapKey.parse_mitigated
  simp only [he, hP.ek.as_ref, hP.ek.clone, Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
  rw [vg_array_eq _ input (by simp)]
  simp only [bind_ok]
  step with vg_mlkem768_check_ek_spec e input as ⟨b, hb⟩
  rw [vgBytes_toVec input 1184 input.property, ekCheck_vg] at hb
  subst hb
  split
  · rename_i hk
    apply (WP.spec_ok _).2
    exact ⟨hk, ⟨rfl, (fun h => absurd h (by simp)), (fun D hD => absurd hD (by simp))⟩, rfl⟩
  · rename_i hk
    unfold error.Error.Insts.CoreConvertFromKeyFormatError.from
    simp only [bind_ok, WP.spec_ok]
    simpa using hk

/-- `EncapKey::encaps_mitigated`, which `Params::encaps` runs, is FIPS 203's
`ML-KEM.Encaps_internal` for ML-KEM-768 where VG's encapsulation runs, for an
encapsulation key that holds `E`: through its decoded form and hash, if it
holds them, and otherwise through VG's encapsulation, given `H(E)` where the
key holds it, or, where VG's routine reaches its bound, through
`Decoded::new`, given that `SampleNTT` finishes on each of the matrix's
inputs. -/
theorem encaps_mitigated_vg_fips (hv : Simd) (h : RunsSha3) (hc : VgEncapsRuns) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P)
    (ek : mid.mlkem.EncapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (E : 𝔹 1184) (he : EkVg ek E)
    (hH : ek.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (m : mid.mlkem.Message) :
    mid.mlkem.EncapKey.encaps_mitigated P ek m ⦃ r =>
      toVec 32 r.1.val r.1.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).1 ∧
        toVec 1088 r.2.val r.2.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold mid.mlkem.EncapKey.encaps_mitigated
  simp only [low.ct.secret_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
  cases hd : ek.decoded with
  | some D =>
    obtain ⟨hD, hs⟩ := he.decoded D hd
    exact encaps_rind_fips hv h P hP ek E (he.h_ek hs) D hD m
  | none =>
    obtain ⟨e, hve⟩ := vg_encaps_some hc P hP
    have hE := he.bytes
    simp only [hve, hP.ek.as_ref, Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
    have hthen : core.bool.Bool.then_some ek.hashed ek.h_ek =
        ok (if ek.hashed then some ek.h_ek else none) := by
      cases ek.hashed <;> simp [core.bool.Bool.then_some]
    rw [hthen, vg_array_eq _ ek.bytes (by simp)]
    simp only [bind_ok]
    have hh : ∀ h', (if ek.hashed then some ek.h_ek else none) = some h' →
        vgBytes h' = VG.Spec.MlKem.H (vgBytes ek.bytes) := by
      intro h' hh'
      cases hs : ek.hashed <;> rw [hs] at hh'
      · cases hh'
      · cases hh'
        rw [vgBytes_toVec ek.h_ek 32 ek.h_ek.property, he.h_ek hs, vgBytes_toVec ek.bytes 1184 ek.bytes.property, hE, H_vg]
    step with vg_mlkem768_encaps_spec e ek.bytes _ m hh as ⟨o, ho⟩
    simp only [mid.mlkem.vg_ran, bind_ok]
    cases o with
    | none =>
      simp only [hP.ek.clone, bind_ok]
      subst hE
      step with decoded_new_spec hv h P hP ek.bytes (hH hd) as ⟨D, hD⟩
      simp only [decoded_clone P hP, bind_ok]
      step with encap_key_new_spec h P hP ek.bytes _ as ⟨ek', hb', hh', hs', hd'⟩
      exact encaps_rind_fips hv h P hP ek' _ (h_eq _ _ _ (by rw [toVec_toList]; exact hh')) _ hD m
    | some kc =>
      obtain ⟨k', c⟩ := kc
      obtain ⟨iters, hi⟩ := ho
      rw [vgBytes_toVec ek.bytes 1184 ek.bytes.property, vgBytes_toVec m 32 m.property, hE] at hi
      have hr := encapsInternal_vg iters E _ _ hi
      simp only [Prod.mk.injEq] at hr
      obtain ⟨hk, hcv⟩ := hr
      split
      next heq => simp at heq
      next p heq =>
        simp only [Option.some.injEq] at heq
        subst heq
        simp only [uncurry_apply_pair, hP.ct.from_slice c.to_slice (by simp), ofOption,
          core.option.Option.unwrap, low.ct.into_public, bind_ok]
        apply (WP.spec_ok _).2
        refine ⟨Vector.toList_inj.mp ?_, Vector.toList_inj.mp ?_⟩
        · rw [← vgBytes_toVec, hk]
        · rw [← hcv, toVec_toList]
          simp [vgBytes, bv]

/-! ## Decapsulation keys -/

/-- `key` holds the fields of the decapsulation key that `D` encodes, and its
encapsulation key holds the `ek` that `D` holds, with that key's hash, and
the decoded form rind's arithmetic reads where it holds one; where it holds
none, as for a key VG generated, `SampleNTT` finishes on each of the matrix's
inputs, which rind's arithmetic then samples. -/
structure DkVg {X : Type} (key : mid.mlkem.DecapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc)
    (D : 𝔹 2400) : Prop where
  bytes : dkBytes key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z = D
  ek : EkHas key.ek_pke (dkEk D)
  halts : key.ek_pke.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts (slice (dkEk D) 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList

theorem DkHolds.vg {X : Type} {key : mid.mlkem.DecapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc}
    {D : 𝔹 2400} (h : DkHolds key D) : DkVg key D :=
  ⟨h.bytes, EkHolds.has h.ek, fun hd => by obtain ⟨_, hD, _⟩ := h.ek.decoded; rw [hd] at hD; cases hD⟩

/-- `DecapKey::decode` without its decoded form splits `dk` into its fields. -/
theorem decode_false_spec {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) (dk : DkBytes) :
    mid.mlkem.DecapKey.decode P dk false ⦃ key =>
      dkBytes key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z = toVec 2400 dk.val dk.property ∧
        toVec 1184 key.ek_pke.bytes.val key.ek_pke.bytes.property = dkEk (toVec 2400 dk.val dk.property) ∧
        toVec 32 key.ek_pke.h_ek.val key.ek_pke.h_ek.property = slice (toVec 2400 dk.val dk.property) 2336 32 ∧
        key.ek_pke.hashed = true ∧ key.ek_pke.decoded = none ⦄ := by
  have hdl : dk.val.length = 2400 := dk.property
  unfold mid.mlkem.DecapKey.decode
  simp only [hP.dk.as_ref, hP.K, hP.enc.filled, hP.enc.as_mut, bind_ok]
  step as ⟨s, hs⟩
  step as ⟨i1, hi1⟩
  step as ⟨dk_pke, rest, h1l, h2l, h1v, h2v⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨ek, rest1, h3l, h4l, h3v, h4v⟩
  step as ⟨h_ek, z, h5l, h6l, h5v, h6v⟩
  step as ⟨s1, back, hs1v, hs1l, hback⟩
  have hfl : (s1.val.flatMap (·.val)).length = 1152 := by
    rw [flat_length]; simp [hs1l]
  step with as_flattened_mut_back_spec s1 (by rw [hfl]; scalar_tac) as ⟨s2, fback, hs2v, hfback⟩
  step as ⟨s3, hs3⟩
  have hsl : s.val.length = 2400 := by rw [hs, hdl]
  have hekl : ek.length = 1184 := by rw [h3l, hi3, hi2]
  have hzl : z.length = 32 := by
    rw [h6l, h4l, h2l, hi3, hi2, hi1]; show s.val.length - _ - _ - _ = _; rw [hsl]
  obtain ⟨hl4, hc4⟩ := hfback s3 (by rw [hs3, h1l, hi1, hs1l])
  rw [hP.ek.from_slice ek hekl]
  simp only [core.option.Option.unwrap, ofOption, bind_ok, Bool.false_eq_true, ↓reduceIte]
  have hekv : ek.val = sub dk.val 1152 1184 := by
    rw [h3v, h2v, hs, hi3, hi2, hi1]
  have hE : toVec 1184 (Std.Array.from (n := 1184#usize) ek.val hekl).val (Std.Array.property _) =
      dkEk (toVec 2400 dk.val dk.property) := by
    rw [dkEk, slice_toVec]
    exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hekv])
  rw [try_copy_eq 32#usize _ h_ek h5l, try_copy_eq 32#usize _ z hzl]
  simp only [core.result.Result.unwrap, bind_ok]
  apply (WP.spec_ok _).2
  have hhv : h_ek.val = sub dk.val 2336 32 := by
    rw [h5v, h4v, h2v, hs, hi3, hi2, hi1]
    simp [sub, List.drop_drop]
  have hzv : z.val = sub dk.val 2368 32 := by
    rw [h6v, h4v, h2v, hs, hi3, hi2, hi1]
    simp [sub, List.drop_drop, List.take_of_length_le, hdl]
  have hpv : ((back (fback s3)).val.flatMap (·.val)) = sub dk.val 0 1152 := by
    apply flat_sub3 _ (back (fback s3)).property _ (sub_length _ _ _ (by omega))
    intro j hj
    rw [hback _ (by rw [hl4, hs1l]), hc4 j (by rw [hs1l]; exact hj), hs3, h1v, hi1, hs]
    simp [sub, List.drop_take, List.take_take]
  refine ⟨?_, hE, ?_, rfl, rfl⟩
  · unfold dkBytes
    apply toVec_congr
    simp only [Std.Array.from_val]
    rw [hpv, hekv, hhv, hzv, sub_append, sub_append, sub_append, sub_all _ _ hdl]
  · rw [slice_toVec]
    exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hhv])

/-- `keygen_mitigated`'s body where rind's arithmetic runs, which
`MlKemKem.keygen_mitigated_fips` proves where VG's key generation does not
run, and which runs too where VG's reaches its bound. -/
theorem keygen_rind_fips (hv : Simd) (h : RunsSha3) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) (seed : Std.Array U8 64#usize)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts ((kgG (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    (do
      let s ← lift (Std.Array.to_slice seed)
      let (d, z) ← core.slice.Slice.split_at s 32#usize
      let r ← core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 d
      let a ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r
      let d1 ← low.ct.into_secret a
      let (ek_pke, dk_pke) ← mid.mlkem.DecapKey.kpke_keygen P d1
      let r1 ← core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 z
      let a1 ← core.result.Result.unwrap core.fmt.DebugTryFromSliceError r1
      let a2 ← low.ct.into_secret a1
      ok ({ ek_pke, dk_pke, z := a2 } : mid.mlkem.DecapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc)) ⦃ key =>
      DkVg key (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2 ⦄ := by
  have hsl : seed.val.length = 64 := seed.property
  step as ⟨s, hs⟩
  step as ⟨d1, z1, hdl, hzl, hdv, hzv⟩
  have hzl' : z1.length = 32 := by rw [hzl]; show s.val.length - 32 = 32; rw [hs, Std.Array.val_to_slice, hsl]
  rw [try_copy_eq 32#usize _ d1 hdl, try_copy_eq 32#usize _ z1 hzl']
  simp only [core.result.Result.unwrap, low.ct.into_secret, bind_ok]
  have hd : toVec 32 (Std.Array.from (n := 32#usize) d1.val hdl).val (Std.Array.property _) = seedD seed := by
    apply toVec_congr
    rw [Std.Array.from_val, hdv, hs, Std.Array.val_to_slice]
    simp [sub]
  have hz : toVec 32 (Std.Array.from (n := 32#usize) z1.val hzl').val (Std.Array.property _) = seedZ seed := by
    apply toVec_congr
    rw [Std.Array.from_val, hzv, hs, Std.Array.val_to_slice]
    simp [sub, List.take_of_length_le, hsl]
  step with kpke_keygen_fips hv h P hP _ (by rw [hd]; exact hH) as ⟨ek, dk, hek, hdk, hk⟩
  rw [hd] at hek hdk
  obtain ⟨hdkEk, -⟩ := keygen_dkEk (seedD seed) (seedZ seed)
  have hb : dkBytes dk ek.bytes ek.h_ek (Std.Array.from (n := 32#usize) z1.val hzl') =
      (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2 := by
    apply Vector.toList_inj.mp
    unfold dkBytes
    rw [toVec_toList, keygen_internal_snd, ← hdk, ← hek, ← hk.h_ek, ← hz]
    unfold dkPke
    simp only [bv, List.map_append, toVec_toList]
  refine DkHolds.vg ⟨hb, ?_⟩
  rw [hdkEk, show (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).1 =
    (K_PKE.KeyGen .ML_KEM_768 (seedD seed)).1 from rfl, ← hek]
  exact hk

theorem seed_take (seed : Std.Array U8 64#usize) : (vgBytes seed).take 32 = (seedD seed).toList := by
  rw [toVec_toList]; simp [vgBytes, bv, sub, List.map_take]

theorem seed_drop (seed : Std.Array U8 64#usize) : (vgBytes seed).drop 32 = (seedZ seed).toList := by
  have hsl : seed.val.length = 64 := seed.property
  rw [toVec_toList]; simp [vgBytes, bv, sub, List.map_drop, List.take_of_length_le, hsl]

/-- The seed `ρ` of the matrix of `KeyGen_internal(d, z)`'s key is `G(d ‖ k)`'s
first half, which `K-PKE.KeyGen` samples the matrix from. -/
theorem keygen_rho (d z : 𝔹 32) :
    slice (dkEk (KeyGen_internal .ML_KEM_768 d z).2) 1152 32 = (kgG d).1 := by
  obtain ⟨hdkEk, -⟩ := keygen_dkEk d z
  rw [hdkEk]
  apply Vector.toList_inj.mp
  rw [rind.spec.vgMlKem.slice_toList, show (KeyGen_internal .ML_KEM_768 d z).1 = (K_PKE.KeyGen .ML_KEM_768 d).1 from rfl,
    (keygen_eq d).1]
  have hl : (enc3 (kgT (kgG d).1 (kgG d).2)).length = 1152 := by simp [enc3]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    List.take_of_length_le (by simp)]

/-- `keygen_mitigated`, which `Params::keygen` runs, is FIPS 203's
`ML-KEM.KeyGen_internal` for ML-KEM-768 from the seed `d ‖ z`, whichever
routine runs: VG's with AVX-512, whose decapsulation key `keygen_mitigated`
splits into the key's fields, without the decoded form rind's arithmetic
reads, and rind's otherwise or where VG's reaches its bound, given that
`SampleNTT` finishes on each of the matrix's inputs. -/
theorem keygen_mitigated_vg_fips (hv : Simd) (h : RunsSha3) (hk : VgKeyPairChecks) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) (seed : Std.Array U8 64#usize)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts ((kgG (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.keygen_mitigated P seed ⦃ key =>
      DkVg key (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2 ⦄ := by
  obtain ⟨o, ho⟩ := vg_key_pair_eq hk P hP
  unfold mid.mlkem.DecapKey.keygen_mitigated
  simp only [ho, bind_ok]
  cases o with
  | none => exact keygen_rind_fips hv h P hP seed hH
  | some vg =>
    simp only
    step with vg_mlkem768_keygen_spec vg seed as ⟨r, hr⟩
    simp only [mid.mlkem.vg_ran, bind_ok]
    cases r with
    | none => exact keygen_rind_fips hv h P hP seed hH
    | some dk =>
      simp only [lift, hP.dk.from_slice dk.to_slice (by simp), core.option.Option.unwrap, ofOption, bind_ok]
      step with decode_false_spec P hP _ as ⟨key, hkb, hke, hkh, hks, hkd⟩
      simp only [hP.ek.clone, low.ct.into_public, bind_ok]
      apply (WP.spec_ok _).2
      obtain ⟨iters, hi⟩ := hr
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hi
      rw [seed_take, seed_drop] at hpr
      obtain ⟨hpe, hH'⟩ := keyGenInternal_vg iters _ _ pr hpr
      have hD : toVec 2400 (Std.Array.from (n := 2400#usize) dk.to_slice.val (by simp)).val (Std.Array.property _) =
          (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2 := by
        have hv' : vgBytes dk = (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2.toList := by
          rw [← hpr2, hpe]
        apply Vector.toList_inj.mp
        rw [toVec_toList, Std.Array.from_val, Std.Array.val_to_slice]
        exact hv'
      rw [hD] at hkb hke hkh
      obtain ⟨-, hc⟩ := keygen_dkEk (seedD seed) (seedZ seed)
      refine ⟨hkb, ⟨hke, ?_, hks, fun D' hD' => by rw [hkd] at hD'; cases hD'⟩, fun _ i hi j hj => ?_⟩
      · rw [hkh, ← (decapsKeyCheck_iff _).mp hc]
      · rw [keygen_rho]
        exact hH' j hj i hi

/-- `decaps_mitigated`, which `Params::decaps` runs, of a key that holds the
FIPS 203 decapsulation key `D` (`DkVg`) is FIPS 203's `ML-KEM.Decaps_internal`
for ML-KEM-768 on `D`: through rind's arithmetic for a key that holds its
encapsulation key's decoded form, and otherwise through VG's decapsulation of
the key's encoding `D` where it runs, or rind's arithmetic on that encoding
where it does not or reaches its bound. -/
theorem decaps_mitigated_vg_fips (hv : Simd) (h : RunsSha3) (hk : VgKeyPairChecks) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P)
    (key : mid.mlkem.DecapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (D : 𝔹 2400) (hkey : DkVg key D)
    (c : CtBytes) :
    mid.mlkem.DecapKey.decaps_mitigated P key c ⦃ k =>
      toVec 32 k.val k.property = Decaps_internal .ML_KEM_768 D (toVec 1088 c.val c.property) ⦄ := by
  unfold mid.mlkem.DecapKey.decaps_mitigated
  cases hd : key.ek_pke.decoded with
  | some Dd =>
    simp only [hd, core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    have hb := hkey.bytes
    have hE := hkey.ek.bytes
    have hDd := hkey.ek.decoded Dd hd
    rw [← hb]
    exact decaps_rind_fips hv h P hP key Dd hd (by rw [hE]; exact hDd) c
  | none =>
    simp only [hd, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    step with encode_spec P hP key as ⟨dk, hdk⟩
    rw [hkey.bytes] at hdk
    have hfb : (do
        let dk1 ← mid.mlkem.DecapKey.decode P dk true
        mid.mlkem.DecapKey.decaps_rind P dk1 c) ⦃ k =>
          toVec 32 k.val k.property = Decaps_internal .ML_KEM_768 D (toVec 1088 c.val c.property) ⦄ := by
      step with decode_spec hv h P hP dk (by rw [hdk]; exact hkey.halts hd) as ⟨key', hkb, hke, _, _, Dd, hD, hDE⟩
      rw [← hdk, ← hkb]
      exact decaps_rind_fips hv h P hP key' Dd hD (by rw [hke]; exact hDE) c
    obtain ⟨o, ho⟩ := vg_key_pair_eq hk P hP
    simp only [ho, bind_ok]
    cases o with
    | none => exact hfb
    | some vg =>
      simp only [hP.dk.as_ref, hP.ct.as_ref, Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
      rw [vg_array_eq _ dk (by simp), vg_array_eq _ c (by simp)]
      simp only [bind_ok]
      step with vg_mlkem768_decaps_spec vg dk c as ⟨o, ho'⟩
      simp only [mid.mlkem.vg_ran, bind_ok]
      cases o with
      | none => exact hfb
      | some k =>
        simp only [WP.spec_ok]
        obtain ⟨iters, hi⟩ := ho'
        rw [vgBytes_toVec dk 2400 dk.property, vgBytes_toVec c 1088 c.property, hdk] at hi
        apply Vector.toList_inj.mp
        rw [← vgBytes_toVec, decapsInternal_vg iters D _ _ hi]

/-! ## The API -/

/-- The API's decapsulation key `k` is the FIPS 203 decapsulation key `D`:
its key holds `D` (`DkVg`), FIPS 203's decapsulation input check passes on
`D`, and its public key holds the encapsulation key `D` holds. A key VG
generated holds this, as does every key `MlKemApi.KeyHolds` describes. -/
structure KeyVg (k : high.kem.DecapsulationKey alg) (D : 𝔹 2400) : Prop where
  key : DkVg k.key D
  check : Decaps.KeyCheck .ML_KEM_768 D = true
  «public» : EkHas k.public.key (dkEk D)

theorem KeyHolds.vg {k : high.kem.DecapsulationKey alg} {D : 𝔹 2400} (h : KeyHolds k D) : KeyVg k D :=
  ⟨DkHolds.vg h.key, h.check, h.public⟩

theorem from_parts_vg_spec (h : Runs) (hv : VgEncapsChecks) (key : mid.mlkem.MlKem768.DecapKey) (D : 𝔹 2400)
    (hk : DkVg key D) (seed : Option (Std.Array U8 64#usize)) :
    high.kem.DecapsulationKey.from_parts alg key seed ⦃ k =>
      k.key = key ∧ EkHas k.public.key (dkEk D) ∧ k.seed.held = (if seed.isSome then 1#usize else 0#usize) ∧
        ∀ s, seed = some s → k.seed.bytes = s ⦄ := by
  unfold high.kem.DecapsulationKey.from_parts
  rw [alg_public_key]
  step with encapsulation_key_has h hv params params_is768 key (dkEk D) hk.ek as ⟨ek, hek⟩
  cases seed with
  | none => simp [mid.mlkem.FixedArray.array, hek]
  | some s => simp [hek]

/-- `DecapKey::from_seed` of `d ‖ z` holds `ML-KEM.KeyGen_internal(d, z)`,
whichever routine runs. -/
theorem keygen_internal_vg_fips (hs : Simd) (h3 : RunsSha3) (hk : VgKeyPairChecks) (seed : Std.Array U8 64#usize)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts ((kgG (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.keygen_internal params seed ⦃ key =>
      DkVg key (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2 ⦄ := by
  unfold mid.mlkem.DecapKey.keygen_internal
  simp only [mid.mlkem.MlKem768.params]
  exact keygen_mitigated_vg_fips hs h3 hk _ base_is768 seed hH

/-- `DecapsulationKey::from_seed` refuses a seed of any length but 64 bytes,
and from `d ‖ z` returns a key holding `ML-KEM.KeyGen_internal(d, z)`'s
decapsulation key, whose public key holds its encapsulation key, and the
seed, which `to_seed` returns, whichever routine runs. -/
theorem from_seed_vg_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (hk : VgKeyPairChecks) (hv : VgEncapsChecks)
    (seed : Slice U8)
    (hH : ∀ s : Std.Array U8 64#usize, s.val = seed.val → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts ((kgG (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    high.kem.DecapsulationKey.from_seed alg seed ⦃ r =>
      if seed.length = 64 then ∃ k, r = .Ok k ∧ k.seed.bytes.val = seed.val ∧ k.seed.held = 1#usize ∧
          KeyVg k (KeyGen_internal .ML_KEM_768 (seedD k.seed.bytes) (seedZ k.seed.bytes)).2 ∧
          toVec 1184 k.public.key.bytes.val k.public.key.bytes.property =
            (KeyGen_internal .ML_KEM_768 (seedD k.seed.bytes) (seedZ k.seed.bytes)).1
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.DecapsulationKey.from_seed
  by_cases hl : seed.length = 64
  · rw [alg_SeedInst]
    simp only [mid.mlkem.FixedArray.array]
    simp only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ↓reduceIte, bind_ok]
    unfold mid.mlkem.DecapKey.from_seed
    step with new_secret_spec h
    set s := Std.Array.make 64#usize seed.val hl
    step with keygen_internal_vg_fips hs h3 hk s (hH s (Std.Array.make_val _ _ _)) as ⟨key, hkey⟩
    step with from_parts_vg_spec h hv key _ hkey (some s) as ⟨k, hk1, hk2, hk3, hk4⟩
    have hb : k.seed.bytes = s := hk4 s rfl
    obtain ⟨hdkEk, hc⟩ := keygen_dkEk (seedD s) (seedZ s)
    refine ⟨k, rfl, by rw [hb]; exact Std.Array.make_val _ _ _, by simpa using hk3, ?_, ?_⟩
    · rw [hb]
      exact ⟨by rw [hk1]; exact hkey, hc, hk2⟩
    · rw [hb, ← hdkEk]
      exact hk2.bytes
  · rw [alg_SeedInst]
    simp only [mid.mlkem.FixedArray.array]
    simp only [UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, ↓reduceIte, bind_ok,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-- `DecapKey::generate`: for the 64 bytes the system random source drew,
`keygen_internal` of them, and the seed; a failed draw is refused. -/
theorem decap_key_generate_vg_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (hk : VgKeyPairChecks)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hH : ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts ((kgG (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.generate params ⦃ res =>
      match r with
      | .Ok _ => ∃ key s, res = core.result.Result.Ok (key, s) ∧ s.val = out.val ∧
          DkVg key (KeyGen_internal .ML_KEM_768 (seedD s) (seedZ s)).2
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold mid.mlkem.DecapKey.generate
  step with new_secret_spec h
  step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
  have hsl0 : sl = (Std.Array.repeat 64#usize 0#u8).to_slice := by
    apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
  subst hsl0 hback
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [hfill, bind_ok]
  rcases r with _ | err
  · simp only [core.result.Result.map_err]
    set s := Std.Array.from_slice (Std.Array.repeat 64#usize 0#u8) out
    have hval : s.val = out.val := Std.Array.from_slice_val _ _ hout
    step with keygen_internal_vg_fips hs h3 hk s (hH s hval) as ⟨key, hkey⟩
    exact ⟨key, s, rfl, hval, hkey⟩
  · simp [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- `DecapsulationKey::generate`: for the 64 bytes the system random source
drew, the key `from_seed` returns from them, whichever routine runs; a failed
draw is refused. The draw itself is outside the functional spec. -/
theorem generate_vg_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (hk : VgKeyPairChecks) (hv : VgEncapsChecks)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hH : ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts ((kgG (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    high.kem.DecapsulationKey.generate alg ⦃ res =>
      match r with
      | .Ok _ => ∃ k, res = core.result.Result.Ok k ∧ k.seed.bytes.val = out.val ∧ k.seed.held = 1#usize ∧
          KeyVg k (KeyGen_internal .ML_KEM_768 (seedD k.seed.bytes) (seedZ k.seed.bytes)).2 ∧
          toVec 1184 k.public.key.bytes.val k.public.key.bytes.property =
            (KeyGen_internal .ML_KEM_768 (seedD k.seed.bytes) (seedZ k.seed.bytes)).1
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.kem.DecapsulationKey.generate
  rw [alg_generate]
  step with decap_key_generate_vg_fips h hs h3 hk r out hout hfill hH as ⟨res, hres⟩
  rcases r with _ | err
  · obtain ⟨key, s, rfl, hval, hkey⟩ := hres
    simp only
    step with from_parts_vg_spec h hv key _ hkey (some s) as ⟨k, hk1, hk2, hk3, hk4⟩
    have hb : k.seed.bytes = s := hk4 s rfl
    obtain ⟨hdkEk, hc⟩ := keygen_dkEk (seedD s) (seedZ s)
    refine ⟨k, rfl, by rw [hb, hval], by simpa using hk3, ?_, ?_⟩
    · rw [hb]
      exact ⟨by rw [hk1]; exact hkey, hc, hk2⟩
    · rw [hb, ← hdkEk]
      exact hk2.bytes
  · subst hres
    exact (WP.spec_ok _).2 rfl

/-- `DecapsulationKey::decapsulate` of a key holding `D` is Algorithm 21's
`ML-KEM.Decaps(D, c)` for every ciphertext `c`, implicit rejection included,
whichever routine runs. -/
theorem decapsulate_vg_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (hk : VgKeyPairChecks)
    (k : high.kem.DecapsulationKey alg) (D : 𝔹 2400) (hkey : KeyVg k D) (c : high.kem.Ciphertext alg) :
    high.kem.DecapsulationKey.decapsulate alg k c ⦃ ss =>
      Decaps .ML_KEM_768 D (toVec 1088 c.val c.property) = some (toVec 32 ss.val ss.property) ⦄ := by
  unfold high.kem.DecapsulationKey.decapsulate
  rw [alg_decapsulate]
  unfold mid.mlkem.DecapKey.decaps
  step with new_secret_spec h
  simp only [mid.mlkem.MlKem768.params]
  apply WP.spec_mono (decaps_mitigated_vg_fips hs h3 hk _ base_is768 k.key D hkey.key c)
  intro ss hss
  unfold Decaps
  rw [hkey.check]
  simp only [↓reduceIte, hss]

/-! ### Encapsulation -/

/-- `EncapsulationKey::new` refuses a key of any length but 1,184 bytes, and
of those accepts exactly the ones FIPS 203's encapsulation key check does,
through VG's check; the key it returns holds them. -/
theorem encapsulation_key_new_vg_fips (h : Runs) (hc : VgEncapsRuns) (bytes : Slice U8) :
    high.kem.EncapsulationKey.new alg bytes ⦃ r =>
      if hl : bytes.length = 1184 then
        match r with
        | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 bytes.val hl) = true ∧
            EkVg ek.key (toVec 1184 bytes.val hl) ∧ ek.key.decoded = none
        | .Err _ => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 bytes.val hl) = false
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.EncapsulationKey.new
  by_cases hl : bytes.length = 1184
  · simp only [params_ek, mid.mlkem.FixedArray.array, UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok]
    set ek := Std.Array.make 1184#usize bytes.val hl
    unfold mid.mlkem.EncapKey.from_bytes
    step with new_public_spec h
    simp only [mid.mlkem.MlKem768.params]
    have hek : toVec 1184 ek.val ek.property = toVec 1184 bytes.val hl :=
      toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
    step with parse_mitigated_vg_fips hc _ base_is768 ek as ⟨r, hr⟩
    rw [hek] at hr
    cases r with
    | Err e => exact (WP.spec_ok _).2 hr
    | Ok key => exact (WP.spec_ok _).2 hr
  · simp only [params_ek, mid.mlkem.FixedArray.array, UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-- `encaps_internal` from a key holding `E` is `ML-KEM.Encaps_internal(E, m)`. -/
theorem encaps_internal_vg_fips (h3 : RunsSha3) (hc : VgEncapsRuns) (hs : Simd)
    (ek : mid.mlkem.EncapKey mid.mlkem.MlKem768 Vec Mat EkBytes CtBytes DkBytes Cache Enc) (E : 𝔹 1184)
    (he : EkVg ek E)
    (hH : ek.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (m : mid.mlkem.Message) :
    mid.mlkem.EncapKey.encaps_internal params ek m ⦃ r =>
      toVec 32 r.1.val r.1.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).1 ∧
        toVec 1088 r.2.val r.2.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold mid.mlkem.EncapKey.encaps_internal
  simp only [mid.mlkem.MlKem768.params]
  exact encaps_mitigated_vg_fips hs h3 hc _ base_is768 ek E he hH m

/-- `EncapKey::encaps` to a key holding `E`: for the 32 bytes `m` the system
random source drew, `ML-KEM.Encaps_internal(E, m)`'s secret and ciphertext; a
failed draw is refused. -/
theorem encaps_vg_fips (h : Runs) (h3 : RunsSha3) (hc : VgEncapsRuns) (hs : Simd)
    (ek : mid.mlkem.EncapKey mid.mlkem.MlKem768 Vec Mat EkBytes CtBytes DkBytes Cache Enc) (E : 𝔹 1184)
    (he : EkVg ek E)
    (hH : ek.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    mid.mlkem.EncapKey.encaps params ek ⦃ res =>
      match r with
      | .Ok _ => ∃ ss c, res = core.result.Result.Ok (ss, c) ∧
          toVec 32 ss.val ss.property = (Encaps_internal .ML_KEM_768 E (toVec 32 out.val hout)).1 ∧
          toVec 1088 c.val c.property = (Encaps_internal .ML_KEM_768 E (toVec 32 out.val hout)).2
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold mid.mlkem.EncapKey.encaps
  step with new_secret_spec h
  step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
  have hsl0 : sl = (Std.Array.repeat 32#usize 0#u8).to_slice := by
    apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
  subst hsl0 hback
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [hfill, bind_ok]
  rcases r with _ | err
  · simp only [core.result.Result.map_err]
    set m := Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out
    have hm : toVec 32 m.val m.property = toVec 32 out.val hout :=
      toVec_congr _ _ _ _ _ (Std.Array.from_slice_val _ _ hout)
    step with encaps_internal_vg_fips h3 hc hs ek E he hH m as ⟨res, hss, hcc⟩
    rw [hm] at hss hcc
    exact ⟨res.1, res.2, rfl, hss, hcc⟩
  · simp [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- `EncapsulationKey::encapsulate` to a key holding `E`: for the 32 bytes `m`
the system random source drew, `ML-KEM.Encaps_internal(E, m)`'s ciphertext and
secret; a failed draw is refused. -/
theorem encapsulate_vg_fips (h : Runs) (h3 : RunsSha3) (hc : VgEncapsRuns) (hs : Simd)
    (ek : high.kem.EncapsulationKey alg) (E : 𝔹 1184) (he : EkVg ek.key E)
    (hH : ek.key.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.kem.EncapsulationKey.encapsulate alg ek ⦃ res =>
      match r with
      | .Ok _ => ∃ (c : high.kem.Ciphertext alg) (ss : high.kem.SharedSecret alg),
          res = core.result.Result.Ok (c, ss) ∧
          toVec 32 ss.val ss.property = (Encaps_internal .ML_KEM_768 E (toVec 32 out.val hout)).1 ∧
          toVec 1088 c.val c.property = (Encaps_internal .ML_KEM_768 E (toVec 32 out.val hout)).2
      | .Err _ => res = core.result.Result.Err error.Error.RngFailed ⦄ := by
  unfold high.kem.EncapsulationKey.encapsulate
  rw [alg_encapsulate]
  step with encaps_vg_fips h h3 hc hs ek.key E he hH r out hout hfill as ⟨res, hres⟩
  rcases r with _ | err
  · obtain ⟨ss, c, rfl, hss, hcc⟩ := hres
    exact (WP.spec_ok _).2 ⟨c, ss, rfl, hss, hcc⟩
  · subst hres
    exact (WP.spec_ok _).2 rfl

/-- `Message::encapsulate` to a key holding `E` is
`ML-KEM.Encaps_internal(E, m)` of the message's bytes. -/
theorem message_encapsulate_vg_fips (h : Runs) (h3 : RunsSha3) (hc : VgEncapsRuns) (hs : Simd)
    (m : mid.mlkem.Message) (ek : high.kem.EncapsulationKey alg) (E : 𝔹 1184) (he : EkVg ek.key E)
    (hH : ek.key.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    high.kem.Message.encapsulate params m ek ⦃ r =>
      toVec 32 r.2.val r.2.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).1 ∧
        toVec 1088 r.1.val r.1.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold high.kem.Message.encapsulate
  step with new_secret_spec h
  step with encaps_internal_vg_fips h3 hc hs ek.key E he hH m as ⟨ss, c, hss, hcc⟩
  exact ⟨hss, hcc⟩

end MlKemVg

end rind.x86_64
