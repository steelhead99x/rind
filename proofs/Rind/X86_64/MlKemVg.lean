module
public import Rind.X86_64.MlKemVgEncaps
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.vgMlKem

/-!
# ML-KEM-768's key generation and decapsulation on pyca/verified-garbage's routines on x86_64

`mid::mlkem` runs VG's key generation and decapsulation where
`low::x86_64::mlkem768_vg::KeyPair::check` finds a token, on CPUs with
AVX-512 F, BW, and VL; `Rind.X86_64.MlKemVgEncaps` proves its encapsulation,
which runs on every x86_64 CPU (`VgEncapsRuns`). `Rind/X86_64/VgMlKem.lean`'s
axioms state what each routine returns over VG's FIPS 203 spec, and
`Rind/X86_64/MlKemVgSpec.lean` that VG's spec is SymCrypt's, so here the glue
around them is FIPS 203's, as `Rind/X86_64/MlKemKem.lean` proves it where
rind's arithmetic runs, whichever routine `KeyPair::check` picks
(`VgKeyPairChecks`):

* `keygen_mitigated_vg_fips`: `DecapKey::keygen_mitigated` is
  `ML-KEM.KeyGen_internal`, splitting VG's FIPS 203 decapsulation key into
  the key's fields, without the decoded form rind's arithmetic reads (`DkVg`);
* `decaps_mitigated_vg_fips`: `DecapKey::decaps_mitigated` of such a key is
  `ML-KEM.Decaps_internal`, through VG's decapsulation of the key's FIPS 203
  encoding where it runs;

and the API's `DecapsulationKey::from_seed`, `generate`, and `decapsulate`
over them (`from_seed_vg_fips`, `generate_vg_fips`, `decapsulate_vg_fips`).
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

/-- An ML-KEM-768 decapsulation key's and ciphertext's bytes as the arrays
VG's routines take, which are the same types. -/
abbrev dkArr (a : DkBytes .ML_KEM_768) : Std.Array U8 2400#usize := a
abbrev ctArr (a : CtBytes .ML_KEM_768) : Std.Array U8 1088#usize := a

/-- `KeyPair::check`, which reads only the CPU, returns. -/
def VgKeyPairChecks : Prop := ∃ o, low.x86_64.mlkem768_vg.KeyPair.check = ok o

theorem vg_key_pair_eq (hc : VgKeyPairChecks) {X : Type}
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P) :
    ∃ o, mid.mlkem.vg_key_pair P = ok o := by
  obtain ⟨o, ho⟩ := hc
  refine ⟨o, ?_⟩
  unfold mid.mlkem.vg_key_pair
  simp only [hP.K, bind_ok]
  exact ho

/-! ## Decapsulation keys -/

/-- `key` holds the fields of the decapsulation key that `D` encodes, and its
encapsulation key holds the `ek` that `D` holds, with that key's hash, and
the decoded form rind's arithmetic reads where it holds one; where it holds
none, as for a key VG generated, `SampleNTT` finishes on each of the matrix's
inputs, which rind's arithmetic then samples. -/
structure DkVg {X : Type} (key : DecapKey .ML_KEM_768 X)
    (D : 𝔹 2400) : Prop where
  bytes : dkBytes .ML_KEM_768 key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z = D
  ek : EkHas .ML_KEM_768 key.ek_pke (dkEk .ML_KEM_768 D)
  halts : key.ek_pke.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
    Halts (slice (dkEk .ML_KEM_768 D) 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList

theorem DkHolds.vg {X : Type} {key : DecapKey .ML_KEM_768 X}
    {D : 𝔹 2400} (h : DkHolds .ML_KEM_768 key D) : DkVg key D :=
  ⟨h.bytes, EkHolds.has h.ek, fun hd => by obtain ⟨_, hD, _⟩ := h.ek.decoded; rw [hd] at hD; cases hD⟩

/-- `DecapKey::decode` without its decoded form splits `dk` into its fields,
for any parameter set, as `MlKemDecapKey.decode_spec` does with it. -/
theorem decode_false_gen (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P) (dk : DkBytes ps) :
    mid.mlkem.DecapKey.decode P dk false ⦃ key =>
      dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z = toVec _ dk.val (dk_length ps dk) ∧
        toVec _ key.ek_pke.bytes.val (ek_length ps key.ek_pke.bytes) =
          dkEk ps (toVec _ dk.val (dk_length ps dk)) ∧
        toVec 32 key.ek_pke.h_ek.val key.ek_pke.h_ek.property =
          slice (toVec _ dk.val (dk_length ps dk)) (768 * k ps + 32) 32 ∧
        key.ek_pke.hashed = true ∧ key.ek_pke.decoded = none ⦄ := by
  have hdl := dk_length ps dk
  have hkU := kU_val ps
  have hk := k_bounds ps
  have hk4 := kU_le ps
  unfold mid.mlkem.DecapKey.decode
  simp only [hP.dk.as_ref, hP.K, hP.enc.filled, hP.enc.as_mut, bind_ok]
  step as ⟨s, hs⟩
  have hsl : s.val.length = 768 * k ps + 96 := by rw [hs, hdl]
  have hsl' : s.length = 768 * k ps + 96 := hsl
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
  step as ⟨dk_pke, rest, h1l, h2l, h1v, h2v⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hi3v : i3.val = 384 * k ps + 32 := by rw [hi3, hi2, hkU, Nat.mul_comm]
  step as ⟨ek, rest1, h3l, h4l, h3v, h4v⟩
  step as ⟨h_ek, z, h5l, h6l, h5v, h6v⟩
  step as ⟨s1, back, hs1v, hs1l, hback⟩
  have hfl : (s1.val.flatMap (·.val)).length = 384 * k ps := by
    rw [flat_length]
    show s1.length * 384 = _
    rw [hs1l, hkU, Nat.mul_comm]
  step with as_flattened_mut_back_spec s1 (by rw [hfl]; scalar_tac) as ⟨s2, fback, hs2v, hfback⟩
  have hs2l : s2.length = 384 * k ps := by show s2.val.length = _; rw [hs2v, hfl]
  have hpl : dk_pke.length = 384 * k ps := by rw [h1l, hi1v]
  step as ⟨s3, hs3⟩
  have hekl : ek.length = 384 * k ps + 32 := by rw [h3l, hi3v]
  have hekl' : ek.length = (ekU ps).val := by rw [hekl, ekU_val]
  have hzl : z.length = 32 := by rw [h6l, h4l, h2l, hi3v, hi1v, hsl']; omega
  obtain ⟨hl4, hc4⟩ := hfback s3 (by rw [hs3, hpl, hs1l, hkU]; exact Nat.mul_comm _ _)
  rw [hP.ek.from_slice ek hekl']
  simp only [core.option.Option.unwrap, ofOption, bind_ok, Bool.false_eq_true, ↓reduceIte]
  have hekv : ek.val = sub dk.val (384 * k ps) (384 * k ps + 32) := by
    rw [h3v, h2v, hs, hi3v, hi1v]
  have hE : toVec _ (Std.Array.from (n := ekU ps) ek.val hekl').val (ek_length ps _) =
      dkEk ps (toVec _ dk.val hdl) := by
    rw [dkEk, slice_toVec]
    exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hekv])
  rw [try_copy_eq 32#usize _ h_ek h5l, try_copy_eq 32#usize _ z hzl]
  simp only [core.result.Result.unwrap, bind_ok]
  apply (WP.spec_ok _).2
  have hhv : h_ek.val = sub dk.val (768 * k ps + 32) 32 := by
    rw [h5v, h4v, h2v, hs, hi3v, hi1v]
    simp only [sub, List.drop_drop]
    congr 2
    omega
  have hzv : z.val = sub dk.val (768 * k ps + 64) 32 := by
    rw [h6v, h4v, h2v, hs, hi3v, hi1v]
    simp only [sub, List.drop_drop]
    rw [List.take_of_length_le (by simp)]
    congr 1
    omega
  have hpv : ((back (fback s3)).val.flatMap (·.val)) = sub dk.val 0 (384 * k ps) := by
    apply flat_sub (k ps) _ (by rw [(back (fback s3)).property, hkU]) _ (sub_length _ _ _ (by omega))
    intro j hj
    rw [hback _ (by rw [hl4, hs1l]), hc4 j (by rw [hs1l, hkU]; exact hj), hs3, h1v, hi1v, hs]
    simp [sub, List.drop_take, List.take_take]
  refine ⟨?_, hE, ?_, rfl, rfl⟩
  · unfold dkBytes
    apply toVec_congr
    simp only [Std.Array.from_val]
    rw [hpv, hekv, hhv, hzv, sub_append _ 0 (384 * k ps) (384 * k ps + 32) (384 * k ps) (768 * k ps + 32)
      (by omega) (by omega), sub_append _ 0 (768 * k ps + 32) 32 (768 * k ps + 32) (768 * k ps + 64)
      (by omega) (by omega), sub_append _ 0 (768 * k ps + 64) 32 (768 * k ps + 64) (768 * k ps + 96)
      (by omega) (by omega), sub_all _ _ hdl]
  · rw [slice_toVec]
    exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hhv])

/-- `decode_false_gen` for ML-KEM-768, in its sizes. -/
theorem decode_false_spec {X : Type}
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P) (dk : DkBytes .ML_KEM_768) :
    mid.mlkem.DecapKey.decode P dk false ⦃ key =>
      dkBytes .ML_KEM_768 key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z = toVec 2400 dk.val dk.property ∧
        toVec 1184 key.ek_pke.bytes.val key.ek_pke.bytes.property = dkEk .ML_KEM_768 (toVec 2400 dk.val dk.property) ∧
        toVec 32 key.ek_pke.h_ek.val key.ek_pke.h_ek.property = slice (toVec 2400 dk.val dk.property) 2336 32 ∧
        key.ek_pke.hashed = true ∧ key.ek_pke.decoded = none ⦄ :=
  decode_false_gen .ML_KEM_768 P hP dk

/-- `keygen_mitigated`'s body where rind's arithmetic runs, which
`MlKemKem.keygen_mitigated_fips` proves where VG's key generation does not
run, and which runs too where VG's reaches its bound. -/
theorem keygen_rind_fips (hv : Simd) (h : RunsSha3) {X : Type}
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P) (seed : Std.Array U8 64#usize)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts ((kgG .ML_KEM_768 (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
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
      ok ({ ek_pke, dk_pke, z := a2 } : DecapKey .ML_KEM_768 X)) ⦃ key =>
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
  step with kpke_keygen_fips hv h .ML_KEM_768 probes8x_768 P hP _ (by rw [hd]; exact hH) as ⟨ek, dk, hek, hdk, hk⟩
  rw [hd] at hek hdk
  obtain ⟨hdkEk, -⟩ := keygen_dkEk .ML_KEM_768 (seedD seed) (seedZ seed)
  have hb : dkBytes .ML_KEM_768 dk ek.bytes ek.h_ek (Std.Array.from (n := 32#usize) z1.val hzl') =
      (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2 := by
    apply Vector.toList_inj.mp
    unfold dkBytes
    rw [toVec_toList, keygen_internal_snd .ML_KEM_768, ← hdk, ← hek, ← hk.h_ek, ← hz]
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
    slice (dkEk .ML_KEM_768 (KeyGen_internal .ML_KEM_768 d z).2) 1152 32 = (kgG .ML_KEM_768 d).1 := by
  obtain ⟨hdkEk, -⟩ := keygen_dkEk .ML_KEM_768 d z
  rw [hdkEk]
  apply Vector.toList_inj.mp
  rw [rind.spec.vgMlKem.slice_toList, show (KeyGen_internal .ML_KEM_768 d z).1 = (K_PKE.KeyGen .ML_KEM_768 d).1 from rfl,
    (keygen_eq .ML_KEM_768 d).1]
  have hl : (enc12 (k .ML_KEM_768) (kgT .ML_KEM_768 (kgG .ML_KEM_768 d).1 (kgG .ML_KEM_768 d).2)).length = 1152 := by simp [enc12_three]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
    List.take_of_length_le (by simp)]

/-- `keygen_mitigated`, which `Params::keygen` runs, is FIPS 203's
`ML-KEM.KeyGen_internal` for ML-KEM-768 from the seed `d ‖ z`, whichever
routine runs: VG's with AVX-512, whose decapsulation key `keygen_mitigated`
splits into the key's fields, without the decoded form rind's arithmetic
reads, and rind's otherwise or where VG's reaches its bound, given that
`SampleNTT` finishes on each of the matrix's inputs. -/
theorem keygen_mitigated_vg_fips (hv : Simd) (h : RunsSha3) (hk : VgKeyPairChecks) {X : Type}
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P) (seed : Std.Array U8 64#usize)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts ((kgG .ML_KEM_768 (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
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
      have hD : toVec 2400 (Std.Array.from (n := dkU .ML_KEM_768) dk.to_slice.val (by simp)).val (Std.Array.property _) =
          (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2 := by
        have hv' : vgBytes dk = (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2.toList := by
          rw [← hpr2, hpe]
        apply Vector.toList_inj.mp
        rw [← hv']
        simp only [toVec, Std.Array.from_val, Slice.from_val, Std.Array.to_slice, Vector.toList_mk, vgBytes]
        simp [bv]
      rw [hD] at hkb hke hkh
      obtain ⟨-, hc⟩ := keygen_dkEk .ML_KEM_768 (seedD seed) (seedZ seed)
      refine ⟨hkb, ⟨hke, ?_, hks, fun D' hD' => by rw [hkd] at hD'; cases hD'⟩, fun _ i hi j hj => ?_⟩
      · rw [hkh]; exact ((decapsKeyCheck_iff .ML_KEM_768 _).mp hc).symm
      · rw [keygen_rho]
        exact hH' j hj i hi

/-- `decaps_mitigated`, which `Params::decaps` runs, of a key that holds the
FIPS 203 decapsulation key `D` (`DkVg`) is FIPS 203's `ML-KEM.Decaps_internal`
for ML-KEM-768 on `D`: through rind's arithmetic for a key that holds its
encapsulation key's decoded form, and otherwise through VG's decapsulation of
the key's encoding `D` where it runs, or rind's arithmetic on that encoding
where it does not or reaches its bound. -/
theorem decaps_mitigated_vg_fips (hv : Simd) (h : RunsSha3) (hk : VgKeyPairChecks) {X : Type}
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P)
    (key : DecapKey .ML_KEM_768 X) (D : 𝔹 2400) (hkey : DkVg key D)
    (c : CtBytes .ML_KEM_768) :
    mid.mlkem.DecapKey.decaps_mitigated P key c ⦃ k =>
      toVec 32 k.val k.property = Decaps_internal .ML_KEM_768 D (toVec 1088 c.val c.property) ⦄ := by
  unfold mid.mlkem.DecapKey.decaps_mitigated
  cases hd : key.ek_pke.decoded with
  | some Dd =>
    simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte]
    have hb := hkey.bytes
    have hE := hkey.ek.bytes
    have hDd := hkey.ek.decoded Dd hd
    rw [← hb]
    exact decaps_rind_fips hv h .ML_KEM_768 P hP key Dd hd (by rw [hE]; exact hDd) c
  | none =>
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    step with encode_spec .ML_KEM_768 P hP key as ⟨dk, hdk⟩
    rw [hkey.bytes] at hdk
    have hfb : (do
        let dk1 ← mid.mlkem.DecapKey.decode P dk true
        mid.mlkem.DecapKey.decaps_rind P dk1 c) ⦃ k =>
          toVec 32 k.val k.property = Decaps_internal .ML_KEM_768 D (toVec 1088 c.val c.property) ⦄ := by
      step with decode_spec hv h .ML_KEM_768 probes8x_768 P hP dk (by rw [hdk]; exact hkey.halts hd) as ⟨key', hkb, hke, _, _, Dd, hD, hDE⟩
      rw [← hdk, ← hkb]
      exact decaps_rind_fips hv h .ML_KEM_768 P hP key' Dd hD (by rw [hke]; exact hDE) c
    obtain ⟨o, ho⟩ := vg_key_pair_eq hk P hP
    simp only [ho, bind_ok]
    cases o with
    | none => exact hfb
    | some vg =>
      simp only [hP.dk.as_ref, hP.ct.as_ref, Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
      rw [vg_array_eq _ (dkArr dk) (by simp only [Slice.from_val]; rfl),
        vg_array_eq _ (ctArr c) (by simp only [Slice.from_val]; rfl)]
      simp only [bind_ok]
      step with vg_mlkem768_decaps_spec vg (dkArr dk) (ctArr c) as ⟨o, ho'⟩
      simp only [mid.mlkem.vg_ran, bind_ok]
      cases o with
      | none => exact hfb
      | some k =>
        simp only [WP.spec_ok]
        obtain ⟨iters, hi⟩ := ho'
        have hdk' : toVec 2400 (dkArr dk).val (dkArr dk).property = D := hdk
        rw [vgBytes_toVec (dkArr dk) 2400 (dkArr dk).property, vgBytes_toVec (ctArr c) 1088 (ctArr c).property,
          hdk'] at hi
        apply Vector.toList_inj.mp
        rw [← vgBytes_toVec, decapsInternal_vg iters D _ _ hi]
        rfl

/-! ## The API -/

/-- The API's decapsulation key `k` is the FIPS 203 decapsulation key `D`:
its key holds `D` (`DkVg`), FIPS 203's decapsulation input check passes on
`D`, and its public key holds the encapsulation key `D` holds. A key VG
generated holds this, as does every key `MlKemApi.KeyHolds` describes. -/
structure KeyVg (k : high.kem.DecapsulationKey (alg .ML_KEM_768)) (D : 𝔹 2400) : Prop where
  key : DkVg k.key D
  check : Decaps.KeyCheck .ML_KEM_768 D = true
  «public» : EkHas .ML_KEM_768 k.public.key (dkEk .ML_KEM_768 D)

theorem KeyHolds.vg {k : high.kem.DecapsulationKey (alg .ML_KEM_768)} {D : 𝔹 2400} (h : KeyHolds .ML_KEM_768 k D) : KeyVg k D :=
  ⟨DkHolds.vg h.key, h.check, h.public⟩

theorem from_parts_vg_spec (h : Runs) (hv : VgEncapsChecks .ML_KEM_768) (key : DecapKey .ML_KEM_768 (Marker .ML_KEM_768)) (D : 𝔹 2400)
    (hk : DkVg key D) (seed : Option (Std.Array U8 64#usize)) :
    high.kem.DecapsulationKey.from_parts (alg .ML_KEM_768) key seed ⦃ k =>
      k.key = key ∧ EkHas .ML_KEM_768 k.public.key (dkEk .ML_KEM_768 D) ∧ k.seed.held = (if seed.isSome then 1#u64 else 0#u64) ∧
        ∀ s, seed = some s → k.seed.bytes = s ⦄ := by
  unfold high.kem.DecapsulationKey.from_parts
  rw [alg_public_key]
  step with encapsulation_key_has h .ML_KEM_768 hv (params .ML_KEM_768) (params_set .ML_KEM_768) key (dkEk .ML_KEM_768 D) hk.ek as ⟨ek, hek⟩
  cases seed with
  | none => simp [mid.mlkem.FixedArray.array, hek]
  | some s => simp [hek]

/-- `DecapKey::from_seed` of `d ‖ z` holds `ML-KEM.KeyGen_internal(d, z)`,
whichever routine runs. -/
theorem keygen_internal_vg_fips (hs : Simd) (h3 : RunsSha3) (hk : VgKeyPairChecks) (seed : Std.Array U8 64#usize)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 → Halts ((kgG .ML_KEM_768 (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.keygen_internal (params .ML_KEM_768) seed ⦃ key =>
      DkVg key (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2 ⦄ := by
  unfold mid.mlkem.DecapKey.keygen_internal
  rw [params_keygen]
  exact keygen_mitigated_vg_fips hs h3 hk _ (base_set .ML_KEM_768) seed hH

/-- `DecapsulationKey::from_seed` refuses a seed of any length but 64 bytes,
and from `d ‖ z` returns a key holding `ML-KEM.KeyGen_internal(d, z)`'s
decapsulation key, whose public key holds its encapsulation key, and the
seed, which `to_seed` returns, whichever routine runs. -/
theorem from_seed_vg_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (hk : VgKeyPairChecks) (hv : VgEncapsChecks .ML_KEM_768)
    (seed : Slice U8)
    (hH : ∀ s : Std.Array U8 64#usize, s.val = seed.val → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts ((kgG .ML_KEM_768 (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    high.kem.DecapsulationKey.from_seed (alg .ML_KEM_768) seed ⦃ r =>
      if seed.length = 64 then ∃ k, r = .Ok k ∧ k.seed.bytes.val = seed.val ∧ k.seed.held = 1#u64 ∧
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
    obtain ⟨hdkEk, hc⟩ := keygen_dkEk .ML_KEM_768 (seedD s) (seedZ s)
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
      Halts ((kgG .ML_KEM_768 (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    mid.mlkem.DecapKey.generate (params .ML_KEM_768) ⦃ res =>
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
theorem generate_vg_fips (h : Runs) (hs : Simd) (h3 : RunsSha3) (hk : VgKeyPairChecks) (hv : VgEncapsChecks .ML_KEM_768)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 64)
    (hfill : getrandom.fill (Std.Array.repeat 64#usize 0#u8).to_slice = ok (r, out))
    (hH : ∀ s : Std.Array U8 64#usize, s.val = out.val → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts ((kgG .ML_KEM_768 (seedD s)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) :
    high.kem.DecapsulationKey.generate (alg .ML_KEM_768) ⦃ res =>
      match r with
      | .Ok _ => ∃ k, res = core.result.Result.Ok k ∧ k.seed.bytes.val = out.val ∧ k.seed.held = 1#u64 ∧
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
    obtain ⟨hdkEk, hc⟩ := keygen_dkEk .ML_KEM_768 (seedD s) (seedZ s)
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
    (k : high.kem.DecapsulationKey (alg .ML_KEM_768)) (D : 𝔹 2400) (hkey : KeyVg k D) (c : high.kem.Ciphertext (alg .ML_KEM_768)) :
    high.kem.DecapsulationKey.decapsulate (alg .ML_KEM_768) k c ⦃ ss =>
      Decaps .ML_KEM_768 D (toVec 1088 c.val c.property) = some (toVec 32 ss.val ss.property) ⦄ := by
  unfold high.kem.DecapsulationKey.decapsulate
  rw [alg_decapsulate]
  unfold mid.mlkem.DecapKey.decaps
  step with new_secret_spec h
  rw [params_decaps]
  apply WP.spec_mono (decaps_mitigated_vg_fips hs h3 hk _ (base_set .ML_KEM_768) k.key D hkey.key c)
  intro ss hss
  unfold Decaps
  rw [hkey.check]
  simp only [↓reduceIte, hss]

end MlKemVg

end rind.x86_64
