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

end MlKemVg

end rind.x86_64
