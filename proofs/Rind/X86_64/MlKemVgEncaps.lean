module
public import Rind.X86_64.MlKemApi
public import Rind.X86_64.MlKemVgSpec
public import Rind.X86_64.VgMlKem
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.vgMlKem

/-!
# ML-KEM-768's encapsulation on pyca/verified-garbage's routines

`mid::mlkem` parses an encapsulation key and encapsulates on VG's routines
wherever `low::<arch>::mlkem768_vg::Encaps::check` finds a token
(`VgEncapsRuns`). `Rind/<Arch>/VgMlKem.lean`'s axioms state what each routine
returns over VG's FIPS 203 spec, and `Rind/<Arch>/MlKemVgSpec.lean` that
VG's spec is SymCrypt's, so here the glue around them is FIPS 203's:

* `parse_mitigated_vg_fips`: `EncapKey::parse_mitigated` accepts a key exactly
  when FIPS 203's encapsulation key check does, through VG's check, and keeps
  its bytes alone (`EkVg`), with no hash, which VG's encapsulation computes;
* `encaps_mitigated_vg_fips`: `EncapKey::encaps_mitigated` is
  `ML-KEM.Encaps_internal` for such a key, through VG's encapsulation, given
  `H(ek)` where the key holds it, or, where VG's routine reports that a
  `SampleNTT` reached its bound, through rind's arithmetic, given that
  `SampleNTT` finishes on the matrix's inputs (`Halts`);

and the API's `EncapsulationKey::new`, `encapsulate`, and
`Message::encapsulate` over them. `admin/prove` writes each target's copy
from x86_64's.
-/

namespace rind.x86_64

namespace MlKemVg

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample MlKemKeygen MlKemKem MlKemDecapKey
open MlKemApi MlKemVgSpec
open MlKemCbd (toVec_toList)
open MlKemSample (toVec_congr)
open scoped Spec.Notations

/-- VG's encapsulation runs: `Encaps::check`, which reads only the CPU, finds
a token. -/
def VgEncapsRuns : Prop := ∃ e, low.x86_64.mlkem768_vg.Encaps.check = ok (some e)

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

-- BEGIN x86_64
/-- ML-KEM-768 runs no AVX-512 probe: it is ML-KEM-1024's. -/
theorem h8x : Probes8x (k .ML_KEM_768) := fun h => absurd h (by decide)
-- END x86_64

/-- `vg_array` copies a slice of `L` bytes into an array of them. -/
theorem vg_array_spec {L : Usize} (s : Slice U8) (h : s.length = L.val) :
    mid.mlkem.vg_array L s ⦃ a => a.val = s.val ⦄ := by
  rw [vg_array_eq s (Std.Array.make L s.val h) (by simp)]
  simp

theorem vg_encaps_some (hc : VgEncapsRuns) {X : Type}
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P) :
    ∃ e, mid.mlkem.vg_encaps P = ok (some e) := by
  obtain ⟨e, he⟩ := hc
  refine ⟨e, ?_⟩
  unfold mid.mlkem.vg_encaps
  simp only [hP.K, bind_ok]
  exact he

/-! ## Encapsulation keys -/

/-- The encapsulation key `ek` holds `E`: its bytes, their hash where it
holds one, and the decoded form rind's encryption reads where it holds one,
with the hash. A key VG's check accepted holds neither. -/
structure EkVg {X : Type} (ek : EncapKey .ML_KEM_768 X)
    (E : 𝔹 1184) : Prop where
  bytes : toVec 1184 ek.bytes.val ek.bytes.property = E
  h_ek : ek.hashed = true → toVec 32 ek.h_ek.val ek.h_ek.property = H E
  decoded : ∀ D, ek.decoded = some D → EkDecoded .ML_KEM_768 D E ∧ ek.hashed = true

theorem EkHas.vg {X : Type} {ek : EncapKey .ML_KEM_768 X}
    {E : 𝔹 1184} (h : EkHas .ML_KEM_768 ek E) : EkVg ek E :=
  ⟨h.bytes, fun _ => h.h_ek, fun D hD => ⟨h.decoded D hD, h.hashed⟩⟩

/-- `EncapKey::parse_mitigated`, which `Params::parse` runs, where VG's
encapsulation runs: it accepts the key exactly when FIPS 203's encapsulation
key check does (`Encaps.KeyCheck`, section 7.2), through VG's check, and the
key it returns holds its bytes, with neither a hash nor a decoded form. -/
theorem parse_mitigated_vg_fips (hc : VgEncapsRuns) {X : Type}
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P) (input : EkBytes .ML_KEM_768) :
    mid.mlkem.EncapKey.parse_mitigated P input ⦃ r => match r with
      | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = true ∧
          EkVg ek (toVec 1184 input.val input.property) ∧ ek.decoded = none
      | .Err _ => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = false ⦄ := by
  obtain ⟨e, he⟩ := vg_encaps_some hc P hP
  unfold mid.mlkem.EncapKey.parse_mitigated
  simp only [he, hP.ek.as_ref, hP.ek.clone, Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
  step with vg_array_spec as ⟨a, ha⟩
  case h => simp
  step with vg_mlkem768_check_ek_spec e a as ⟨b, hb⟩
  rw [vgBytes_toVec a 1184 a.property, ekCheck_vg,
    toVec_congr 1184 _ _ a.property input.property (by simpa using ha)] at hb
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
    (P : Params .ML_KEM_768 X) (hP : IsSet .ML_KEM_768 P)
    (ek : EncapKey .ML_KEM_768 X) (E : 𝔹 1184) (he : EkVg ek E)
    (hH : ek.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (m : mid.mlkem.Message) :
    mid.mlkem.EncapKey.encaps_mitigated P ek m ⦃ r =>
      toVec 32 r.1.val r.1.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).1 ∧
        toVec _ r.2.val (ct_length .ML_KEM_768 r.2) = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold mid.mlkem.EncapKey.encaps_mitigated
  simp only [low.ct.secret_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
  cases hd : ek.decoded with
  | some D =>
    obtain ⟨hD, hs⟩ := he.decoded D hd
    exact encaps_rind_fips hv h .ML_KEM_768 P hP ek E (he.h_ek hs) D hD m
  | none =>
    obtain ⟨e, hve⟩ := vg_encaps_some hc P hP
    have hE := he.bytes
    simp only [hve, hP.ek.as_ref, Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
    have hthen : core.bool.Bool.then_some ek.hashed ek.h_ek =
        ok (if ek.hashed then some ek.h_ek else none) := by
      cases ek.hashed <;> simp [core.bool.Bool.then_some]
    rw [hthen]
    simp only [bind_ok]
    step with vg_array_spec as ⟨a, ha⟩
    case h => simp
    have hab : vgBytes a = vgBytes ek.bytes := by
      rw [vgBytes_toVec a 1184 a.property, vgBytes_toVec ek.bytes 1184 ek.bytes.property,
        toVec_congr 1184 _ _ a.property ek.bytes.property (by simpa using ha)]
    have hh : ∀ h', (if ek.hashed then some ek.h_ek else none) = some h' →
        vgBytes h' = VG.Spec.MlKem.H (vgBytes a) := by
      intro h' hh'
      rw [hab]
      cases hs : ek.hashed <;> rw [hs] at hh'
      · cases hh'
      · cases hh'
        rw [vgBytes_toVec ek.h_ek 32 ek.h_ek.property, he.h_ek hs, vgBytes_toVec ek.bytes 1184 ek.bytes.property, hE, H_vg]
    step with vg_mlkem768_encaps_spec e a _ m hh as ⟨o, ho⟩
    simp only [mid.mlkem.vg_ran, bind_ok]
    cases o with
    | none =>
      simp only [hP.ek.clone, bind_ok]
      subst hE
      step with decoded_new_spec hv h .ML_KEM_768 h8x P hP ek.bytes (hH hd) as ⟨D, hD⟩
      simp only [decoded_clone .ML_KEM_768 P hP, bind_ok]
      step with encap_key_new_spec h .ML_KEM_768 P hP ek.bytes _ as ⟨ek', hb', hh', hs', hd'⟩
      exact encaps_rind_fips hv h .ML_KEM_768 P hP ek' _ (h_eq _ _ _ (by rw [toVec_toList]; exact hh')) _ hD m
    | some kc =>
      obtain ⟨k', c⟩ := kc
      obtain ⟨iters, hi⟩ := ho
      rw [hab, vgBytes_toVec ek.bytes 1184 ek.bytes.property, vgBytes_toVec m 32 m.property, hE] at hi
      have hr := encapsInternal_vg iters E _ _ hi
      simp only [Prod.mk.injEq] at hr
      obtain ⟨hk, hcv⟩ := hr
      split
      next heq => simp at heq
      next p heq =>
        simp only [Option.some.injEq] at heq
        subst heq
        simp only [uncurry_apply_pair, hP.ct.from_slice c.to_slice (by simp <;> rfl), ofOption,
          core.option.Option.unwrap, low.ct.into_public, bind_ok]
        apply (WP.spec_ok _).2
        refine ⟨Vector.toList_inj.mp ?_, Vector.toList_inj.mp ?_⟩
        · rw [← vgBytes_toVec, hk]
        · rw [← hcv, toVec_toList]
          simp [vgBytes, bv]

/-! ### Encapsulation -/

/-- `EncapsulationKey::new` refuses a key of any length but 1,184 bytes, and
of those accepts exactly the ones FIPS 203's encapsulation key check does,
through VG's check; the key it returns holds them. -/
theorem encapsulation_key_new_vg_fips (h : Runs) (hc : VgEncapsRuns) (bytes : Slice U8) :
    high.kem.EncapsulationKey.new (alg .ML_KEM_768) bytes ⦃ r =>
      if hl : bytes.length = 1184 then
        match r with
        | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 bytes.val hl) = true ∧
            EkVg ek.key (toVec 1184 bytes.val hl) ∧ ek.key.decoded = none
        | .Err _ => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 bytes.val hl) = false
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.kem.EncapsulationKey.new
  dsimp only [high.kem.mlkem]
  rw [params_ek]
  by_cases hl : bytes.length = 1184
  · have hl' : bytes.length = (ekU .ML_KEM_768).val := hl
    simp only [mid.mlkem.FixedArray.array, hl', ekU_val, ↓reduceDIte, bind_ok]
    set ek := Std.Array.make (ekU .ML_KEM_768) bytes.val hl'
    unfold mid.mlkem.EncapKey.from_bytes
    step with new_public_spec h
    rw [params_parse]
    have hek : toVec 1184 ek.val ek.property = toVec 1184 bytes.val hl :=
      toVec_congr _ _ _ _ _ (Std.Array.make_val _ _ _)
    step with parse_mitigated_vg_fips hc _ (base_set .ML_KEM_768) ek as ⟨r, hr⟩
    rw [hek] at hr
    cases r with
    | Err e => exact (WP.spec_ok _).2 hr
    | Ok key => exact (WP.spec_ok _).2 hr
  · have hl' : ¬ bytes.length = (ekU .ML_KEM_768).val := hl
    simp only [mid.mlkem.FixedArray.array, hl', hl, ↓reduceDIte, bind_ok,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-- `encaps_internal` from a key holding `E` is `ML-KEM.Encaps_internal(E, m)`. -/
theorem encaps_internal_vg_fips (h3 : RunsSha3) (hc : VgEncapsRuns) (hs : Simd)
    (ek : EncapKey .ML_KEM_768 (Marker .ML_KEM_768)) (E : 𝔹 1184)
    (he : EkVg ek E)
    (hH : ek.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (m : mid.mlkem.Message) :
    mid.mlkem.EncapKey.encaps_internal (params .ML_KEM_768) ek m ⦃ r =>
      toVec 32 r.1.val r.1.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).1 ∧
        toVec _ r.2.val (ct_length .ML_KEM_768 r.2) = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold mid.mlkem.EncapKey.encaps_internal
  rw [params_encaps]
  exact encaps_mitigated_vg_fips hs h3 hc _ (base_set .ML_KEM_768) ek E he hH m

/-- `EncapKey::encaps` to a key holding `E`: for the 32 bytes `m` the system
random source drew, `ML-KEM.Encaps_internal(E, m)`'s secret and ciphertext; a
failed draw is refused. -/
theorem encaps_vg_fips (h : Runs) (h3 : RunsSha3) (hc : VgEncapsRuns) (hs : Simd)
    (ek : EncapKey .ML_KEM_768 (Marker .ML_KEM_768)) (E : 𝔹 1184)
    (he : EkVg ek E)
    (hH : ek.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    mid.mlkem.EncapKey.encaps (params .ML_KEM_768) ek ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ (ss : mid.mlkem.SharedSecret) (c : CtBytes .ML_KEM_768), res = core.result.Result.Ok (ss, c) ∧
          toVec 32 ss.val ss.property = (Encaps_internal .ML_KEM_768 E (toVec 32 out.val hout)).1 ∧
          toVec _ c.val (ct_length .ML_KEM_768 c) = (Encaps_internal .ML_KEM_768 E (toVec 32 out.val hout)).2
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
    (ek : high.kem.EncapsulationKey (alg .ML_KEM_768)) (E : 𝔹 1184) (he : EkVg ek.key E)
    (hH : ek.key.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    high.kem.EncapsulationKey.encapsulate (alg .ML_KEM_768) ek ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ (c : high.kem.Ciphertext (alg .ML_KEM_768)) (ss : high.kem.SharedSecret (alg .ML_KEM_768)),
          res = core.result.Result.Ok (c, ss) ∧
          toVec 32 ss.val ss.property = (Encaps_internal .ML_KEM_768 E (toVec 32 out.val hout)).1 ∧
          toVec _ c.val (ct_length .ML_KEM_768 c) = (Encaps_internal .ML_KEM_768 E (toVec 32 out.val hout)).2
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
    (m : mid.mlkem.Message) (ek : high.kem.EncapsulationKey (alg .ML_KEM_768)) (E : 𝔹 1184) (he : EkVg ek.key E)
    (hH : ek.key.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    high.kem.Message.encapsulate (params .ML_KEM_768) m ek ⦃ r =>
      toVec 32 r.2.val r.2.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).1 ∧
        toVec _ r.1.val (ct_length .ML_KEM_768 r.1) = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold high.kem.Message.encapsulate
  step with new_secret_spec h
  step with encaps_internal_vg_fips h3 hc hs ek.key E he hH m as ⟨ss, c, hss, hcc⟩
  exact ⟨hss, hcc⟩

end MlKemVg

end rind.x86_64
