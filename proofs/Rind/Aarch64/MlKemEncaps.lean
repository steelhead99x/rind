import Rind.Aarch64.MlKemApi
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n

/-!
# ML-KEM-768's encapsulation through rind's arithmetic on aarch64

aarch64 never runs pyca/verified-garbage's key generation or decapsulation
(`noVgKeyPair`), and runs its encapsulation only on the SHA-3 instructions,
so the encapsulation theorems here, which x86_64, where VG's encapsulation
always runs, has no counterpart of, assume
`low::aarch64::mlkem768_vg::Encaps::check` finds none (`NoVgEncaps`): the
entry points, `DecapKey::encapsulation_key`, and the API's
`EncapsulationKey::new` and `encapsulate` over `Rind.Aarch64.MlKemApi`. Each
theorem that samples a matrix assumes `SampleNTT` finishes on its inputs
(`Halts`), which no proof shows for every input.
-/

namespace rind.aarch64

namespace MlKemKem

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample MlKemKeygen
open MlKemCbd (toVec_toList)
open scoped Spec.Notations

/-- pyca/verified-garbage's encapsulation does not run here: the CPU lacks the
SHA-3 instructions it needs, so its check finds no token. -/
def NoVgEncaps : Prop := low.aarch64.mlkem768_vg.Encaps.check = ok none

theorem vg_encaps_none (hvg : NoVgEncaps) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) :
    mid.mlkem.vg_encaps P = ok none := by
  unfold mid.mlkem.vg_encaps
  simp only [hP.K, bind_ok]
  exact hvg

/-- `encaps_mitigated`, which `Params::encaps` runs, is FIPS 203's
`ML-KEM.Encaps_internal` for ML-KEM-768 on aarch64 without the SHA-3
instructions, where rind's arithmetic runs, for an encapsulation key whose
bytes are `E`: through its decoded form and hash, if it holds them, and
otherwise through `Decoded::new`, given that `SampleNTT` finishes on each of
the matrix's inputs. -/
theorem encaps_mitigated_fips (hv : Simd) (h : RunsSha3) (hvg : NoVgEncaps) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P)
    (ek : mid.mlkem.EncapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (E : 𝔹 1184)
    (hE : toVec 1184 ek.bytes.val ek.bytes.property = E)
    (hdec : ∀ D, ek.decoded = some D → EkDecoded D E ∧ toVec 32 ek.h_ek.val ek.h_ek.property = H E)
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
    obtain ⟨hD, hh⟩ := hdec D hd
    exact encaps_rind_fips hv h P hP ek E hh D hD m
  | none =>
    simp only [vg_encaps_none hvg P hP, hP.ek.clone, bind_ok]
    subst hE
    step with decoded_new_spec hv h P hP ek.bytes (hH hd) as ⟨D, hD⟩
    simp only [decoded_clone P hP, bind_ok]
    step with encap_key_new_spec h P hP ek.bytes _ as ⟨ek', hb', hh', hs', hd'⟩
    exact encaps_rind_fips hv h P hP ek' _ (h_eq _ _ _ (by rw [toVec_toList]; exact hh')) _ hD m

/-- `parse_mitigated`, which `Params::parse` runs, is FIPS 203's encapsulation
key check for ML-KEM-768 on aarch64 without the SHA-3 instructions, where
rind's arithmetic runs: it accepts the key exactly when `Encaps.KeyCheck` does,
and the key it returns holds its bytes, their hash, and its decoded form
(`EkHolds`), given that `SampleNTT` finishes on each of the matrix's inputs,
which it samples before the check. -/
theorem parse_mitigated_fips (hv : Simd) (h : RunsSha3) (hvg : NoVgEncaps) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) (input : EkBytes)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice (toVec 1184 input.val input.property) 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    mid.mlkem.EncapKey.parse_mitigated P input ⦃ r => match r with
      | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = true ∧
          EkHolds ek (toVec 1184 input.val input.property)
      | .Err _ => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = false ⦄ := by
  have hil : input.val.length = 1184 := input.property
  unfold mid.mlkem.EncapKey.parse_mitigated
  simp only [vg_encaps_none hvg P hP, hP.K, hP.ek.as_ref, hP.enc.as_ref, hP.ek.clone, bind_ok]
  step with decoded_new_spec hv h P hP input hH as ⟨D, hD⟩
  obtain ⟨⟨th, ⟨⟩⟩, ta⟩ := D
  step as ⟨s, hs⟩
  step as ⟨i1, hi1⟩
  step as ⟨t_hat, ht1, ht2⟩
  refine WP.spec_bind (to_bytes_spec hv P.VectorInst hP.vec hP.enc th _ hD.t_hat) ?_
  intro enc henc
  step as ⟨s1, hs1⟩
  step with as_flattened_spec s1 (by rw [array_length s1 enc hs1]; scalar_tac) as ⟨s2, hs2⟩
  step with slice_ne_spec t_hat s2 as ⟨b, hb⟩
  have hts : bv t_hat.val = (slice (toVec 1184 input.val input.property) 0 1152).toList := by
    rw [slice_toVec, toVec_toList, ht1, hi1, hs]
    simp [List.slice, sub]
  have hencb : bv s2.val = enc3 (fun j =>
      (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (slice (toVec 1184 input.val input.property) 0 1152))[j]!) := by
    rw [hs2, hs1]
    exact bv_flat3 enc.val enc.property _ (fun j hj => henc j hj)
  have hkc : b = true ↔ Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = false := by
    rw [hb, ← Bool.not_eq_true, keycheck_iff, ← hts, ← hencb, ne_eq, bv_inj, eq_comm]
  split
  · rename_i hbt
    have hk := hkc.mp hbt
    unfold error.Error.Insts.CoreConvertFromKeyFormatError.from
    simp only [bind_ok, WP.spec_ok]
    exact hk
  · rename_i hbf
    have hk : Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = true := by
      cases hc : Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property)
      · exact absurd (hkc.mpr hc) hbf
      · rfl
    step with encap_key_new_spec h P hP input _ as ⟨ek, hb', hh', hs', hd'⟩
    have hh2 : bv ek.h_ek.val = sha3_256 (toVec 1184 ek.bytes.val ek.bytes.property).toList := by
      rw [toVec_toList, hb']; exact hh'
    refine ⟨hk, ⟨by rw [hb'], ?_, hs', _, hd', hD⟩⟩
    rw [h_eq _ _ _ hh2]
    congr 1
    rw [hb']

end MlKemKem

namespace MlKemDecapKey

open MlKemPke MlKemKem

/-- `DecapKey::encapsulation_key`, where pyca/verified-garbage's encapsulation
does not run, returns the key's encapsulation key, so it keeps what that key
holds, such as `EkHolds`. -/
theorem encapsulation_key_spec (h : Runs) (hvg : NoVgEncaps) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P)
    (key : mid.mlkem.DecapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc) :
    mid.mlkem.DecapKey.encapsulation_key P key ⦃ ek => ek = key.ek_pke ⦄ := by
  unfold mid.mlkem.DecapKey.encapsulation_key
  step with new_public_spec h
  simp only [vg_encaps_none hvg P hP, mid.mlkem.EncapKey.Insts.CoreCloneClone.clone, hP.ek.clone, bind_ok]
  cases hd : key.ek_pke.decoded with
  | none =>
    simp only [core.option.Option.Insts.CoreCloneClone.clone, bind_ok]
    apply (WP.spec_ok _).2
    rw [← hd]
  | some D =>
    simp only [core.option.Option.Insts.CoreCloneClone.clone, alloc.boxed.CloneBox.clone, decoded_clone P hP,
      bind_ok]
    apply (WP.spec_ok _).2
    rw [← hd]

end MlKemDecapKey

namespace MlKemApi

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemSample MlKemKeygen MlKemKem MlKemDecapKey
open MlKemSample (toVec_congr)
open scoped Spec.Notations

theorem NoVgEncaps.checks (h : NoVgEncaps) : VgEncapsChecks := ⟨none, h⟩

/-- `EncapsulationKey::new` refuses a key of any length but 1,184 bytes, and
of those, on a CPU without the SHA-3 instructions, accepts exactly the ones
FIPS 203's encapsulation key check does; the key it returns holds them. -/
theorem encapsulation_key_new_fips (h : Runs) (h3 : RunsSha3) (hvg : NoVgEncaps) (bytes : Slice U8)
    (hH : ∀ ek : EkBytes, ek.val = bytes.val → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice (toVec 1184 ek.val ek.property) 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    high.kem.EncapsulationKey.new alg bytes ⦃ r =>
      if hl : bytes.length = 1184 then
        match r with
        | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 bytes.val hl) = true ∧
            EkHas ek.key (toVec 1184 bytes.val hl)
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
    step with MlKemKem.parse_mitigated_fips trivial h3 hvg _ base_is768 ek (hH ek (Std.Array.make_val _ _ _)) as ⟨r, hr⟩
    rw [hek] at hr
    cases r with
    | Err e => exact (WP.spec_ok _).2 hr
    | Ok key => exact (WP.spec_ok _).2 ⟨hr.1, EkHolds.has hr.2⟩
  · simp only [params_ek, mid.mlkem.FixedArray.array, UScalar.ofNatCore_val_eq, hl, ↓reduceDIte, bind_ok, error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok]
    exact (WP.spec_ok _).2 rfl

/-- `encaps_internal` from a key holding `E`, on a CPU without the SHA-3
instructions, is `ML-KEM.Encaps_internal(E, m)`. -/
theorem encaps_internal_fips (h3 : RunsSha3) (hvg : NoVgEncaps)
    (ek : mid.mlkem.EncapKey mid.mlkem.MlKem768 Vec Mat EkBytes CtBytes DkBytes Cache Enc) (E : 𝔹 1184)
    (he : EkHas ek E)
    (hH : ek.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (m : mid.mlkem.Message) :
    mid.mlkem.EncapKey.encaps_internal params ek m ⦃ r =>
      toVec 32 r.1.val r.1.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).1 ∧
        toVec 1088 r.2.val r.2.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold mid.mlkem.EncapKey.encaps_internal
  simp only [mid.mlkem.MlKem768.params]
  exact encaps_mitigated_fips trivial h3 hvg _ base_is768 ek E he.bytes
    (fun D hD => ⟨he.decoded D hD, he.h_ek⟩) hH m

/-- `EncapKey::encaps` to a key holding `E`, on a CPU without the SHA-3
instructions: for the 32 bytes `m` the system random source drew,
`ML-KEM.Encaps_internal(E, m)`'s secret and ciphertext; a failed draw is
refused. -/
theorem encaps_fips (h : Runs) (h3 : RunsSha3) (hvg : NoVgEncaps)
    (ek : mid.mlkem.EncapKey mid.mlkem.MlKem768 Vec Mat EkBytes CtBytes DkBytes Cache Enc) (E : 𝔹 1184)
    (he : EkHas ek E)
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
  have hs : sl = (Std.Array.repeat 32#usize 0#u8).to_slice := by
    apply Slice.ext; rw [hsl]; simp [Std.Array.to_slice]
  subst hs hback
  unfold mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [hfill, bind_ok]
  rcases r with _ | err
  · simp only [core.result.Result.map_err]
    set m := Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out
    have hm : toVec 32 m.val m.property = toVec 32 out.val hout :=
      toVec_congr _ _ _ _ _ (Std.Array.from_slice_val _ _ hout)
    step with encaps_internal_fips h3 hvg ek E he hH m as ⟨res, hss, hc⟩
    rw [hm] at hss hc
    exact ⟨res.1, res.2, rfl, hss, hc⟩
  · simp [core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- `EncapsulationKey::encapsulate` to a key holding `E`, on a CPU without the
SHA-3 instructions: for the 32 bytes `m` the system random source drew,
`ML-KEM.Encaps_internal(E, m)`'s ciphertext and secret; a failed draw is
refused. -/
theorem encapsulate_fips (h : Runs) (h3 : RunsSha3) (hvg : NoVgEncaps) (ek : high.kem.EncapsulationKey alg)
    (E : 𝔹 1184) (he : EkHas ek.key E)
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
  step with encaps_fips h h3 hvg ek.key E he hH r out hout hfill as ⟨res, hres⟩
  rcases r with _ | err
  · obtain ⟨ss, c, rfl, hss, hc⟩ := hres
    exact (WP.spec_ok _).2 ⟨c, ss, rfl, hss, hc⟩
  · subst hres
    exact (WP.spec_ok _).2 rfl

/-- `Message::encapsulate` to a key holding `E`, on a CPU without the SHA-3
instructions, is `ML-KEM.Encaps_internal(E, m)` of the message's bytes. -/
theorem message_encapsulate_fips (h : Runs) (h3 : RunsSha3) (hvg : NoVgEncaps) (m : mid.mlkem.Message)
    (ek : high.kem.EncapsulationKey alg) (E : 𝔹 1184) (he : EkHas ek.key E)
    (hH : ek.key.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    high.kem.Message.encapsulate params m ek ⦃ r =>
      toVec 32 r.2.val r.2.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).1 ∧
        toVec 1088 r.1.val r.1.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold high.kem.Message.encapsulate
  step with new_secret_spec h
  step with encaps_internal_fips h3 hvg ek.key E he hH m as ⟨ss, c, hss, hc⟩
  exact ⟨hss, hc⟩

end MlKemApi

end rind.aarch64
