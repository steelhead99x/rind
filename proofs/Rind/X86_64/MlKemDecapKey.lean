import Rind.X86_64.MlKemKem
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem

/-!
# ML-KEM-768's decapsulation key parsing on x86_64

A decapsulation key from outside rind arrives as FIPS 203's encoding
`dk = dkPKE ‖ ek ‖ H(ek) ‖ z`. `DecapKey::parse_mitigated`, which
`Params::parse_decap_key` runs, accepts it exactly when it passes the
decapsulation input check (`Decaps.KeyCheck`, section 7.3), the modulus check
on its encapsulation key (`Encaps.KeyCheck`, section 7.2), and the same check
on its secret vector `dkPKE` (`Reduced`), which FIPS 203 does not ask for but
Wycheproof holds such a key to (`parse_mitigated_fips`).
`DecapKey::from_bytes_mitigated`, the decapsulation input check alone, which
the FIPS module's ACVP build tests, accepts exactly when `Decaps.KeyCheck`
does (`from_bytes_mitigated_fips`). The key either returns holds `dk`'s fields
and its encapsulation key's decoded form, so `decaps_mitigated` on it is
Algorithm 21's `ML-KEM.Decaps` (`decaps_parsed_fips`). Both sample the matrix
before they check the hash, so each assumes `SampleNTT` finishes on the
matrix's inputs (`Halts`), as every theorem that samples it does.
-/

namespace rind.x86_64

namespace MlKemDecapKey

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample MlKemKeygen MlKemKem
open MlKemCbd (toVec_toList)
open scoped Spec.Notations

/-! ## FIPS 203's checks -/

/-- The encapsulation key `ek` that the encoding `dk` of an ML-KEM-768
decapsulation key holds: its bytes from `384k`. -/
abbrev dkEk (D : 𝔹 2400) : 𝔹 1184 := slice D 1152 1184

/-- FIPS 203's modulus check (equation 7.1) on the 1152 bytes encoding an
ML-KEM-768 vector: `ByteEncode_12` of their `ByteDecode_12` gives them back, as
it does exactly when every coefficient they encode is below `q`.
`Encaps.KeyCheck` is this check on the encapsulation key's `t̂`
(`keyCheck_reduced`). -/
def Reduced (v : 𝔹 1152) : Prop :=
  PolyVector.ByteEncode 12 (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 v) = v

/-- The checks `DecapKey::parse` makes of `dk`: FIPS 203's decapsulation input
check, its encapsulation key check on the `ek` that `dk` holds, and the same
modulus check on `dkPKE`. -/
def Accepted (D : 𝔹 2400) : Prop :=
  Decaps.KeyCheck .ML_KEM_768 D = true ∧ Encaps.KeyCheck .ML_KEM_768 (dkEk D) = true ∧
    Reduced (slice D 0 1152)

theorem reduced_iff (v : 𝔹 1152) :
    Reduced v ↔ enc3 (fun j => (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 v)[j]!) = v.toList := by
  unfold Reduced
  rw [← Vector.toList_inj, encode12_3]
  unfold enc3
  simp (disch := decide) only [vget!]

theorem keyCheck_reduced (E : 𝔹 1184) : Encaps.KeyCheck .ML_KEM_768 E = true ↔ Reduced (slice E 0 1152) := by
  rw [keycheck_iff, reduced_iff]

/-- `Decaps.KeyCheck`, for every parameter set: unfolding it at ML-KEM-768's
lengths makes the kernel recurse too deep, as `keyCheck_def` says of
`Encaps.KeyCheck`. -/
theorem decapsKeyCheck_iff' (p : ParameterSet) (D : 𝔹 (768 * k p + 96)) :
    Decaps.KeyCheck p D = true ↔
      H (slice D (384 * k p) (384 * k p + 32) (by omega)) = slice D (768 * k p + 32) 32 (by omega) := by
  unfold Decaps.KeyCheck
  exact decide_eq_true_iff

/-- FIPS 203's decapsulation input check for ML-KEM-768: the hash `dk` holds
is `H` of the encapsulation key it holds. -/
theorem decapsKeyCheck_iff (D : 𝔹 2400) :
    Decaps.KeyCheck .ML_KEM_768 D = true ↔ H (dkEk D) = slice D 2336 32 :=
  decapsKeyCheck_iff' .ML_KEM_768 D

/-! ## `DecapKey::reduced` -/

/-- `[u8; N] == [u8; N]`. -/
theorem array_eq_spec {N : Usize} (a b : Std.Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r ↔ a.val = b.val ⦄ := by
  have he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    unfold core.array.equality.PartialEqArray.eq core.slice.cmp.PartialEqSlice.eq
    simp [Slice.length, Array.length]
  rw [he]
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a.to_slice b.to_slice
    (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff]
  simp

/-- Polynomial `j` of the vector that 1152 bytes `B` encode is the 12-bit
decoding of their 384 from `384 j`. -/
theorem decode_vec (B : List U8) (hB : B.length = 1152) (b : Std.Array U8 384#usize) (j : ℕ) (hj : j < 3)
    (hb : b.val = sub B (384 * j) 384) :
    decode12 b = (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (toVec 1152 B hB))[j]! := by
  interval_cases j <;>
  · unfold decode12 PolyVector.ByteDecode
    simp (disch := decide) only [vget!, Vector.getElem_ofFn, slice_toVec]
    congr 1
    apply toVec_congr
    rw [hb]

/-- `DecapKey::reduced` of 1152 bytes is FIPS 203's modulus check of them. -/
theorem reduced_spec (hv : Simd) {X : Type} (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc)
    (hP : Is768 P) (h : low.entry.Entry.assert_held = ok ()) (bytes : Slice U8) (hl : bytes.length = 1152) :
    mid.mlkem.DecapKey.reduced P bytes ⦃ b => b = true ↔ Reduced (toVec 1152 bytes.val hl) ⦄ := by
  unfold mid.mlkem.DecapKey.reduced
  simp only [hP.enc.filled, hP.enc.as_mut, hP.enc.as_ref, bind_ok]
  step as ⟨s1, back, hs1v, hs1l, hback⟩
  have hfl : (s1.val.flatMap (·.val)).length = 1152 := by
    rw [flat_length]; simp [hs1l]
  step with as_flattened_mut_back_spec s1 (by rw [hfl]; scalar_tac) as ⟨s2, fback, hs2v, hfback⟩
  step as ⟨s3, hs3⟩
  obtain ⟨hl4, hc4⟩ := hfback s3 (by rw [hs3, hl, hs1l])
  step with from_bytes_spec hv P.VectorInst hP.vec hP.enc (back (fback s3)) as ⟨c, hc⟩
  obtain ⟨cv, ⟨⟩⟩ := c
  refine WP.spec_bind (to_bytes_spec hv P.VectorInst hP.vec hP.enc cv _ hc) ?_
  intro enc henc
  step as ⟨s4, hs4⟩
  step with as_flattened_spec s4 (by rw [array_length s4 enc hs4]; scalar_tac) as ⟨s5, hs5⟩
  apply WP.spec_mono (ct_equal_spec h s5 bytes)
  intro b hb
  have hdec : ∀ j < 3, decode12 ((back (fback s3)).val[j]!) =
      (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (toVec 1152 bytes.val hl))[j]! := by
    intro j hj
    exact decode_vec _ hl _ j hj (by rw [hback _ (by rw [hl4, hs1l]), hc4 j (by rw [hs1l]; exact hj), hs3])
  have hencb : bv s5.val = enc3 (fun j =>
      (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (toVec 1152 bytes.val hl))[j]!) := by
    rw [hs5, hs4]
    exact bv_flat3 enc.val enc.property _ (fun j hj => by rw [henc j hj, hdec j hj])
  rw [hb, decide_eq_true_iff, reduced_iff, toVec_toList, ← hencb, bv_inj]

/-! ## `DecapKey::decode` -/

/-- `key` holds the fields of the decapsulation key that `D` encodes, and its
encapsulation key holds the `ek` that `D` holds, with that key's hash and
decoded form. -/
structure DkHolds {X : Type} (key : mid.mlkem.DecapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc)
    (D : 𝔹 2400) : Prop where
  bytes : dkBytes key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z = D
  ek : EkHolds key.ek_pke (dkEk D)

theorem sub_sub (l : List U8) (a b c d : ℕ) (h : c + d ≤ b) : sub (sub l a b) c d = sub l (a + c) d := by
  simp only [sub, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem sub_append (l : List U8) (a b c : ℕ) : sub l a b ++ sub l (a + b) c = sub l a (b + c) := by
  simp only [sub, List.take_add, List.drop_drop]

theorem sub_all (l : List U8) (n : ℕ) (h : l.length = n) : sub l 0 n = l := by
  simp [sub, List.take_of_length_le, h]

/-- Three arrays of 384 bytes, each the next 384 of `t`, flatten to `t`. -/
theorem flat_sub3 (l : List (Std.Array U8 384#usize)) (hl : l.length = 3) (t : List U8) (ht : t.length = 1152)
    (h : ∀ j < 3, (l[j]!).val = sub t (384 * j) 384) : l.flatMap (·.val) = t := by
  rw [flat3 l hl, h 0 (by omega), h 1 (by omega), h 2 (by omega), sub_append, sub_append]
  exact sub_all t 1152 ht

/-- `DecapKey::decode` with its decoded form splits `dk` into its fields,
and decodes its encapsulation key, given that `SampleNTT` finishes on each of
the matrix's inputs. -/
theorem decode_spec (hv : Simd) (h : RunsSha3) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) (dk : DkBytes)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice (dkEk (toVec 2400 dk.val dk.property)) 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    mid.mlkem.DecapKey.decode P dk true ⦃ key =>
      dkBytes key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z = toVec 2400 dk.val dk.property ∧
        toVec 1184 key.ek_pke.bytes.val key.ek_pke.bytes.property = dkEk (toVec 2400 dk.val dk.property) ∧
        toVec 32 key.ek_pke.h_ek.val key.ek_pke.h_ek.property = slice (toVec 2400 dk.val dk.property) 2336 32 ∧
        key.ek_pke.hashed = true ∧
        ∃ D, key.ek_pke.decoded = some D ∧ EkDecoded D (dkEk (toVec 2400 dk.val dk.property)) ⦄ := by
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
  simp only [core.option.Option.unwrap, ofOption, bind_ok, ↓reduceIte]
  have hekv : ek.val = sub dk.val 1152 1184 := by
    rw [h3v, h2v, hs, hi3, hi2, hi1]
  have hE : toVec 1184 (Std.Array.from (n := 1184#usize) ek.val hekl).val (Std.Array.property _) =
      dkEk (toVec 2400 dk.val dk.property) := by
    rw [dkEk, slice_toVec]
    exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hekv])
  step with decoded_new_spec hv h P hP (Std.Array.from (n := 1184#usize) ek.val hekl) (by rw [hE]; exact hH)
    as ⟨D, hD⟩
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
  refine ⟨?_, hE, ?_, rfl, D, rfl, hE ▸ hD⟩
  · unfold dkBytes
    apply toVec_congr
    simp only [Std.Array.from_val]
    rw [hpv, hekv, hhv, hzv, sub_append, sub_append, sub_append, sub_all _ _ hdl]
  · rw [slice_toVec]
    exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hhv])

/-! ## `DecapKey::from_bytes_mitigated` -/

/-- `DecapKey::from_bytes_mitigated`, which `DecapKey::from_bytes` runs, is
FIPS 203's decapsulation input check for ML-KEM-768 (`Decaps.KeyCheck`,
section 7.3): it returns a key exactly when the check passes, and that key
holds `dk` (`DkHolds`), given that `SampleNTT` finishes on each of the
matrix's inputs, which it samples before the check. -/
theorem from_bytes_mitigated_fips (hv : Simd) (h : RunsSha3) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) (dk : DkBytes)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice (dkEk (toVec 2400 dk.val dk.property)) 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    mid.mlkem.DecapKey.from_bytes_mitigated P dk ⦃ r => match r with
      | some key => Decaps.KeyCheck .ML_KEM_768 (toVec 2400 dk.val dk.property) = true ∧
          DkHolds key (toVec 2400 dk.val dk.property)
      | none => Decaps.KeyCheck .ML_KEM_768 (toVec 2400 dk.val dk.property) = false ⦄ := by
  unfold mid.mlkem.DecapKey.from_bytes_mitigated
  step with decode_spec hv h P hP dk hH as ⟨key, hkb, hke, hkh, hks, D, hD, hDE⟩
  step with sha3ctx_new_spec 136#usize 32#usize (by decide) (by decide) as ⟨c, hc⟩
  simp only [hP.ek.as_ref]
  step as ⟨s, hs⟩
  step with sha3ctx_update_spec h (by decide) c [] hc s as ⟨c1, hc1⟩
  step with sha3ctx_finish_spec h (by decide) c1 _ hc1 as ⟨a, ha⟩
  step with array_eq_spec a key.ek_pke.h_ek as ⟨b, hb⟩
  have hHa : toVec 32 a.val a.property = H (dkEk (toVec 2400 dk.val dk.property)) := by
    rw [← hke]
    exact h_eq _ _ _ (by rw [toVec_toList, ha, List.nil_append, hs]; rfl)
  have hkc : Decaps.KeyCheck .ML_KEM_768 (toVec 2400 dk.val dk.property) = true ↔ a.val = key.ek_pke.h_ek.val := by
    rw [decapsKeyCheck_iff, ← hHa, ← hkh, toVec_inj]
  simp only [core.bool.Bool.then_some, WP.spec_ok]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hc' : Decaps.KeyCheck .ML_KEM_768 (toVec 2400 dk.val dk.property)
    · rfl
    · exact absurd (hb.mpr (hkc.mp hc')) (by simp)
  · simp only [↓reduceIte]
    have he := hb.mp rfl
    refine ⟨hkc.mpr he, hkb, hke, ?_, hks, D, hD, hDE⟩
    rw [← hHa]
    exact toVec_congr _ _ _ _ _ he.symm

/-! ## `DecapKey::parse_mitigated` -/

/-- `DecapKey::parse_mitigated`, which `Params::parse_decap_key` runs, accepts
FIPS 203's encoding `dk` of an ML-KEM-768 decapsulation key
exactly when it passes FIPS 203's decapsulation input check, the encapsulation
key check on the `ek` it holds, and the same modulus check on `dkPKE`
(`Accepted`), and the key it returns holds `dk` (`DkHolds`), given that
`SampleNTT` finishes on each of the matrix's inputs, which it samples before
it checks the hash. -/
theorem parse_mitigated_fips (hv : Simd) (h : RunsSha3) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) (dk : DkBytes)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice (dkEk (toVec 2400 dk.val dk.property)) 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    mid.mlkem.DecapKey.parse_mitigated P dk ⦃ r => match r with
      | .Ok key => Accepted (toVec 2400 dk.val dk.property) ∧ DkHolds key (toVec 2400 dk.val dk.property)
      | .Err _ => ¬ Accepted (toVec 2400 dk.val dk.property) ⦄ := by
  have hdl : dk.val.length = 2400 := dk.property
  unfold mid.mlkem.DecapKey.parse_mitigated
  simp only [hP.dk.as_ref, hP.K, bind_ok]
  step as ⟨s, hs⟩
  step as ⟨i1, hi1⟩
  step as ⟨dk_pke, rest, h1l, h2l, h1v, h2v⟩
  step as ⟨i2, hi2⟩
  step as ⟨t_hat, rest1, h3l, h4l, h3v, h4v⟩
  simp only [low.ct.into_public, bind_ok]
  have htl : t_hat.length = 1152 := by rw [h3l, hi2]
  have hpl : dk_pke.length = 1152 := by rw [h1l, hi1]
  have htv : toVec 1152 t_hat.val htl = slice (dkEk (toVec 2400 dk.val dk.property)) 0 1152 := by
    rw [dkEk, slice_toVec, slice_toVec]
    exact toVec_congr _ _ _ _ _ (by rw [sub_sub _ _ _ _ _ (by omega), h3v, h2v, hs, hi1, hi2])
  have hpv : toVec 1152 dk_pke.val hpl = slice (toVec 2400 dk.val dk.property) 0 1152 := by
    rw [slice_toVec]
    exact toVec_congr _ _ _ _ _ (by rw [h1v, hs, hi1]; simp [sub])
  step with reduced_spec hv P hP h.2.1 t_hat htl as ⟨b, hb⟩
  rw [htv, ← keyCheck_reduced] at hb
  split
  · rename_i hbt
    step with reduced_spec hv P hP h.2.1 dk_pke hpl as ⟨b1, hb1⟩
    rw [hpv] at hb1
    split
    · rename_i hb1t
      step with from_bytes_mitigated_fips hv h P hP dk hH as ⟨o, ho⟩
      cases o with
      | none =>
        simp only at ho ⊢
        unfold error.Error.Insts.CoreConvertFromKeyFormatError.from
        simp only [bind_ok, WP.spec_ok]
        rintro ⟨hk, -, -⟩
        rw [ho] at hk
        exact Bool.false_ne_true hk
      | some key =>
        simp only [WP.spec_ok] at ho ⊢
        exact ⟨⟨ho.1, hb.mp hbt, hb1.mp hb1t⟩, ho.2⟩
    · rename_i hb1f
      unfold error.Error.Insts.CoreConvertFromKeyFormatError.from
      simp only [bind_ok, WP.spec_ok]
      rintro ⟨-, -, hr⟩
      exact hb1f (hb1.mpr hr)
  · rename_i hbf
    unfold error.Error.Insts.CoreConvertFromKeyFormatError.from
    simp only [bind_ok, WP.spec_ok]
    rintro ⟨-, he, -⟩
    exact hbf (hb.mpr he)

/-! ## Decapsulating a parsed key -/

/-- `decaps_mitigated`, which `Params::decaps` runs, of a key that
`DecapKey::parse` or `DecapKey::from_bytes` returned for `dk` is FIPS 203's
`ML-KEM.Decaps` (Algorithm 21) on `dk` for ML-KEM-768: the input
check passed, so it is `Decaps_internal`. -/
theorem decaps_parsed_fips (hv : Simd) (h : RunsSha3) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P)
    (key : mid.mlkem.DecapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (D : 𝔹 2400)
    (hk : Decaps.KeyCheck .ML_KEM_768 D = true) (hkey : DkHolds key D) (c : CtBytes) :
    mid.mlkem.DecapKey.decaps_mitigated P key c ⦃ k =>
      some (toVec 32 k.val k.property) = Decaps .ML_KEM_768 D (toVec 1088 c.val c.property) ⦄ := by
  obtain ⟨hb, hE, -, -, Dd, hD, hDE⟩ := hkey
  apply WP.spec_mono (decaps_mitigated_fips hv h P hP key Dd hD (by rw [hE]; exact hDE) c)
  intro k hk'
  unfold Decaps
  rw [hk]
  simp only [↓reduceIte]
  rw [hk', hb]

/-! ## The accessors -/

/-- `DecapKey::encode`, which `as_bytes` runs, is FIPS 203's encoding of the
key's fields, `dkPKE ‖ ek ‖ H(ek) ‖ z`. -/
theorem encode_spec {X : Type} (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc)
    (hP : Is768 P) (key : mid.mlkem.DecapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc) :
    mid.mlkem.DecapKey.encode P key ⦃ dk =>
      toVec 2400 dk.val dk.property = dkBytes key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z ⦄ := by
  unfold mid.mlkem.DecapKey.encode
  simp only [hP.dk.filled, hP.dk.as_mut, hP.K, hP.enc.as_ref, hP.ek.as_ref, bind_ok]
  step as ⟨s, back, hsv, hsl, hback⟩
  step as ⟨i1, hi1⟩
  step as ⟨dkp, rest, sb, h1, h2, h3, h4, h5⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨ek, rest1, sb1, h6, h7, h8, h9, h10⟩
  have hrl : rest1.length = 64 := by rw [h7, h2, hsl, hi3, hi2, hi1]
  step as ⟨hh, z, sb2, h11, h12, h13, h14, h15⟩
  simp only [lift, bind_ok]
  step as ⟨s1, hs1⟩
  have hs1l : s1.length = 3 := array_length s1 key.dk_pke hs1
  step with as_flattened_spec s1 (by rw [hs1l]; scalar_tac) as ⟨s2, hs2⟩
  have hs2l : s2.length = 1152 := by
    show s2.val.length = _
    rw [hs2, hs1, flat_length, key.dk_pke.property]; rfl
  step as ⟨dkp1, hdkp1⟩
  have hi1v : i1.val = 1152 := by rw [hi1]
  have hi3v : i3.val = 1184 := by rw [hi3, hi2]
  have hzl : z.length = 32 := by rw [h12, hrl]
  have hekl : ek.length = 1184 := by rw [h6, hi3v]
  step as ⟨s3, hs3⟩
  have hs3l : s3.length = 1184 := by
    show s3.val.length = _; rw [hs3]; exact key.ek_pke.bytes.property
  step as ⟨ek1, hek1⟩
  have hhl : key.ek_pke.h_ek.to_slice.length = 32 := by simp [Slice.length, key.ek_pke.h_ek.property]
  step as ⟨hh1, hhh1⟩
  have hzl' : key.z.to_slice.length = 32 := by simp [Slice.length, key.z.property]
  step as ⟨z1, hz1⟩
  have hek1v : ek1.val = key.ek_pke.bytes.val := by rw [hek1, hs3]
  have hhh1v : hh1.val = key.ek_pke.h_ek.val := by rw [hhh1, Std.Array.val_to_slice]
  have hz1v : z1.val = key.z.val := by rw [hz1, Std.Array.val_to_slice]
  obtain ⟨hv2, hl2⟩ := h15 hh1 z1 (by rw [hhh1, hhl]) (by rw [hz1, hzl', hrl])
  obtain ⟨hv1, hl1⟩ := h10 ek1 (sb2 (hh1, z1)) (by rw [hek1, hs3l, hi3v]) (by rw [hl2, ← h7])
  obtain ⟨hv0, hl0⟩ := h5 dkp1 (sb1 (ek1, sb2 (hh1, z1))) (by rw [hdkp1, hs2l, hi1v])
    (by rw [hl1, ← h2])
  unfold dkBytes
  refine toVec_congr _ _ _ _ _ ?_
  rw [hback _ (by rw [hl0, hsl]), hv0, hv1, hv2, hdkp1, hs2, hs1, hek1v, hhh1v, hz1v]
  simp only [List.append_assoc]

end MlKemDecapKey

end rind.x86_64
