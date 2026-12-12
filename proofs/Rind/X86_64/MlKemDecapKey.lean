module
public import Rind.X86_64.MlKemKem
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.x86_64.mlkem

/-!
# ML-KEM's decapsulation key parsing on x86_64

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
Algorithm 21's `ML-KEM.Decaps` (`decaps_parsed_fips`). Both parse functions
refuse a bad `H(ek)` before sampling the matrix, unconditionally:
`from_bytes_mitigated` returns `None`, and `parse_mitigated` returns
`Err(MismatchedPublicKey)`, after its modulus checks, which return
`Err(MlKemModulus)` first. Both return the decoded key when `SampleNTT`
finishes on every matrix input, and diverge without failing or panicking
otherwise.

`DecapKey::decode` also serves key generation and decapsulation where
pyca/verified-garbage's run, which is for ML-KEM-768 on x86_64 with AVX-512:
`keygen_mitigated_fips` is `ML-KEM.KeyGen_internal`, through VG's key
generation, whose `dk` `decode … false` splits into fields with no decoded
form, and `decaps_undecoded_fips` is `ML-KEM.Decaps_internal` for such a key,
through VG's decapsulation on its encoding, each composing VG's contract
(`Rind.X86_64.VgMlKem`) with the bridge to SymCrypt's FIPS 203
(`Rind.VgMlKemSpec`), and each falling back to rind's arithmetic where VG's
`SampleNTT` reaches its bound or VG does not run. A successful VG call
witnesses termination on every matrix input. If any sample diverges, the
fallback diverges without failing or panicking. `decaps_parsed_fips` covers
both kinds of key; decapsulation samples a matrix only for a key with no
decoded form. `decaps_split_fips` covers a key whose decoded form
`split_encapsulation_key` moved to the encapsulation key decapsulation is
given alongside it.
-/

namespace rind.x86_64

namespace MlKemDecapKey

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample MlKemKeygen MlKemKem
open MlKemCbd (toVec_toList)
open scoped Spec.Notations

/-! ## FIPS 203's checks -/

theorem dk_length (ps : ParameterSet) (dk : DkBytes ps) : dk.val.length = 768 * k ps + 96 := by
  rw [dk.property, dkU_val]

/-- The encapsulation key `ek` that the encoding `dk` of a decapsulation key
holds: its bytes from `384k`. -/
abbrev dkEk (ps : ParameterSet) (D : 𝔹 (768 * k ps + 96)) : 𝔹 (384 * k ps + 32) :=
  slice D (384 * k ps) (384 * k ps + 32)

/-- FIPS 203's modulus check (equation 7.1) on the `384 k` bytes encoding a
vector: `ByteEncode_12` of their `ByteDecode_12` gives them back, as it does
exactly when every coefficient they encode is below `q`. `Encaps.KeyCheck` is
this check on the encapsulation key's `t̂` (`keyCheck_reduced`). -/
def Reduced (ps : ParameterSet) (v : 𝔹 (384 * k ps)) : Prop :=
  PolyVector.ByteEncode 12 (PolyVector.ByteDecode (k := k ps) 12 v) = v.cast (Nat.mul_comm _ _)

/-- The checks `DecapKey::parse` makes of `dk`: FIPS 203's decapsulation input
check, its encapsulation key check on the `ek` that `dk` holds, and the same
modulus check on `dkPKE`. -/
def Accepted (ps : ParameterSet) (D : 𝔹 (768 * k ps + 96)) : Prop :=
  Decaps.KeyCheck ps D = true ∧ Encaps.KeyCheck ps (dkEk ps D) = true ∧
    Reduced ps (slice D 0 (384 * k ps))

theorem reduced_iff (ps : ParameterSet) (v : 𝔹 (384 * k ps)) :
    Reduced ps v ↔ enc12 (k ps) (fun j => (PolyVector.ByteDecode (k := k ps) 12 v)[j]!) = v.toList := by
  unfold Reduced
  rw [← Vector.toList_inj, Vector.toList_cast]
  unfold enc12
  rcases ps
  · rw [encode12_2, flatMap_range2]
    simp (disch := decide) only [vget!]
  · rw [encode12_3, flatMap_range3]
    simp (disch := decide) only [vget!]
  · rw [encode12_4, flatMap_range4]
    simp (disch := decide) only [vget!]

theorem keyCheck_reduced (ps : ParameterSet) (E : 𝔹 (384 * k ps + 32)) :
    Encaps.KeyCheck ps E = true ↔ Reduced ps (slice E 0 (384 * k ps)) := by
  rw [keyCheck_def, decide_eq_true_iff]
  rfl

/-- `Decaps.KeyCheck`, for every parameter set: unfolding it at a set's
lengths makes the kernel recurse too deep, as `keyCheck_def` says of
`Encaps.KeyCheck`. -/
theorem decapsKeyCheck_iff' (p : ParameterSet) (D : 𝔹 (768 * k p + 96)) :
    Decaps.KeyCheck p D = true ↔
      H (slice D (384 * k p) (384 * k p + 32) (by omega)) = slice D (768 * k p + 32) 32 (by omega) := by
  unfold Decaps.KeyCheck
  exact decide_eq_true_iff

/-- FIPS 203's decapsulation input check: the hash `dk` holds is `H` of the
encapsulation key it holds. -/
theorem decapsKeyCheck_iff (ps : ParameterSet) (D : 𝔹 (768 * k ps + 96)) :
    Decaps.KeyCheck ps D = true ↔ H (dkEk ps D) = slice D (768 * k ps + 32) 32 :=
  decapsKeyCheck_iff' ps D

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

/-- Polynomial `j` of the vector that `384 k` bytes `B` encode is the 12-bit
decoding of their 384 from `384 j`. -/
theorem decode_vec (ps : ParameterSet) (B : List U8) (hB : B.length = 384 * k ps) (b : Std.Array U8 384#usize)
    (j : ℕ) (hj : j < k ps) (hb : b.val = sub B (384 * j) 384) :
    decode12 b = (PolyVector.ByteDecode (k := k ps) 12 (toVec _ B hB))[j]! := by
  have hjl := mul_succ_le 384 j (k ps) hj
  unfold decode12 PolyVector.ByteDecode
  rw [vget! _ _ hj, Vector.getElem_ofFn]
  simp (disch := omega) only [slice_toVec]
  congr 1
  apply toVec_congr
  rw [hb]

/-- `DecapKey::reduced` of `384 k` bytes is FIPS 203's modulus check of them,
as a word, 1 or 0. -/
theorem reduced_spec (hv : Simd) (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P)
    (h : low.entry.Entry.assert_held = ok ()) (bytes : Slice U8) (hl : bytes.length = 384 * k ps) :
    mid.mlkem.DecapKey.reduced P bytes ⦃ b =>
      b.val ≤ 1 ∧ (b.val = 1 ↔ Reduced ps (toVec _ bytes.val hl)) ⦄ := by
  have hkU := kU_val ps
  have hk := k_bounds ps
  unfold mid.mlkem.DecapKey.reduced
  simp only [hP.enc.filled, hP.enc.as_mut, hP.enc.as_ref, bind_ok]
  step as ⟨s1, back, hs1v, hs1l, hback⟩
  have hfl : (s1.val.flatMap (·.val)).length = 384 * k ps := by
    rw [flat_length]
    show s1.length * 384 = _
    rw [hs1l, hkU, Nat.mul_comm]
  step with as_flattened_mut_back_spec s1 (by rw [hfl]; scalar_tac) as ⟨s2, fback, hs2v, hfback⟩
  have hs2l : s2.length = 384 * k ps := by show s2.val.length = _; rw [hs2v, hfl]
  step as ⟨s3, hs3⟩
  obtain ⟨hl4, hc4⟩ := hfback s3 (by rw [hs3, hl, hs1l, hkU]; exact Nat.mul_comm _ _)
  step with from_bytes_spec hv P.VectorInst hP.vec hP.enc (back (fback s3)) as ⟨c, hc⟩
  obtain ⟨cv, ⟨⟩⟩ := c
  refine WP.spec_bind (to_bytes_spec hv P.VectorInst hP.vec hP.enc cv _ hc) ?_
  intro enc henc
  step as ⟨s4, hs4⟩
  step with as_flattened_spec s4 (by rw [array_length s4 enc hs4, hkU]; scalar_tac) as ⟨s5, hs5⟩
  apply WP.spec_mono (ct_equal_word_spec h s5 bytes)
  intro b hb
  have hdec : ∀ j < (k ps : ℕ), decode12 ((back (fback s3)).val[j]!) =
      (PolyVector.ByteDecode (k := k ps) 12 (toVec _ bytes.val hl))[j]! := by
    intro j hj
    exact decode_vec ps _ hl _ j hj (by rw [hback _ (by rw [hl4, hs1l]), hc4 j (by rw [hs1l, hkU]; exact hj), hs3])
  have hencb : bv s5.val = enc12 (k ps) (fun j =>
      (PolyVector.ByteDecode (k := k ps) 12 (toVec _ bytes.val hl))[j]!) := by
    rw [hs5, hs4]
    exact bv_flat (k ps) enc.val (by rw [enc.property, hkU]) _
      (fun j hj => by rw [henc j (by rw [hkU]; exact hj), hdec j hj])
  have hiff : s5.val = bytes.val ↔ Reduced ps (toVec _ bytes.val hl) := by
    rw [reduced_iff, toVec_toList, ← hencb, bv_inj]
  rw [hb, ← hiff]
  by_cases hc : s5.val = bytes.val <;> simp [hc]

/-! ## `DecapKey::decode` -/

/-- `key` holds the fields of the decapsulation key that `D` encodes, and its
encapsulation key holds the `ek` that `D` holds (`EkHas`): with that key's
decoded form where rind's key generation or parsing made the key, and without
it where pyca/verified-garbage's key generation did. -/
structure DkHolds (ps : ParameterSet) {X : Type} (key : DecapKey ps X) (D : 𝔹 (768 * k ps + 96)) : Prop where
  bytes : dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z = D
  ek : EkHas ps key.ek_pke (dkEk ps D)

theorem sub_sub (l : List U8) (a b c d : ℕ) (h : c + d ≤ b) : sub (sub l a b) c d = sub l (a + c) d := by
  simp only [sub, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

theorem sub_append (l : List U8) (a b c d e : ℕ) (hd : d = a + b) (he : e = b + c) :
    sub l a b ++ sub l d c = sub l a e := by
  subst hd he
  simp only [sub, List.take_add, List.drop_drop]

theorem sub_all (l : List U8) (n : ℕ) (h : l.length = n) : sub l 0 n = l := by
  simp [sub, List.take_of_length_le, h]

theorem flatMap_sub (t : List U8) (n : ℕ) :
    (List.range n).flatMap (fun j => sub t (384 * j) 384) = sub t 0 (384 * n) := by
  induction n with
  | zero => simp [sub]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact sub_append t 0 (384 * n) 384 _ _ (by omega) (by omega)

/-- `n` arrays of 384 bytes, each the next 384 of `t`, flatten to `t`. -/
theorem flat_sub (n : ℕ) (l : List (Std.Array U8 384#usize)) (hl : l.length = n) (t : List U8)
    (ht : t.length = 384 * n) (h : ∀ j < n, (l[j]!).val = sub t (384 * j) 384) : l.flatMap (·.val) = t := by
  rw [flatMap_eq_range, hl, flatMap_range_congr n _ _ h, flatMap_sub, sub_all t _ ht]

/-- `DecapKey::decode` splits `dk` into its fields, trusting the hash it
holds, and, if `decode`, decodes its encapsulation key when `SampleNTT`
finishes on each of the matrix's inputs, diverging without failing or panicking
otherwise; if `¬ decode`, the key holds no decoded form and returns
unconditionally. -/
theorem decode_any_spec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps)) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (dk : DkBytes ps) (decode : Bool) :
    ((decode = true → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps (toVec _ dk.val (dk_length ps dk))) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
          #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decode P dk decode ⦃ key =>
        dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z = toVec _ dk.val (dk_length ps dk) ∧
          toVec _ key.ek_pke.bytes.val (ek_length ps key.ek_pke.bytes) =
            dkEk ps (toVec _ dk.val (dk_length ps dk)) ∧
          toVec 32 key.ek_pke.h_ek.val key.ek_pke.h_ek.property =
            slice (toVec _ dk.val (dk_length ps dk)) (768 * k ps + 32) 32 ∧
          key.ek_pke.hashed = true ∧
          if decode then ∃ D, key.ek_pke.decoded = some D ∧ EkDecoded ps D (dkEk ps (toVec _ dk.val (dk_length ps dk)))
          else key.ek_pke.decoded = none ⦄) ∧
    (decode = true →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps (toVec _ dk.val (dk_length ps dk))) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
          #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decode P dk decode ⦃ _ => False ⦄div) := by
  have hdl := dk_length ps dk
  have hkU := kU_val ps
  have hk := k_bounds ps
  have hk4 := kU_le ps
  constructor
  · intro hH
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
    simp only [core.option.Option.unwrap, ofOption, bind_ok]
    have hekv : ek.val = sub dk.val (384 * k ps) (384 * k ps + 32) := by
      rw [h3v, h2v, hs, hi3v, hi1v]
    have hE : toVec _ (Std.Array.from (n := ekU ps) ek.val hekl').val (ek_length ps _) =
        dkEk ps (toVec _ dk.val hdl) := by
      rw [dkEk, slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hekv])
    rw [try_copy_eq 32#usize _ h_ek h5l, try_copy_eq 32#usize _ z hzl]
    simp only [core.result.Result.unwrap, bind_ok]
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
    have hB : dkBytes ps (back (fback s3)) (Std.Array.from (n := ekU ps) ek.val hekl')
        (Std.Array.from (n := 32#usize) h_ek.val h5l) (Std.Array.from (n := 32#usize) z.val hzl) =
        toVec _ dk.val hdl := by
      unfold dkBytes
      apply toVec_congr
      simp only [Std.Array.from_val]
      rw [hpv, hekv, hhv, hzv, sub_append _ 0 (384 * k ps) (384 * k ps + 32) (384 * k ps) (768 * k ps + 32)
        (by omega) (by omega), sub_append _ 0 (768 * k ps + 32) 32 (768 * k ps + 32) (768 * k ps + 64)
        (by omega) (by omega), sub_append _ 0 (768 * k ps + 64) 32 (768 * k ps + 64) (768 * k ps + 96)
        (by omega) (by omega), sub_all _ _ hdl]
    have hh : toVec 32 (Std.Array.from (n := 32#usize) h_ek.val h5l).val (Std.Array.property _) =
        slice (toVec _ dk.val hdl) (768 * k ps + 32) 32 := by
      rw [slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hhv])
    cases decode
    · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      exact (WP.spec_ok _).2 ⟨hB, hE, hh, rfl, rfl⟩
    · simp only [↓reduceIte]
      step with (decoded_new_spec hv h ps h8x P hP (Std.Array.from (n := ekU ps) ek.val hekl')).1
        (by rw [hE]; exact hH rfl) as ⟨D, hD⟩
      exact ⟨hB, hE, hh, D, rfl, hE ▸ hD⟩
  · intro hdec hn
    subst hdec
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
    step as ⟨h_ek, z, h5l, h6l, _, _⟩
    step as ⟨s1, back, hs1v, hs1l, _⟩
    have hs1l' : s1.length = k ps := by rw [Slice.length, hs1v]; simp [hkU]
    have hfl : (s1.val.flatMap (·.val)).length = 384 * k ps := by
      rw [flat_length]; show s1.length * 384 = _; rw [hs1l']; exact Nat.mul_comm _ _
    step with as_flattened_mut_back_spec s1 (by rw [hfl]; scalar_tac) as ⟨s2, fback, hs2v, _⟩
    have hs2l : s2.length = 384 * k ps := by show s2.val.length = _; rw [hs2v, hfl]
    have hpl : dk_pke.length = 384 * k ps := by rw [h1l, hi1v]
    step as ⟨s3, _⟩
    have hekl : ek.length = 384 * k ps + 32 := by rw [h3l, hi3v]
    have hekl' : ek.length = (ekU ps).val := by rw [hekl, ekU_val]
    have hzl : z.length = 32 := by rw [h6l, h4l, h2l, hi3v, hi1v, hsl']; omega
    rw [hP.ek.from_slice ek hekl']
    simp only [core.option.Option.unwrap, ofOption, bind_ok]
    rw [try_copy_eq 32#usize _ h_ek h5l, try_copy_eq 32#usize _ z hzl]
    simp only [core.result.Result.unwrap, ↓reduceIte, bind_ok]
    have hekv : ek.val = sub dk.val (384 * k ps) (384 * k ps + 32) := by
      rw [h3v, h2v, hs, hi3v, hi1v]
    have hE : toVec _ (Std.Array.from (n := ekU ps) ek.val hekl').val (ek_length ps _) =
        dkEk ps (toVec _ dk.val hdl) := by
      rw [dkEk, slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [Std.Array.from_val, hekv])
    step with (decoded_new_spec hv h ps h8x P hP (Std.Array.from (n := ekU ps) ek.val hekl')).2
      (by rw [hE]; exact hn)

/-- `DecapKey::decode` with its decoded form splits `dk` into its fields,
and decodes its encapsulation key when `SampleNTT` finishes on each of
the matrix's inputs, diverging without failing or panicking otherwise. -/
theorem decode_spec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps)) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (dk : DkBytes ps) :
    ((∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps (toVec _ dk.val (dk_length ps dk))) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
          #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decode P dk true ⦃ key =>
        dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z = toVec _ dk.val (dk_length ps dk) ∧
          toVec _ key.ek_pke.bytes.val (ek_length ps key.ek_pke.bytes) =
            dkEk ps (toVec _ dk.val (dk_length ps dk)) ∧
          toVec 32 key.ek_pke.h_ek.val key.ek_pke.h_ek.property =
            slice (toVec _ dk.val (dk_length ps dk)) (768 * k ps + 32) 32 ∧
          key.ek_pke.hashed = true ∧
          ∃ D, key.ek_pke.decoded = some D ∧ EkDecoded ps D (dkEk ps (toVec _ dk.val (dk_length ps dk))) ⦄) ∧
    (¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps (toVec _ dk.val (dk_length ps dk))) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
          #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decode P dk true ⦃ _ => False ⦄div) :=
  ⟨fun hH => WP.spec_mono ((decode_any_spec hv h ps h8x P hP dk true).1 (fun _ => hH)) fun _ hk => hk,
   (decode_any_spec hv h ps h8x P hP dk true).2 rfl⟩

/-! ## `DecapKey::from_bytes_mitigated` -/

private theorem from_bytes_mitigated_div (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    {X : Type} (P : Params ps X) (hP : IsSet ps P) (dk : DkBytes ps)
    (hkt : Decaps.KeyCheck ps (toVec _ dk.val (dk_length ps dk)) = true)
    (hn : ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps (toVec _ dk.val (dk_length ps dk))) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
          #v[(j : Byte)]).toList)) :
    mid.mlkem.DecapKey.from_bytes_mitigated P dk ⦃ _ => False ⦄div := by
  have hdl := dk_length ps dk
  have hkU := kU_val ps
  have hk := k_bounds ps
  have hk4 := kU_le ps
  have hmul : (kU ps).val * (384#usize).val ≤ UScalar.max .Usize := by scalar_tac
  unfold mid.mlkem.DecapKey.from_bytes_mitigated
  simp only [hP.dk.as_ref, hP.K, bind_ok]
  step as ⟨s, hs⟩
  have hsl : s.val.length = 768 * k ps + 96 := by rw [hs, hdl]
  have hsl' : s.length = 768 * k ps + 96 := hsl
  step with UScalar.mul_spec hmul as ⟨i1, hi1⟩
  have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
  step with core.slice.Slice.split_at.spec s i1 (by show i1.val ≤ s.val.length; rw [hi1v, hsl]; omega)
    as ⟨dk_pke, rest, h1l, h2l, h1v, h2v⟩
  step with UScalar.mul_spec hmul as ⟨i2, hi2⟩
  step with UScalar.add_spec (x := i2) (y := 32#usize) (by rw [hi2, hkU]; scalar_tac) as ⟨i3, hi3⟩
  have hi3v : i3.val = 384 * k ps + 32 := by rw [hi3, hi2, hkU, Nat.mul_comm]
  step with core.slice.Slice.split_at.spec rest i3
    (by show i3.val ≤ rest.val.length; rw [hi3v, show rest.val.length = rest.length from rfl, h2l, hi1v, hsl']; omega)
    as ⟨ek, rest1, h3l, h4l, h3v, h4v⟩
  step with core.slice.Slice.split_at.spec rest1 32#usize
    (by show 32 ≤ rest1.val.length; rw [show rest1.val.length = rest1.length from rfl, h4l, h2l, hi3v, hi1v, hsl']; omega)
    as ⟨h_ek, z, h5l, _, h5v, _⟩
  step with sha3ctx_new_spec 136#usize 32#usize (by decide) (by decide) as ⟨c, hc⟩
  step with sha3ctx_update_spec h (by decide) c [] hc ek as ⟨c1, hc1⟩
  step with sha3ctx_finish_spec h (by decide) c1 _ hc1 as ⟨a, ha⟩
  simp only [lift, bind_ok]
  step with slice_ne_spec h_ek a.to_slice as ⟨b, hb⟩
  have hekv : ek.val = sub dk.val (384 * k ps) (384 * k ps + 32) := by
    rw [h3v, h2v, hs, hi3v, hi1v]
  have hhv : h_ek.val = sub dk.val (768 * k ps + 32) 32 := by
    rw [h5v, h4v, h2v, hs, hi3v, hi1v]
    simp only [sub, List.drop_drop, show 384 * (k ps : ℕ) + (384 * k ps + 32) = 768 * k ps + 32 by ring]
  have hHa : toVec 32 a.val a.property = H (dkEk ps (toVec _ dk.val hdl)) := by
    apply h_eq _ _ _
    rw [ha, List.nil_append, dkEk, slice_toVec, toVec_toList, hekv]; rfl
  have hslice : toVec 32 h_ek.val h5l = slice (toVec _ dk.val hdl) (768 * k ps + 32) 32 := by
    rw [slice_toVec]
    exact toVec_congr _ _ _ _ _ hhv
  have hkc : b = true ↔ Decaps.KeyCheck ps (toVec _ dk.val hdl) = false := by
    rw [hb, Std.Array.val_to_slice, ← Bool.not_eq_true, decapsKeyCheck_iff, ← hHa, ← hslice,
      ne_eq, toVec_inj, eq_comm]
  split
  · rename_i hbt
    have hkf := hkc.mp hbt
    rw [hkt] at hkf
    cases hkf
  · exact WP.dspec_bind ((decode_spec hv h ps h8x P hP dk).2 hn) (fun _ h => h.elim)

/-- `DecapKey::from_bytes_mitigated`, which `DecapKey::from_bytes` runs, is
FIPS 203's decapsulation input check (`Decaps.KeyCheck`, section 7.3): it
refuses any key whose hash fails the check before sampling, returns a key
holding `dk` (`DkHolds`) when the check passes and `SampleNTT` finishes on
each matrix input, and diverges without failing or panicking otherwise. -/
theorem from_bytes_mitigated_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    {X : Type} (P : Params ps X) (hP : IsSet ps P) (dk : DkBytes ps) :
    ((Decaps.KeyCheck ps (toVec _ dk.val (dk_length ps dk)) = true →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (dkEk ps (toVec _ dk.val (dk_length ps dk))) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
            #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.from_bytes_mitigated P dk ⦃ r => match r with
        | some key => Decaps.KeyCheck ps (toVec _ dk.val (dk_length ps dk)) = true ∧
            DkHolds ps key (toVec _ dk.val (dk_length ps dk)) ∧ key.ek_pke.decoded.isSome
        | none => Decaps.KeyCheck ps (toVec _ dk.val (dk_length ps dk)) = false ⦄) ∧
    (Decaps.KeyCheck ps (toVec _ dk.val (dk_length ps dk)) = true →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (dkEk ps (toVec _ dk.val (dk_length ps dk))) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
            #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.from_bytes_mitigated P dk ⦃ _ => False ⦄div) := by
  have hdl := dk_length ps dk
  have hkU := kU_val ps
  have hk := k_bounds ps
  have hk4 := kU_le ps
  have hmul : (kU ps).val * (384#usize).val ≤ UScalar.max .Usize := by scalar_tac
  refine ⟨?_, from_bytes_mitigated_div hv h ps h8x P hP dk⟩
  intro hH
  unfold mid.mlkem.DecapKey.from_bytes_mitigated
  simp only [hP.dk.as_ref, hP.K, bind_ok]
  step as ⟨s, hs⟩
  have hsl : s.val.length = 768 * k ps + 96 := by rw [hs, hdl]
  have hsl' : s.length = 768 * k ps + 96 := hsl
  step with UScalar.mul_spec hmul as ⟨i1, hi1⟩
  have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
  step with core.slice.Slice.split_at.spec s i1 (by show i1.val ≤ s.val.length; rw [hi1v, hsl]; omega)
    as ⟨dk_pke, rest, h1l, h2l, h1v, h2v⟩
  step with UScalar.mul_spec hmul as ⟨i2, hi2⟩
  step with UScalar.add_spec (x := i2) (y := 32#usize) (by rw [hi2, hkU]; scalar_tac) as ⟨i3, hi3⟩
  have hi3v : i3.val = 384 * k ps + 32 := by rw [hi3, hi2, hkU, Nat.mul_comm]
  step with core.slice.Slice.split_at.spec rest i3
    (by show i3.val ≤ rest.val.length; rw [hi3v, show rest.val.length = rest.length from rfl, h2l, hi1v, hsl']; omega)
    as ⟨ek, rest1, h3l, h4l, h3v, h4v⟩
  step with core.slice.Slice.split_at.spec rest1 32#usize
    (by show 32 ≤ rest1.val.length; rw [show rest1.val.length = rest1.length from rfl, h4l, h2l, hi3v, hi1v, hsl']; omega)
    as ⟨h_ek, z, h5l, h6l, h5v, h6v⟩
  step with sha3ctx_new_spec 136#usize 32#usize (by decide) (by decide) as ⟨c, hc⟩
  step with sha3ctx_update_spec h (by decide) c [] hc ek as ⟨c1, hc1⟩
  step with sha3ctx_finish_spec h (by decide) c1 _ hc1 as ⟨a, ha⟩
  simp only [lift, bind_ok]
  step with slice_ne_spec h_ek a.to_slice as ⟨b, hb⟩
  have hekv : ek.val = sub dk.val (384 * k ps) (384 * k ps + 32) := by
    rw [h3v, h2v, hs, hi3v, hi1v]
  have hhv : h_ek.val = sub dk.val (768 * k ps + 32) 32 := by
    rw [h5v, h4v, h2v, hs, hi3v, hi1v]
    simp only [sub, List.drop_drop, show 384 * (k ps : ℕ) + (384 * k ps + 32) = 768 * k ps + 32 by ring]
  have hHa : toVec 32 a.val a.property = H (dkEk ps (toVec _ dk.val hdl)) := by
    apply h_eq _ _ _
    rw [ha, List.nil_append, dkEk, slice_toVec, toVec_toList, hekv]; rfl
  have hslice : toVec 32 h_ek.val h5l = slice (toVec _ dk.val hdl) (768 * k ps + 32) 32 := by
    rw [slice_toVec]
    exact toVec_congr _ _ _ _ _ hhv
  have hkc : b = true ↔ Decaps.KeyCheck ps (toVec _ dk.val hdl) = false := by
    rw [hb, Std.Array.val_to_slice, ← Bool.not_eq_true, decapsKeyCheck_iff, ← hHa, ← hslice,
      ne_eq, toVec_inj, eq_comm]
  split
  · rename_i hbt
    simp only [WP.spec_ok]
    exact hkc.mp hbt
  · rename_i hbf
    have hkt : Decaps.KeyCheck ps (toVec _ dk.val hdl) = true := by
      cases hc' : Decaps.KeyCheck ps (toVec _ dk.val hdl)
      · exact absurd (hkc.mpr hc') hbf
      · rfl
    step with (decode_spec hv h ps h8x P hP dk).1 (hH hkt) as ⟨key, hkb, hke, hkh, hks, D, hD, hDE⟩
    refine ⟨hkt, ⟨hkb, hke, fun _ => ?_, fun D' hD' => ?_⟩, by rw [hD]; rfl⟩
    · rw [hkh]
      exact ((decapsKeyCheck_iff ps _).mp hkt).symm
    · rw [hD] at hD'
      cases hD'
      exact ⟨hDE, hks⟩

/-! ## `DecapKey::parse_mitigated` -/

/-- `DecapKey::parse_mitigated`, which `Params::parse_decap_key` runs, refuses
any encoding `dk` failing FIPS 203's decapsulation input check, its
encapsulation key check on `ek`, or the modulus check on `dkPKE` (`Accepted`)
before sampling; otherwise it returns a key holding `dk` (`DkHolds`) when
`SampleNTT` finishes on each matrix input, and diverges without failing or
panicking otherwise. -/
theorem parse_mitigated_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps)) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (dk : DkBytes ps) :
    ((Accepted ps (toVec _ dk.val (dk_length ps dk)) →
        ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (dkEk ps (toVec _ dk.val (dk_length ps dk))) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
            #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.parse_mitigated P dk ⦃ r => match r with
        | .Ok key => Accepted ps (toVec _ dk.val (dk_length ps dk)) ∧
            DkHolds ps key (toVec _ dk.val (dk_length ps dk)) ∧ key.ek_pke.decoded.isSome
        | .Err _ => ¬ Accepted ps (toVec _ dk.val (dk_length ps dk)) ⦄) ∧
    (Accepted ps (toVec _ dk.val (dk_length ps dk)) →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
          Halts (slice (dkEk ps (toVec _ dk.val (dk_length ps dk))) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
            #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.parse_mitigated P dk ⦃ _ => False ⦄div) := by
  have hdl := dk_length ps dk
  have hkU := kU_val ps
  have hk := k_bounds ps
  have hk4 := kU_le ps
  constructor
  · intro hH
    unfold mid.mlkem.DecapKey.parse_mitigated
    simp only [hP.dk.as_ref, hP.K, bind_ok]
    step as ⟨s, hs⟩
    have hsl' : s.length = 768 * k ps + 96 := by show s.val.length = _; rw [hs, hdl]
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
    step as ⟨dk_pke, rest, h1l, h2l, h1v, h2v⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = 384 * k ps := by rw [hi2, hkU, Nat.mul_comm]
    step as ⟨t_hat, rest1, h3l, h4l, h3v, h4v⟩
    simp only [low.ct.into_public, bind_ok]
    have htl : t_hat.length = 384 * k ps := by rw [h3l, hi2v]
    have hpl : dk_pke.length = 384 * k ps := by rw [h1l, hi1v]
    have htv : toVec _ t_hat.val htl = slice (dkEk ps (toVec _ dk.val hdl)) 0 (384 * k ps) := by
      rw [dkEk, slice_toVec, slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [sub_sub _ _ _ _ _ (by omega), h3v, h2v, hs, hi1v, hi2v]; rfl)
    have hpv : toVec _ dk_pke.val hpl = slice (toVec _ dk.val hdl) 0 (384 * k ps) := by
      rw [slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [h1v, hs, hi1v]; simp [sub])
    step with reduced_spec hv ps P hP h.2.1 t_hat htl as ⟨b, hbl, hb⟩
    rw [htv, ← keyCheck_reduced] at hb
    step with reduced_spec hv ps P hP h.2.1 dk_pke hpl as ⟨b1, hb1l, hb1⟩
    rw [hpv] at hb1
    simp only [lift, bind_ok]
    -- Both verdicts are 0 or 1, so their AND is 1 exactly when both are.
    have hand : (b &&& b1) = 1#u64 ↔ b.val = 1 ∧ b1.val = 1 := by
      have hv : (b &&& b1).val = 1 ↔ b.val = 1 ∧ b1.val = 1 := by
        rw [UScalar.val_and]
        rcases (show b.val = 0 ∨ b.val = 1 by omega) with h0 | h0 <;>
          rcases (show b1.val = 0 ∨ b1.val = 1 by omega) with h1 | h1 <;> simp [h0, h1]
      rw [← hv]
      constructor
      · intro he; rw [he]; rfl
      · intro he; exact UScalar.eq_of_val_eq (by simp [he])
    split
    · rename_i hne
      have hne' : ¬ (b &&& b1) = 1#u64 := by simpa using hne
      unfold error.Error.Insts.CoreConvertFromKeyFormatError.from
      simp only [bind_ok, WP.spec_ok]
      rintro ⟨-, he, hr⟩
      exact hne' (hand.mpr ⟨hb.mpr he, hb1.mpr hr⟩)
    · rename_i heq
      obtain ⟨hbt, hb1t⟩ := hand.mp (UScalar.eq_of_val_eq (by simpa using heq))
      step with (from_bytes_mitigated_fips hv h ps h8x P hP dk).1
        (fun hkc => hH ⟨hkc, hb.mp hbt, hb1.mp hb1t⟩) as ⟨o, ho⟩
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
        exact ⟨⟨ho.1, hb.mp hbt, hb1.mp hb1t⟩, ho.2.1, ho.2.2⟩
  · intro hacc hn
    unfold mid.mlkem.DecapKey.parse_mitigated
    simp only [hP.dk.as_ref, hP.K, bind_ok]
    step as ⟨s, hs⟩
    have hsl' : s.length = 768 * k ps + 96 := by show s.val.length = _; rw [hs, hdl]
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
    step as ⟨dk_pke, rest, h1l, h2l, h1v, h2v⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = 384 * k ps := by rw [hi2, hkU, Nat.mul_comm]
    step as ⟨t_hat, rest1, h3l, _, h3v, _⟩
    simp only [low.ct.into_public, bind_ok]
    have htl : t_hat.length = 384 * k ps := by rw [h3l, hi2v]
    have hpl : dk_pke.length = 384 * k ps := by rw [h1l, hi1v]
    have htv : toVec _ t_hat.val htl = slice (dkEk ps (toVec _ dk.val hdl)) 0 (384 * k ps) := by
      rw [dkEk, slice_toVec, slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [sub_sub _ _ _ _ _ (by omega), h3v, h2v, hs, hi1v, hi2v]; rfl)
    have hpv : toVec _ dk_pke.val hpl = slice (toVec _ dk.val hdl) 0 (384 * k ps) := by
      rw [slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [h1v, hs, hi1v]; simp [sub])
    step with reduced_spec hv ps P hP h.2.1 t_hat htl as ⟨b, hbl, hb⟩
    rw [htv, ← keyCheck_reduced] at hb
    step with reduced_spec hv ps P hP h.2.1 dk_pke hpl as ⟨b1, hb1l, hb1⟩
    rw [hpv] at hb1
    simp only [lift, bind_ok]
    have hbt : b.val = 1 := hb.mpr hacc.2.1
    have hb1t : b1.val = 1 := hb1.mpr hacc.2.2
    have hand : (b &&& b1) = 1#u64 :=
      UScalar.eq_of_val_eq (by rw [UScalar.val_and, hbt, hb1t]; rfl)
    split
    · rename_i hne
      exact absurd hand (by simpa using hne)
    · exact WP.dspec_bind ((from_bytes_mitigated_fips hv h ps h8x P hP dk).2 hacc.1 hn) (fun _ h => h.elim)

/-! ## pyca/verified-garbage's key pair -/

/-- `vg_key_pair` gives a routine only for ML-KEM-768. -/
theorem vg_key_pair_some {ps : ParameterSet} {X : Type} (P : Params ps X) (hP : IsSet ps P) {vg}
    (h : mid.mlkem.vg_key_pair P = ok (some vg)) : ps = .ML_KEM_768 := by
  unfold mid.mlkem.vg_key_pair at h
  simp only [hP.K, bind_ok] at h
  rcases ps
  · have h' : (ok none : Result _) = ok (some vg) := h
    exact absurd h' (by simp)
  · rfl
  · have h' : (ok none : Result _) = ok (some vg) := h
    exact absurd h' (by simp)

theorem slice_toList {n : ℕ} (v : 𝔹 n) (off len : ℕ) (h : off + len ≤ n) :
    (slice v off len h).toList = (v.toList.drop off).take len := by
  apply List.ext_getElem
  · simp only [Vector.length_toList, List.length_take, List.length_drop]; omega
  · intro i h1 h2
    simp [slice, Vector.getElem_toList]

/-- `KeyGen_internal`'s decapsulation key holds its encapsulation key, whose
hash it holds too, so FIPS 203's input check passes on it. -/
theorem keygen_dkEk (ps : ParameterSet) (d z : 𝔹 32) :
    dkEk ps (KeyGen_internal ps d z).2 = (KeyGen_internal ps d z).1 ∧
      Decaps.KeyCheck ps (KeyGen_internal ps d z).2 = true := by
  have hsnd := keygen_internal_snd ps d z
  have hfst : (KeyGen_internal ps d z).1 = (K_PKE.KeyGen ps d).1 := rfl
  have hek : dkEk ps (KeyGen_internal ps d z).2 = (KeyGen_internal ps d z).1 := by
    apply Vector.toList_inj.mp
    rw [hfst, dkEk, slice_toList, hsnd]
    simp only [List.append_assoc]
    rw [List.drop_left' (by simp), List.take_left' (by simp)]
  refine ⟨hek, ?_⟩
  rw [decapsKeyCheck_iff, hek]
  apply Vector.toList_inj.mp
  rw [slice_toList, hsnd, hfst]
  simp only [List.append_assoc]
  rw [List.drop_append, List.drop_of_length_le (by simp; omega), List.drop_append,
    List.drop_of_length_le (by simp; omega), List.nil_append, List.nil_append,
    show 768 * k ps + 32 - (K_PKE.KeyGen ps d).2.toList.length - (K_PKE.KeyGen ps d).1.toList.length = 0 by
      simp; omega]
  simp

/-! ## Key generation -/

-- The fallback `all_goals` covers two routes on x86_64. The aarch64 copy
-- drops the VG calls and `cases vg` rules out its empty KeyPair, leaving one.
set_option linter.unusedTactic false in
/-- `keygen_mitigated`, which `Params::keygen` runs, is FIPS 203's
`ML-KEM.KeyGen_internal` from the seed `d ‖ z`, on every CPU whose check for
pyca/verified-garbage's key generation returns (`hvk`): the key's
encapsulation key holds `ek` (`EkHas`) and its fields encode `dk`. Where VG's
key generation runs, which is for ML-KEM-768 alone, its contract and the
bridge to SymCrypt's spec give `dk`, which `decode … false` splits into the
key's fields, with no decoded form. Otherwise, or where VG's `SampleNTT`
reaches its bound, rind's arithmetic computes the key, with its decoded form,
exactly when `SampleNTT` finishes on each matrix input. Otherwise key
generation diverges without failing or panicking. -/
theorem keygen_mitigated_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps)) {X : Type}
    (P : Params ps X) (hP : IsSet ps P)
    (hvk : ∃ o, mid.mlkem.vg_key_pair P = ok o) (seed : Std.Array U8 64#usize) :
    ((∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.keygen_mitigated P seed ⦃ key =>
        toVec _ key.ek_pke.bytes.val (ek_length ps key.ek_pke.bytes) =
            (KeyGen_internal ps (seedD seed) (seedZ seed)).1 ∧
          dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z =
            (KeyGen_internal ps (seedD seed) (seedZ seed)).2 ∧
          EkHas ps key.ek_pke (toVec _ key.ek_pke.bytes.val (ek_length ps key.ek_pke.bytes)) ⦄) ∧
    (¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts ((kgG ps (seedD seed)).1 ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) →
      mid.mlkem.DecapKey.keygen_mitigated P seed ⦃ _ => False ⦄div) := by
  have hsl : seed.val.length = 64 := seed.property
  -- BEGIN x86_64
  have hsd : (vgBytes seed).take 32 = (seedD seed).toList := by
    rw [toVec_toList]
    simp [vgBytes, bv, sub, List.map_take]
  -- END x86_64
  constructor
  · intro hH
    obtain ⟨o, hvg⟩ := hvk
    unfold mid.mlkem.DecapKey.keygen_mitigated
    simp only [hvg, bind_ok]
    cases o
    case' some vg =>
      obtain rfl := vg_key_pair_some P hP hvg
      -- BEGIN x86_64
      step with vg_mlkem768_keygen_spec vg seed as ⟨o1, ho1⟩
      simp only [mid.mlkem.vg_ran, bind_ok]
      cases o1
      case some dk =>
        obtain ⟨iters, hi⟩ := ho1
        obtain ⟨⟨ek', dk'⟩, hkg, hdk'⟩ := Option.map_eq_some_iff.mp hi
        simp only at hdk'
        have hsz : (vgBytes seed).drop 32 = (seedZ seed).toList := by
          rw [toVec_toList]
          simp [vgBytes, bv, sub, List.map_drop, List.take_of_length_le, hsl]
        rw [hsd, hsz] at hkg
        obtain ⟨-, hK2⟩ := rind.spec.vgMlKem.keyGenInternal_eq iters _ _ ek' dk' hkg
        step as ⟨s, hs⟩
        have hl : s.length = (dkU .ML_KEM_768).val := by
          show s.val.length = _
          rw [hs, Std.Array.val_to_slice, dk.property]; rfl
        simp only [hP.dk.from_slice s hl, core.option.Option.unwrap, ofOption, bind_ok]
        have hD : toVec _ (Std.Array.from (n := dkU .ML_KEM_768) s.val hl).val (dk_length _ _) =
            (KeyGen_internal .ML_KEM_768 (seedD seed) (seedZ seed)).2 := by
          apply Vector.toList_inj.mp
          rw [hK2, hdk', toVec_toList, Std.Array.from_val, hs, Std.Array.val_to_slice]
          rfl
        step with (decode_any_spec hv h _ h8x P hP _ false).1 (by intro hf; cases hf) as ⟨key, hkb, hke, hkh, hks, hkd⟩
        simp only [hP.ek.clone, low.ct.into_public, bind_ok, WP.spec_ok]
        rw [hD] at hkb hke hkh
        obtain ⟨hdkEk, hc⟩ := keygen_dkEk _ (seedD seed) (seedZ seed)
        rw [hdkEk] at hke
        refine ⟨hke, hkb, rfl, fun _ => ?_, fun D hD' => ?_⟩
        · rw [hkh, hke, ← hdkEk]
          exact ((decapsKeyCheck_iff _ _).mp hc).symm
        · simp only [Bool.false_eq_true, ↓reduceIte] at hkd
          rw [hkd] at hD'
          cases hD'
      -- END x86_64
      try cases vg
    all_goals
      step as ⟨s, hs⟩
      step as ⟨d1, z1, hdl, hzl, hdv, hzv⟩
      have hzl' : z1.length = 32 := by
        rw [hzl]; show s.val.length - 32 = 32; rw [hs, Std.Array.val_to_slice, hsl]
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
      step with (kpke_keygen_fips hv h _ h8x P hP _).1 (by rw [hd]; exact hH) as ⟨ek, dk, hek, hdk, hk⟩
      rw [hd] at hek hdk
      refine ⟨hek, ?_, EkHolds.has hk⟩
      apply Vector.toList_inj.mp
      unfold dkBytes
      rw [toVec_toList, keygen_internal_snd, ← hdk, ← hek, ← hk.h_ek, ← hz]
      unfold dkPke
      simp only [bv, List.map_append, toVec_toList]
  · intro hn
    obtain ⟨o, hvg⟩ := hvk
    unfold mid.mlkem.DecapKey.keygen_mitigated
    simp only [hvg, bind_ok]
    cases o
    case' some vg =>
      obtain rfl := vg_key_pair_some P hP hvg
      -- BEGIN x86_64
      step with vg_mlkem768_keygen_spec vg seed as ⟨o1, ho1⟩
      simp only [mid.mlkem.vg_ran, bind_ok]
      cases o1
      case some dk =>
        obtain ⟨iters, hi⟩ := ho1
        obtain ⟨_, hkg, -⟩ := Option.map_eq_some_iff.mp hi
        rw [hsd] at hkg
        exact absurd (rind.spec.vgMlKem.keyGenInternal_halts _ hkg) hn
      -- END x86_64
      try cases vg
    all_goals
      step as ⟨s, hs⟩
      step as ⟨d1, z1, hdl, hzl, hdv, hzv⟩
      have hzl' : z1.length = 32 := by rw [hzl]; show s.val.length - 32 = 32; rw [hs, Std.Array.val_to_slice, hsl]
      rw [try_copy_eq 32#usize _ d1 hdl, try_copy_eq 32#usize _ z1 hzl']
      simp only [core.result.Result.unwrap, low.ct.into_secret, bind_ok]
      have hd : toVec 32 (Std.Array.from (n := 32#usize) d1.val hdl).val (Std.Array.property _) = seedD seed := by
        apply toVec_congr
        rw [Std.Array.from_val, hdv, hs, Std.Array.val_to_slice]
        simp [sub]
      exact WP.dspec_bind ((kpke_keygen_fips hv h _ h8x P hP _).2 (by rw [hd]; exact hn)) (fun _ h => h.elim)

/-! ## The accessors -/

/-- `DecapKey::encode`, which `as_bytes` runs, is FIPS 203's encoding of the
key's fields, `dkPKE ‖ ek ‖ H(ek) ‖ z`. -/
theorem encode_spec (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P) (key : DecapKey ps X) :
    mid.mlkem.DecapKey.encode P key ⦃ dk =>
      toVec _ dk.val (dk_length ps dk) = dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z ⦄ := by
  have hkU := kU_val ps
  have hk := k_bounds ps
  have hk4 := kU_le ps
  unfold mid.mlkem.DecapKey.encode
  simp only [hP.dk.filled, hP.dk.as_mut, hP.K, hP.enc.as_ref, hP.ek.as_ref, bind_ok]
  step as ⟨s, back, hsv, hsl, hback⟩
  have hsl' : s.length = 768 * k ps + 96 := by rw [hsl, dkU_val]
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
  step as ⟨dkp, rest, sb, h1, h2, h3, h4, h5⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hi3v : i3.val = 384 * k ps + 32 := by rw [hi3, hi2, hkU, Nat.mul_comm]
  step as ⟨ek, rest1, sb1, h6, h7, h8, h9, h10⟩
  have hrl : rest1.length = 64 := by rw [h7, h2, hsl', hi3v, hi1v]; omega
  step as ⟨hh, z, sb2, h11, h12, h13, h14, h15⟩
  simp only [lift, bind_ok]
  step as ⟨s1, hs1⟩
  have hs1l : s1.length = k ps := by rw [array_length s1 key.dk_pke hs1, hkU]
  step with as_flattened_spec s1 (by rw [hs1l]; scalar_tac) as ⟨s2, hs2⟩
  have hs2l : s2.length = 384 * k ps := by
    show s2.val.length = _
    rw [hs2, hs1, enc_flat_length]
  step as ⟨dkp1, hdkp1⟩
  have hzl : z.length = 32 := by rw [h12, hrl]
  have hekl : ek.length = 384 * k ps + 32 := by rw [h6, hi3v]
  step as ⟨s3, hs3⟩
  have hs3l : s3.length = 384 * k ps + 32 := by
    show s3.val.length = _; rw [hs3]; exact ek_length ps key.ek_pke.bytes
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

/-! ## Decapsulation -/

/-- `decaps_mitigated`'s fallback for a key without its decoded form: its
encoding `dk`, decoded with its decoded form, which rind's decapsulation then
reads, when `SampleNTT` finishes on each of the matrix's inputs; otherwise the
decoding diverges without failing or panicking. -/
theorem decode_decaps_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps)) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (key : DecapKey ps X) (dk : DkBytes ps)
    (hdk : toVec _ dk.val (dk_length ps dk) = dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z)
    (c : CtBytes ps) :
    ((∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps (dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z)) (384 * k ps) 32 ‖
          #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decode P dk true ⦃ key' => ∃ D, key'.ek_pke.decoded = some D ∧
        mid.mlkem.DecapKey.decaps_rind P key' D c ⦃ k =>
          toVec 32 k.val k.property =
            Decaps_internal ps (dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z)
              (toVec _ c.val (ct_length ps c)) ⦄ ⦄) ∧
    (¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps (dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z)) (384 * k ps) 32 ‖
          #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decode P dk true ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    apply WP.spec_mono ((decode_spec hv h ps h8x P hP dk).1 (by rw [hdk]; exact hH))
    rintro key' ⟨hkb, hke, _, _, D, hD, hDE⟩
    refine ⟨D, hD, ?_⟩
    rw [← hdk, ← hkb]
    exact decaps_rind_fips hv h ps P hP key' D (by rw [hke]; exact hDE) c
  · intro hn
    exact (decode_spec hv h ps h8x P hP dk).2 (by rw [hdk]; exact hn)

-- The closing `all_goals cases vg` is aarch64's, whose copy drops the x86_64
-- block before it; on x86_64 it finds no goal.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- `decaps_mitigated`, which `Params::decaps` runs, is FIPS 203's
`ML-KEM.Decaps_internal` for a key without its decoded form, as
pyca/verified-garbage's key generation makes, given an encapsulation key `ek`
without one either, on every CPU whose check for
VG's decapsulation returns (`hvk`): through VG's routine on the key's
encoding where it runs, which is for ML-KEM-768 alone, as its contract and the
bridge to SymCrypt's spec give it, falling back to rind's arithmetic where VG's
`SampleNTT` reaches its bound; and where VG does not run, through the encoding
decoded with its decoded form and rind's arithmetic, returning `Decaps_internal`
exactly when `SampleNTT` finishes on each matrix input and diverging otherwise
without failing or panicking. -/
theorem decaps_undecoded_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps)) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (hvk : ∃ o, mid.mlkem.vg_key_pair P = ok o) (key : DecapKey ps X)
    (ek : EncapKey ps X) (hd : key.ek_pke.decoded = none) (hde : ek.decoded = none) (c : CtBytes ps) :
    ((∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps (dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z)) (384 * k ps) 32 ‖
          #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decaps_mitigated P key ek c ⦃ k =>
        toVec 32 k.val k.property =
          Decaps_internal ps (dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z)
            (toVec _ c.val (ct_length ps c)) ⦄) ∧
    (¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps (dkBytes ps key.dk_pke key.ek_pke.bytes key.ek_pke.h_ek key.z)) (384 * k ps) 32 ‖
          #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decaps_mitigated P key ek c ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    obtain ⟨o, hvg⟩ := hvk
    unfold mid.mlkem.DecapKey.decaps_mitigated
    simp only [hd, hde]
    step with encode_spec ps P hP key as ⟨dk, hdk⟩
    simp only [hvg, bind_ok]
    cases o with
    | none =>
      try dsimp only
      step with (decode_decaps_fips hv h ps h8x P hP key dk hdk c).1 hH as ⟨key', D, hD, hk⟩
      simp only [hD]
      exact hk
    | some vg =>
      obtain rfl := vg_key_pair_some P hP hvg
      -- BEGIN x86_64
      simp only [hP.dk.as_ref, hP.ct.as_ref]
      step as ⟨sl, hsv⟩
      have hl : sl.length = (2400#usize).val := by
        show sl.val.length = _
        rw [hsv, dk_length]; rfl
      simp only [vg_array_spec 2400#usize sl hl, bind_ok]
      step as ⟨sl1, hsv1⟩
      have hl1 : sl1.length = (1088#usize).val := by
        show sl1.val.length = _
        rw [hsv1, ct_length]; rfl
      simp only [vg_array_spec 1088#usize sl1 hl1, bind_ok]
      step with vg_mlkem768_decaps_spec vg _ _ as ⟨o1, ho1⟩
      simp only [mid.mlkem.vg_ran, bind_ok]
      cases o1 with
      | none =>
        try dsimp only
        step with (decode_decaps_fips hv h _ h8x P hP key dk hdk c).1 hH as ⟨key', D, hD, hk⟩
        simp only [hD]
        exact hk
      | some kk =>
        obtain ⟨iters, hi⟩ := ho1
        rw [vg_array_bytes 2400#usize sl hl dk hsv, vgBytes_toVec dk _ (dk_length .ML_KEM_768 dk), hdk,
          vg_array_bytes 1088#usize sl1 hl1 c hsv1, vgBytes_toVec c _ (ct_length .ML_KEM_768 c)] at hi
        have hK := rind.spec.vgMlKem.decapsInternal_eq iters _ _ _ hi
        apply (WP.spec_ok _).2
        apply Vector.toList_inj.mp
        rw [hK, toVec_toList]
        rfl
      -- END x86_64
      -- aarch64's `KeyPair` is empty: VG's decapsulation never runs there.
      all_goals cases vg
  · intro hn
    obtain ⟨o, hvg⟩ := hvk
    unfold mid.mlkem.DecapKey.decaps_mitigated
    simp only [hd, hde]
    refine WP.dspec_bind (WP.spec_dspec _ _ _ (encode_spec ps P hP key)) ?_
    intro dk hdk
    simp only [hvg, bind_ok]
    have hdiv := (decode_decaps_fips hv h ps h8x P hP key dk hdk c).2 hn
    cases o with
    | none => exact WP.dspec_bind hdiv (fun _ h => h.elim)
    | some vg =>
      obtain rfl := vg_key_pair_some P hP hvg
      -- BEGIN x86_64
      simp only [hP.dk.as_ref, hP.ct.as_ref]
      step as ⟨sl, hsv⟩
      have hl : sl.length = (2400#usize).val := by
        show sl.val.length = _
        rw [hsv, dk_length]; rfl
      simp only [vg_array_spec 2400#usize sl hl, bind_ok]
      step as ⟨sl1, hsv1⟩
      have hl1 : sl1.length = (1088#usize).val := by
        show sl1.val.length = _
        rw [hsv1, ct_length]; rfl
      simp only [vg_array_spec 1088#usize sl1 hl1, bind_ok]
      step with vg_mlkem768_decaps_spec vg _ _ as ⟨o1, ho1⟩
      simp only [mid.mlkem.vg_ran, bind_ok]
      cases o1 with
      | none => exact WP.dspec_bind hdiv (fun _ h => h.elim)
      | some kk =>
        obtain ⟨iters, hi⟩ := ho1
        beta_reduce at hi
        rw [vg_array_bytes 2400#usize sl hl dk hsv, vgBytes_toVec dk _ (dk_length .ML_KEM_768 dk), hdk] at hi
        exact absurd (rind.spec.vgMlKem.decapsInternal_halts _ hi) hn
      -- END x86_64
      all_goals cases vg

/-- `decaps_mitigated`, which `Params::decaps` runs, of a key holding the
encoding `dk` (`DkHolds`) on which FIPS 203's input check passes, as one key
generation, `DecapKey::parse`, or `DecapKey::from_bytes` returns, and `ek`, an
encapsulation key holding `dk`'s, such as the one `split_encapsulation_key`
returns, is FIPS 203's `ML-KEM.Decaps` (Algorithm 21) on `dk`:
`Decaps_internal`, through rind's arithmetic unconditionally where the key or
`ek` holds its decoded form, and otherwise as `decaps_undecoded_fips` gives it,
on a CPU whose check for VG's decapsulation returns (`hvk`). -/
theorem decaps_split_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (key : DecapKey ps X) (ek : EncapKey ps X)
    (hvk : key.ek_pke.decoded = none → ek.decoded = none → ∃ o, mid.mlkem.vg_key_pair P = ok o)
    -- BEGIN x86_64
    (h8x : key.ek_pke.decoded = none → ek.decoded = none → Probes8x (k ps))
    -- END x86_64
    (D : 𝔹 (768 * k ps + 96)) (hk : Decaps.KeyCheck ps D = true) (hkey : DkHolds ps key D)
    (hek : EkHas ps ek (dkEk ps D)) (c : CtBytes ps) :
    ((key.ek_pke.decoded = none → ek.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps D) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decaps_mitigated P key ek c ⦃ k =>
        some (toVec 32 k.val k.property) = Decaps ps D (toVec _ c.val (ct_length ps c)) ⦄) ∧
    (key.ek_pke.decoded = none → ek.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps D) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decaps_mitigated P key ek c ⦃ _ => False ⦄div) := by
  constructor
  · intro hH
    have hint : mid.mlkem.DecapKey.decaps_mitigated P key ek c ⦃ k =>
        toVec 32 k.val k.property = Decaps_internal ps D (toVec _ c.val (ct_length ps c)) ⦄ := by
      rw [← hkey.bytes]
      cases hd : key.ek_pke.decoded with
      | some Dd =>
        obtain ⟨hDE, -⟩ := hkey.ek.decoded Dd hd
        exact decaps_mitigated_fips hv h ps P hP key ek Dd (.inl hd) (by rw [hkey.ek.bytes]; exact hDE) c
      | none =>
        cases hde : ek.decoded with
        | some Dd =>
          obtain ⟨hDE, -⟩ := hek.decoded Dd hde
          exact decaps_mitigated_fips hv h ps P hP key ek Dd (.inr ⟨hd, hde⟩) (by rw [hkey.ek.bytes]; exact hDE) c
        | none =>
          -- BEGIN x86_64
          have h8x := h8x hd hde
          -- END x86_64
          exact (decaps_undecoded_fips hv h ps h8x P hP (hvk hd hde) key ek hd hde c).1
            (by rw [hkey.bytes]; exact hH hd hde)
    apply WP.spec_mono hint
    intro k hk'
    unfold Decaps
    rw [hk]
    simp only [↓reduceIte]
    rw [hk']
  · intro hd hde hn
    -- BEGIN x86_64
    have h8x := h8x hd hde
    -- END x86_64
    exact (decaps_undecoded_fips hv h ps h8x P hP (hvk hd hde) key ek hd hde c).2 (by rw [hkey.bytes]; exact hn)

/-- `decaps_split_fips` for a key with its own encapsulation key, as
`DecapKey::decaps` passes: FIPS 203's `ML-KEM.Decaps` on `dk`, through rind's
arithmetic unconditionally for a key that holds its decoded form. -/
theorem decaps_parsed_fips (hv : Simd) (h : RunsSha3) (ps : ParameterSet) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (key : DecapKey ps X)
    (hvk : key.ek_pke.decoded = none → ∃ o, mid.mlkem.vg_key_pair P = ok o)
    -- BEGIN x86_64
    (h8x : key.ek_pke.decoded = none → Probes8x (k ps))
    -- END x86_64
    (D : 𝔹 (768 * k ps + 96)) (hk : Decaps.KeyCheck ps D = true) (hkey : DkHolds ps key D) (c : CtBytes ps) :
    ((key.ek_pke.decoded = none → ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps D) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decaps_mitigated P key key.ek_pke c ⦃ k =>
        some (toVec 32 k.val k.property) = Decaps ps D (toVec _ c.val (ct_length ps c)) ⦄) ∧
    (key.ek_pke.decoded = none →
      ¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (dkEk ps D) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.DecapKey.decaps_mitigated P key key.ek_pke c ⦃ _ => False ⦄div) :=
  have hs := decaps_split_fips hv h ps P hP key key.ek_pke (fun hd _ => hvk hd)
    -- BEGIN x86_64
    (fun hd _ => h8x hd)
    -- END x86_64
    D hk hkey hkey.ek c
  ⟨fun hH => hs.1 (fun hd _ => hH hd), fun hd hn => hs.2 hd hd hn⟩

end MlKemDecapKey

end rind.x86_64
