module
public import Rind.X86_64.Edwards25519Point
public import Rind.X86_64.Vrf
public import Rind.Iter
public import Rind.Ed25519Torsion
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec curve25519

/-!
# ECVRF-EDWARDS25519-SHA512-TAI on x86_64

`high::vrf`'s Edwards25519 suite computes `Rind.Vrf`'s RFC 9381 model:
try-and-increment, proof-to-hash, key loading, proving, and verification,
over `Rind.X86_64.Edwards25519Point`'s point and scalar operations and
SHA-512's context.

`admin/prove` writes the aarch64 copy by renaming the target and the routines
that x86_64 dispatches on BMI2 and ADX.
-/

namespace rind.x86_64.Edwards25519

open Msm (Rep)

/-! ## Encodings -/

theorem leNat_leBytesOf : ∀ k n : Nat, leNat (leBytesOf k n) = n % 256 ^ k
  | 0, n => by simp [leBytesOf, leNat, Nat.mod_one]
  | k + 1, n => by
    rw [leBytesOf_succ]
    simp only [leNat, List.map_cons, Nat.ofDigits_cons]
    rw [show Nat.ofDigits 256 ((leBytesOf k (n / 256)).map (·.val)) = leNat (leBytesOf k (n / 256)) from rfl,
      leNat_leBytesOf k, pow_succ', Nat.mod_mul]
    simp [UScalar.val, BitVec.toNat_ofNat]

theorem edEncode_lt (P : EdPoint) : edEncode P < 256 ^ 32 := by
  have := edModEncode_lt P.2
  have hb : edModEncode P.1 % 2 ≤ 1 := by omega
  unfold edEncode
  have hp : p25519 < 2 ^ 255 := by norm_num [p25519]
  calc 2 ^ 255 * (edModEncode P.1 % 2) + edModEncode P.2 < 2 ^ 255 * 1 + 2 ^ 255 := by
        have := Nat.mul_le_mul_left (2 ^ 255) hb
        omega
    _ = 256 ^ 32 := by norm_num

theorem leNat_edPointToString (P : EdPoint) : leNat (edPointToString P) = edEncode P := by
  rw [edPointToString, leNat_leBytesOf, Nat.mod_eq_of_lt (edEncode_lt P)]

/-- Two points of the group with one string are the same point. -/
theorem edPointToString_inj {P Q : EdPoint} (hP : edOnCurve P) (hQ : edOnCurve Q) :
    edPointToString P = edPointToString Q ↔ P = Q := by
  refine ⟨fun h => edEncode_inj hP hQ ?_, fun h => h ▸ rfl⟩
  rw [← leNat_edPointToString, h, leNat_edPointToString]

/-- `EDWARDS25519_IDENTITY` is the identity's string. -/
theorem identity_spec : high.vrf.EDWARDS25519_IDENTITY ⦃ a => a.val = edPointToString (0, 1) ⦄ := by
  unfold high.vrf.EDWARDS25519_IDENTITY
  simp only [Array.update, Array.repeat]
  simp [edPointToString, edEncode, edModEncode, leBytesOf, p25519]
  decide

theorem array_u8_ne_spec {N : Usize} (a b : Std.Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b ⦃ r => r ↔ a.val ≠ b.val ⦄ := by
  have : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.val_to_slice]
  unfold core.array.equality.PartialEqArray.ne
  rw [this]
  apply WP.spec_bind (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ (fun x y => by simp [liftFun2]))
  intro r hr
  simp only [WP.spec_ok]
  simp [hr, Slice.eq_iff, Array.val_to_slice]

/-! ## Try-and-increment, `high::vrf::edwards25519_encode_to_curve` -/

/-- A point of the group, held in extended coordinates, and its string. -/
def Encoded (P : EdPoint) (b : mid.edwards25519.Point × Std.Array U8 32#usize) : Prop :=
  ∃ g : EdG, g.1 = P ∧ Rep g b.1.val ∧ b.2.val = edPointToString P

theorem encoded_of (g : EdG) (q : mid.edwards25519.Point) (e : Std.Array U8 32#usize) (hq : Rep g q.val)
    (he : e.val = edPointToString g.1) : Encoded g.1 (q, e) :=
  ⟨g, rfl, hq, he⟩

/-- One try hashes the suite, the public key, `alpha`, and the counter, and
returns the multiple by the cofactor of the point the hash's first 32 bytes
encode, with its string, unless it is the identity. -/
theorem encode_try_spec (h : Runs) (hs : RunsSha512) (c : high.vrf.edwards25519_encode_to_curve.closure)
    (hl : c.2.length < 2 ^ 63) (i : U8) :
    high.vrf.edwards25519_encode_to_curve.closure.Insts.CoreOpsFunctionFnMutTupleU8OptionPairPointArrayU832.call_mut
      c i
    ⦃ r => r.2 = c ∧ Option.Rel Encoded (vrfEdTry c.1.val c.2.val i.val) r.1 ⦄ := by
  unfold high.vrf.edwards25519_encode_to_curve.closure.Insts.CoreOpsFunctionFnMutTupleU8OptionPairPointArrayU832.call_mut
  obtain ⟨pk, alpha⟩ := c
  simp only at hl ⊢
  step with context_new_spec as ⟨c0, hc0⟩
  step as ⟨s1, hs1⟩
  step with context_update_spec hs _ c0 [] s1 hc0 (by simp [Slice.length, hs1]) as ⟨c1, hc1⟩
  step as ⟨s2, hs2⟩
  step with context_update_spec hs _ c1 _ s2 hc1 (by simp [Slice.length, hs1, hs2]) as ⟨c2, hc2⟩
  step with context_update_spec hs _ c2 _ alpha hc2 (by simp [Slice.length, hs1, hs2] at *; omega)
    as ⟨c3, hc3⟩
  step as ⟨s3, hs3⟩
  step with context_update_spec hs _ c3 _ s3 hc3 (by simp [Slice.length, hs1, hs2, hs3] at *; omega)
    as ⟨c4, hc4⟩
  step with context_finish_spec hs _ c4 _ hc4 as ⟨hash, hhash⟩
  have hH : hash.val = sha512 ([3#u8, 1#u8] ++ pk.val ++ alpha.val ++ leBytesOf 1 i.val ++ [0#u8]) := by
    rw [hhash, leBytesOf_one]
    simp [sha512, hs1, hs2, hs3, Array.val_to_slice, high.vrf.EDWARDS25519_SUITE, high.vrf.ENCODE_TO_CURVE,
      Array.make]
  step as ⟨s4, hs4⟩
  have h32 : (32#usize).val ≤ s4.length := by
    have : hash.val.length = 64 := hash.property
    simp [Slice.length, hs4, Array.val_to_slice, this]
  simp only [core.slice.Slice.first_chunk, h32, ↓reduceDIte, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    bind_ok]
  unfold vrfEdTry edStringToPoint
  rw [← hH]
  have hv32 : s4.val.take 32 = hash.val.take 32 := by rw [hs4, Array.val_to_slice]
  step with from_bytes_spec h _ as ⟨o1, ho1⟩
  simp only [Std.Array.from_val, show (32#usize).val = 32 from rfl, hv32] at ho1
  split at ho1
  · rename_i hv
    replace hv : edValidEncode (leNat (hash.val.take 32)) := by
      simpa [Std.Array.from_val, hv32] using hv
    obtain ⟨q, rfl, hq⟩ := ho1
    simp only [hv, ↓reduceIte, Option.bind_some, bind_ok]
    step with mul_by_cofactor_spec h q _ hq as ⟨q8, hq8⟩
    step with to_bytes_spec h q8 _ hq8 as ⟨e, he⟩
    step with identity_spec as ⟨id, hid⟩
    step with array_u8_ne_spec e id as ⟨b, hb⟩
    simp only [core.bool.Bool.then_some, bind_ok, WP.spec_ok]
    refine ⟨rfl, ?_⟩
    have hon := (edDecode_spec _ hv).1
    rw [EdG.pow_val] at he
    simp only at he
    have hne : (b = true) ↔ edPow (edDecode (leNat (hash.val.take 32))) 8 ≠ (0, 1) := by
      have h01 : edOnCurve ((0, 1) : EdPoint) := edOnCurve_id
      rw [hb, he, hid, Ne, Ne, edPointToString_inj (edOnCurve_pow hon 8) h01]
    by_cases hi : edPow (edDecode (leNat (hash.val.take 32))) 8 = (0, 1)
    · have : b = false := by simpa [hi] using hne
      simp only [this, hi, ↓reduceIte, Bool.false_eq_true]
      exact Option.Rel.none
    · have : b = true := by simpa [hi] using hne
      simp only [this, hi, ↓reduceIte]
      have := encoded_of _ q8 e hq8 (by rw [EdG.pow_val]; exact he)
      rw [EdG.pow_val] at this
      exact Option.Rel.some this
  · rename_i hv
    replace hv : ¬ edValidEncode (leNat (hash.val.take 32)) := by
      simpa [Std.Array.from_val, hv32] using hv
    subst ho1
    simp only [hv, ↓reduceIte, Option.bind_none, bind_ok, WP.spec_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    exact ⟨rfl, Option.Rel.none⟩

/-- Try-and-increment returns `vrfEdEncodeToCurve`'s point, with its string. -/
theorem encode_to_curve_spec (h : Runs) (hs : RunsSha512) (pk : Std.Array U8 32#usize) (alpha : Slice U8)
    (hl : alpha.length < 2 ^ 63) :
    high.vrf.edwards25519_encode_to_curve pk alpha
    ⦃ o => Option.Rel Encoded (vrfEdEncodeToCurve pk.val alpha.val) o ⦄ := by
  unfold high.vrf.edwards25519_encode_to_curve
  step with core.ops.range.RangeInclusive.new_spec as ⟨r, hs0, he0, hx0⟩
  step with find_map_u8_spec
    high.vrf.edwards25519_encode_to_curve.closure.Insts.CoreOpsFunctionFnMutTupleU8OptionPairPointArrayU832
    (pk, alpha) (vrfEdTry pk.val alpha.val) Encoded (fun i => encode_try_spec h hs (pk, alpha) hl i) r
    as ⟨o, it, ho⟩
  rw [hx0, hs0, he0] at ho
  simpa [vrfEdEncodeToCurve, List.range_eq_range', core.num.U8.MAX, U8.rMax] using ho

/-! ## Proof to hash, `high::vrf::edwards25519_proof_to_hash` -/

/-- The output is the hash of `Gamma` times the cofactor. -/
theorem proof_to_hash_spec (h : Runs) (hs : RunsSha512) (gamma : mid.edwards25519.Point) (g : EdG)
    (hg : Rep g gamma.val) :
    high.vrf.edwards25519_proof_to_hash gamma ⦃ out =>
      out.len.val = 64 ∧ out.bytes.val = sha512 ([3#u8, 3#u8] ++ edPointToString (edPow g.1 8) ++ [0#u8]) ⦄ := by
  unfold high.vrf.edwards25519_proof_to_hash
  step with context_new_spec as ⟨c0, hc0⟩
  step as ⟨s1, hs1⟩
  step with context_update_spec hs _ c0 [] s1 hc0 (by simp [Slice.length, hs1]) as ⟨c1, hc1⟩
  step with mul_by_cofactor_spec h gamma g hg as ⟨q8, hq8⟩
  step with to_bytes_spec h q8 _ hq8 as ⟨e, he⟩
  step as ⟨s2, hs2⟩
  step with context_update_spec hs _ c1 _ s2 hc1 (by simp [Slice.length, hs1, hs2]) as ⟨c2, hc2⟩
  step as ⟨s3, hs3⟩
  step with context_update_spec hs _ c2 _ s3 hc2 (by simp [Slice.length, hs1, hs2, hs3]) as ⟨c3, hc3⟩
  step with context_finish_spec hs _ c3 _ hc3 as ⟨hash, hhash⟩
  step as ⟨s4, hs4⟩
  refine ⟨?_, ?_⟩
  · have : hash.val.length = 64 := hash.property
    simp [Slice.len, hs4, Array.val_to_slice, this]
  · rw [hhash, EdG.pow_val] at *
    rw [hhash]
    simp [sha512, hs1, hs2, hs3, he, Array.val_to_slice, high.vrf.EDWARDS25519_SUITE,
      high.vrf.PROOF_TO_HASH, Array.make]

/-! ## Keys, `high::vrf::KeyPair::load` and `PublicKey::new` -/

theorem and_248 : ∀ n < 256, n &&& 248 = n / 8 * 8 := by decide

theorem and_127_or_64 : ∀ n < 256, n &&& 127 ||| 64 = 64 + n % 64 := by decide

/-- RFC 8032's clamping of a secret scalar's 32 bytes, written over the low
half of 64 zero bytes. -/
theorem leNat_clamp (a : List U8) (ha : a.length = 32) (i1 i5 : U8)
    (h1 : i1.val = a[0]!.val &&& 248) (h5 : i5.val = a[31]!.val &&& 127 ||| 64) :
    leNat (((a ++ List.replicate 32 0#u8).set 0 i1).set 31 i5) = edClamp (leNat a) := by
  obtain ⟨x, r, rfl⟩ : ∃ x r, a = x :: r := by
    cases a with
    | nil => simp at ha
    | cons x r => exact ⟨x, r, rfl⟩
  have hr : r.length = 31 := by simpa using ha
  obtain ⟨m, y, rfl⟩ : ∃ m y, r = m ++ [y] := by
    rcases List.eq_nil_or_concat r with h | ⟨m, y, h⟩
    · simp [h] at hr
    · exact ⟨m, y, by simpa using h⟩
  have hm : m.length = 30 := by simpa using hr
  have e : ((x :: (m ++ [y]) ++ List.replicate 32 0#u8).set 0 i1).set 31 i5 =
      i1 :: (m ++ [i5] ++ List.replicate 32 0#u8) := by
    simp only [List.cons_append, List.set_cons_zero, List.set_cons_succ, List.append_assoc]
    rw [List.set_append_right _ _ (by omega), hm]
    simp
  have hx : x.val < 256 := x.hBounds
  have hy : y.val < 256 := y.hBounds
  have h1' : i1.val = x.val / 8 * 8 := by rw [h1]; simpa using and_248 x.val hx
  have h5' : i5.val = 64 + y.val % 64 := by
    rw [h5]
    have : (x :: (m ++ [y]))[31]! = y := by simp [hm]
    rw [this]
    exact and_127_or_64 y.val hy
  have hz : leNat (List.replicate 32 0#u8) = 0 := by decide +kernel
  have hM := leNat_lt m
  rw [e]
  simp only [leNat, List.map_cons, Nat.ofDigits_cons] at hz ⊢
  rw [show Nat.ofDigits 256 (List.map (·.val) (m ++ [i5] ++ List.replicate 32 0#u8)) =
      leNat (m ++ [i5] ++ List.replicate 32 0#u8) from rfl,
    show Nat.ofDigits 256 (List.map (·.val) (m ++ [y])) = leNat (m ++ [y]) from rfl,
    leNat_append, leNat_append, leNat_append, hm]
  simp only [leNat, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil] at hz ⊢
  rw [show Nat.ofDigits 256 (List.map (·.val) m) = leNat m from rfl, hz, h1', h5', edClamp]
  rw [hm] at hM
  simp only [List.length_append, List.length_cons, List.length_nil, hm]
  norm_num at hM ⊢
  omega

/-- A point of the group's string encodes it. -/
theorem valid_string {P : EdPoint} (hP : edOnCurve P) : edValidEncode (leNat (edPointToString P)) :=
  ⟨P, hP, (leNat_edPointToString P).symm⟩

theorem decode_string {P : EdPoint} (hP : edOnCurve P) : edDecode (leNat (edPointToString P)) = P := by
  have hv := edDecode_spec _ (valid_string hP)
  exact edEncode_inj hv.1 hP (by rw [hv.2, leNat_edPointToString])

theorem stringToPoint_string {P : EdPoint} (hP : edOnCurve P) : edStringToPoint (edPointToString P) = some P := by
  simp [edStringToPoint, valid_string hP, decode_string hP]

/-- Decoding a point's string gives back the point. -/
theorem from_bytes_string (h : Runs) (c : Std.Array U8 32#usize) (g : EdG) (hc : c.val = edPointToString g.1) :
    mid.edwards25519.Point.from_bytes c ⦃ o => ∃ q, o = some q ∧ Rep g q.val ⦄ := by
  apply WP.spec_mono (from_bytes_spec h c)
  intro o ho
  have hv : edValidEncode (leNat c.val) := by rw [hc]; exact valid_string g.2
  simp only [hv, ↓reduceDIte] at ho
  obtain ⟨q, rfl, hq⟩ := ho
  have hd : edDecode (leNat c.val) = g.1 := by rw [hc]; exact decode_string g.2
  have e : (⟨edDecode (leNat c.val), (edDecode_spec _ hv).1⟩ : EdG) = g := Subtype.ext hd
  exact ⟨q, rfl, e ▸ hq⟩

theorem gB_pow_mod (n : Nat) : Msm.gB ^ (n % n25519) = Msm.gB ^ n :=
  (pow_eq_pow_mod n (Subtype.ext (by rw [EdG.pow_val]; exact edPow_B_L))).symm

/-- `kp` is the Edwards25519 key pair whose RFC 8032 private key is `seed`:
its secret scalar reduced, the second half of the seed's hash, and the public
key's string and point. -/
def SeedKeyPair (kp : high.vrf.KeyPair) (seed : List U8) : Prop :=
  ∃ sb x pre pub pt, kp = ⟨.Edwards25519 sb x pre, .Edwards25519 pub pt⟩ ∧ sb.val = seed ∧
    wordsNat x.val = ed25519Scalar seed % n25519 ∧ pre.val = (sha512 seed).drop 32 ∧
    pub.val = edPointToString (edPow edB (ed25519Scalar seed)) ∧
    Rep (Msm.gB ^ ed25519Scalar seed) pt.val

/-- Loading a 32-byte private key derives RFC 8032's secret scalar, the
second half of the seed's hash, and the public key. -/
theorem load_spec (h : Runs) (hs : RunsSha512) (alg : high.vrf.Algorithm)
    (halg : alg.id = .Edwards25519Sha512Tai) (bytes : Std.Array U8 32#usize) :
    high.vrf.KeyPair.load alg bytes ⦃ r => ∃ kp, r = .Ok kp ∧ SeedKeyPair kp bytes.val ⦄ := by
  unfold high.vrf.KeyPair.load
  rw [halg]
  simp only
  step with context_new_spec as ⟨c0, hc0⟩
  step as ⟨s, hs0⟩
  step with context_update_spec hs _ c0 [] s hc0 (by simp [Slice.length, hs0]) as ⟨c1, hc1⟩
  step with context_finish_spec hs _ c1 _ hc1 as ⟨hh, hhv⟩
  have hH : hh.val = sha512 bytes.val := by rw [hhv, hs0]; simp [sha512, Array.val_to_slice]
  step with Msm.index_mut_to_spec (Array.repeat 64#usize 0#u8) 32#usize (by decide) as ⟨pre, back, hl, hback⟩
  step*
  have hhl : hh.val.length = 64 := hh.property
  have hW : (back s3).val = hh.val.take 32 ++ List.replicate 32 0#u8 := by
    rw [hback s3 (by rw [s3_post, s2_post1]), s3_post, s2_post]
    simp [Array.repeat, List.slice, Array.val_to_slice]
  have hw4 : wide4.val = ((hh.val.take 32 ++ List.replicate 32 0#u8).set 0 i1).set 31 i5 := by
    rw [wide4_post, wide3_post, wide2_post]
    simp [Std.Array.set_val_eq, hW, List.set_set]
  have hi1 : i1.val = (hh.val.take 32)[0]!.val &&& 248 := by
    rw [i1_post, UScalar.val_and, i_post]
    simp [hW, hhl]
  have hi5 : i5.val = (hh.val.take 32)[31]!.val &&& 127 ||| 64 := by
    have hi4 : i4 = i3 := by rw [i4_post, wide3_post]; simp [Std.Array.set_val_eq]
    rw [i5_post, UScalar.val_or, hi4, i3_post, UScalar.val_and, i2_post, wide2_post]
    simp [Std.Array.set_val_eq, hW, hhl]
  have hx := leNat_clamp (hh.val.take 32) (by simp [hhl]) i1 i5 hi1 hi5
  rw [← hw4, hH, ← ed25519Scalar] at hx
  step with ristretto255_scalar_from_uniform_bytes wide4 as ⟨x, hxv⟩
  rw [hx] at hxv
  step with mul_base_spec h x as ⟨p, hp⟩
  rw [hxv, gB_pow_mod] at hp
  step with to_bytes_spec h p _ hp as ⟨a, ha⟩
  simp only [low.ct.into_public, bind_ok]
  step with from_bytes_string h a _ ha as ⟨o, q, ho, hq⟩
  subst ho
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step as ⟨s4, hs4⟩
  have hlast : (32#usize).val ≤ s4.length := by simp [Slice.length, hs4, Array.val_to_slice, hhl]
  simp only [core.slice.Slice.last_chunk, hlast, ↓reduceDIte, core.option.Option.expect, Result.ofOption,
    bind_ok, WP.spec_ok]
  refine ⟨_, rfl, bytes, x, _, a, q, rfl, rfl, hxv, ?_, ?_, hq⟩
  · have : (sha512 bytes.val).length = 64 := by rw [← hH]; exact hhl
    simp [Std.Array.from_val, Array.val_to_slice, Slice.length, hs4, hH, this]
  · rw [ha, EdG.pow_val]; rfl

/-- Loading the private key `seed` takes 32 bytes. -/
theorem from_seed_spec (h : Runs) (hs : RunsSha512) (alg : high.vrf.Algorithm)
    (halg : alg.id = .Edwards25519Sha512Tai) (seed : Slice U8) :
    high.vrf.KeyPair.from_seed alg seed ⦃ r =>
      if seed.length = 32 then ∃ kp, r = .Ok kp ∧ SeedKeyPair kp seed.val else ∃ e, r = .Err e ⦄ := by
  unfold high.vrf.KeyPair.from_seed
  step with new_secret_spec h
  step with try_from_shared_spec 32#usize seed as ⟨r, hr⟩
  split_ifs at hr ⊢ with hl
  · obtain ⟨a, rfl, ha⟩ := hr
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      low.ct.into_secret]
    apply WP.spec_mono (load_spec h hs alg halg a)
    rintro r ⟨kp, rfl, hk⟩
    exact ⟨kp, rfl, ha ▸ hk⟩
  · obtain ⟨e, rfl⟩ := hr
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      high.vrf.KeyPair.from_seed.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorKeyFormatError.call_once,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- A valid encoding's low 255 bits are its point's y. -/
theorem y_of_valid {n : Nat} (hv : edValidEncode n) : n % 2 ^ 255 = (edDecode n).2.toNat := by
  obtain ⟨hon, he⟩ := edDecode_spec n hv
  have hy := edModEncode_of_onCurve _ hon.2.2.1 hon.2.2.2.1
  have hlt := edModEncode_lt (edDecode n).2
  have hp : p25519 < 2 ^ 255 := by norm_num [p25519]
  have hy' : (edDecode n).2.toNat = edModEncode (edDecode n).2 := by omega
  rw [hy']
  unfold edEncode at he
  omega

/-- `key` is the Edwards25519 public key `pk`, which `vrfEdValidKey` accepts,
with its point. -/
def PubKey (key : high.vrf.PublicKey) (pk : List U8) : Prop :=
  ∃ b pt, ∃ g : EdG, key = .Edwards25519 b pt ∧ b.val = pk ∧ vrfEdValidKey pk ∧
    edStringToPoint pk = some g.1 ∧ Rep g pt.val

open Classical in
/-- `PublicKey::new` accepts exactly RFC 9381's valid keys. -/
theorem public_key_new_spec (h : Runs) (alg : high.vrf.Algorithm)
    (halg : alg.id = .Edwards25519Sha512Tai) (bytes : Slice U8) :
    high.vrf.PublicKey.new alg bytes ⦃ r =>
      if vrfEdValidKey bytes.val then ∃ key, r = .Ok key ∧ PubKey key bytes.val else ∃ e, r = .Err e ⦄ := by
  unfold high.vrf.PublicKey.new
  step with new_public_spec h
  rw [halg]
  simp only
  step with core.array.TryFromArrayCopySlice.try_from.step 32#usize core.marker.CopyU8 bytes as ⟨r, hr⟩
  rcases r with a | e
  · obtain ⟨ha, -⟩ := hr
    have hl : bytes.length = 32 := by rw [Slice.length, ← ha]; exact a.property
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨s, hs⟩
    step with has_small_order_spec s as ⟨b, hb⟩
    have hsv : s.val = bytes.val := by rw [hs, Array.val_to_slice, ha]
    have hsl : s.length = 32 := by rw [Slice.length, hsv]; exact hl
    by_cases hv : edValidEncode (leNat bytes.val)
    · have hon := (edDecode_spec _ hv).1
      have hy := y_of_valid hv
      have hiff := edPow_8_eq_id_iff hon
      have hkey : vrfEdValidKey bytes.val ↔ edPow (edDecode (leNat bytes.val)) 8 ≠ (0, 1) := by
        simp [vrfEdValidKey, edStringToPoint, hv, hl]
      by_cases hsmall : edPow (edDecode (leNat bytes.val)) 8 = (0, 1)
      · have hbt : b = true := by
          rw [hb, hsl, hsv, hy]
          simpa using hiff.mp hsmall
        have hk : ¬ vrfEdValidKey bytes.val := by rw [hkey]; exact fun h => h hsmall
        simp only [hbt, ↓reduceIte, hk]
        simp [error.Error.Insts.CoreConvertFromKeyFormatError.from]
      · have hbf : b = false := by
          rw [hb, hsl, hsv, hy]
          simpa using fun h => hsmall (hiff.mpr h)
        have hk : vrfEdValidKey bytes.val := hkey.mpr hsmall
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hk]
        step with from_bytes_spec h a as ⟨o, ho⟩
        rw [ha] at ho
        simp only [hv, ↓reduceDIte] at ho
        obtain ⟨q, ho, hq⟩ := ho
        subst ho
        simp only [core.option.Option.ok_or, bind_ok, WP.spec_ok]
        refine ⟨_, rfl, a, q, ⟨edDecode (leNat bytes.val), hon⟩, rfl, ha, hk, ?_, hq⟩
        simp [edStringToPoint, hv]
    · have hk : ¬ vrfEdValidKey bytes.val := by
        rintro ⟨-, Y, hY, -⟩
        simp [edStringToPoint, hv] at hY
      simp only [hk, ↓reduceIte]
      by_cases hbt : b = true
      · simp [hbt, error.Error.Insts.CoreConvertFromKeyFormatError.from]
      · simp only [Bool.not_eq_true] at hbt
        simp only [hbt, Bool.false_eq_true, ↓reduceIte]
        step with from_bytes_spec h a as ⟨o, ho⟩
        rw [ha] at ho
        simp only [hv, ↓reduceDIte] at ho
        subst ho
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only at hr
    have hk : ¬ vrfEdValidKey bytes.val := fun hk => hr (by simpa [Slice.length] using hk.1)
    simp only [hk, ↓reduceIte]
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.Error.Insts.CoreConvertFromKeyFormatError.from,
      high.vrf.PublicKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorKeyFormatError.call_once]

/-! ## Proving, `high::vrf::KeyPair::prove` -/

-- BEGIN mux
/-- x86_64's AVX2 multiplication of a point by a scalar's signed radix-16
digits, which `Rind.X86_64.RistrettoMul` assumes until its proof
(`quest/m4/verified/ristretto255-avx2-mul.md`) lands, multiplies every point
of the group, where the CPU runs it. -/
def MulAvx2 : Prop :=
  ∃ available, low.x86_64.cpu.HaveAvx2.check_edwards25519 = ok available ∧
    ∀ token, available = some token → ∀ (p : mid.edwards25519.Point) (g : EdG), Rep g p.val →
      ∀ ds : Std.Array I8 64#usize, (∀ j < 64, -8 ≤ ds.val[j]!.val ∧ ds.val[j]!.val ≤ 8) →
        low.x86_64.edwards25519_msm_avx2.edwards25519_mul (Std.Array.repeat 16#usize 0#u64) ds p token
          ⦃ r => Rep (g ^ Radix16.value ds.val) r.val ⦄
-- END mux

/-- `Point::mul` by a reduced scalar. -/
theorem mul_spec (h : Runs) (hmul : MulAvx2) (p : mid.edwards25519.Point) (s : mid.edwards25519.Scalar)
    (g : EdG) (hp : Rep g p.val) (hs : wordsNat s.val < n25519) :
    mid.edwards25519.Point.mul p s ⦃ r => Rep (g ^ wordsNat s.val) r.val ⦄ := by
  -- BEGIN mux
  obtain ⟨available, check, avx⟩ := hmul
  -- END mux
  exact RistrettoMul.edwards_mul h p s g hp hs
    -- BEGIN mux
    available check (fun t ht => avx t ht p g hp)
    -- END mux

/-- Try-and-increment's point is a multiple by the cofactor, so its order
divides the prime order. -/
theorem encode_order {pk alpha : List U8} {H : EdPoint} (he : vrfEdEncodeToCurve pk alpha = some H) :
    ∃ hH : edOnCurve H, (⟨H, hH⟩ : EdG) ^ n25519 = 1 := by
  obtain ⟨ctr, -, hc⟩ := List.exists_of_findSome?_eq_some he
  unfold vrfEdTry at hc
  obtain ⟨P, hP, hc⟩ := Option.bind_eq_some_iff.mp hc
  have hon : edOnCurve P := by
    unfold edStringToPoint at hP
    split at hP
    · rename_i hv
      cases hP
      exact (edDecode_spec _ hv).1
    · cases hP
  split at hc
  · cases hc
  · cases hc
    refine ⟨edOnCurve_pow hon 8, ?_⟩
    have e : (⟨edPow P 8, edOnCurve_pow hon 8⟩ : EdG) = ⟨P, hon⟩ ^ 8 := Subtype.ext (by rw [EdG.pow_val])
    rw [e, ← pow_mul, EdG.pow_exponent]

theorem response_mod (c x k : Nat) : (c * (x % n25519) + k) % n25519 = (k + c * x) % n25519 := by
  rw [Nat.add_comm k]
  exact (Nat.ModEq.add_right k (Nat.ModEq.mul_left c (Nat.mod_modEq x n25519)))

/-- A proof's three fields decode back. -/
theorem decodeProof_mk {G : EdPoint} (hG : edOnCurve G) (c : List U8) (hc : c.length = 16) (s : Nat)
    (hs : s < n25519) :
    vrfEdDecodeProof (edPointToString G ++ c ++ leBytesOf 32 s) = some (G, leNat c, s) := by
  have h32 : (edPointToString G).length = 32 := by simp [edPointToString]
  have hs' : leNat (leBytesOf 32 s) = s := by
    rw [leNat_leBytesOf, Nat.mod_eq_of_lt (hs.trans (by decide))]
  have hd48 : (edPointToString G ++ (c ++ leBytesOf 32 s)).drop 48 = leBytesOf 32 s := by
    simp [List.drop_append, h32, hc]
  have ht32 : (edPointToString G ++ (c ++ leBytesOf 32 s)).take 32 = edPointToString G := by
    simp [h32]
  unfold vrfEdDecodeProof
  rw [List.append_assoc]
  simp [h32, hc, hd48, hs', hs, ht32, stringToPoint_string hG]

theorem take_proof (A B C : List U8) (hA : A.length = 32) (hB : B.length = 16) (hC : C.length = 32) :
    (A ++ B ++ C ++ [0#u8]).take 80 = A ++ B ++ C := by
  rw [List.take_append_of_le_length (by simp [hA, hB, hC]), List.take_of_length_le (by simp [hA, hB, hC])]

theorem proof_len : high.vrf.EDWARDS25519_PROOF_LEN ⦃ i => i.val = 80 ⦄ := by
  unfold high.vrf.EDWARDS25519_PROOF_LEN high.vrf.CHALLENGE_LEN
  step*

/-- `prove` under the key pair of `seed` returns RFC 9381's proof of `alpha`
and its output, or `Fault` if try-and-increment finds no point. -/
theorem prove_spec (h : Runs) (hs : RunsSha512) (hmul : MulAvx2) (kp : high.vrf.KeyPair) (seed : List U8)
    (hk : SeedKeyPair kp seed) (alpha : Slice U8) (hl : alpha.length < 2 ^ 63) :
    high.vrf.KeyPair.prove kp alpha ⦃ r =>
      match vrfEdProve seed alpha.val with
      | some pi => ∃ proof out, r = .Ok (proof, out) ∧ proof.bytes.val.take proof.len.val = pi ∧
          vrfEdProofToHash pi = some (out.bytes.val.take out.len.val)
      | none => r = .Err .Fault ⦄ := by
  obtain ⟨sb, x, pre, pub, pt, rfl, -, hx, hpre, hpub, -⟩ := hk
  unfold high.vrf.KeyPair.prove high.vrf.CHALLENGE_LEN
  step with new_secret_spec h
  step with proof_len as ⟨i, hi⟩
  step with encode_to_curve_spec h hs pub alpha hl as ⟨o, ho⟩
  rw [hpub] at ho
  unfold vrfEdProve
  generalize hE : vrfEdEncodeToCurve (edPointToString (edPow edB (ed25519Scalar seed))) alpha.val = E at ho ⊢
  cases ho with
  | none =>
    simp [hE, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | @some H b hr =>
    obtain ⟨hq, hstr⟩ := b
    obtain ⟨g, hg1, hgq, hgs⟩ := hr
    simp only at hgq hgs
    obtain ⟨hH, hord⟩ := encode_order hE
    have hg : g = ⟨H, hH⟩ := Subtype.ext hg1
    subst hg
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hxl : wordsNat x.val < n25519 := by rw [hx]; exact Nat.mod_lt _ (by decide)
    step with mul_spec h hmul hq x _ hgq hxl as ⟨gp, hgp⟩
    rw [hx, ← pow_eq_pow_mod _ hord] at hgp
    step with to_bytes_spec h gp _ hgp as ⟨gamma, hgamma⟩
    step with context_new_spec as ⟨c0, hc0⟩
    step as ⟨s, hs0⟩
    step with context_update_spec hs _ c0 [] s hc0 (by simp [Slice.length, hs0]) as ⟨c1, hc1⟩
    step as ⟨s1, hs1⟩
    step with context_update_spec hs _ c1 _ s1 hc1 (by simp [Slice.length, hs0, hs1]) as ⟨c2, hc2⟩
    step with context_finish_spec hs _ c2 _ hc2 as ⟨a1, ha1⟩
    step with ristretto255_scalar_from_uniform_bytes a1 as ⟨k, hk⟩
    have hkl : wordsNat k.val < n25519 := by rw [hk]; exact Nat.mod_lt _ (by decide)
    step with mul_base_spec h k as ⟨p1, hp1⟩
    step with to_bytes_spec h p1 _ hp1 as ⟨u, hu⟩
    step with mul_spec h hmul hq k _ hgq hkl as ⟨p2, hp2⟩
    step with to_bytes_spec h p2 _ hp2 as ⟨v, hv⟩
    step as ⟨s2, hs2⟩
    step with context_update_spec hs _ c0 [] s2 hc0 (by simp [Slice.length, hs2]) as ⟨c3, hc3⟩
    step as ⟨s3, hs3⟩
    step with context_update_spec hs _ c3 _ s3 hc3 (by simp [Slice.length, hs2, hs3]) as ⟨c4, hc4⟩
    step as ⟨s4, hs4⟩
    step with context_update_spec hs _ c4 _ s4 hc4 (by simp [Slice.length, hs2, hs3, hs4]) as ⟨c5, hc5⟩
    step as ⟨s5, hs5⟩
    step with context_update_spec hs _ c5 _ s5 hc5 (by simp [Slice.length, hs2, hs3, hs4, hs5]) as ⟨c6, hc6⟩
    step as ⟨s6, hs6⟩
    step with context_update_spec hs _ c6 _ s6 hc6 (by simp [Slice.length, hs2, hs3, hs4, hs5, hs6])
      as ⟨c7, hc7⟩
    step as ⟨s7, hs7⟩
    step with context_update_spec hs _ c7 _ s7 hc7 (by simp [Slice.length, hs2, hs3, hs4, hs5, hs6, hs7])
      as ⟨c8, hc8⟩
    step as ⟨s8, hs8⟩
    step with context_update_spec hs _ c8 _ s8 hc8
      (by simp [Slice.length, hs2, hs3, hs4, hs5, hs6, hs7, hs8]) as ⟨c9, hc9⟩
    step with context_finish_spec hs _ c9 _ hc9 as ⟨cc, hcc⟩
    step as ⟨ch, hch, hchl⟩
    step with vrf_edwards_challenge ch (by simpa [Slice.length] using hchl) as ⟨s9, hs9⟩
    step with scalar_mul_add_spec h s9 x k as ⟨s10, hs10⟩
    step with Msm.index_mut_to_spec (Array.repeat 81#usize 0#u8) 32#usize (by decide)
      as ⟨s11, back, hl11, hback⟩
    step as ⟨s12, hs12⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s11 s12 (by simp [hl11, Slice.length, hs12])
      as ⟨s13, hs13⟩
    step as ⟨s14, back1, h14, hl14, hback1⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s14 ch (by simp [hl14, hchl])
      as ⟨s15, hs15⟩
    step as ⟨s16, back2, h16, hl16, hback2⟩
    step with scalar_to_bytes_spec s10 as ⟨a4, ha4⟩
    step as ⟨s17, hs17⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s16 s17 (by simp [hl16, Slice.length, hs17])
      as ⟨s18, hs18⟩
    step with proof_to_hash_spec h hs gp _ hgp as ⟨out, hol, hob⟩
    simp only [low.ct.into_public, bind_ok, WP.spec_ok]
    rw [hE, Option.map_some]
    simp only
    have hGv : (⟨H, hH⟩ ^ ed25519Scalar seed : EdG).1 = edPow H (ed25519Scalar seed) := EdG.pow_val _ _
    have hGc : edOnCurve (edPow H (ed25519Scalar seed)) := edOnCurve_pow hH _
    have hK : wordsNat k.val = leNat (sha512 ((sha512 seed).drop 32 ++ edPointToString H)) % n25519 := by
      rw [hk, ha1, hs0, hs1]
      simp [sha512, Array.val_to_slice, hpre, hgs]
    have hcc' : cc.val = sha512 ([3#u8, 2#u8] ++ edPointToString (edPow edB (ed25519Scalar seed)) ++
        edPointToString H ++ edPointToString (edPow H (ed25519Scalar seed)) ++
        edPointToString (edPow edB (leNat (sha512 ((sha512 seed).drop 32 ++ edPointToString H)) % n25519)) ++
        edPointToString (edPow H (leNat (sha512 ((sha512 seed).drop 32 ++ edPointToString H)) % n25519)) ++
        [0#u8]) := by
      rw [hcc, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
      simp [sha512, Array.val_to_slice, hpub, hgs, hgamma, hu, hv, hK, EdG.pow_val, Msm.gB,
        high.vrf.EDWARDS25519_SUITE, high.vrf.CHALLENGE, Array.make]
    have hchv : ch.val = vrfEdChallenge (edPow edB (ed25519Scalar seed)) H (edPow H (ed25519Scalar seed))
        (edPow edB (leNat (sha512 ((sha512 seed).drop 32 ++ edPointToString H)) % n25519))
        (edPow H (leNat (sha512 ((sha512 seed).drop 32 ++ edPointToString H)) % n25519)) := by
      rw [hch, vrfEdChallenge, ← hcc']
      simp [List.slice, Array.val_to_slice]
    have hS : wordsNat s10.val = (leNat (sha512 ((sha512 seed).drop 32 ++ edPointToString H)) % n25519 +
        leNat (vrfEdChallenge (edPow edB (ed25519Scalar seed)) H (edPow H (ed25519Scalar seed))
          (edPow edB (leNat (sha512 ((sha512 seed).drop 32 ++ edPointToString H)) % n25519))
          (edPow H (leNat (sha512 ((sha512 seed).drop 32 ++ edPointToString H)) % n25519))) *
          ed25519Scalar seed) % n25519 := by
      rw [hs10, hs9, hx, hK, hchv, response_mod]
    have ha4v : a4.val = leBytesOf 32 (wordsNat s10.val) := by
      have := leBytesOf_leNat a4.val
      rw [a4.property, ha4] at this
      exact this.symm
    have hgl : gamma.val.length = 32 := gamma.property
    have hproof : (back2 s18).val = gamma.val ++ ch.val ++ a4.val ++ [0#u8] := by
      have hb : (back s13).val = gamma.val ++ List.replicate 49 0#u8 := by
        rw [hback s13 (by rw [hs13, hs12]; simp [Slice.length]), hs13, hs12]
        simp [Array.val_to_slice, Array.repeat]
      have hb1 : (back1 s15).val = gamma.val ++ ch.val ++ List.replicate 33 0#u8 := by
        rw [hback1, hb, hs15, setSlice!_at _ _ _ 32 hgl (by simp [Slice.length] at hchl; simp [hchl])]
        simp [Slice.length] at hchl
        simp [hchl]
      rw [hback2, hb1, hs18, hs17, Array.val_to_slice,
        setSlice!_at _ _ _ 48 (by simp [Slice.length] at hchl; simp [hgl, hchl]) (by simp)]
      simp
    have hchl' : ch.val.length = 16 := by simpa [Slice.length] using hchl
    have ha4l : a4.val.length = 32 := a4.property
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp only [hi, hproof]
      rw [take_proof _ _ _ hgl hchl' ha4l, hgamma, hGv, hchv, ha4v, hS]
    · have hCl := hchl'
      rw [hchv] at hCl
      have hob' : out.bytes.val.take out.len.val = out.bytes.val :=
        List.take_of_length_le (by rw [hol, out.bytes.property]; rfl)
      rw [hob', hob, hGv, vrfEdProofToHash, decodeProof_mk hGc _ hCl _ (Nat.mod_lt _ (by decide))]
      rfl

/-! ## Verification, `high::vrf::PublicKey::verify` -/

/-- A 32-byte string that decodes is its point's string. -/
theorem string_of_stringToPoint {s : List U8} (hl : s.length = 32) {P : EdPoint}
    (h : edStringToPoint s = some P) : edPointToString P = s ∧ edOnCurve P := by
  unfold edStringToPoint at h
  split at h
  · rename_i hv
    cases h
    obtain ⟨hon, he⟩ := edDecode_spec _ hv
    refine ⟨?_, hon⟩
    rw [edPointToString, he, ← hl, leBytesOf_leNat]
  · cases h

/-- The proof's three fields, decoded. -/
theorem decodeProof_split (gs cb sb : List U8) (hg : gs.length = 32) (hc : cb.length = 16)
    (hs : sb.length = 32) :
    vrfEdDecodeProof (gs ++ cb ++ sb) =
      if leNat sb < n25519 then (edStringToPoint gs).map fun G => (G, leNat cb, leNat sb) else none := by
  unfold vrfEdDecodeProof
  have hlen : (gs ++ cb ++ sb).length = 80 := by simp [hg, hc, hs]
  have hd : (gs ++ cb ++ sb).drop 48 = sb := by
    rw [List.append_assoc]; simp [List.drop_append, hg, hc]
  have ht : (gs ++ cb ++ sb).take 32 = gs := by
    rw [List.append_assoc]; simp [hg]
  have hm : ((gs ++ cb ++ sb).drop 32).take 16 = cb := by
    rw [List.append_assoc]; simp [hg, hc]
  simp only [hlen, hd, ht, hm, true_and]

open Classical in
/-- `verify` under a public key that `PublicKey::new` accepted returns RFC
9381's output exactly when the proof verifies, and `BadSignature` otherwise. -/
theorem verify_spec (h : Runs) (hs : RunsSha512) (hmsm : Msm.MsmRuns) (key : high.vrf.PublicKey)
    (pk : List U8) (hk : PubKey key pk) (alpha proof : Slice U8) (hl : alpha.length < 2 ^ 63) :
    high.vrf.PublicKey.verify key alpha proof ⦃ r =>
      match vrfEdVerify pk alpha.val proof.val with
      | some beta => ∃ out, r = .Ok out ∧ out.bytes.val.take out.len.val = beta
      | none => r = .Err .BadSignature ⦄ := by
  obtain ⟨b, pt, g, rfl, hb, hvk, hY, hpt⟩ := hk
  unfold high.vrf.PublicKey.verify high.vrf.CHALLENGE_LEN
  step with new_public_spec h
  step with vrf_split_proof 32#usize proof as ⟨parts, hparts⟩
  unfold vrfEdVerify
  rw [hY]
  obtain ⟨hpkl, -⟩ := hvk
  have hYs := string_of_stringToPoint hpkl hY
  by_cases hlen : proof.length = 32 + 16 + 32
  · simp only [hlen, ↓reduceIte] at hparts
    obtain ⟨gs, cb, sb, hp, hcat⟩ := hparts
    subst hp
    have hgl : gs.val.length = 32 := gs.property
    have hcl : cb.val.length = 16 := cb.property
    have hsl : sb.val.length = 32 := sb.property
    rw [← hcat, decodeProof_split _ _ _ hgl hcl hsl]
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with from_bytes_spec h gs as ⟨o1, ho1⟩
    by_cases hgv : edValidEncode (leNat gs.val)
    · simp only [hgv, ↓reduceDIte] at ho1
      obtain ⟨Gq, ho1, hGq⟩ := ho1
      subst ho1
      simp only [bind_ok]
      step with vrf_edwards_response sb as ⟨o2, ho2⟩
      by_cases hsv : leNat sb.val < n25519
      · simp only [hsv, ↓reduceIte] at ho2
        obtain ⟨sc, ho2, hsc⟩ := ho2
        subst ho2
        simp only [bind_ok]
        step with encode_to_curve_spec h hs b alpha hl as ⟨o3, ho3⟩
        rw [hb] at ho3
        generalize hE : vrfEdEncodeToCurve pk alpha.val = E at ho3 ⊢
        cases ho3 with
        | none =>
          simp [hsv, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | @some H bb hr =>
          obtain ⟨hq, hstr⟩ := bb
          obtain ⟨gH, hg1, hgq, hgs⟩ := hr
          simp only at hgq hgs
          subst hg1
          have hGon := (edDecode_spec _ hgv).1
          have hst : edStringToPoint gs.val = some (edDecode (leNat gs.val)) := by
            simp [edStringToPoint, hgv]
          have hgsv := (string_of_stringToPoint hgl hst).1
          rw [ite_eq_left_of_eq_true _ _ (eq_true hsv), hst, Option.map_some, Option.bind_some, Option.bind_some]
          simp only []
          step as ⟨s, hs0⟩
          step with vrf_edwards_challenge s (by simp [hs0, Array.val_to_slice, hcl]) as ⟨cs, hcs⟩
          have hcs' : wordsNat cs.val = leNat cb.val := by rw [hcs, hs0, Array.val_to_slice]
          step with neg_spec pt g hpt as ⟨np, hnp⟩
          -- BEGIN mux
          have hcb : wordsNat cs.val < 2 ^ 255 := by
            rw [hcs']; exact lt_of_lt_of_le (leNat_lt cb.val) (by rw [hcl]; norm_num)
          -- END mux
          step with public_mul_base_add_spec h hmsm np g⁻¹ hnp sc cs
            -- BEGIN mux
            hcb
            -- END mux
            as ⟨uu, huu⟩
          step with neg_spec Gq _ hGq as ⟨ng, hng⟩
          have hsum := Ed25519Sum.public_mul_sum_spec h hmsm
            (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (mid.edwards25519.Point × mid.edwards25519.Scalar)
              2#usize) (Array.make 2#usize [(hq, sc), (ng, cs)] (by simp)) _ (array_into_iter _)
            [(hq, sc), (ng, cs)] (yields_array (N := 2#usize) _)
            [gH, (⟨edDecode (leNat gs.val), hGon⟩ : EdG)⁻¹] rfl (by
              intro n hn
              simp only [List.length_cons, List.length_nil] at hn
              interval_cases n
              · simpa using hgq
              · simpa using hng)
            -- BEGIN mux
            (by
              intro n hn
              simp only [List.length_cons, List.length_nil] at hn
              interval_cases n
              · simpa [hsc] using lt_trans hsv (by decide : n25519 < 2 ^ 255)
              · simpa using hcb)
            -- END mux
          step with hsum as ⟨vv, hvv⟩
          generalize hR : (some gH.1).bind (fun a => vrfEdCheck (gs.val ++ cb.val ++ sb.val) g.1 a
            (edDecode (leNat gs.val)) (leNat cb.val) (leNat sb.val)) = R
          rw [Option.bind_some, vrfEdCheck] at hR

          step with context_new_spec as ⟨c0, hc0⟩
          step as ⟨s1, hs1⟩
          step with context_update_spec hs _ c0 [] s1 hc0 (by simp [Slice.length, hs1]) as ⟨c1, hc1⟩
          step as ⟨s2, hs2⟩
          step with context_update_spec hs _ c1 _ s2 hc1 (by simp [Slice.length, hs1, hs2]) as ⟨c2, hc2⟩
          step as ⟨s3, hs3⟩
          step with context_update_spec hs _ c2 _ s3 hc2 (by simp [Slice.length, hs1, hs2, hs3]) as ⟨c3, hc3⟩
          step as ⟨s4, hs4⟩
          step with context_update_spec hs _ c3 _ s4 hc3 (by simp [Slice.length, hs1, hs2, hs3, hs4])
            as ⟨c4, hc4⟩
          step with to_bytes_spec h uu _ huu as ⟨ua, hua⟩
          step as ⟨s5, hs5⟩
          step with context_update_spec hs _ c4 _ s5 hc4 (by simp [Slice.length, hs1, hs2, hs3, hs4, hs5])
            as ⟨c5, hc5⟩
          step with to_bytes_spec h vv _ hvv as ⟨va, hva⟩
          step as ⟨s6, hs6⟩
          step with context_update_spec hs _ c5 _ s6 hc5
            (by simp [Slice.length, hs1, hs2, hs3, hs4, hs5, hs6]) as ⟨c6, hc6⟩
          step as ⟨s7, hs7⟩
          step with context_update_spec hs _ c6 _ s7 hc6
            (by simp [Slice.length, hs1, hs2, hs3, hs4, hs5, hs6, hs7]) as ⟨c7, hc7⟩
          step with context_finish_spec hs _ c7 _ hc7 as ⟨want, hwant⟩
          have hwl : want.val.length = 64 := want.property
          step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 16#usize }
            want.to_slice (by simp [Slice.length, Array.val_to_slice, hwl]) as ⟨w16, hw16, hw16l⟩
          step with vrf_challenge_eq w16 cb as ⟨beq, hbeq⟩
          have hU : (Msm.gB ^ wordsNat sc.val * g⁻¹ ^ wordsNat cs.val).1 =
              edMul (edPow edB (leNat sb.val)) (edNeg (edPow g.1 (leNat cb.val))) := by
            rw [hsc, hcs', inv_pow, EdG.mul_val, EdG.inv_val, EdG.pow_val, EdG.pow_val]
            rfl
          have hV : (Msm.inputs [gH, ⟨edDecode (leNat gs.val), hGon⟩⁻¹] [(hq, sc), (ng, cs)]).1 =
              edMul (edPow gH.1 (leNat sb.val)) (edNeg (edPow (edDecode (leNat gs.val)) (leNat cb.val))) := by
            simp only [Msm.inputs, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil,
              mul_one]
            rw [hsc, hcs', inv_pow, EdG.mul_val, EdG.inv_val, EdG.pow_val, EdG.pow_val]
          have hwv : want.val = sha512 ([3#u8, 2#u8] ++ edPointToString g.1 ++ edPointToString gH.1 ++
              edPointToString (edDecode (leNat gs.val)) ++
              edPointToString (edMul (edPow edB (leNat sb.val)) (edNeg (edPow g.1 (leNat cb.val)))) ++
              edPointToString
                (edMul (edPow gH.1 (leNat sb.val)) (edNeg (edPow (edDecode (leNat gs.val)) (leNat cb.val)))) ++
              [0#u8]) := by
            rw [hwant, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
            simp only [Array.val_to_slice]
            rw [hua, hva, hU, hV]
            simp [sha512, hb, hYs.1, hgs, hgsv, high.vrf.EDWARDS25519_SUITE, high.vrf.CHALLENGE, Array.make]
          have hwc : w16.val = vrfEdChallenge g.1 gH.1 (edDecode (leNat gs.val))
              (edMul (edPow edB (leNat sb.val)) (edNeg (edPow g.1 (leNat cb.val))))
              (edMul (edPow gH.1 (leNat sb.val)) (edNeg (edPow (edDecode (leNat gs.val)) (leNat cb.val)))) := by
            rw [hw16, vrfEdChallenge, ← hwv]
            simp [List.slice, Array.val_to_slice]
          have hw16l' : w16.val.length = 16 := by simpa [Slice.length] using hw16l
          have hcond : beq = true ↔ leNat (vrfEdChallenge g.1 gH.1 (edDecode (leNat gs.val))
              (edMul (edPow edB (leNat sb.val)) (edNeg (edPow g.1 (leNat cb.val))))
              (edMul (edPow gH.1 (leNat sb.val)) (edNeg (edPow (edDecode (leNat gs.val)) (leNat cb.val))))) =
              leNat cb.val := by
            rw [hbeq, ← hwc]
            exact ⟨fun e => by rw [e], fun e => leNat_inj _ _ (by rw [hw16l', hcl]) e⟩
          by_cases hc : leNat (vrfEdChallenge g.1 gH.1 (edDecode (leNat gs.val))
              (edMul (edPow edB (leNat sb.val)) (edNeg (edPow g.1 (leNat cb.val))))
              (edMul (edPow gH.1 (leNat sb.val)) (edNeg (edPow (edDecode (leNat gs.val)) (leNat cb.val))))) =
              leNat cb.val
          · have hbt : beq = true := hcond.mpr hc
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hR
            subst hR
            simp only [hbt, ↓reduceIte]
            step with proof_to_hash_spec h hs Gq _ hGq as ⟨out, hol, hob⟩
            rw [vrfEdProofToHash, decodeProof_split _ _ _ hgl hcl hsl, ite_eq_left_of_eq_true _ _ (eq_true hsv),
              hst, Option.map_some, Option.map_some]
            have hob' : out.bytes.val.take out.len.val = out.bytes.val :=
              List.take_of_length_le (by rw [hol, out.bytes.property]; rfl)
            exact ⟨out, rfl, by rw [hob', hob]⟩
          · have hbf : beq = false := by
              cases beq
              · rfl
              · exact absurd (hcond.mp rfl) hc
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hR
            subst hR
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      · simp only [hsv, ↓reduceIte] at ho2
        subst ho2
        simp [hsv, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp only [hgv, ↓reduceDIte] at ho1
      subst ho1
      have hn : edStringToPoint gs.val = none := by simp [edStringToPoint, hgv]
      simp [hn, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp only [hlen, ↓reduceIte] at hparts
    subst hparts
    have hn : vrfEdDecodeProof proof.val = none := by
      unfold vrfEdDecodeProof
      have : ¬ proof.val.length = 80 := by simpa [Slice.length] using hlen
      simp [this]
    simp [hn, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end rind.x86_64.Edwards25519
