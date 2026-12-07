module
public import Rind.X86_64.OprfGroup
public import Rind.X86_64.NistSuites
public import Rind.X86_64.NistKeys
public import Rind.X86_64.NistScalars
public import Rind.X86_64.P384Sum
public import Rind.X86_64.P384Ecdsa
public import Rind.X86_64.P384Keygen
public import Rind.X86_64.P384Table
public import Rind.X86_64.OprfRistretto
public import Rind.P384Multiples
public import Mathlib.Tactic.NormNum.LegendreSymbol
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.oprf rind.spec.xmd

/-!
# RFC 9497's P384-SHA384 on x86_64

`high::oprf`'s `P384` group meets `Rind.X86_64.OprfGroup`'s `Lawful` contract
against `p384Sha384`, RFC 9497 section 4.4's P384-SHA384 over Mathlib's group of
the curve's points, so the generic protocol theorems hold of it. An element
holds its point's affine coordinates in Montgomery form, with (0, 0), which is
off the curve, for the identity, as `as_affine` writes it; a scalar holds its
number below the order.

`admin/prove` writes the aarch64 copy by renaming the target.
-/

namespace rind.x86_64.OprfP384

open P384

/-- The curve's points, Mathlib's group. -/
abbrev C := p384Curve.Point

open Classical in
/-- The point of Mathlib's group that a point of `nist`'s is, or zero off the
curve. -/
noncomputable def toM (P : nist.Point) : C :=
  if h : ∃ X : C, nist.fromM X = P then Classical.choose h else 0

theorem fromM_toM {P : nist.Point} (h : p384OnCurve P) : nist.fromM (toM P) = P := by
  have he := nist.exists_fromM b384_ne_two.1 b384_ne_two.2 h
  rw [toM, dif_pos he]
  exact Classical.choose_spec he

theorem toM_fromM (X : C) : toM (nist.fromM X) = X :=
  fromM_inj _ _ (fromM_toM (nist.onCurve_fromM X))

/-- A solution of the curve's equation in the field is a point on it. -/
theorem onCurve_of_eq (x y : ZMod p384) (h : y ^ 2 = x ^ 3 - 3 * x + b384) :
    p384OnCurve (some (x.val, y.val)) := by
  refine ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast [Nat.cast_sub (by decide : 3 ≤ p384)]
  rw [ZMod.natCast_self, ZMod.natCast_val, ZMod.natCast_val]
  simp only [ZMod.cast_id', id]
  linear_combination h

/-- In a prime field, the product of two nonsquares is a square. -/
theorem isSquare_mul_of_not {p : ℕ} [Fact p.Prime] {x y : ZMod p}
    (hx : ¬IsSquare x) (hy : ¬IsSquare y) : IsSquare (x * y) := by
  have hx0 : x ≠ 0 := fun h => hx (h ▸ ⟨0, by simp⟩)
  have hy0 : y ≠ 0 := fun h => hy (h ▸ ⟨0, by simp⟩)
  have ex : x ^ (p / 2) = -1 := (ZMod.pow_div_two_eq_neg_one_or_one p hx0).resolve_left
    fun h => hx ((ZMod.euler_criterion p hx0).mpr h)
  have ey : y ^ (p / 2) = -1 := (ZMod.pow_div_two_eq_neg_one_or_one p hy0).resolve_left
    fun h => hy ((ZMod.euler_criterion p hy0).mpr h)
  exact (ZMod.euler_criterion p (mul_ne_zero hx0 hy0)).mpr (by rw [mul_pow, ex, ey]; ring)

/-- The signed SWU ordinate is a square root of the curve's right side
whenever Z is a nonsquare and the exceptional abscissa has a root, as RFC
9380 section 6.6.2 requires of a p384Sha384. -/
theorem swuAffine_root {p : ℕ} [Fact p.Prime] (a b z u : ZMod p) (ha : a ≠ 0)
    (hz : ¬IsSquare z) (exc : IsSquare (swu.g a b (b / (z * a)))) :
    (swuAffine a b z u).2 ^ 2 = swu.g a b (swuAffine a b z u).1 := by
  classical
  have root : ∃ y, y ^ 2 = swu.g a b (if IsSquare (swu.g a b (swu.firstX a b z (z * u ^ 2)))
      then swu.firstX a b z (z * u ^ 2) else z * u ^ 2 * swu.firstX a b z (z * u ^ 2)) := by
    by_cases hs : IsSquare (swu.g a b (swu.firstX a b z (z * u ^ 2)))
    · obtain ⟨r, hr⟩ := id hs
      exact ⟨r, by rw [if_pos hs, hr, sq]⟩
    · rw [if_neg hs]
      have he : (z * u ^ 2) ^ 2 + z * u ^ 2 ≠ 0 := by
        intro h
        apply hs
        have hx : swu.firstX a b z (z * u ^ 2) = b / (z * a) := if_pos h
        rwa [hx]
      rw [swu.second_rhs a b z _ ha he]
      obtain ⟨r, hr⟩ := isSquare_mul_of_not hz hs
      exact ⟨z * u ^ 3 * r, by linear_combination (-(z ^ 2 * u ^ 6)) * hr⟩
  have sq_root : ∀ (v : ZMod p) (s : ∃ y, y ^ 2 = v),
      (if h : ∃ y, y ^ 2 = v then signedRoot u h.choose else 0) ^ 2 = v := by
    intro v s
    rw [dif_pos s]
    unfold signedRoot
    split_ifs <;> simp [neg_sq, s.choose_spec]
  exact sq_root _ root

/-- P-384's Z, -12, is not a square, by its Legendre symbol. -/
theorem z384_nonsq : ¬IsSquare (-12 : ZMod p384) := by
  have : (-12 : ZMod p384) = ((p384 - 12 : ℕ) : ZMod p384) := by
    rw [Nat.cast_sub (by decide), ZMod.natCast_self]; ring
  rw [this]
  apply (legendreSym.eq_neg_one_iff' p384).mp
  norm_num [p384]

theorem neg3 : (-3 : ZMod p384) ≠ 0 := neg_ne_zero.mpr nist.three_ne_zero'

theorem rfcMap_eq {p : ℕ} [Fact p.Prime] (a b z u : ZMod p) :
    rfcMap a b z u = some ((swuAffine a b z u).1.val, (swuAffine a b z u).2.val) := rfl

/-- Each SWU output lies on P-384. The point is generalized first: `ring`
on its coordinates as atoms does not terminate in reasonable memory. -/
theorem rfcMap_onCurve (u : ZMod p384) : p384OnCurve (rfcMap (-3) b384 (-12) u) := by
  have h := swuAffine_root (-3 : ZMod p384) b384 (-12) u neg3 z384_nonsq p384_swu_exceptional
  rw [rfcMap_eq]
  generalize swuAffine (-3 : ZMod p384) b384 (-12) u = P at h ⊢
  obtain ⟨x, y⟩ := P
  simp only [swu.g] at h
  exact onCurve_of_eq x y (by linear_combination h)

/-- RFC 9380's `expand_message_xmd` with SHA-384 to `len` bytes; empty outside
its domain, which no input the protocol hashes reaches. -/
def xmdSha384 (msg dst : List U8) (len : Nat) : List U8 :=
  ofBv ((expand sha384Bytes 128 48 (bv msg) (bv dst) len).getD [])

/-- RFC 9380's `hash_to_curve` for P384_XMD:SHA-384_SSWU_RO_. -/
noncomputable def hashToCurve (msg dst : List U8) : nist.Point :=
  nist.add p384 (rfcMap (p := p384) (-3) b384 (-12) (beNat ((xmdSha384 msg dst 144).take 72)))
    (rfcMap (p := p384) (-3) b384 (-12) (beNat ((xmdSha384 msg dst 144).drop 72)))

/-- SEC 1's compressed encoding of the affine point `(x, y)`: the parity of y
plus 2, then x's 48 big-endian bytes. -/
def compress (xy : Nat × Nat) : List U8 := byte (2 + xy.2 % 2) :: (leBytesOf 48 xy.1).reverse

/-- SEC 1's decompression: a tag of 2 or 3, then the 48 big-endian bytes of an
x below p whose x³ - 3x + b is a square, and the square root of the tag's
parity. p is 3 mod 4, so the root is the right side to the (p + 1)/4 if it has
one. -/
noncomputable def decompress : List U8 → Option C
  | [] => none
  | tag :: xs =>
    if xs.length = 48 ∧ (tag.val = 2 ∨ tag.val = 3) ∧ beNat xs < p384 then
      let x : ZMod p384 := beNat xs
      let rhs := x ^ 3 - 3 * x + b384
      let y := rhs ^ ((p384 + 1) / 4)
      if y ^ 2 = rhs then some (toM (some (x.val, (if y.val % 2 = tag.val % 2 then y else -y).val)))
      else none
    else none

/-- RFC 9497 section 4.4's P384-SHA384. -/
noncomputable def p384Sha384 : Suite where
  E := C
  identifier := [80#u8, 51#u8, 56#u8, 52#u8, 45#u8, 83#u8, 72#u8, 65#u8, 51#u8, 56#u8, 52#u8]
  order := n384
  isIdentity P := P = 0
  generator := toM p384G
  serialize P := compress ((nist.fromM P).getD (0, 0))
  deserialize := decompress
  serializeScalar n := (leBytesOf 48 n).reverse
  deserializeScalar b := if b.length = 48 ∧ beNat b < n384 then some (beNat b) else none
  hash := sha384
  hashToGroup msg dst := toM (hashToCurve msg dst)
  hashToScalar msg dst := beNat (xmdSha384 msg dst 72) % n384

/-- `hash_to_curve`'s sum is a point of Mathlib's group, so `toM` keeps it. -/
theorem fromM_hashToGroup (msg dst : List U8) :
    nist.fromM (p384Sha384.hashToGroup msg dst) = hashToCurve msg dst := by
  obtain ⟨X1, h1⟩ := nist.exists_fromM b384_ne_two.1 b384_ne_two.2
    (rfcMap_onCurve (beNat ((xmdSha384 msg dst 144).take 72)))
  obtain ⟨X2, h2⟩ := nist.exists_fromM b384_ne_two.1 b384_ne_two.2
    (rfcMap_onCurve (beNat ((xmdSha384 msg dst 144).drop 72)))
  have hc : hashToCurve msg dst = nist.fromM (X1 + X2) := by
    rw [hashToCurve, ← h1, ← h2, nist.fromM_add]
  show nist.fromM (toM (hashToCurve msg dst)) = _
  rw [hc, toM_fromM]

/-- Every element but zero has the group's prime order. -/
theorem addOrderOf_C {X : C} (hX : X ≠ 0) : addOrderOf X = n384 := by
  obtain ⟨G, -, hG0, hn⟩ := p384_fromM_G
  haveI : Fact n384.Prime := ⟨n384_prime⟩
  exact nist.addOrderOf_eq p384_noRoot (by simp [p384, n384]) hG0 hn hX

theorem nsmul_ne_zero {X : C} (hX : X ≠ 0) (k : Nat) (hk : k % n384 ≠ 0) : k • X ≠ 0 := by
  intro h
  apply hk
  have := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
  rw [addOrderOf_C hX] at this
  exact Nat.mod_eq_zero_of_dvd this

theorem generator_ne : p384Sha384.generator ≠ 0 := by
  intro h
  have h1 : nist.fromM (toM p384G) = p384G := fromM_toM p384OnCurve_G
  have h2 : toM p384G = (0 : C) := h
  have h0 : nist.fromM (0 : C) = none := rfl
  rw [h2, h0] at h1
  simp [p384G] at h1

/-- An affine point holds `X`: its coordinates in Montgomery form, each below
p, are `X`'s, or (0, 0) for zero. -/
def ERep (X : C) (e : mid.p384.Point) : Prop :=
  (pairNat6 e.xy.val).1 < p384 ∧ (pairNat6 e.xy.val).2 < p384 ∧
    (p384RInv * (pairNat6 e.xy.val).1 % p384, p384RInv * (pairNat6 e.xy.val).2 % p384) =
      (nist.fromM X).getD (0, 0)

/-- A scalar holds its number, below the order. -/
def SRep (n : Nat) (s : mid.p384.Scalar) : Prop := scNat s = n ∧ n < n384

abbrev G := high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint

theorem erep_represents {X : C} {e : mid.p384.Point} (h : ERep X e) (hX : X ≠ 0) :
    p384Represents2 (nist.fromM X) (pairNat6 e.xy.val) := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases hf : nist.fromM X with _ | ⟨x, y⟩
  · exact absurd (nist.eq_zero_of_fromM hf) hX
  · rw [hf] at h3
    exact ⟨h1, h2, by simpa using congrArg some h3⟩

/-! ## Bytes -/

theorem beNat_leBytesOf (k n : Nat) : beNat (leBytesOf k n).reverse = n % 256 ^ k := by
  rw [beNat, List.reverse_reverse, Edwards25519.leNat_leBytesOf]

theorem leBytesOf_beNat {l : List U8} (hl : l.length = 48) : (leBytesOf 48 (beNat l)).reverse = l := by
  rw [beNat, ← hl, ← List.length_reverse, leBytesOf_leNat, List.reverse_reverse]

/-! ## Scalars -/

theorem is_zero (n : Nat) (s : mid.p384.Scalar) (hs : SRep n s) :
    G.is_zero s ⦃ b => b = decide (n = 0) ⦄ := by
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.is_zero
  apply WP.spec_mono (is_zero_spec s)
  intro b hb
  rw [← hs.1]
  cases b <;> simp_all

theorem invert (n : Nat) (s : mid.p384.Scalar) (hs : SRep n s) (hn : n ≠ 0) :
    G.invert s ⦃ t => SRep (p384Sha384.inverse n) t ⦄ := by
  obtain ⟨rfl, hlt⟩ := hs
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.invert
  apply WP.spec_mono (scalar_inv_spec s (Nat.pos_of_ne_zero hn) hlt)
  rintro t ⟨htl, hinv⟩
  have hfact : Fact n384.Prime := ⟨n384_prime⟩
  refine ⟨?_, ?_⟩
  swap
  · show ((scNat s : ZMod n384)⁻¹).val < n384
    exact ZMod.val_lt _
  show scNat t = ((scNat s : ZMod n384)⁻¹).val
  have hs0 : (scNat s : ZMod n384) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hd => hn (Nat.eq_zero_of_dvd_of_lt hd hlt)
  have heq : (scNat s : ZMod n384) * scNat t = 1 := by
    have := congrArg (fun k : Nat => (k : ZMod n384)) hinv
    simpa using this
  rw [← eq_inv_of_mul_eq_one_right heq, ZMod.val_natCast, Nat.mod_eq_of_lt htl]

theorem mul_add (h : Runs) (a b c : Nat) (sa sb sc : mid.p384.Scalar) (ha : SRep a sa) (hb : SRep b sb)
    (hc : SRep c sc) : G.mul_add sa sb sc ⦃ t => SRep ((a * b + c) % p384Sha384.order) t ⦄ := by
  obtain ⟨rfl, ha⟩ := ha
  obtain ⟨rfl, hb⟩ := hb
  obtain ⟨rfl, hc⟩ := hc
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.mul_add mid.p384.Scalar.mul_add
  step with scalar_as_mont_spec sa ha as ⟨x, hx⟩
  step with scalar_as_mont_spec sb hb as ⟨y, hy⟩
  step with scalar_mont_mul_spec x y (by rw [hx]; exact Nat.mod_lt _ n384_pos)
    (by rw [hy]; exact Nat.mod_lt _ n384_pos) as ⟨z, hz⟩
  step with scalar_demont_spec z as ⟨w, hw⟩
  step with scalar_add_spec w sc (by rw [hw]; exact Nat.mod_lt _ n384_pos) hc as ⟨t, ht⟩
  refine ⟨?_, Nat.mod_lt _ n384_pos⟩
  show scNat t = (scNat sa * scNat sb + scNat sc) % n384
  rw [ht, hw, hz, hx, hy]
  have hr := n384RInv_spec
  apply (ZMod.natCast_eq_natCast_iff' _ _ n384).mp
  push_cast [ZMod.natCast_mod]
  have hR : ((n384RInv : Nat) : ZMod n384) * ((2 ^ 384 : Nat) : ZMod n384) = 1 := by
    have := congrArg (fun k : Nat => (k : ZMod n384)) hr
    simp only [Nat.cast_mul, ZMod.natCast_mod] at this
    rw [mul_comm]
    simpa [show (1 % n384 : Nat) = 1 from Nat.mod_eq_of_lt (by unfold n384; decide)] using this
  push_cast at hR
  linear_combination (scNat sa * scNat sb : ZMod n384) * (1 + (n384RInv : ZMod n384) * 2 ^ 384) * hR

theorem zeros6 : wordsNat (Std.Array.repeat 6#usize 0#u64).val = 0 := by
  simp [wordsNat, Std.Array.repeat, Nat.ofDigits]

theorem neg (n : Nat) (s : mid.p384.Scalar) (hs : SRep n s) :
    G.neg s ⦃ t => SRep ((n384 - n) % n384) t ⦄ := by
  obtain ⟨rfl, h2⟩ := hs
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.neg mid.p384.Scalar.neg
    mid.p384.Scalar.Insts.CoreDefaultDefault.default core.default.DefaultArray.default
  simp only [Array.to_slice_mut, lift, bind_ok]
  step with bignum_modsub_spec (Std.Array.repeat 6#usize core.default.DefaultU64.default).to_slice
    (Std.Array.repeat 6#usize 0#u64).to_slice
    s.to_slice mid.p384.CURVE_ORDER.to_slice (by simp) (by simp) (by simp)
    (by simp only [Array.val_to_slice, zeros6, CURVE_ORDER_val]; exact n384_pos)
    (by simp only [Array.val_to_slice, CURVE_ORDER_val]; exact h2) as ⟨r, hl, hr⟩
  simp only [Array.val_to_slice, zeros6, CURVE_ORDER_val] at hr
  refine ⟨?_, Nat.mod_lt _ n384_pos⟩
  have hv : ∀ a : Std.Array U64 6#usize, (Std.Array.from_slice a r).val = r.val := by
    intro a
    simp [Std.Array.from_slice, hl]
  rw [scNat, hv]
  have key : ((0 : Int) - scNat s) % (n384 : Int) = (((n384 - scNat s) % n384 : Nat) : Int) := by
    rw [Int.natCast_mod, Nat.cast_sub h2.le, show ((n384 : Int) - scNat s) = (0 - scNat s) + n384 by ring,
      Int.add_emod_right]
  rw [Nat.cast_zero, key] at hr
  exact_mod_cast hr

theorem from_bytes_below_n (a : Std.Array U8 48#usize) :
    mid.p384.Scalar.from_bytes_below_n a ⦃ o =>
      if beNat a.val < n384 then ∃ s, o = some s ∧ scNat s = beNat a.val else o = none ⦄ := by
  unfold mid.p384.Scalar.from_bytes_below_n
  step with be_to_u64x6_spec a as ⟨w, hw⟩
  step with reduce_mod_n_spec w as ⟨s, hs⟩
  step with private_eq_spec s w as ⟨b, hb⟩
  subst hb
  simp only [low.ct.into_public, bind_ok, core.bool.Bool.then_some]
  by_cases hlt : beNat a.val < n384
  · have he : wordsNat s.val = wordsNat w.val := by rw [hs, hw, Nat.mod_eq_of_lt hlt]
    simp [he, hlt, hw]
  · have he : wordsNat s.val ≠ wordsNat w.val := by
      rw [hs, hw]
      intro h
      exact hlt (h ▸ Nat.mod_lt _ n384_pos)
    simp [he, hlt]

theorem scalar_from_bytes (b : Slice U8) :
    G.scalar_from_bytes b ⦃ o =>
      match p384Sha384.deserializeScalar b.val with
      | some n => ∃ s, o = some s ∧ SRep n s
      | none => o = none ⦄ := by
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.scalar_from_bytes
  step with try_from_shared_spec 48#usize b as ⟨r, hr⟩
  by_cases hl : b.length = 48
  · simp only [hl, ↓reduceIte] at hr
    obtain ⟨a, rfl, ha⟩ := hr
    simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    apply WP.spec_mono (from_bytes_below_n a)
    intro o ho
    have hbl : b.val.length = 48 := hl
    rw [ha] at ho
    by_cases hlt : beNat b.val < n384
    · simp only [hlt, ↓reduceIte] at ho
      obtain ⟨s, rfl, hs⟩ := ho
      simp only [p384Sha384, hbl, hlt, and_self, ↓reduceIte]
      exact ⟨s, rfl, hs, hlt⟩
    · simp only [hlt, ↓reduceIte] at ho
      simp [p384Sha384, hlt, ho]
  · simp only [hl, ↓reduceIte] at hr
    obtain ⟨e, rfl⟩ := hr
    have hbl : ¬b.val.length = 48 := hl
    simp [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, p384Sha384, hbl]

theorem scalar_to_bytes (n : Nat) (s : mid.p384.Scalar) (out : Slice U8) (hs : SRep n s)
    (hl : out.length = 48) :
    G.scalar_to_bytes s out ⦃ o => o.val = p384Sha384.serializeScalar n ⦄ := by
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.scalar_to_bytes
    mid.p384.Scalar.as_bytes
  step with u64x6_to_be_spec s as ⟨a, ha⟩
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ out a.to_slice (by simp [hl]) as ⟨o, ho⟩
  rw [ho, Array.val_to_slice, ← hs.1]
  change a.val = (leBytesOf 48 (wordsNat s.val)).reverse
  have hal : a.val.length = 48 := a.property
  rw [← ha, leBytesOf_beNat hal]

/-! ## Field elements -/

private theorem low_bit (n : ℕ) :
    UScalar.cast .U8 ((⟨BitVec.ofNat 64 n⟩ : U64) &&& 1#u64) = (⟨BitVec.ofNat 8 (n % 2)⟩ : U8) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalar.val_and]
  change ((n % 2^64 &&& 1) % 256) = n % 2 % 256
  rw [show (1 : ℕ) = 2^1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem limb0 (n : Nat) :
    Std.Array.index_usize (limbArray 6#usize n) 0#usize = ok (⟨BitVec.ofNat 64 n⟩ : U64) := by rfl

theorem tag_byte (n : Nat) : (2#u8 ||| (⟨BitVec.ofNat 8 (n % 2)⟩ : U8)) = byte (2 + n % 2) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

/-- A field element below p is `repr` of the number its Montgomery form
decodes to. -/
theorem rinv_R : (p384RInv : ZMod p384) * Swu.R = 1 := by
  rw [mul_comm]
  exact_mod_cast rinv_cast

theorem fe_repr (fe : mid.p384.FieldElement) (hfe : feNat fe < p384) :
    fe = Swu.repr ((p384RInv * feNat fe % p384 : Nat) : ZMod p384) := by
  apply eq_limbArray
  rw [ZMod.natCast_mod]
  push_cast
  rw [mul_assoc, mul_comm (p384RInv : ZMod p384), mul_assoc, mul_comm Swu.R, rinv_R, mul_one,
    ZMod.val_natCast, Nat.mod_eq_of_lt hfe]

theorem val_cast_lt {n : Nat} (h : n < p384) : ((n : ZMod p384)).val = n := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-! ## Encoding -/

theorem to_compressed (h : Runs) (X : C) (e : mid.p384.Point) (he : ERep X e) :
    mid.p384.Point.to_compressed e ⦃ a => a.val = compress ((nist.fromM X).getD (0, 0)) ⦄ := by
  obtain ⟨hX, hY, hxy⟩ := he
  generalize hP : (nist.fromM X).getD (0, 0) = P at hxy ⊢
  obtain ⟨x, y⟩ := P
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨hx, hy⟩ := hxy
  have hxp : x < p384 := hx ▸ Nat.mod_lt _ P384.p384_pos
  have hyp : y < p384 := hy ▸ Nat.mod_lt _ P384.p384_pos
  unfold mid.p384.Point.to_compressed
  step with point_y_spec e as ⟨fy, hfy⟩
  rw [fe_repr fy (hfy ▸ hY), hfy, hy, Swu.demont h]
  simp only [bind_ok]
  rw [limb0]
  simp only [lift, bind_ok, low_bit, val_cast_lt hyp, tag_byte]
  step as ⟨r1, hr1⟩
  step with index_mut_from_spec r1 1#usize (by simp) as ⟨s, back, hs, hback⟩
  step with point_x_spec e as ⟨fx, hfx⟩
  rw [fe_repr fx (hfx ▸ hX), hfx, hx, Swu.demont h]
  simp only [bind_ok]
  step with u64x6_to_be_spec _ as ⟨a, ha⟩
  have hal : a.val.length = 48 := a.property
  step with core.slice.Slice.copy_from_slice.step_spec _ s a.to_slice (by simp [hs, Slice.length, hal])
    as ⟨o, ho⟩
  have hol : o.length = 48 := by simp [Slice.length, ho, hal]
  rw [hback o (by simpa using hol), ho, Array.val_to_slice, hr1]
  rw [val_cast_lt hxp, limbArray_value (k := 6#usize) (lt_trans hxp p384_lt)] at ha
  rw [compress, ← ha, leBytesOf_beNat hal]
  simp [Array.repeat]

/-! ## Decoding -/

theorem a_mont : mid.p384.CURVE_A_MONT = Swu.repr (-3) := by
  apply eq_limbArray
  decide +kernel

theorem b_mont : mid.p384.CURVE_B_MONT = Swu.repr b384 := by
  apply eq_limbArray
  decide +kernel

theorem as_mont_repr (h : Runs) (w : mid.p384.FieldElement) (hw : feNat w < p384) :
    mid.p384.FieldElement.as_mont w = ok (Swu.repr (feNat w : ZMod p384)) := by
  apply result_limbArray
  apply WP.spec_mono (as_mont_spec h w)
  intro r hr
  change feNat r = ((feNat w : ZMod p384) * (2 ^ 384 : ZMod p384)).val
  rw [hr, ← ZMod.val_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]

/-- The square-root candidate is the input to the (p + 1)/4. -/
theorem sqrt_candidate (h : Runs) (a : ZMod p384) :
    mid.p384.FieldElement.mont_sqrt_candidate (Swu.repr a) = ok (Swu.repr (a ^ ((p384 + 1) / 4))) := by
  have mm (m : ℕ) : a ^ m * a = a ^ (m + 1) := (pow_succ a m).symm
  simp only [mid.p384.FieldElement.mont_sqrt_candidate, Swu.sqr_n h, Swu.mul h, bind_ok, ← pow_mul,
    ← pow_add, mm]
  rfl

theorem repr_eq_iff (a b : ZMod p384) : feNat (Swu.repr a) = feNat (Swu.repr b) ↔ a = b := by
  simp only [feNat, Swu.value]
  constructor
  · intro hab
    have h1 := ZMod.val_injective _ hab
    have hR : (Swu.R : ZMod p384) ≠ 0 := by decide +kernel
    exact mul_right_cancel₀ hR h1
  · rintro rfl; rfl

theorem rinv_repr (a : ZMod p384) : p384RInv * feNat (Swu.repr a) % p384 = a.val := by
  rw [feNat, Swu.value, ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id,
    mul_comm a, ← mul_assoc, rinv_R, one_mul]

private theorem flip_val (n : Nat) (tag : U8) :
    (UScalar.cast .U8 (((⟨BitVec.ofNat 64 n⟩ : U64) ^^^ core.convert.num.FromU64U8.from tag) &&& 1#u64)).val =
      (n + tag.val) % 2 := by
  have ht : (core.convert.num.FromU64U8.from tag).val = tag.val := by
    simp only [core.convert.num.FromU64U8.from]
    show (BitVec.setWidth 64 tag.bv).toNat = tag.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (lt_trans tag.bv.isLt (by norm_num))
  rw [UScalar.cast_val_eq, UScalar.val_and, UScalar.val_xor, ht]
  change (((n % 2 ^ 64) ^^^ tag.val) &&& 1) % 256 = (n + tag.val) % 2
  rw [show (1 : ℕ) = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, pow_one, Nat.xor_mod_two_eq]
  omega

/-- What decoding a point returns: a representative of the point that SEC 1
decompression gives, or some error. -/
def Decoded (o : Option C) (r : core.result.Result mid.p384.AffineMontPoint error.Error) : Prop :=
  match o with
  | some P => ∃ e, r = .Ok e ∧ ERep P e
  | none => ∃ err, r = .Err err

/-- `decompress` of a well-formed encoding, with x and the candidate root named. -/
theorem decompress_cons (t : U8) (xs : List U8) (hxl : xs.length = 48) (htag : t.val = 2 ∨ t.val = 3)
    (hlt : beNat xs < p384) (X Y : ZMod p384) (hX : (beNat xs : ZMod p384) = X)
    (hY : (X ^ 3 - 3 * X + b384) ^ ((p384 + 1) / 4) = Y) :
    decompress (t :: xs) = if Y ^ 2 = X ^ 3 - 3 * X + b384 then
      some (toM (some (X.val, (if Y.val % 2 = t.val % 2 then Y else -Y).val))) else none := by
  subst hX hY
  simp only [decompress, hxl, htag, hlt, and_self, ↓reduceIte]

theorem from_x962_compressed_spec (h : Runs) (b : Slice U8) :
    mid.p384.AffineMontPoint.from_x962_compressed b ⦃ r => Decoded (decompress b.val) r ⦄ := by
  unfold mid.p384.AffineMontPoint.from_x962_compressed
  rcases hbv : b.val with _ | ⟨tag, xs⟩
  · have : core.slice.Slice.split_first b = ok none := by
      unfold core.slice.Slice.split_first
      split <;> simp_all
    simp [this, decompress, Decoded, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  obtain ⟨x, hx, hxv⟩ : ∃ x : Slice U8, core.slice.Slice.split_first b = ok (some (tag, x)) ∧ x.val = xs := by
    unfold core.slice.Slice.split_first
    split <;> rename_i h' <;> simp_all
  rw [hx]
  simp only [bind_ok]
  show (match tag with | 2#uscalar => _ | 3#uscalar => _ | _ => _) ⦃ _ ⦄
  split
  rotate_left 2
  · rename_i _ h2 h3
    have hne : ¬(tag.val = 2 ∨ tag.val = 3) := by
      rintro (h' | h')
      · exact h2 (UScalar.eq_of_val_eq (h'.trans rfl))
      · exact h3 (UScalar.eq_of_val_eq (h'.trans rfl))
    simp [Decoded, decompress, hne, core.convert.IntoFrom.into,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]
  all_goals
    first
    | obtain ⟨t, hL⟩ : ∃ t : U8, (2#8#uscalar : U8) = t := ⟨_, rfl⟩
      have htag : t.val = 2 ∨ t.val = 3 := by subst hL; decide
      simp only [hL]
    | obtain ⟨t, hL⟩ : ∃ t : U8, (3#8#uscalar : U8) = t := ⟨_, rfl⟩
      have htag : t.val = 2 ∨ t.val = 3 := by subst hL; decide
      simp only [hL]
  all_goals
    clear hL
    step with be_slice_to_u64x6_spec x as ⟨o1, ho1⟩
    by_cases hl : x.length = 48
    swap
    · simp only [hl, ↓reduceIte] at ho1
      subst ho1
      have hl' : ¬xs.length = 48 := by rw [← hxv]; exact hl
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Decoded, decompress, hl', core.convert.IntoFrom.into,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
    simp only [hl, ↓reduceIte] at ho1
    obtain ⟨w, rfl, hw⟩ := ho1
    have hxl : xs.length = 48 := by rw [← hxv]; exact hl
    rw [hxv] at hw
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with below_p_spec w as ⟨bp, hbp⟩
    rw [hw] at hbp
    by_cases hlt : beNat xs < p384
    swap
    · have : bp = false := by simpa [hlt] using hbp
      subst this
      simp [Decoded, decompress, hlt, core.convert.IntoFrom.into,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
    have : bp = true := by simpa [hlt] using hbp
    subst this
    simp only [↓reduceIte]
    have hwp : feNat w < p384 := by rw [feNat, hw]; exact hlt
    rw [as_mont_repr h w hwp]
    simp only [bind_ok, Swu.sqr h, a_mont, Swu.add, Swu.mul h, b_mont, sqrt_candidate h]
    rw [feNat, hw]
    generalize hX : ((beNat xs : Nat) : ZMod p384) = X
    have hrhs : (X ^ 2 + -3) * X + (b384 : ZMod p384) = X ^ 3 - 3 * X + b384 := by ring
    rw [hrhs]
    generalize hY : (X ^ 3 - 3 * X + (b384 : ZMod p384)) ^ ((p384 + 1) / 4) = Y
    rw [decompress_cons t xs hxl htag hlt X Y hX hY]
    step with fe_public_eq_spec _ _ as ⟨b1, hb1⟩
    rw [repr_eq_iff] at hb1
    by_cases hsq : Y ^ 2 = X ^ 3 - 3 * X + b384
    swap
    · have : b1 = false := by simpa [hsq] using hb1
      subst this
      rw [if_neg hsq]
      simp only [Bool.false_eq_true, ↓reduceIte, error.Error.Insts.CoreConvertFromKeyFormatError.from,
        bind_ok, WP.spec_ok, Decoded]
      exact ⟨_, rfl⟩
    have : b1 = true := by simpa [hsq] using hb1
    subst this
    rw [if_pos hsq]
    simp only [↓reduceIte]
    have hYl : Y.val < p384 := ZMod.val_lt Y
    have hy1 : feNat (limbArray 6#usize Y.val) = Y.val := limbArray_value (lt_trans hYl p384_lt)
    rw [Swu.demont h]
    step with fe_negate_spec _ (by rw [hy1]; exact hYl.le) as ⟨ng, hng⟩
    rw [hy1, ← ZMod.neg_val'] at hng
    simp only [limb0, lift, bind_ok]
    step with fe_select_spec _ _ _ as ⟨y2, hy2⟩
    rw [flip_val] at hy2
    have hys : feNat y2 = (if Y.val % 2 = t.val % 2 then Y else -Y).val := by
      rw [hy2]
      by_cases hp : Y.val % 2 = t.val % 2
      · rw [if_pos (by omega), if_pos hp, hy1]
      · rw [if_neg (by omega), if_neg hp, hng]
    have hsq' : (if Y.val % 2 = t.val % 2 then Y else -Y) ^ 2 = X ^ 3 - 3 * X + b384 := by
      split_ifs <;> simp only [neg_sq, hsq]
    generalize (if Y.val % 2 = t.val % 2 then Y else -Y) = ys at hys hsq' ⊢
    have hon : p384OnCurve (some (X.val, ys.val)) := onCurve_of_eq X ys hsq'
    rw [as_mont_repr h y2 (by rw [hys]; exact ZMod.val_lt _), hys, ZMod.natCast_zmod_val]
    step with from_xy_spec _ _ as ⟨amp, hamp⟩
    refine ⟨amp, rfl, ?_⟩
    rw [ERep, hamp, rinv_repr, rinv_repr, fromM_toM hon]
    exact ⟨by simpa [feNat] using ZMod.val_lt (X * Swu.R),
      by simpa [feNat] using ZMod.val_lt (ys * Swu.R), rfl⟩

theorem from_compressed (h : Runs) (b : Slice U8) (hb : b.length = 49) :
    mid.p384.Point.from_compressed b ⦃ o =>
      match decompress b.val with
      | some P => ∃ e, o = some e ∧ ERep P e
      | none => o = none ⦄ := by
  unfold mid.p384.Point.from_compressed
  step with from_x962_compressed_spec h b as ⟨r, hr⟩
  unfold Decoded at hr
  split at hr
  · obtain ⟨e, rfl, he⟩ := hr
    rename_i P hP
    simp only [hP, WP.spec_ok]
    exact ⟨e, rfl, he⟩
  · obtain ⟨err, rfl⟩ := hr
    rename_i hP
    simp [hP]

/-! ## Group operations -/

/-- The generator, typed as a point of Mathlib's group. -/
noncomputable abbrev gen : C := toM p384G

theorem fromM_gen : nist.fromM gen = p384G := fromM_toM p384OnCurve_G

theorem zpow_fromM (X : C) (z : Int) : p384ZPow (nist.fromM X) z = nist.fromM (z • X) := by
  cases z with
  | ofNat k => simp only [p384ZPow, p384Pow, nist.pow_fromM, Int.ofNat_eq_coe, natCast_zsmul]
  | negSucc k => simp only [p384ZPow, p384Pow, p384Neg, nist.pow_fromM, nist.neg_fromM, negSucc_zsmul]

theorem twin_fromM (X : C) (g p : Nat) :
    twin384 p384G (nist.fromM X) g p = nist.fromM (g • gen + p • X) := by
  rw [twin384, ← fromM_gen, zpow_fromM, zpow_fromM, natCast_zsmul, natCast_zsmul, p384Add, nist.fromM_add]

theorem fromM_ne_none {X : C} (hX : X ≠ 0) : nist.fromM X ≠ none := fun h => hX (nist.eq_zero_of_fromM h)

theorem mul (h : Runs) (X : C) (e : mid.p384.Point) (n : Nat) (s : mid.p384.Scalar) (he : ERep X e)
    (hX : X ≠ 0) (hs : SRep n s) : G.mul e s ⦃ e' => ERep (n • X) e' ⦄ := by
  obtain ⟨rfl, -⟩ := hs
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.mul mid.p384.Point.mul
  step with multiply_spec h s e (nist.fromM X) (nist.onCurve_fromM X) (erep_represents he hX) as ⟨j, hj⟩
  step with as_affine_spec h j _ hj as ⟨a, ha1, ha2, ha3⟩
  simp only [p384Pow] at ha3
  rw [nist.pow_fromM] at ha3
  exact ⟨ha1, ha2, ha3⟩

theorem mul_base (h : Runs) (n : Nat) (s : mid.p384.Scalar) (hs : SRep n s) :
    G.mul_base s ⦃ e => ERep (n • p384Sha384.generator) e ⦄ := by
  obtain ⟨rfl, hn⟩ := hs
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.mul_base mid.p384.Point.mul_base
  step with base_multiply_spec h P384.tabulated s hn as ⟨j, hj⟩
  step with as_affine_spec h j _ hj as ⟨a, ha1, ha2, ha3⟩
  simp only [p384Pow] at ha3
  rw [← fromM_gen, nist.pow_fromM] at ha3
  exact ⟨ha1, ha2, ha3⟩

theorem public_representative (X : C) (e : mid.p384.Point) (enc : Slice U8) (he : ERep X e) :
    G.public_representative e enc ⦃ r => ∃ e', r = .Ok e' ∧ ERep X e' ⦄ := by
  simp [high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.public_representative,
    low.ct.into_public, he]

theorem public_mul_base_add (h : Runs) (g : Nat) (X : C) (e : mid.p384.Point) (p : Nat)
    (sg sp : mid.p384.Scalar) (he : ERep X e) (hX : X ≠ 0) (hg : SRep g sg) (hp : SRep p sp) :
    G.public_mul_base_add sg e sp ⦃ o =>
      (g • gen + p • X = 0 → o = none) ∧
      (¬g • gen + p • X = 0 → ∃ e', o = some e' ∧ ERep (g • gen + p • X) e') ⦄ := by
  obtain ⟨rfl, -⟩ := hg
  obtain ⟨rfl, -⟩ := hp
  have hon := nist.onCurve_fromM X
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.public_mul_base_add
    mid.p384.Point.public_mul_base_add
  step with odd_multiples_spec h e (nist.fromM X) hon (p384_order _ hon (fromM_ne_none hX))
    (erep_represents he hX) as ⟨odd, hodd⟩
  step with twin_multiply_spec h sg sp (nist.fromM X) hon odd hodd none (by simp) as ⟨j, hj⟩
  rw [twin_fromM] at hj
  step with is_infinity_spec j _ hj as ⟨b, hb⟩
  by_cases hz : scNat sg • gen + scNat sp • X = 0
  · have : b = true := by simpa [hz, nist.fromM] using hb
    subst this
    simp [core.bool.Bool.then, hz]
  · have : b = false := by simpa [hz, fromM_ne_none] using hb
    subst this
    simp only [core.bool.Bool.then, Bool.false_eq_true, not_false_eq_true, decide_true,
      ↓reduceIte, mid.p384.Point.public_mul_base_add.closure.Insts.CoreOpsFunctionFnOnceTuplePoint,
      mid.p384.Point.public_mul_base_add.closure.Insts.CoreOpsFunctionFnOnceTuplePoint.call_once,
      Std.bind_assoc_eq, Std.bind_assoc, Std.bind_pure, bind_ok]
    step with as_affine_spec h j _ hj as ⟨a, ha1, ha2, ha3⟩
    exact ⟨fun h0 => absurd h0 hz, fun _ => ⟨a, rfl, ha1, ha2, ha3⟩⟩

theorem foldl_sum (terms : List (C × Nat)) (a : C) :
    terms.foldl (fun M pn => pn.2 • pn.1 + M) a = a + (terms.map fun pn => pn.2 • pn.1).sum := by
  induction terms generalizing a with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; abel

theorem inputs_eq (terms : List (C × Nat)) (xs : List (mid.p384.Point × mid.p384.Scalar))
    (hF : List.Forall₂ (fun (pn : C × Nat) (es : mid.p384.Point × mid.p384.Scalar) =>
      ERep pn.1 es.1 ∧ SRep pn.2 es.2) terms xs) :
    P384Sum.inputs (terms.map (·.1)) xs = (terms.map fun pn => pn.2 • pn.1).sum := by
  induction hF with
  | nil => rfl
  | cons hx _ ih =>
    rename_i pn es _ _
    simp only [P384Sum.inputs, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
    rw [ih, ← hx.2.1, scNat, natCast_zsmul]

theorem public_mul_sum (h : Runs) {T I : Type}
    (ii : core.iter.traits.collect.IntoIterator T (mid.p384.Point × mid.p384.Scalar) I) (t : T) (it : I)
    (hit : ii.into_iter t = ok it) (xs : List (mid.p384.Point × mid.p384.Scalar))
    (hy : rind.publicSum.Yields ii.iteratorInst.next it xs) (terms : List (C × Nat))
    (hF : List.Forall₂ (fun (pn : C × Nat) (es : mid.p384.Point × mid.p384.Scalar) =>
      ERep pn.1 es.1 ∧ SRep pn.2 es.2) terms xs) (hnz : ∀ pn ∈ terms, pn.1 ≠ 0) :
    G.public_mul_sum ii t ⦃ o =>
      (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0 = 0 → o = none) ∧
      (¬terms.foldl (fun M pn => pn.2 • pn.1 + M) 0 = 0 →
        ∃ e, o = some e ∧ ERep (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0) e) ⦄ := by
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.public_mul_sum
  have hl : (terms.map (·.1)).length = xs.length := by simp [hF.length_eq]
  have hX : ∀ n < xs.length, p384Represents2 (nist.fromM (terms.map (·.1))[n]!) (pairNat6 (xs[n]!).1.xy.val) := by
    intro n hn
    have hn' : n < terms.length := hF.length_eq ▸ hn
    have hr := (List.forall₂_iff_get.mp hF).2 n hn' hn
    simp only [List.get_eq_getElem] at hr
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hn', Option.map_some,
      Option.getD_some, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    exact erep_represents hr.1 (hnz _ (List.getElem_mem hn'))
  apply WP.spec_mono (P384Sum.public_mul_sum_spec h ii t it hit xs hy _ hl hX)
  intro r hr
  rw [inputs_eq terms xs hF] at hr
  rw [foldl_sum, zero_add]
  rcases r with _ | a
  · refine ⟨fun _ => rfl, fun hz => absurd hr hz⟩
  · refine ⟨fun hz => ?_, fun hz => ⟨a, rfl, ?_⟩⟩
    · rw [hz] at hr
      exact absurd hr.2.2 (by simp [nist.fromM])
    · obtain ⟨h1, h2, h3⟩ := hr
      refine ⟨h1, h2, ?_⟩
      rw [← h3]
      rfl

/-! ## Hashing -/

/-- `expand_message_xmd` with SHA-384, to either length the p384Sha384 asks for,
under a DST that is not empty. -/
theorem xmd_some (msg dst : List U8) (len : Nat) (hd0 : dst ≠ []) (hlen : len = 144 ∨ len = 72) :
    ∃ b, expand sha384Bytes 128 48 (bv msg) (bv dst) len = some b ∧ xmdSha384 msg dst len = ofBv b := by
  have hv : valid len 48 (bv dst).length :=
    ⟨by omega, by simp [bv, hd0], by rcases hlen with rfl | rfl <;> decide⟩
  cases e : expand sha384Bytes 128 48 (bv msg) (bv dst) len with
  | none => simp [expand, hv] at e
  | some b =>
    refine ⟨b, rfl, ?_⟩
    show ofBv ((expand sha384Bytes 128 48 (bv msg) (bv dst) len).getD []) = _
    rw [e]
    rfl

theorem hash_bounds (msg dst : List Byte) (hm : msg.length ≤ 2 ^ 20) (hd : dst.length ≤ 48) :
    rind.xmd.HashBounds (xmdTraitOps mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd 128#usize 48#usize)
      (2 ^ 64 - 1) msg dst := by
  refine ⟨fun h => absurd h (by omega), ?_⟩
  simp only [xmdTraitOps]
  split <;> simp <;> omega

theorem hash_to_group (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (msg dst : Slice U8) (hm : msg.length ≤ 65535) (hd0 : 0 < dst.length) (hd : dst.length ≤ 48) :
    G.hash_to_group msg dst ⦃ r =>
      (p384Sha384.hashToGroup msg.val dst.val = 0 → r = .Err (.KeyRejected .SmallOrder)) ∧
      (¬p384Sha384.hashToGroup msg.val dst.val = 0 →
        ∃ e, r = .Ok e ∧ ERep (p384Sha384.hashToGroup msg.val dst.val) e) ⦄ := by
  have hne : dst.val ≠ [] := fun he => by simp [Slice.length, he] at hd0
  obtain ⟨b, hb, hx⟩ := xmd_some msg.val dst.val 144 hne (.inl rfl)
  have hf := fromM_hashToGroup msg.val dst.val
  have hcurve : hashToCurve msg.val dst.val = nist.add p384
      (rfcMap (p := p384) (-3) b384 (-12) (beNat ((ofBv b).take 72)))
      (rfcMap (p := p384) (-3) b384 (-12) (beNat ((ofBv b).drop 72))) := by
    rw [hashToCurve, hx]
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.hash_to_group
  step with Swu.hash_to_key h h64 sha msg dst
    (fun _ => hash_bounds _ _ (by simp [bv, Slice.length] at hm ⊢; omega)
      (by simp [bv, Slice.length] at hd ⊢; omega)) as ⟨r, hr⟩
  rw [hb] at hr
  simp only at hr
  rw [← hcurve, ← hf] at hr
  generalize p384Sha384.hashToGroup msg.val dst.val = X at hr ⊢
  rcases hX : nist.fromM X with _ | ⟨x, y⟩
  · rw [hX] at hr
    have hX0 : X = 0 := nist.eq_zero_of_fromM hX
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, hX0]
  · rw [hX] at hr
    obtain ⟨key, rfl, hkey⟩ := hr
    have hX0 : X ≠ 0 := fun h0 => by
      have h0' : nist.fromM X = none := by rw [h0]; rfl
      rw [h0'] at hX
      exact absurd hX (by simp)
    have hon := nist.onCurve_fromM X
    rw [hX] at hon
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.convert.IntoFrom.into,
      mid.p384.Point.Insts.CoreConvertFromPublicKey.from, WP.spec_ok]
    refine ⟨fun h0 => absurd h0 hX0, fun _ => ⟨key.point, rfl, ?_⟩⟩
    have l1 : (Swu.repr (x : ZMod p384)).val.length = 6 := (Swu.repr _).property
    have l2 : (Swu.repr (y : ZMod p384)).val.length = 6 := (Swu.repr _).property
    have hp : pairNat6 key.point.xy.val = (feNat (Swu.repr x), feNat (Swu.repr y)) := by
      simp only [pairNat6, hkey, List.take_left' l1, List.drop_left' l1, List.take_of_length_le l2.le, feNat]
    unfold ERep
    rw [hp, hX, rinv_repr, rinv_repr, val_cast_lt hon.1, val_cast_lt hon.2.1]
    exact ⟨by simpa [feNat] using ZMod.val_lt ((x : ZMod p384) * Swu.R),
      by simpa [feNat] using ZMod.val_lt ((y : ZMod p384) * Swu.R), rfl⟩

theorem hash_to_scalar (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (msg : Slice (Slice U8)) (dst : Slice U8) (hm : (msg.val.map (·.val)).flatten.length ≤ 2 ^ 20)
    (hd0 : 0 < dst.length) (hd : dst.length ≤ 48) :
    G.hash_to_scalar msg dst ⦃ r =>
      ∃ s, r = .Ok s ∧ SRep (p384Sha384.hashToScalar (msg.val.map (·.val)).flatten dst.val) s ⦄ := by
  have hne : dst.val ≠ [] := fun he => by simp [Slice.length, he] at hd0
  have hflat : (xmdParts msg).flatten = bv (msg.val.map (·.val)).flatten := by
    simp only [xmdParts, bv, List.map_flatten, List.map_map]
    rfl
  obtain ⟨b, hb, hx⟩ := xmd_some (msg.val.map (·.val)).flatten dst.val 72 hne (.inr rfl)
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.hash_to_scalar
  apply WP.spec_mono (P384.hash_to_scalar h h64 sha msg dst
    (fun _ => hash_bounds _ _ (by rw [hflat, bv, List.length_map]; exact hm)
      (by simp [bv, Slice.length] at hd ⊢; omega)))
  intro r hr
  rw [hflat, hb] at hr
  obtain ⟨s, rfl, hs⟩ := hr
  refine ⟨s, rfl, ?_, Nat.mod_lt _ n384_pos⟩
  show scNat s = beNat (xmdSha384 _ dst.val 72) % n384
  rw [hx, hs]

/-- `finish_into` writes the digest at the front of the buffer. -/
theorem finish_prefix (c : mid.sha2.Sha384Context) (buf : Std.Array U8 64#usize) (d : Std.Array U8 48#usize)
    (done : mid.sha2.Sha384Context.finish c = ok d) :
    mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd.finish_into c buf ⦃ w => w.val.take 48 = d.val ⦄ := by
  unfold mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd.finish_into
  have output : mid.sha2.Sha384Context.Insts.RindMidHash_to_curveXmd.OUTPUT = 48#usize := by decide +kernel
  rw [output]
  step as ⟨part, restore, hs, hl, back⟩
  simp only [done, bind_ok, lift]
  step as ⟨copied, hc⟩
  rw [back, hc, Array.val_to_slice]
  have h := take_setSlice! buf.val d.val 0 (by simp)
  simpa using h

theorem sha384_finish (sha : RunsSha512) (c : mid.sha2.Sha384Context) (m : List U8)
    (hc : Hashed sha384Iv c.inner m) :
    mid.sha2.Sha384Context.finish c ⦃ d => d.val = sha384 m ⦄ := by
  unfold mid.sha2.Sha384Context.finish
  step with context_finish_spec sha _ c.inner m hc as ⟨d, hd⟩
  step with sha384_truncate_spec d as ⟨t, ht⟩
  rw [ht, hd]
  rfl

/-! ## The contract -/

theorem deserialize_serialize (b : List U8) (P : C) (hd : p384Sha384.deserialize b = some P) :
    p384Sha384.serialize P = b ∧ ¬P = 0 := by
  change decompress b = some P at hd
  rcases b with _ | ⟨tag, xs⟩
  · simp [decompress] at hd
  simp only [decompress] at hd
  by_cases hc : xs.length = 48 ∧ (tag.val = 2 ∨ tag.val = 3) ∧ beNat xs < p384
  swap
  · rw [if_neg hc] at hd; exact absurd hd (by simp)
  rw [if_pos hc] at hd
  obtain ⟨hl, htag, hlt⟩ := hc
  generalize hX : ((beNat xs : Nat) : ZMod p384) = x at hd
  generalize hy : (x ^ 3 - 3 * x + b384) ^ ((p384 + 1) / 4) = y at hd
  by_cases hsq : y ^ 2 = x ^ 3 - 3 * x + b384
  swap
  · rw [if_neg hsq] at hd; exact absurd hd (by simp)
  rw [if_pos hsq, Option.some.injEq] at hd
  subst hd
  have hy0 : y ≠ 0 := by
    intro h0
    exact nist.no_root p384_noRoot x (by rw [← hsq, h0]; ring)
  have hpar : (if y.val % 2 = tag.val % 2 then y else -y).val % 2 = tag.val % 2 := by
    split_ifs with hp
    · exact hp
    · have hv : (-y).val = p384 - y.val := by rw [ZMod.neg_val, if_neg hy0]
      have hyl := ZMod.val_lt y
      have hodd : p384 % 2 = 1 := by decide
      rw [hv]
      omega
  have hsq' : (if y.val % 2 = tag.val % 2 then y else -y) ^ 2 = x ^ 3 - 3 * x + b384 := by
    split_ifs <;> simp only [neg_sq, hsq]
  generalize (if y.val % 2 = tag.val % 2 then y else -y) = ys at hpar hsq' ⊢
  have hf := fromM_toM (onCurve_of_eq x ys hsq')
  refine ⟨?_, fun h0 => by rw [h0] at hf; simp [nist.fromM] at hf⟩
  show compress ((nist.fromM (toM _)).getD (0, 0)) = _
  rw [hf, Option.getD_some, compress, ← hX, val_cast_lt hlt, leBytesOf_beNat hl, hpar]
  congr 1
  apply UScalar.eq_of_val_eq
  rcases htag with h' | h' <;> rw [h'] <;> decide

theorem deserializeScalar_serialize (b : List U8) (n : Nat) (hd : p384Sha384.deserializeScalar b = some n) :
    p384Sha384.serializeScalar n = b := by
  change (if b.length = 48 ∧ beNat b < n384 then some (beNat b) else none) = some n at hd
  split_ifs at hd with hl
  rw [Option.some.injEq] at hd
  subst hd
  exact leBytesOf_beNat hl.1

theorem serializeScalar_inj (a b : Nat) (ha : a < n384) (hb : b < n384)
    (hab : p384Sha384.serializeScalar a = p384Sha384.serializeScalar b) : a = b := by
  have h := congrArg beNat hab
  change beNat (leBytesOf 48 a).reverse = beNat (leBytesOf 48 b).reverse at h
  have hn : n384 < 256 ^ 48 := by decide
  rwa [beNat_leBytesOf, beNat_leBytesOf, Nat.mod_eq_of_lt (ha.trans hn), Nat.mod_eq_of_lt (hb.trans hn)] at h

theorem element_from_bytes (h : Runs) (b : Slice U8) (hb : b.length = 49) :
    G.element_from_bytes b ⦃ o =>
      match p384Sha384.deserialize b.val with
      | some P => ∃ e, o = some e ∧ ERep P e
      | none => o = none ⦄ := by
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.element_from_bytes
  exact from_compressed h b hb

theorem element_to_bytes (h : Runs) (X : C) (e : mid.p384.Point) (out : Slice U8) (he : ERep X e)
    (hl : out.length = 49) :
    G.element_to_bytes e out ⦃ o => o.val = p384Sha384.serialize X ⦄ := by
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.element_to_bytes
  step with to_compressed h X e he as ⟨a, ha⟩
  simp only [lift, bind_ok]
  step with core.slice.Slice.copy_from_slice.step_spec _ out a.to_slice (by simp [hl]) as ⟨o, ho⟩
  rw [ho, Array.val_to_slice, ha]
  rfl

theorem elementLen_ok : G.ELEMENT_LEN = ok 49#usize := by
  dsimp only [G]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.ELEMENT_LEN
    mid.p384.Point.COMPRESSED_BYTES
  simp only [mid.p384.FieldElement.BYTES]
  have hs := @UScalar.add_spec _ 1#usize 48#usize (by scalar_tac)
  cases e : (1#usize + 48#usize) with
  | ret z =>
    rw [e, WP.spec_ok] at hs
    exact congrArg ok (UScalar.eq_of_val_eq (by simpa using hs))
  | vis _ _ | div => rw [e] at hs; simp at hs

noncomputable def lawful (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512) :
    Oprf.Lawful G p384Sha384 where
  Rep := ERep
  ScRep := SRep
  nameBytes := high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.NAME
  name_ok := rfl
  name_val := by
    unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.NAME
    rfl
  name_len := by
    unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.NAME
    simp [Slice.length]
  elementLen := 49#usize
  elementLen_ok := elementLen_ok
  elementLen_le := by decide
  elementLen_pos := by decide
  zerosAreIdentity := false
  zeros_ok := by with_unfolding_all rfl
  scalarLen := 48#usize
  scalarLen_ok := by with_unfolding_all rfl
  scalarLen_le := by decide
  serialize_len := fun P => by simp [p384Sha384, compress, length_leBytesOf]
  serializeScalar_len := fun n => by simp [p384Sha384, length_leBytesOf]
  deserialize_serialize := deserialize_serialize
  deserializeScalar_serialize := deserializeScalar_serialize
  serializeScalar_inj := serializeScalar_inj
  outputLen := 48#usize
  output_ok := by with_unfolding_all rfl
  output_le := by decide
  hash_len := fun m => by
    show (sha384 m).length = 48
    simp [sha384, sha512Words_length sha384Iv rfl]
  Absorbed := fun m c => Hashed sha384Iv c.inner m
  new := by
    show mid.sha2.Sha384Context.new ⦃ c => Hashed sha384Iv c.inner [] ⦄
    simpa only [high.hash.Sha384Context.Insts.RindHighDigestVariant.NEW, Std.bind_pure] using
      sha384_variant_new
  update := fun m c b hc hl => by
    show mid.sha2.Sha384Context.update c b ⦃ c' => Hashed sha384Iv c'.inner (m ++ b.val) ⦄
    unfold mid.sha2.Sha384Context.update
    step with context_update_spec sha _ c.inner m b hc (by omega) as ⟨c', hc'⟩
    exact hc'
  finish_into := fun m c buf hc _ => by
    have hs := sha384_finish sha c m hc
    cases e : mid.sha2.Sha384Context.finish c with
    | ret d =>
      rw [e, WP.spec_ok] at hs
      apply WP.spec_mono (finish_prefix c buf d e)
      intro w hw
      show List.take 48 w.val = sha384 m
      rw [hw, hs]
    | vis _ _ | div => simp [e] at hs
  clone := fun c => rfl
  hash_to_group := fun msg dst hm hd0 hd => hash_to_group h h64 sha msg dst hm hd0 hd
  hash_to_scalar := fun msg dst hm hd0 hd => hash_to_scalar h h64 sha msg dst hm hd0 hd
  scRep_lt := fun _ _ hs => hs.2
  hashToGroup_nsmul n _ _ hX hn := nsmul_ne_zero hX n hn
  generator_nsmul n hn := nsmul_ne_zero generator_ne n hn
  is_zero := is_zero
  invert := invert
  neg := neg
  mul_add := mul_add h
  scalar_from_bytes := fun b => by
    apply WP.spec_mono (scalar_from_bytes b)
    intro o
    cases p384Sha384.deserializeScalar b.val <;> exact id
  scalar_to_bytes := fun n s out hs hl => scalar_to_bytes n s out hs (by simpa using hl)
  element_from_bytes := fun b hb => by
    apply WP.spec_mono (element_from_bytes h b (by simpa using hb))
    intro o
    cases p384Sha384.deserialize b.val <;> exact id
  element_to_bytes := fun P e out he hl => element_to_bytes h P e out he (by simpa using hl)
  public_representative := fun P e enc he _ _ => public_representative P e enc he
  mul := mul h
  mul_base := mul_base h
  public_mul_base_add := public_mul_base_add h
  public_mul_sum := public_mul_sum h

/-! ## The OPRF's public API in P384-SHA384 -/

/-- A server key holds the private key `n` of P384-SHA384. -/
def KeyHolds (key : high.oprf.ServerKey) (n : Nat) : Prop :=
  ∃ k, key = .P384 k ∧ SRep n k.k

/-- A client's blind holds the scalar `b`, not zero, and has hashed the
input's length and the input, in P384-SHA384. -/
def BlindHolds (blind : high.oprf.Blind) (input : List U8) (b : Nat) : Prop :=
  ∃ cs, blind = .P384 cs ∧ SRep b cs.blind ∧ b ≠ 0 ∧ Hashed sha384Iv cs.hash.inner (framed input) ∧
    input.length ≤ 65534

/-- `ServerKey::derive`: `DeriveKeyPair(seed, info)`'s private key. -/
theorem server_derive (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (suite : high.oprf.Suite)
    (hs : suite.id = .P384Sha384) (seed info : Slice U8) (hseed : seed.length ≤ 2 ^ 19) :
    high.oprf.ServerKey.derive suite seed info ⦃ r =>
      if info.length ≤ 65534 then
        match p384Sha384.deriveKeyPair (Oprf.modeByte .Oprf) seed.val info.val with
        | none => r = .Err (.KeyRejected .ScalarOutOfRange)
        | some n => ∃ key, r = .Ok key ∧ KeyHolds key n
      else r = .Err .WrongLength ⦄ := by
  unfold high.oprf.ServerKey.derive
  step with new_secret_spec h
  simp only [hs]
  step with Oprf.derive_scalar_spec (lawful h h64 sha) .Oprf seed info hseed as ⟨r, hr⟩
  by_cases hi : info.length ≤ 65534
  · simp only [hi, ↓reduceIte] at hr ⊢
    revert hr
    cases p384Sha384.deriveKeyPair (Oprf.modeByte .Oprf) seed.val info.val with
    | none =>
      intro hr
      subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    | some n =>
      rintro ⟨sc, rfl, hk⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.convert.IntoFrom.into,
        high.oprf.KeyInner.Insts.CoreConvertFromKeyP384Sha384ContextScalarPoint.from, WP.spec_ok]
      exact ⟨_, rfl, { k := sc }, rfl, hk⟩
  · simp only [hi, ↓reduceIte] at hr ⊢
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- `ServerKey::blind_evaluate`: `BlindEvaluate(skS, blindedElement)`. -/
theorem server_blind_evaluate (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (key : high.oprf.ServerKey) (n : Nat)
    (hk : KeyHolds key n) (blinded : Slice U8) :
    high.oprf.ServerKey.blind_evaluate key blinded ⦃ r =>
      if blinded.length = 49 then
        match p384Sha384.blindEvaluate n blinded.val with
        | some Z => ∃ ev, r = .Ok ev ∧ Oprf.Holds ev (p384Sha384.serialize Z)
        | none => ∃ kfe, r = .Err (.KeyRejected kfe)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  obtain ⟨k, rfl, hk⟩ := hk
  unfold high.oprf.ServerKey.blind_evaluate
  step with new_secret_spec h
  apply WP.spec_mono (Oprf.evaluate_element_spec (lawful h h64 sha) k n hk blinded)
  intro r
  show (if blinded.length = 49 then _ else _) → _
  split
  · cases p384Sha384.blindEvaluate n blinded.val <;> exact id
  · exact id

/-- `ServerKey::evaluate`: `Evaluate(skS, input)`. -/
theorem server_evaluate (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (key : high.oprf.ServerKey) (n : Nat)
    (hk : KeyHolds key n) (input : Slice U8) :
    high.oprf.ServerKey.evaluate key input ⦃ r =>
      if input.length ≤ 65534 then
        match p384Sha384.evaluate (Oprf.modeByte .Oprf) n input.val with
        | some out => ∃ o, r = .Ok o ∧ Oprf.Holds o out
        | none => r = .Err (.KeyRejected .SmallOrder)
      else r = .Err .WrongLength ⦄ := by
  obtain ⟨k, rfl, hk⟩ := hk
  unfold high.oprf.ServerKey.evaluate high.oprf.Key.evaluate
  step with new_secret_spec h
  apply WP.spec_mono (Oprf.evaluate_spec (lawful h h64 sha) .Oprf k.k n hk input)
  intro r
  split
  · cases p384Sha384.evaluate (Oprf.modeByte .Oprf) n input.val <;> exact id
  · exact id

/-- `Blind::finalize`: `Finalize(input, blind, evaluatedElement)`. -/
theorem blind_finalize (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (blind : high.oprf.Blind) (input : List U8) (b : Nat)
    (hb : BlindHolds blind input b) (evaluated : Slice U8) :
    high.oprf.Blind.finalize blind evaluated ⦃ r =>
      if evaluated.length = 49 then
        match p384Sha384.deserialize evaluated.val with
        | some Z => ∃ o, r = .Ok o ∧ Oprf.Holds o (p384Sha384.finalize input b Z)
        | none => ∃ kfe, r = .Err (.KeyRejected kfe)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  obtain ⟨cs, rfl, hsr, hb0, ha, hin⟩ := hb
  unfold high.oprf.Blind.finalize
  step with new_secret_spec h
  apply WP.spec_mono (Oprf.finalize_encoded_spec (lawful h h64 sha) cs input b hsr hb0 ha hin evaluated)
  intro r
  show (if evaluated.length = 49 then _ else _) → _
  split
  · cases p384Sha384.deserialize evaluated.val <;> exact id
  · exact id

/-! ## Random scalars -/

/-- What `Scalar::random` returns: `RngFailed`, or a scalar from 1 to n - 1. -/
def RandomPost (res : core.result.Result mid.p384.Scalar error.Error) : Prop :=
  Oprf.Sampled (fun b => 0 < b ∧ b < n384) (fun b res => ∃ s, res = .Ok s ∧ SRep b s) res

/-- `Scalar::random_from`'s reading of a draw: its buffer's bytes, big-endian. -/
def drawNat (out : Slice U8) : Nat := beNat ((Std.Array.repeat 48#usize 0#u8).from_slice out).val

/-- What `Scalar::random_from` returns with `k` draws left from a source in
state `rng` whose fill of its zeroed buffer is `draw`: the first draw whose
bytes, read big-endian, are from 1 to n - 1, as `Oprf.FirstDraw` says. -/
def RandomFrom {T : Type} (draw : T → core.result.Result Unit error.Error × T × Slice U8) (k : Nat)
    (rng : T) (res : core.result.Result mid.p384.Scalar error.Error) : Prop :=
  Oprf.FirstDraw draw drawNat (fun b => 0 < b ∧ b < n384) (fun b res => ∃ s, res = .Ok s ∧ SRep b s) k rng res

/-- `Scalar::random_from`'s loop, from a source whose fill of its zeroed buffer
is `draw`: each draw is the source's next, so a retry's bytes are fresh. -/
theorem random_from_loop {T : Type} (inst : mid.rng.RandomSource T)
    (draw : T → core.result.Result Unit error.Error × T × Slice U8)
    (hd : ∀ rng, inst.fill rng (Std.Array.repeat 48#usize 0#u8).to_slice = ok (draw rng))
    (it : core.ops.range.Range I32) (hs0 : 0 ≤ it.start.val) (hs64 : it.start.val ≤ 64)
    (he : it.«end».val = 64) (rng : T) :
    mid.p384.Scalar.random_from_loop inst it rng ⦃ res =>
      RandomFrom draw (64 - it.start.val).toNat rng res.1 ⦄ := by
  unfold mid.p384.Scalar.random_from_loop
  apply loop.spec_decr_nat (fun x => (64 - x.1.start.val).toNat)
    (fun x => 0 ≤ x.1.start.val ∧ x.1.start.val ≤ 64 ∧ x.1.«end».val = 64 ∧
      ∀ res, RandomFrom draw (64 - x.1.start.val).toNat x.2 res →
        RandomFrom draw (64 - it.start.val).toNat rng res)
  · rintro ⟨x, rng'⟩ ⟨hs0, hs64, hend, hinv⟩
    dsimp only at hs0 hs64 hend hinv ⊢
    unfold mid.p384.Scalar.random_from_loop.body
    step with OprfRistretto.range_i32_next x hs0 hend as ⟨o, it1, hn1, hn2⟩
    by_cases hlt : x.start.val < 64
    · obtain ⟨hsome, hst, hen⟩ := hn1 hlt
      obtain ⟨i, rfl⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨k, hk⟩ : ∃ k, (64 - x.start.val).toNat = k + 1 := ⟨(64 - x.start.val).toNat - 1, by omega⟩
      rw [hk] at hinv
      simp only
      step with Std.Array.to_slice_mut_spec as ⟨sl, back, hsl, hback⟩
      subst hback
      have hsl' : sl = (Std.Array.repeat 48#usize 0#u8).to_slice :=
        Slice.ext _ _ (by rw [Array.val_to_slice]; exact hsl)
      rw [hsl', hd rng', bind_ok]
      rcases hdr : draw rng' with ⟨r1, rng1, s1⟩
      simp only [RandomFrom, Oprf.FirstDraw, hdr] at hinv
      rcases r1 with _ | e
      · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, low.ct.secret_slice] at hinv ⊢
        step with Std.Array.to_slice_mut_spec as ⟨sl2, back2, hsl2, hback2⟩
        subst hback2
        simp only [lift, bind_ok]
        rw [Oprf.from_slice_self _ sl2 hsl2]
        step with P384.from_bytes_checked_spec _ as ⟨rc, hrc⟩
        rw [show beNat ((Std.Array.repeat 48#usize 0#u8).from_slice s1).to_slice.val = drawNat s1 by
          rw [Array.val_to_slice]; rfl] at hrc
        split_ifs at hrc with hok
        · obtain ⟨sc, rfl, hsc⟩ := hrc
          simp only [low.ct.into_secret, bind_ok, WP.spec_ok]
          apply hinv
          rw [ite_eq_left hok]
          exact ⟨sc, rfl, hsc, hok.2⟩
        · subst hrc
          simp only [WP.spec_ok]
          refine ⟨by omega, by omega, by rw [hen]; exact hend, fun res h => hinv res ?_, by omega⟩
          rw [ite_eq_right hok]
          rwa [show (64 - it1.start.val).toNat = k by omega, RandomFrom] at h
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact hinv _ rfl
    · rw [hn2 hlt]
      simp only [WP.spec_ok]
      apply hinv
      rw [show (64 - x.start.val).toNat = 0 by omega]
      rfl
  · exact ⟨hs0, hs64, he, fun res h => h⟩

/-- `Scalar::random_from`, from a source whose fill of its zeroed buffer is
`draw`. -/
theorem random_from (h : Runs) {T : Type} (inst : mid.rng.RandomSource T)
    (draw : T → core.result.Result Unit error.Error × T × Slice U8)
    (hd : ∀ rng, inst.fill rng (Std.Array.repeat 48#usize 0#u8).to_slice = ok (draw rng)) (rng : T) :
    mid.p384.Scalar.random_from inst rng ⦃ res => RandomFrom draw 64 rng res.1 ⦄ := by
  unfold mid.p384.Scalar.random_from
  step with new_secret_spec h
  simpa using random_from_loop inst draw hd { start := 0#i32, «end» := 64#i32 } (by simp) (by simp)
    (by simp) rng

/-- `Scalar::random`, when the system source returns. The translation's
source gives the same draw from every state (`Oprf.system_random_draw`), so
this theorem says nothing of a refused first draw followed by one in range;
`random_from`'s theorem, over any source, covers that. -/
theorem scalar_random (h : Runs) (hfill : ∀ s : Slice U8, ∃ r, getrandom.fill s = ok r) :
    mid.p384.Scalar.random ⦃ res => RandomPost res ⦄ := by
  obtain ⟨d, hd, herr⟩ := Oprf.system_random_draw hfill (Std.Array.repeat 48#usize 0#u8).to_slice
  unfold mid.p384.Scalar.random
  step with random_from h mid.rng.SystemRandom.Insts.RindMidRngRandomSource (fun _ => d) hd () as ⟨res, hres⟩
  exact Oprf.FirstDraw.sampled (fun _ => herr) 64 () _ hres

/-- `Blind::new`: `Blind(input)` with the scalar the system source draws, as
`Oprf.Sampled` says. -/
theorem blind_new (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (suite : high.oprf.Suite) (hs : suite.id = .P384Sha384) (input : Slice U8)
    (hfill : ∀ s : Slice U8, ∃ r, getrandom.fill s = ok r) :
    high.oprf.Blind.new suite input ⦃ res =>
      Oprf.Sampled (fun b => 0 < b ∧ b < n384) (fun b res =>
        if input.length ≤ 65534 then
          match p384Sha384.blind (Oprf.modeByte .Oprf) input.val b with
          | some P => ∃ blind blinded, res = core.result.Result.Ok (blind, blinded) ∧
              BlindHolds blind input.val b ∧ Oprf.Holds blinded (p384Sha384.serialize P)
          | none => res = core.result.Result.Err (error.Error.KeyRejected .SmallOrder)
        else res = core.result.Result.Err error.Error.WrongLength) res ⦄ := by
  unfold high.oprf.Blind.new
  step with new_secret_spec h
  simp only [hs]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.random_scalar
  step with scalar_random h hfill as ⟨res1, hres1⟩
  rcases res1 with sc | e
  · refine Oprf.Sampled.ok_spec hres1 fun b hb hsc => ?_
    have hz0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb.1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with Oprf.blind_spec (lawful h h64 sha) .Oprf input sc _ hsc as ⟨r1, hr1⟩
    by_cases hi : input.length ≤ 65534
    · simp only [hi, ↓reduceIte] at hr1 ⊢
      revert hr1
      cases p384Sha384.blind (Oprf.modeByte .Oprf) input.val b with
      | none =>
        intro hr1
        subst hr1
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | some P =>
        rintro ⟨st, e, enc, rfl, -, henc, hbl, hab⟩
        simp only [bind_ok,
          high.oprf.BlindInner.Insts.CoreConvertFromClientStateP384Sha384ContextScalarPoint.from]
        simp only [uncurry_apply_pair, WP.spec_ok]
        exact ⟨_, enc, rfl, ⟨st, rfl, hbl ▸ hsc, hz0, hab, hi⟩, henc⟩
    · simp only [hi, ↓reduceIte] at hr1 ⊢
      subst hr1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [Oprf.Sampled.err_eq hres1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    exact Or.inl rfl

theorem deriveKeyPair_ne_zero {mode : U8} {seed info : List U8} {n : Nat}
    (h : p384Sha384.deriveKeyPair mode seed info = some n) : n ≠ 0 := by
  unfold Suite.deriveKeyPair at h
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hc
  split_ifs at hc with h0
  simp only [Option.some.injEq] at hc
  rw [← hc]
  exact h0

/-- A VOPRF server key holds the private key `n`, not zero, and its public
key `n G`. -/
def VKeyHolds (key : high.oprf.voprf.ServerKey) (n : Nat) : Prop :=
  ∃ k pub, key = { key := .P384 k, «public» := .P384 pub } ∧ SRep n k.k ∧ n ≠ 0 ∧
    ERep (n • p384Sha384.generator) pub.element ∧ Oprf.Holds pub.bytes (p384Sha384.serialize (n • p384Sha384.generator))

/-- A VOPRF public key holds the element `B`, not the identity. -/
def PubHolds (pk : high.oprf.voprf.PublicKey) (B : p384Curve.Point) : Prop :=
  ∃ pub, pk = .P384 pub ∧ ERep B pub.element ∧ Oprf.Holds pub.bytes (p384Sha384.serialize B) ∧
    ¬B = 0

/-- A VOPRF client's blind holds a request's input and blind `b`, not zero,
and its blinded element `C`, not the identity. -/
def VBlindHolds (blind : high.oprf.voprf.Blind) (input : List U8) (b : Nat) (C : p384Curve.Point) :
    Prop :=
  ∃ vs, blind = .P384 vs ∧ SRep b vs.state.blind ∧ b ≠ 0 ∧
    Hashed sha384Iv vs.state.hash.inner (framed input) ∧ input.length ≤ 65534 ∧ ERep C vs.blinded ∧
    Oprf.Holds vs.encoded (p384Sha384.serialize C) ∧ ¬C = 0

theorem server_key_new (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (k : high.oprf.Key high.oprf.P384 mid.sha2.Sha384Context mid.p384.Scalar mid.p384.Point) (n : Nat) (hk : SRep n k.k) (hn : n ≠ 0) :
    high.oprf.voprf.ServerKey.new G
      high.oprf.KeyInner.Insts.CoreConvertFromKeyP384Sha384ContextScalarPoint
      high.oprf.voprf.PublicInner.Insts.CoreConvertFromPublicP384Sha384ContextScalarPoint k ⦃ r =>
      ∃ key, r = .Ok key ∧ VKeyHolds key n ⦄ := by
  unfold high.oprf.voprf.ServerKey.new
  step with Oprf.public_of_spec (lawful h h64 sha) k.k n hk hn as ⟨r, pub, hr, hpe, hpb⟩
  subst hr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
    high.oprf.voprf.PublicInner.Insts.CoreConvertFromPublicP384Sha384ContextScalarPoint.from,
    high.oprf.KeyInner.Insts.CoreConvertFromKeyP384Sha384ContextScalarPoint.from, WP.spec_ok]
  exact ⟨_, rfl, k, pub, rfl, hk, hn, hpe, hpb⟩

/-- VOPRF `ServerKey::derive`: `DeriveKeyPair(seed, info)` in the VOPRF
mode. -/
theorem voprf_server_derive (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (suite : high.oprf.Suite)
    (hs : suite.id = .P384Sha384) (seed info : Slice U8) (hseed : seed.length ≤ 2 ^ 19) :
    high.oprf.voprf.ServerKey.derive suite seed info ⦃ r =>
      if info.length ≤ 65534 then
        match p384Sha384.deriveKeyPair (Oprf.modeByte .Voprf) seed.val info.val with
        | none => r = .Err (.KeyRejected .ScalarOutOfRange)
        | some n => ∃ key, r = .Ok key ∧ VKeyHolds key n
      else r = .Err .WrongLength ⦄ := by
  unfold high.oprf.voprf.ServerKey.derive
  step with new_secret_spec h
  simp only [hs]
  step with Oprf.derive_scalar_spec (lawful h h64 sha) .Voprf seed info hseed as ⟨r, hr⟩
  by_cases hi : info.length ≤ 65534
  · simp only [hi, ↓reduceIte] at hr ⊢
    revert hr
    rcases hd : p384Sha384.deriveKeyPair (Oprf.modeByte .Voprf) seed.val info.val with _ | n
    · intro hr
      subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rintro ⟨sc, rfl, hk⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact server_key_new h h64 sha { k := sc } n hk (deriveKeyPair_ne_zero hd)
  · simp only [hi, ↓reduceIte] at hr ⊢
    subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- VOPRF `ServerKey::blind_evaluate`: `BlindEvaluate` over the batch of
encoded blinded elements, with the nonce the system source draws, as
`Oprf.Sampled` says. -/
theorem voprf_server_blind_evaluate (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (key : high.oprf.voprf.ServerKey) (n : Nat) (hk : VKeyHolds key n) (blinded : Slice U8)
    (hfill : ∀ s : Slice U8, ∃ r, getrandom.fill s = ok r) :
    high.oprf.voprf.ServerKey.blind_evaluate key blinded ⦃ res =>
      Oprf.Sampled (fun b => 0 < b ∧ b < n384) (fun b res =>
        if blinded.length = 0 ∨ blinded.length % 49 ≠ 0 ∨ 65536 < blinded.length / 49 then
          res = core.result.Result.Err error.Error.WrongLength
        else match p384Sha384.blindEvaluateBatch n (n • p384Sha384.generator)
            (Oprf.chunks 49 (blinded.length / 49) blinded.val) b with
          | some (ev, proof) => ∃ e p, res = core.result.Result.Ok (e, p) ∧ e.val = ev.flatten ∧
              Oprf.Holds p proof
          | none => ∃ e, res = core.result.Result.Err e) res ⦄ := by
  obtain ⟨k, pub, rfl, hk, hn, hpe, hpb⟩ := hk
  unfold high.oprf.voprf.ServerKey.blind_evaluate high.oprf.voprf.Key.blind_evaluate
  step with new_secret_spec h
  simp only [high.oprf.voprf.PublicInner.Insts.RindHighOprfPickPublicP384Sha384ContextScalarPoint.pick,
    core.option.Option.expect, Result.ofOption, bind_ok]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.random_scalar
  step with scalar_random h hfill as ⟨res1, hres1⟩
  rcases res1 with sc | e
  · refine Oprf.Sampled.ok_spec hres1 fun b hb hsc => ?_
    have hz0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb.1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (Oprf.blind_evaluate_with_spec (lawful h h64 sha) k n hk pub
      (n • p384Sha384.generator) hpb blinded sc _ hsc)
    intro res hres
    rw [show (lawful h h64 sha).elementLen.val = 49 by with_unfolding_all rfl] at hres
    exact hres
  · rw [Oprf.Sampled.err_eq hres1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    exact Or.inl rfl

/-- VOPRF `ServerKey::evaluate`: `Evaluate(skS, input)` in the VOPRF mode. -/
theorem voprf_server_evaluate (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (key : high.oprf.voprf.ServerKey) (n : Nat)
    (hk : VKeyHolds key n) (input : Slice U8) :
    high.oprf.voprf.ServerKey.evaluate key input ⦃ r =>
      if input.length ≤ 65534 then
        match p384Sha384.evaluate (Oprf.modeByte .Voprf) n input.val with
        | some out => ∃ o, r = .Ok o ∧ Oprf.Holds o out
        | none => r = .Err (.KeyRejected .SmallOrder)
      else r = .Err .WrongLength ⦄ := by
  obtain ⟨k, pub, rfl, hk, -, -, -⟩ := hk
  unfold high.oprf.voprf.ServerKey.evaluate
  step with new_secret_spec h
  apply WP.spec_mono (Oprf.evaluate_spec (lawful h h64 sha) .Voprf k.k n hk input)
  intro r
  split
  · cases p384Sha384.evaluate (Oprf.modeByte .Voprf) n input.val <;> exact id
  · exact id

/-- VOPRF `PublicKey::new`: `DeserializeElement`. -/
theorem public_key_new (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (suite : high.oprf.Suite)
    (hs : suite.id = .P384Sha384) (bytes : Slice U8) :
    high.oprf.voprf.PublicKey.new suite bytes ⦃ r =>
      if bytes.length = 49 then
        match p384Sha384.deserialize bytes.val with
        | some B => ∃ pk, r = .Ok pk ∧ PubHolds pk B
        | none => ∃ kfe, r = .Err (.KeyRejected kfe)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.oprf.voprf.PublicKey.new
  step with new_public_spec h
  simp only [hs]
  step with Oprf.decode_spec (lawful h h64 sha) bytes as ⟨r1, hr1⟩
  change (if bytes.length = 49 then _ else _) at hr1
  by_cases hl : bytes.length = 49
  · simp only [hl, ↓reduceIte] at hr1 ⊢
    revert hr1
    rcases hd : p384Sha384.deserialize bytes.val with _ | B
    · rintro ⟨kfe, rfl⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rintro ⟨e, rfl, he⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with Oprf.encode_spec (lawful h h64 sha) B e he as ⟨b, hb⟩
      simp only [core.convert.IntoFrom.into,
        high.oprf.voprf.PublicInner.Insts.CoreConvertFromPublicP384Sha384ContextScalarPoint.from,
        bind_ok, WP.spec_ok]
      exact ⟨_, rfl, _, rfl, he, hb, (deserialize_serialize _ _ hd).2⟩
  · simp only [hl, ↓reduceIte] at hr1 ⊢
    subst hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- VOPRF `Blind::new`: `Blind(input)` in the VOPRF mode, with the scalar the
system source draws, as `Oprf.Sampled` says. -/
theorem voprf_blind_new (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (suite : high.oprf.Suite) (hs : suite.id = .P384Sha384) (input : Slice U8)
    (hfill : ∀ s : Slice U8, ∃ r, getrandom.fill s = ok r) :
    high.oprf.voprf.Blind.new suite input ⦃ res =>
      Oprf.Sampled (fun b => 0 < b ∧ b < n384) (fun b res =>
        if input.length ≤ 65534 then
          match p384Sha384.blind (Oprf.modeByte .Voprf) input.val b with
          | some P => ∃ blind blinded, res = core.result.Result.Ok (blind, blinded) ∧
              VBlindHolds blind input.val b P ∧ Oprf.Holds blinded (p384Sha384.serialize P)
          | none => res = core.result.Result.Err (error.Error.KeyRejected .SmallOrder)
        else res = core.result.Result.Err error.Error.WrongLength) res ⦄ := by
  unfold high.oprf.voprf.Blind.new
  step with new_secret_spec h
  simp only [hs]
  unfold high.oprf.P384.Insts.RindHighOprfGroupSha384ContextScalarPoint.random_scalar
  step with scalar_random h hfill as ⟨res1, hres1⟩
  rcases res1 with sc | e
  · refine Oprf.Sampled.ok_spec hres1 fun b hb hsc => ?_
    have hz0 : b ≠ 0 := Nat.pos_iff_ne_zero.mp hb.1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with Oprf.verifiable_state_new_spec (lawful h h64 sha) input sc _ hsc hz0 as ⟨r1, hr1⟩
    by_cases hi : input.length ≤ 65534
    · simp only [hi, ↓reduceIte] at hr1 ⊢
      revert hr1
      cases p384Sha384.blind (Oprf.modeByte .Voprf) input.val b with
      | none =>
        intro hr1
        subst hr1
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      | some P =>
        rintro ⟨vs, enc, rfl, hv, henc⟩
        simp only [bind_ok, core.convert.IntoFrom.into,
          high.oprf.voprf.BlindInner.Insts.CoreConvertFromVerifiableStateP384Sha384ContextScalarPoint.from]
        simp only [uncurry_apply_pair, WP.spec_ok]
        exact ⟨_, enc, rfl, ⟨vs, rfl, hv⟩, henc⟩
    · simp only [hi, ↓reduceIte] at hr1 ⊢
      subst hr1
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · rw [Oprf.Sampled.err_eq hres1]
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      bind_ok, bind_tc_ok, WP.spec_ok]
    exact Or.inl rfl

theorem pick_states (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    {bls : List high.oprf.voprf.Blind}
    {reqs : List ((List U8 × Nat) × p384Curve.Point)}
    (hb : List.Forall₂ (fun bl (x : (List U8 × Nat) × p384Curve.Point) =>
      VBlindHolds bl x.1.1 x.1.2 x.2) bls reqs) :
    ∃ states, List.Forall₂ (fun bl st =>
        (high.oprf.voprf.BlindInner.Insts.RindHighOprfPickVerifiableStateP384Sha384ContextScalarPoint).pick
          bl = ok (some st)) bls states ∧
      List.Forall₂ (fun st (x : (List U8 × Nat) × p384Curve.Point) =>
        Oprf.VHolds (lawful h h64 sha) st x.1.1 x.1.2 x.2) states reqs := by
  induction hb with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons hx _ ih =>
    obtain ⟨vs, rfl, hv⟩ := hx
    obtain ⟨sts, h1, h2⟩ := ih
    exact ⟨vs :: sts, .cons rfl h1, .cons hv h2⟩

/-- VOPRF `Blind::finalize_batch`: `Finalize` over the batch of the client's
requests, each its input and blind with the blinded element it sent. -/
theorem voprf_blind_finalize_batch (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (blinds : alloc.vec.Vec high.oprf.voprf.Blind)
    (reqs : List ((List U8 × Nat) × p384Curve.Point))
    (hb : List.Forall₂ (fun bl (x : (List U8 × Nat) × p384Curve.Point) =>
      VBlindHolds bl x.1.1 x.1.2 x.2) blinds.val reqs)
    (hcap : blinds.val.length * 49 ≤ Usize.max) (pk : high.oprf.voprf.PublicKey) (B : p384Curve.Point)
    (hpk : PubHolds pk B) (evaluated proof : Slice U8) :
    high.oprf.voprf.Blind.finalize_batch blinds evaluated proof pk ⦃ r =>
      match (if evaluated.length = reqs.length * 49 ∧ reqs.length ≠ 0 ∧ reqs.length ≤ 65536 ∧
          proof.length = 96 then
          (p384Sha384.deserializeScalar (proof.val.take 48)).bind fun c =>
          (p384Sha384.deserializeScalar (proof.val.drop 48)).bind fun s =>
          p384Sha384.finalizeBatch B (reqs.map (·.1)) (reqs.map (·.2)) (Oprf.chunks 49 reqs.length evaluated.val)
            c s
        else none) with
      | some outs => ∃ v, r = .Ok v ∧ List.Forall₂ Oprf.Holds v.val outs
      | none => ∃ e, r = .Err e ⦄ := by
  obtain ⟨pub, rfl, hpe, hpb, hB0⟩ := hpk
  obtain ⟨states, hpick, hst⟩ := pick_states h h64 sha hb
  unfold high.oprf.voprf.Blind.finalize_batch
  step with new_secret_spec h
  have hdv : (alloc.vec.Vec.deref blinds).val = blinds.val := by simp [alloc.vec.Vec.deref]
  rw [← hdv] at hpick hcap
  apply WP.spec_mono (Oprf.finalize_batch_spec (lawful h h64 sha) _ (alloc.vec.Vec.deref blinds) states
    hpick reqs hst hcap pub B hpe hpb hB0 evaluated proof)
  intro r hr
  rw [show (lawful h h64 sha).elementLen.val = 49 by with_unfolding_all rfl,
    show (lawful h h64 sha).scalarLen.val = 48 by with_unfolding_all rfl] at hr
  exact hr

/-- VOPRF `Blind::finalize`: `Finalize` of one request, its input and blind
with the blinded element `C` it sent. -/
theorem voprf_blind_finalize (h : Runs) (h64 : System.Platform.numBits = 64) (sha : RunsSha512)
    (blind : high.oprf.voprf.Blind) (input : List U8)
    (b : Nat) (C : p384Curve.Point) (hb : VBlindHolds blind input b C) (pk : high.oprf.voprf.PublicKey)
    (B : p384Curve.Point) (hpk : PubHolds pk B) (evaluated proof : Slice U8) :
    high.oprf.voprf.Blind.finalize blind evaluated proof pk ⦃ r =>
      match (if evaluated.length = 49 ∧ proof.length = 96 then
          (p384Sha384.deserializeScalar (proof.val.take 48)).bind fun c =>
          (p384Sha384.deserializeScalar (proof.val.drop 48)).bind fun s =>
          p384Sha384.finalizeBatch B [(input, b)] [C] [evaluated.val] c s
        else none) with
      | some (out :: _) => ∃ o, r = .Ok o ∧ Oprf.Holds o out
      | _ => ∃ e, r = .Err e ⦄ := by
  unfold high.oprf.voprf.Blind.finalize
  simp only [lift, bind_ok]
  have hv : (alloc.slice.Slice.into_vec (Std.Array.to_slice
      (Array.make 1#usize [blind] : Array high.oprf.voprf.Blind 1#usize))).val = [blind] := rfl
  step with voprf_blind_finalize_batch h h64 sha _ [((input, b), C)] (by rw [hv]; exact .cons hb .nil)
    (by rw [hv]; scalar_tac) pk B hpk evaluated proof as ⟨r1, hr1⟩
  have hcond : (if evaluated.length = [((input, b), C)].length * 49 ∧ [((input, b), C)].length ≠ 0 ∧
        [((input, b), C)].length ≤ 65536 ∧ proof.length = 96 then
        (p384Sha384.deserializeScalar (proof.val.take 48)).bind fun c =>
        (p384Sha384.deserializeScalar (proof.val.drop 48)).bind fun s =>
        p384Sha384.finalizeBatch B ([((input, b), C)].map (·.1)) ([((input, b), C)].map (·.2))
          (Oprf.chunks 49 [((input, b), C)].length evaluated.val) c s
      else none) = (if evaluated.length = 49 ∧ proof.length = 96 then
        (p384Sha384.deserializeScalar (proof.val.take 48)).bind fun c =>
        (p384Sha384.deserializeScalar (proof.val.drop 48)).bind fun s =>
        p384Sha384.finalizeBatch B [(input, b)] [C] [evaluated.val] c s
      else none) := by
    by_cases hc : evaluated.length = 49 ∧ proof.length = 96
    · have hl : evaluated.val.length = 49 := hc.1
      have hch : Oprf.chunks 49 1 evaluated.val = [evaluated.val.take 49] := rfl
      rw [List.take_of_length_le hl.le] at hch
      rw [if_pos ⟨by simpa using hc.1, by simp, by simp, hc.2⟩, if_pos hc]
      simp only [List.map_cons, List.map_nil, List.length_singleton, hch] <;> rfl
    · rw [if_neg hc, if_neg (by simpa using hc)]
  rw [hcond] at hr1
  generalize (if evaluated.length = 49 ∧ proof.length = 96 then
      (p384Sha384.deserializeScalar (proof.val.take 48)).bind fun c =>
      (p384Sha384.deserializeScalar (proof.val.drop 48)).bind fun s =>
      p384Sha384.finalizeBatch B [(input, b)] [C] [evaluated.val] c s
    else none) = O at hr1 ⊢
  rcases O with _ | outs
  · obtain ⟨e, rfl⟩ := hr1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · obtain ⟨v, rfl, hvo⟩ := hr1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, core.slice.Slice.first]
    rcases outs with _ | ⟨out, outs⟩
    · have hhd : (alloc.vec.Vec.deref v).val.head? = none := by
        simp [alloc.vec.Vec.deref, List.forall₂_nil_right_iff.mp hvo]
      simp [hhd, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · obtain ⟨o, os, hho, -, hvv⟩ := List.forall₂_cons_right_iff.mp hvo
      have hhd : (alloc.vec.Vec.deref v).val.head? = some o := by
        simp [alloc.vec.Vec.deref, hvv]
      simp only [hhd, core.option.Option.ok_or, bind_ok]
      step with Oprf.bytes_clone_spec o as ⟨o', ho'⟩
      exact ⟨o, by rw [ho'], hho⟩

end rind.x86_64.OprfP384
