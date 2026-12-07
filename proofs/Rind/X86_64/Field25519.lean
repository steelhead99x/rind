module
public import Rind.X86_64.Ed25519
public import Rind.X86_64.S2nInvSqrt
public import Rind.DalekEdwards
public import Rind.LimbArray
public import Rind.RistrettoCodec
public import Proofs.Curve25519.Ristretto.SqrtRatio
import all ForHumans.Specs.Constants -- Reduce curve25519.p in the limb checks and pow_p58.
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec curve25519

namespace rind.x86_64.Fe25519

/-- The reduced four limbs that s2n-bignum's field operations read and write. -/
noncomputable def repr (a : ZMod p) : mid.edwards25519.Fe := limbArray 4#usize a.val

@[simp] theorem value (a : ZMod p) : wordsNat (repr a).val = a.val := by
  apply limbArray_value
  exact lt_trans (ZMod.val_lt _) (by decide +kernel : p < 2 ^ (64 * (4#usize).val))

/-! The translation's constants, as `repr` of the spec's. -/

theorem zero_eq : mid.edwards25519.Fe.ZERO = repr 0 := eq_limbArray _ (by decide +kernel)
theorem one_eq : mid.edwards25519.Fe.ONE = repr 1 := eq_limbArray _ (by decide +kernel)
theorem d_eq : mid.edwards25519.Fe.D = repr curve25519.d := eq_limbArray _ (by decide +kernel)
theorem sqrtM1_eq : mid.edwards25519.Fe.SQRT_M1 = repr curve25519.sqrtM1 :=
  eq_limbArray _ (by decide +kernel)
theorem oneMinusDSq_eq : mid.ristretto255.ONE_MINUS_D_SQ = repr curve25519.oneMinusDSq :=
  eq_limbArray _ (by decide +kernel)
theorem dMinusOneSq_eq : mid.ristretto255.D_MINUS_ONE_SQ = repr curve25519.dMinusOneSq :=
  eq_limbArray _ (by decide +kernel)
theorem invsqrtAMinusD_eq : mid.ristretto255.INVSQRT_A_MINUS_D = repr curve25519.invsqrtAMinusD :=
  eq_limbArray _ (by decide +kernel)
theorem sqrtAdMinusOne_eq : mid.ristretto255.SQRT_AD_MINUS_ONE = repr curve25519.sqrtAdMinusOne :=
  eq_limbArray _ (by decide +kernel)

private theorem result {m : Result mid.edwards25519.Fe} {a : ZMod p}
    (h : m ⦃ r => wordsNat r.val = a.val ⦄) : m = ok (repr a) := by
  exact result_limbArray h

theorem add (a b : ZMod p) :
    mid.edwards25519.Fe.add (repr a) (repr b) = ok (repr (a + b)) := by
  apply result
  unfold mid.edwards25519.Fe.add
  step as ⟨r, hr⟩
  rw [value, value, ← p_eq] at hr
  simpa [ZMod.val_add] using hr a.val_lt b.val_lt

theorem sub (a b : ZMod p) :
    mid.edwards25519.Fe.sub (repr a) (repr b) = ok (repr (a - b)) := by
  apply result
  unfold mid.edwards25519.Fe.sub
  step as ⟨r, hr⟩
  rw [value, value, ← p_eq] at hr
  have e := hr a.val_lt b.val_lt
  have hz : ((wordsNat r.val : ℕ) : ZMod p) = a - b := by
    have e' := congrArg (fun v : ℤ => (v : ZMod p)) e
    simpa using e'
  have hlt : wordsNat r.val < p := by
    have := Int.emod_lt_of_pos ((a.val : Int) - b.val) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p) : (0 : ℤ) < p)
    omega
  simpa [Nat.mod_eq_of_lt hlt] using congrArg ZMod.val hz

theorem mul (h : Runs) (a b : ZMod p) :
    mid.edwards25519.Fe.mul (repr a) (repr b) = ok (repr (a * b)) := by
  apply result
  unfold mid.edwards25519.Fe.mul
  step as ⟨r, hr⟩
  simpa [← p_eq, ZMod.val_mul] using hr

theorem sqr (h : Runs) (a : ZMod p) :
    mid.edwards25519.Fe.square (repr a) = ok (repr (a ^ 2)) := by
  apply result
  unfold mid.edwards25519.Fe.square
  step as ⟨r, hr⟩
  simpa [← p_eq, pow_two, ZMod.val_mul] using hr

theorem neg (a : ZMod p) :
    mid.edwards25519.Fe.neg (repr a) = ok (repr (-a)) := by
  apply result
  unfold mid.edwards25519.Fe.neg
  step as ⟨r, hr⟩
  rw [value, ← p_eq] at hr
  simpa only [ZMod.neg_val'] using hr a.val_lt.le

theorem read (h : Runs) (b : Std.Array U8 32#usize) :
    mid.edwards25519.Fe.from_le_bytes b =
      ok (repr (leNat b.val), if leNat b.val < p then 1#u64 else 0#u64) := by
  have one : wordsNat mid.edwards25519.Fe.ONE.val = 1 := by decide +kernel
  have prime : wordsNat mid.edwards25519.P.val = p := by decide +kernel
  have run : mid.edwards25519.Fe.from_le_bytes b ⦃ r =>
      wordsNat r.1.val = leNat b.val % p ∧ r.2.val = if leNat b.val < p then 1 else 0 ⦄ := by
    unfold mid.edwards25519.Fe.from_le_bytes mid.edwards25519.Fe.mul
    step as ⟨x, hx⟩
    step as ⟨s, hs⟩
    step*
    all_goals simp_all [one, prime, ← p_eq]
  cases er : mid.edwards25519.Fe.from_le_bytes b with
  | ret pair =>
    obtain ⟨a, flag⟩ := pair
    rw [er, WP.spec_ok] at run
    have ea : a = repr (leNat b.val) := eq_limbArray a (by simpa [ZMod.val_natCast] using run.1)
    rw [ea]
    congr 2
    apply UScalar.eq_of_val_eq
    split <;> simp_all
  | vis e k | div => simp [er] at run

theorem eq (a b : ZMod p) :
    mid.edwards25519.Fe.ct_eq (repr a) (repr b) = ok (if a = b then 1#u64 else 0#u64) := by
  unfold mid.edwards25519.Fe.ct_eq
  have spec := bignum_eq_spec (repr a).to_slice (repr b).to_slice
  cases er : low.x86_64.bignum_eq.bignum_eq (repr a).to_slice (repr b).to_slice with
  | ret flag =>
    rw [er, WP.spec_ok] at spec
    simp only [Array.val_to_slice, value, (ZMod.val_injective p).eq_iff] at spec
    simp [lift, er, spec, bind_ok]
    split <;> simp_all [UScalar.cast_fromBool] <;> rfl
  | vis e k | div => simp [er] at spec

/-- A Jacobi symbol of 1 is exactly the success flag used for inverse roots. -/
private theorem jacobi_one (a : ZMod p) :
    jacobiSym a.val p = 1 ↔ (sqrtRatioM1 1 a).1 = true := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, sqrtRatioM1_one_fst_iff]
  by_cases h : a = 0
  · simp [h, legendreSym.eq_zero_iff]
  · have hn : (a.val : ZMod p) ≠ 0 := by simpa using h
    simpa [h] using legendreSym.eq_one_iff' p hn

theorem invsqrt (h : Runs) (a : ZMod p) :
    ∃ r, mid.edwards25519.Fe.invsqrt (repr a) =
      ok (if (sqrtRatioM1 1 a).1 then 1#u64 else 0#u64, repr r) ∧
      ((sqrtRatioM1 1 a).1 = true → r = (sqrtRatioM1 1 a).2) := by
  let f := low.x86_64.adx_mux.bignum_invsqrt_p25519 mid.edwards25519.Fe.ZERO (repr a)
  have run := bignum_invsqrt_p25519_mux_spec h mid.edwards25519.Fe.ZERO (repr a)
  change f ⦃ _ => _ ⦄ at run
  cases er : f with
  | vis e k | div => simp [er] at run
  | ret pair =>
    obtain ⟨flag, w⟩ := pair
    rw [er, WP.spec_ok] at run
    obtain ⟨hflag, hlt, hev, hsq⟩ := run
    rw [← p_eq] at hflag hlt hsq
    rw [value] at hflag hsq
    let r : ZMod p := wordsNat w.val
    have hv : r.val = wordsNat w.val := ZMod.val_natCast_of_lt hlt
    have hw : w = repr r := eq_limbArray w hv.symm
    have flag1 : flag = 1#u64 ↔ (sqrtRatioM1 1 a).1 = true := by
      rw [← jacobi_one, ← hflag]
      constructor
      · rintro rfl; rfl
      · intro h1
        cases flag
        congr 1
        exact BitVec.eq_of_toInt_eq h1
    refine ⟨r, ?_, ?_⟩
    · dsimp only [f] at er
      simp only [mid.edwards25519.Fe.invsqrt, er, bind_ok, lift, flag1, hw]
      change ok (UScalar.cast_fromBool .U64 (decide (flag = 1#u64)), repr r) = _
      simp only [flag1, decide_eq_true_eq]
      cases (sqrtRatioM1 1 a).1 <;> rfl
    · intro h1
      have hval := hsq ((jacobi_one a).mpr h1)
      have heq : a * r ^ 2 = 1 := by
        have e := congrArg (fun n : Nat => (n : ZMod p)) hval
        simpa [r] using e
      have hn : ¬ r.IsNeg := by
        rw [ZMod.not_isNeg_iff, hv, ← Nat.dvd_iff_mod_eq_zero]
        exact even_iff_two_dvd.mp hev
      rw [sqrtRatioM1_one_eq_of_mul_sq_eq heq hn]

theorem square_times (h : Runs) (x : ZMod p) (k : U32) :
    mid.edwards25519.Fe.square_times (repr x) k = ok (repr (x ^ (2 ^ k.val))) := by
  apply result
  unfold mid.edwards25519.Fe.square_times mid.edwards25519.Fe.square_times_loop
  apply loop.spec_decr_nat (fun s => k.val - s.1.start.val)
    (fun s => s.1.start.val ≤ k.val ∧ s.1.end = k ∧ s.2 = repr (x ^ (2 ^ s.1.start.val)))
  · rintro ⟨it, a⟩ ⟨hle, hend, heq⟩
    dsimp only at hle hend heq ⊢
    subst a
    unfold mid.edwards25519.Fe.square_times_loop.body
    step as ⟨o, it', ho, hi⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hnext⟩ := ho
      simp only [sqr h, bind_ok, WP.spec_ok]
      rw [hend] at hlt
      simp only [Prod.fst, hnext]
      refine ⟨by omega, hi.trans hend, ?_, by omega⟩
      rw [← pow_mul, pow_succ]
    · obtain ⟨rfl, _⟩ := ho
      have heq : it.start.val = k.val := by rw [hend] at hlt; omega
      simp [heq]
  · simp

/-- The addition chain in the translated RFC 9496 square-root ratio. -/
theorem pow_p58 (h : Runs) (x : ZMod p) :
    mid.edwards25519.Fe.pow_p58 (repr x) = ok (repr (x ^ ((p - 5) / 8))) := by
  have mm (m : Nat) : x ^ m * x = x ^ (m + 1) := (pow_succ x m).symm
  simp only [mid.edwards25519.Fe.pow_p58, sqr h, mul h, square_times h, bind_ok, ← pow_mul,
    ← pow_add, mm]
  rfl

theorem sign (a : ZMod p) :
    mid.edwards25519.Fe.is_negative (repr a) = ok (if a.IsNeg then 1#u64 else 0#u64) := by
  simp only [mid.edwards25519.Fe.is_negative, repr, limbArray_first, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  have low : ((⟨BitVec.ofNat 64 a.val⟩ : U64) &&& 1#u64).val = a.val % 2 := by
    change (a.val % 2^64 &&& 1) = _
    rw [show (1 : Nat) = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [low]
  split_ifs with hn
  · exact (ZMod.isNeg_iff.mp hn)
  · exact (ZMod.not_isNeg_iff.mp hn)

theorem select (choice : Bool) (a b : ZMod p) :
    mid.edwards25519.Fe.select (if choice then 1#u64 else 0#u64) (repr a) (repr b) =
      ok (repr (if choice then a else b)) := by
  apply result
  unfold mid.edwards25519.Fe.select
  simp only [Array.to_slice_mut, lift, bind_ok]
  step as ⟨s, hlen, hval⟩
  rw [Array.from_slice_val _ _ (by simpa [Slice.length] using hlen)]
  cases choice <;> simpa [Array.val_to_slice] using hval

theorem abs (a : ZMod p) : mid.edwards25519.Fe.abs (repr a) = ok (repr a.abs) := by
  unfold mid.edwards25519.Fe.abs mid.edwards25519.Fe.negate_if
  simp only [sign, neg, bind_ok]
  simpa [decide_eq_true_eq, ZMod.abs] using select (decide a.IsNeg) (-a) a

private theorem or_flags (a b : Prop) [Decidable a] [Decidable b] :
    (if a then 1#u64 else 0#u64) ||| (if b then 1#u64 else 0#u64) =
      (if a ∨ b then 1#u64 else 0#u64) := by
  by_cases a <;> by_cases b <;> simp_all <;> rfl

theorem sqrt_ratio_m1 (h : Runs) (u v : ZMod p) :
    mid.edwards25519.Fe.sqrt_ratio_m1 (repr u) (repr v) =
      ok (if (sqrtRatioM1 u v).1 then 1#u64 else 0#u64, repr (sqrtRatioM1 u v).2) := by
  have i : mid.edwards25519.Fe.SQRT_M1 = repr curve25519.sqrtM1 := eq_limbArray _ (by decide +kernel)
  have choose (c : Prop) [Decidable c] (a b : ZMod p) :
      mid.edwards25519.Fe.select (if c then 1#u64 else 0#u64) (repr a) (repr b) =
        ok (repr (if c then a else b)) := by simpa using select (decide c) a b
  have v3 : v ^ 2 * v = v ^ 3 := by ring
  have v7 : (v ^ 3) ^ 2 * v = v ^ 7 := by ring
  simp only [mid.edwards25519.Fe.sqrt_ratio_m1, sqr h, mul h, pow_p58 h, neg, eq, abs, i,
    bind_ok, lift, or_flags, choose, v3, v7, rind.spec.ristretto255.sqrt_ratio_m1,
    decide_eq_true_eq]

/-- Extended coordinates occupy four consecutive little-endian limb arrays. -/
def pack (x y z t : mid.edwards25519.Fe) : mid.edwards25519.Point :=
  Std.Array.from (x.val ++ y.val ++ z.val ++ t.val) (by simp)

theorem from_coordinates (x y z t : mid.edwards25519.Fe) :
    mid.edwards25519.Point.from_coordinates x y z t = ok (pack x y z t) := by
  have run : mid.edwards25519.Point.from_coordinates x y z t ⦃ q =>
      q.val = x.val ++ y.val ++ z.val ++ t.val ⦄ := by
    unfold mid.edwards25519.Point.from_coordinates
    step* <;> try solve | simp_all [Slice.length]
    have hz : (Array.repeat 16#usize 0#u64).val = [] ++ List.replicate 16 0#u64 := by simp
    rw [s9_post2, s6_post2, s3_post2, s_post2, hz, s11_post, s10_post, s8_post, s7_post,
      s5_post, s4_post, s2_post, s1_post]
    simp only [Array.val_to_slice]
    rw [setSlice!_at [] _ _ 0 rfl (by simp)]
    rw [setSlice!_at _ _ _ 4 (by simp) (by simp)]
    rw [setSlice!_at _ _ _ 8 (by simp) (by simp)]
    rw [setSlice!_at _ _ _ 12 (by simp) (by simp)]
    simp
  cases e : mid.edwards25519.Point.from_coordinates x y z t with
  | div | vis _ _ => simp [e] at run
  | ret q =>
    have hq : q.val = x.val ++ y.val ++ z.val ++ t.val := (WP.spec_ok q).mp (e ▸ run)
    exact congrArg ok (Std.Array.ext _ _ (by simpa only [pack, Std.Array.from_val] using hq))

/-- The inverse projection reads the same four blocks back from the extended point. -/
theorem coordinates (x y z t : ZMod p) :
    mid.edwards25519.Point.coordinates (pack (repr x) (repr y) (repr z) (repr t)) =
      ok (Array.make 4#usize [repr x, repr y, repr z, repr t]) := by
  let q := pack (repr x) (repr y) (repr z) (repr t)
  have block (i : Usize) (v : ZMod p) (hi : i.val < 4)
      (hs : q.val.slice (4 * i.val) (4 * i.val + 4) = (repr v).val) :
      mid.edwards25519.Point.coordinates.closure.Insts.CoreOpsFunctionFnTupleUsizeFe.call q i =
        ok (repr v) := by
    apply result
    unfold mid.edwards25519.Point.coordinates.closure.Insts.CoreOpsFunctionFnTupleUsizeFe.call
    step* <;> try scalar_tac
    all_goals simp_all [Slice.length]
  unfold mid.edwards25519.Point.coordinates
  change (do
    let a ← mid.edwards25519.Point.coordinates.closure.Insts.CoreOpsFunctionFnTupleUsizeFe.call q 0#usize
    let b ← mid.edwards25519.Point.coordinates.closure.Insts.CoreOpsFunctionFnTupleUsizeFe.call q 1#usize
    let c ← mid.edwards25519.Point.coordinates.closure.Insts.CoreOpsFunctionFnTupleUsizeFe.call q 2#usize
    let d ← mid.edwards25519.Point.coordinates.closure.Insts.CoreOpsFunctionFnTupleUsizeFe.call q 3#usize
    ok (Array.make 4#usize [a, b, c, d])) = _
  simp only [block 0#usize x (by decide) (by rfl), block 1#usize y (by decide) (by rfl),
    block 2#usize z (by decide) (by rfl), block 3#usize t (by decide) (by rfl),
    bind_tc_eq, bind_ok]

end rind.x86_64.Fe25519
