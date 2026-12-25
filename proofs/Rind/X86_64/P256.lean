module
public import Rind.X86_64.Rng
public import Rind.X86_64.P256Base
public import Rind.P256Multiples
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-!
# P-256 key generation

Scalar parsing and public-key derivation for P-256, over the generator
multiplication `Rind.X86_64.P256Base` states, which each target proves its own
way. The agreement API's `p256_*` theorems over them are
`Rind.X86_64.P256Agreement`'s. Only the 64-bit backends also dispatch to
verified-garbage.
-/

namespace rind.x86_64

/-! ## What the theorems state -/

/-- `b` is X9.62's uncompressed encoding of `d` times the generator. -/
def p256PublicKey (d : Nat) (b : List U8) : Prop :=
  b.length = 65 ∧ b.head? = some 4#u8 ∧ p256Pow p256G d = some (x962Coords b)

namespace P256

/-! ## Key generation -/

@[step]
theorem private_eq_spec (a b : mid.p256.Scalar) :
    mid.p256.Scalar.private_eq a b ⦃ r => r = decide (wordsNat a.val = wordsNat b.val) ⦄ := by
  unfold mid.p256.Scalar.private_eq
  step*

@[step]
theorem reduce_mod_n_spec (a : mid.p256.Scalar) :
    mid.p256.Scalar.reduce_mod_n a ⦃ r => wordsNat r.val = wordsNat a.val % n256 ⦄ := by
  unfold mid.p256.Scalar.reduce_mod_n mid.p256.Scalar.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*

theorem into_range_check_spec (sc : mid.p256.Scalar) :
    mid.p256.Scalar.into_range_check sc ⦃ r =>
      if 0 < wordsNat sc.val ∧ wordsNat sc.val < n256 then r = .Ok sc
      else r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold mid.p256.Scalar.into_range_check mid.p256.Scalar.is_zero
    mid.p256.Scalar.Insts.CoreDefaultDefault.default core.default.DefaultArray.default low.ct.into_public
  simp only [core.convert.IntoFrom.into, error.Error.Insts.CoreConvertFromKeyFormatError.from, lift,
    bind_ok, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
  step as ⟨red, hred⟩
  step as ⟨b, hb⟩
  step as ⟨b1, hb1⟩
  have hn : 0 < n256 := by simp [n256]
  have hbv : b = decide (wordsNat sc.val < n256) := by
    rw [hb, hred]; exact decide_eq_decide.mpr (Nat.mod_eq_iff_lt (by omega))
  have hb1v : b1 = decide (wordsNat sc.val = 0) := by
    rw [hb1]; congr 2
  -- The verdict is a word, 1 exactly when `b` holds and `b1` does not.
  have hword : core.convert.num.FromU64Bool.from b &&& (core.convert.num.FromU64Bool.from b1 ^^^ 1#u64) =
      if b && !b1 then 1#u64 else 0#u64 := by
    cases b <;> cases b1 <;> decide
  rw [hword]
  subst hbv hb1v
  by_cases hr : 0 < wordsNat sc.val ∧ wordsNat sc.val < n256
  · have h0 : wordsNat sc.val ≠ 0 := by omega
    simp only [hr, h0, decide_true, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte]
    split
    · simp
    · contradiction
  · simp only [hr, ↓reduceIte]
    have hv : (decide (wordsNat sc.val < n256) && !decide (wordsNat sc.val = 0)) = false := by
      by_cases h0 : wordsNat sc.val = 0
      · simp [h0]
      · have : ¬ wordsNat sc.val < n256 := fun h => hr ⟨by omega, h⟩
        simp [this]
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
    split
    · contradiction
    · simp

/-- `Scalar::from_bytes_checked` of big-endian bytes of any length: their
value, if it is in [1, n). -/
theorem from_bytes_checked_spec (bytes : Slice U8) :
    mid.p256.Scalar.from_bytes_checked bytes ⦃ r =>
      if 0 < beNat bytes.val ∧ beNat bytes.val < n256 then
        ∃ sc, r = .Ok sc ∧ wordsNat sc.val = beNat bytes.val
      else r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold mid.p256.Scalar.from_bytes_checked
  step with be_any_size_4_spec bytes as ⟨o, ho⟩
  by_cases hfit : beNat bytes.val < 2 ^ 256
  · simp only [hfit, ↓reduceIte] at ho
    obtain ⟨w, rfl, hw⟩ := ho
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    apply WP.spec_mono (into_range_check_spec w)
    intro r hr
    rw [hw] at hr
    split_ifs at hr ⊢
    · exact ⟨w, hr, hw⟩
    · exact hr
  · simp only [hfit, ↓reduceIte] at ho
    subst ho
    have hn : n256 < 2 ^ 256 := by unfold n256; decide
    have hout : ¬ (0 < beNat bytes.val ∧ beNat bytes.val < n256) := fun h => hfit (by omega)
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.Error.Insts.CoreConvertFromKeyFormatError.from, hout]

theorem from_bytes_spec (bytes : Slice U8) :
    mid.p256.PrivateKey.from_bytes bytes ⦃ r =>
      if 0 < beNat bytes.val ∧ beNat bytes.val < n256 then
        ∃ k, r = .Ok k ∧ wordsNat k.scalar.val = beNat bytes.val
      else r = .Err (.KeyRejected .ScalarOutOfRange) ⦄ := by
  unfold mid.p256.PrivateKey.from_bytes
  step with from_bytes_checked_spec bytes as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨sc, rfl, hsc⟩ := hr
    simp [core.result.Result.map,
      mid.p256.PrivateKey.from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleScalarPrivateKey.call_once,
      low.ct.into_secret, hsc]
  · subst hr
    simp [core.result.Result.map]

theorem public_point_spec (h : Runs) (k : mid.p256.PrivateKey) (hk : wordsNat k.scalar.val < n256) (x y : Nat)
    (hq : p256Pow p256G (wordsNat k.scalar.val) = some (x, y)) (hc : p256OnCurve (some (x, y))) :
    mid.p256.PrivateKey.public_point k ⦃ pt =>
      pairNat pt.xy.val = (2 ^ 256 * x % p256, 2 ^ 256 * y % p256) ⦄ := by
  unfold mid.p256.PrivateKey.public_point low.ct.into_public
  step with base_multiply_spec h k.scalar hk as ⟨q, rx, ry, hz, hqq⟩
  unfold p256AffineZ at hz
  split_ifs at hz with h0
  · rw [hz] at hq; cases hq
  · rw [hz] at hq
    simp only [Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    step as ⟨b, hb⟩
    rw [hqq] at hb
    simp only [rinv_tomont_mod] at hb
    have hbt : b = true := hb.mpr hc
    subst hbt
    step
    rw [hqq, tomont_mod, tomont_mod]

-- BEGIN vg
/-- `PrivateKey::vg_public_key`: pyca/verified-garbage's public key of a
scalar below n, which rind checks is on the curve. -/
-- BEGIN x86_64
theorem vg_public_key_spec (h : Runs) (vg : low.x86_64.p256_vg.P256) (k : mid.p256.PrivateKey)
-- END x86_64
/- BEGIN aarch64
theorem vg_public_key_spec (h : Runs) (run : vg_p256_public_key_exec) (vg : low.x86_64.p256_vg.P256)
    (k : mid.p256.PrivateKey)
END aarch64 -/
    (hk : wordsNat k.scalar.val < n256) (x y : Nat)
    (hq : p256Pow p256G (wordsNat k.scalar.val) = some (x, y)) (hc : p256OnCurve (some (x, y))) :
    mid.p256.PrivateKey.vg_public_key k vg ⦃ b =>
      b.val.head? = some 4#u8 ∧ x962Coords b.val = (x, y) ⦄ := by
  have hk0 : 0 < wordsNat k.scalar.val := by
    rcases Nat.eq_zero_or_pos (wordsNat k.scalar.val) with h0 | h0
    · rw [h0] at hq; simp [p256Pow, nist.pow] at hq
    · exact h0
  obtain ⟨x', y', hpk, hpow⟩ := vgNist.publicKey_eq vgP256.curve_matches _ hk0 hk
  change p256Pow p256G _ = _ at hpow
  rw [hq, Option.some.injEq, Prod.mk.injEq] at hpow
  obtain ⟨rfl, rfl⟩ := hpow
  unfold mid.p256.PrivateKey.vg_public_key mid.p256.Scalar.as_bytes low.ct.into_public
  step with u64x4_to_be_spec k.scalar as ⟨a, ha⟩
-- BEGIN x86_64
  step with vg_p256_public_key_spec vg a as ⟨o, ho⟩
-- END x86_64
  -- aarch64: step with vg_p256_public_key_spec run vg a as ⟨o, ho⟩
  simp only [vgBytes, vgNist.ofBytes_bv, ha, hpk] at ho
  obtain ⟨out, rfl, hout⟩ := ho
  obtain ⟨h4, hx, hy⟩ := vgNist.encode_affine vgP256.curve_matches x' y' out.val hout
  have hxy : x962Coords out.val = (x'.val, y'.val) := Prod.ext hx hy
  step as ⟨s, hs⟩
  step with from_x962_spec h s as ⟨r, hr⟩
  have hsl : s.length = 65 := by simp [hs]
  have hsv : s.val = out.val := by simp [hs]
  simp only [hsv, h4, ↓reduceIte, hsl, hxy, hc] at hr
  obtain ⟨pt, rfl, -⟩ := hr
  simp only [WP.spec_ok]
  exact ⟨h4, hxy⟩

-- END vg
theorem public_key_uncompressed_spec (h : Runs) (hvg : RunsP256) (k : mid.p256.PrivateKey) (hk : wordsNat k.scalar.val < n256)
    (x y : Nat) (hq : p256Pow p256G (wordsNat k.scalar.val) = some (x, y)) (hc : p256OnCurve (some (x, y))) :
    mid.p256.PrivateKey.public_key_uncompressed k ⦃ b =>
      b.val.head? = some 4#u8 ∧ x962Coords b.val = (x, y) ⦄ := by
  unfold mid.p256.PrivateKey.public_key_uncompressed
  step
-- BEGIN vg
  -- aarch64: obtain ⟨hvg, hv⟩ := hvg
  obtain ⟨-, t, ht⟩ := hvg
  simp only [ht, bind_ok]
  rcases t with _ | vg
  swap
-- BEGIN x86_64
  · exact vg_public_key_spec h vg k hk x y hq hc
-- END x86_64
  -- aarch64: · exact hv.public_key h vg k hk x y hq hc
  simp only
-- END vg
  -- armv7: simp only [low.generic.p256_vg.P256.check_public_key, bind_ok]
  step with public_point_spec h k hk x y hq hc as ⟨pt, hpt⟩
  have hp : 0 < p256 := by simp [p256]
  step with as_bytes_uncompressed_spec h pt (by rw [hpt]; exact Nat.mod_lt _ hp)
    (by rw [hpt]; exact Nat.mod_lt _ hp) as ⟨b, hb4, hbc⟩
  refine ⟨hb4, ?_⟩
  rw [hbc, hpt]
  simp only [rinv_tomont _ hc.1, rinv_tomont _ hc.2.1]

/-- Whether a draw's scalar is in [1, n). -/
def ValidDraw (a : Std.Array U8 32#usize) : Prop := 0 < beNat a.val ∧ beNat a.val < n256

/-- A key's scalar is the draw's. -/
def OfDraw (a : Std.Array U8 32#usize) (k : mid.p256.PrivateKey) : Prop := wordsNat k.scalar.val = beNat a.val

/-- `PrivateKey::generate`'s loop is `drawKey`. -/
theorem generate_loop_eq {T : Type} (inst : mid.rng.RandomSource T) (rng : T) :
    mid.p256.PrivateKey.generate_loop inst { start := 0#i32, «end» := 64#i32 } rng =
      drawKey inst 32#usize (fun a => mid.p256.PrivateKey.from_bytes a.to_slice) 64 rng := by
  unfold mid.p256.PrivateKey.generate_loop
  refine loop_eq_drawKey inst 32#usize _ _ ?_ 64 _ (by simp) rng
  intro iter rng
  simp only [mid.p256.PrivateKey.generate_loop.body, Array.to_slice_mut, lift, low.ct.secret_slice, bind_ok]
  congr 1
  funext ⟨o, iter'⟩
  rcases o with _ | _
  · rfl
  refine congrArg (Std.bind _) (funext fun ⟨r, rng', s⟩ => ?_)
  rcases r with _ | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair, bind_ok, from_slice_twice]
    refine congrArg (Std.bind _) (funext fun k => ?_)
    rcases k <;> rfl
  · simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem read_draw_spec (a : Std.Array U8 32#usize) :
    mid.p256.PrivateKey.from_bytes a.to_slice ⦃ r =>
      (ValidDraw a ∧ ∃ k, r = .Ok k ∧ OfDraw a k) ∨ (¬ ValidDraw a ∧ ∃ e, r = .Err e) ⦄ := by
  apply WP.spec_mono (from_bytes_spec a.to_slice)
  intro r hr
  split_ifs at hr with hv
  · exact .inl ⟨by simpa [ValidDraw] using hv, by simpa [OfDraw] using hr⟩
  · exact .inr ⟨by simpa [ValidDraw] using hv, _, hr⟩

/-- `PrivateKey::new_random`, which key agreement draws its keys with. -/
theorem new_random_spec (h : Runs) {r : core.result.Result Unit getrandom.error.Error} {out : Slice U8}
    (hf : getrandom.fill (Array.repeat 32#usize 0#u8).to_slice = ok (r, out)) :
    mid.p256.PrivateKey.new_random ⦃ key =>
      SystemKey ValidDraw OfDraw r ((Array.repeat 32#usize 0#u8).from_slice out) key ⦄ := by
  unfold mid.p256.PrivateKey.new_random mid.p256.PrivateKey.generate
  step with new_secret_spec h
  rw [generate_loop_eq]
  step with drawKey_system (read_draw_spec) hf 63 as ⟨res, hres⟩
  exact hres

end P256

end rind.x86_64
