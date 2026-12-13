module
public import Rind.X86_64.Ed25519Msm
public import Rind.X86_64.Ed25519Avx2Msm
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.edwards

/-!
# x86_64's dispatch of Ed25519 verification's multiplication

`low::x86_64::adx_mux::edwards25519_msm` runs curve25519-dalek's AVX2 backend
where `HaveAvx2::check_ed25519_verify` finds it, which
`Rind.X86_64.Ed25519Avx2Msm` proves, and otherwise rind's Straus loop over
s2n-bignum's point routines, which `Rind.X86_64.Ed25519Msm` proves.
`msm_spec` proves both write `[base]B + [s₀]P₀ + [s₁]P₁` in projective
coordinates, given the check and `Mcdt::enter` returning (`MsmRuns`; both
are opaque) and each scalar below `2^255`, which the AVX2 wrapper asserts.
The AVX2 proof imports `Rind.X86_64.Ed25519Msm`, so this module comes after
both.

`admin/prove` writes the aarch64 proofs without this module, since aarch64
runs the Straus loop on every CPU.
-/

namespace rind.x86_64

namespace Msm

open Avx2Lanes (chunkNat)

/-- Ed25519 verification's dispatch returns: `HaveAvx2::check_ed25519_verify`
answers, and the AVX2 backend's `Mcdt::enter` returns. Neither reads an
input. -/
def MsmRuns : Prop :=
  (∃ o, low.x86_64.cpu.HaveAvx2.check_ed25519_verify = ok o) ∧ ∃ g, low.mcdt.Mcdt.enter = ok g

theorem chunkNat_zero (l : List U64) : chunkNat l 0 = wordsNat (l.take 4) := rfl
theorem chunkNat_one (l : List U64) : chunkNat l 1 = wordsNat ((l.drop 4).take 4) := rfl
theorem chunkNat_two (l : List U64) : chunkNat l 2 = wordsNat ((l.drop 8).take 4) := rfl
theorem chunkNat_three (l : List U64) : chunkNat l 3 = wordsNat ((l.drop 12).take 4) := rfl

/-- Four words below `2^255` have their top word's top bit clear. -/
theorem top_lt (l : List U64) (hl : l.length = 4) (h : wordsNat l < 2 ^ 255) : (l[3]!).val < 2 ^ 63 := by
  match l, hl with
  | [a, b, c, d], _ =>
    simp only [wordsNat, List.map, Nat.ofDigits, Nat.cast_id] at h
    have bd : ∀ x : U64, x.val < 2 ^ 64 := fun x => x.hBounds
    have := bd a; have := bd b; have := bd c
    have hd : d.val < 2 ^ 63 := by omega
    exact hd

/-- Four words: the low two, and the high two times `2^128`. -/
theorem wordsNat_halves (l : List U64) (hl : l.length = 4) :
    wordsNat l = wordsNat (l.take 2) + 2 ^ 128 * wordsNat (l.drop 2) := by
  match l, hl with
  | [a, b, c, d], _ =>
    rw [show [a, b, c, d].take 2 = [a, b] from rfl, show [a, b, c, d].drop 2 = [c, d] from rfl]
    simp only [wordsNat, List.map, Nat.ofDigits, Nat.cast_id]
    ring

theorem p25519_lt : p25519 < 2 ^ 255 := by decide

/-- Extended coordinates of a point read as the AVX2 wrapper reads them:
each below `2^255`. -/
theorem chunks_lt {P : EdPoint} {w : List U64} (h : ExProjective P w) : ∀ c < 4, chunkNat w c < 2 ^ 255 := by
  obtain ⟨⟨hx, hy, hz, -, -, -⟩, ht, -⟩ := h
  have hp := p25519_lt
  intro c hc
  interval_cases c
  · rw [chunkNat_zero]; omega
  · rw [chunkNat_one]; omega
  · rw [chunkNat_two]; omega
  · rw [chunkNat_three]; omega

theorem toPoint_fst (P : EdPoint) (hP : edOnCurve P) : (toPoint P hP).1.1 = (P.1 : Fp) := by
  rw [← cast_ofPoint_fst, ofPoint_toPoint]

theorem toPoint_snd (P : EdPoint) (hP : edOnCurve P) : (toPoint P hP).1.2 = (P.2 : Fp) := by
  rw [← cast_ofPoint_snd, ofPoint_toPoint]

/-- HOL Light's extended projective coordinates of a point of the group are
`IsExtended` ones of the same point. -/
theorem extended_of {P : EdPoint} (hP : edOnCurve P) {w : List U64} (h : ExProjective P w) :
    IsExtended (toPoint P hP) (chunkNat w 0) (chunkNat w 1) (chunkNat w 2) (chunkNat w 3) := by
  obtain ⟨⟨-, -, hz, hz0, hxc, hyc⟩, -, htc⟩ := h
  unfold IsExtended
  rw [chunkNat_zero, chunkNat_one, chunkNat_two, chunkNat_three, toPoint_fst, toPoint_snd]
  rw [← ZMod.intCast_eq_intCast_iff] at hxc hyc htc
  push_cast at hxc hyc htc
  have hZ : (wordsNat ((w.drop 8).take 4) : Fp) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    exact hz0 (Nat.eq_zero_of_dvd_of_lt hd hz)
  refine ⟨hZ, by rw [hxc]; ring, by rw [hyc]; ring, mul_right_cancel₀ hZ ?_⟩
  rw [htc, hxc, hyc]
  ring

/-- The AVX2 wrapper's output, reduced projective coordinates of `R`, is
HOL Light's `Projective` of the point `R` names. -/
theorem projective_of (R : Point dF) (r : List U64)
    (hr : (∀ c < 3, chunkNat r c < p25519) ∧ (chunkNat r 2 : Fp) ≠ 0 ∧
      (chunkNat r 0 : Fp) = chunkNat r 2 * R.1.1 ∧ (chunkNat r 1 : Fp) = chunkNat r 2 * R.1.2) :
    Projective (ofPoint R) r := by
  obtain ⟨hb, hZ, hX, hY⟩ := hr
  have h0 := hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have h2 := hb 2 (by omega)
  rw [chunkNat_zero] at h0 hX
  rw [chunkNat_one] at h1 hY
  rw [chunkNat_two] at h2 hZ hX hY
  refine ⟨h0, h1, h2, fun h => hZ (by rw [h]; simp), ?_, ?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [cast_ofPoint_fst, hX, mul_comm]
  · rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [cast_ofPoint_snd, hY, mul_comm]

/-- `low::x86_64::adx_mux::edwards25519_msm` writes what `msm_point_spec`
says on every CPU: through curve25519-dalek's AVX2 backend where
`HaveAvx2::check_ed25519_verify` finds it, for scalars below `2^255`, and
otherwise through the Straus loop. -/
theorem msm_spec (h : Runs) (hm : MsmRuns) (res : Std.Array U64 12#usize) (base : Std.Array U64 4#usize)
    (scalars : Std.Array (Std.Array U64 4#usize) 2#usize) (points : Std.Array (Std.Array U64 16#usize) 2#usize)
    (P₀ P₁ : EdPoint) (hP₀ : edOnCurve P₀) (hP₁ : edOnCurve P₁)
    (h₀ : ExProjective P₀ (points.val[0]!).val) (h₁ : ExProjective P₁ (points.val[1]!).val)
    (hs₀ : wordsNat (scalars.val[0]!).val < 2 ^ 255) (hs₁ : wordsNat (scalars.val[1]!).val < 2 ^ 255) :
    low.x86_64.adx_mux.edwards25519_msm res base scalars points ⦃ r =>
      Projective (edMul (edMul (edPow edB (wordsNat base.val)) (edPow P₀ (wordsNat (scalars.val[0]!).val)))
        (edPow P₁ (wordsNat (scalars.val[1]!).val))) r.val ⦄ := by
  obtain ⟨⟨o, ho⟩, hmcdt⟩ := hm
  unfold low.x86_64.adx_mux.edwards25519_msm
  rw [ho]
  simp only [bind_ok]
  cases o with
  | none =>
    try dsimp only
    exact msm_point_spec h res base scalars points P₀ P₁ hP₀ hP₁ h₀ h₁
  | some token =>
    try dsimp only
    apply WP.spec_mono (Avx2Lanes.edwards25519_msm_spec hmcdt res base scalars points token
      (toPoint P₀ hP₀) (toPoint P₁ hP₁)
      (top_lt _ (by simp) hs₀) (top_lt _ (by simp) hs₁)
      (chunks_lt h₀) (extended_of hP₀ h₀) (chunks_lt h₁) (extended_of hP₁ h₁))
    intro r hr
    try dsimp only at hr
    have hQ : (wordsNat (base.val.take 2) : Int) • basePoint +
        (wordsNat (base.val.drop 2) : Int) • ((2 ^ 128 : Nat) • basePoint) +
        (wordsNat (scalars.val[0]!).val : Int) • toPoint P₀ hP₀ +
        (wordsNat (scalars.val[1]!).val : Int) • toPoint P₁ hP₁ =
        wordsNat base.val • toPoint edB edOnCurve_B + wordsNat (scalars.val[0]!).val • toPoint P₀ hP₀ +
          wordsNat (scalars.val[1]!).val • toPoint P₁ hP₁ := by
      rw [wordsNat_halves base.val (by simp)]
      simp only [natCast_zsmul, add_nsmul, smul_smul, basePoint, Nat.mul_comm]
    rw [hQ] at hr
    have hpow : ∀ (P : EdPoint) (hP : edOnCurve P) (n : Nat), edPow P n = ofPoint (n • toPoint P hP) := by
      intro P hP n
      rw [← edPow_ofPoint, ofPoint_toPoint]
    rw [hpow edB edOnCurve_B, hpow P₀ hP₀, hpow P₁ hP₁, edMul_ofPoint, edMul_ofPoint]
    exact projective_of _ _ hr

end Msm

end rind.x86_64
