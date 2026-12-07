module
public import Rind.NistGroup
public import Rind.Pratt
public import Mathlib.NumberTheory.LucasLehmer
@[expose] public section

/-!
# P-521's group

P-521's field prime is a Mersenne prime, by the Lucas–Lehmer test, its group
order is prime, by a Pratt certificate over the primes HOL Light's `PRIME_N521`
lists, and n·G is infinity, so G and its multiples by [1, n) have order n. `Rind.NistGroup` then gives
`p521Add` as Mathlib's group law.
-/

namespace rind.spec

namespace p521Prime

theorem prime_1458105463 : Nat.Prime 1458105463 :=
  prime_of_lucas 3 [(2, 1), (3, 5), (11, 1), (311, 1), (877, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_186406729 : Nat.Prime 186406729 :=
  prime_of_lucas 7 [(2, 3), (3, 1), (61, 1), (157, 1), (811, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_88599952463812275001 : Nat.Prime 88599952463812275001 :=
  prime_of_lucas 11 [(2, 3), (3, 1), (5, 5), (19, 1), (281, 1), (1187, 1), (186406729, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_186406729, trivial⟩

theorem prime_1647781915921980690468599 : Nat.Prime 1647781915921980690468599 :=
  prime_of_lucas 13 [(2, 1), (17, 1), (547, 1), (88599952463812275001, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, prime_88599952463812275001, trivial⟩

theorem prime_10924559 : Nat.Prime 10924559 :=
  prime_of_lucas 7 [(2, 1), (59, 1), (92581, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_3473195323567808068309 : Nat.Prime 3473195323567808068309 :=
  prime_of_lucas 2 [(2, 2), (3, 2), (13, 1), (19, 1), (59, 1), (9227, 1), (65677, 1), (10924559, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_10924559, trivial⟩

theorem prime_144471089338257942164514676806340723 : Nat.Prime 144471089338257942164514676806340723 :=
  prime_of_lucas 11 [(2, 1), (3, 2), (11, 1), (109, 1), (14461, 1), (133279, 1), (3473195323567808068309, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_3473195323567808068309, trivial⟩

theorem prime_10577321 : Nat.Prime 10577321 :=
  prime_of_lucas 17 [(2, 3), (5, 1), (13, 1), (20341, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_101785224689 : Nat.Prime 101785224689 :=
  prime_of_lucas 3 [(2, 4), (7, 1), (131, 1), (6937379, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_43800962361397 : Nat.Prime 43800962361397 :=
  prime_of_lucas 6 [(2, 2), (3, 1), (41, 1), (10861, 1), (8196883, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_19353437 : Nat.Prime 19353437 :=
  prime_of_lucas 2 [(2, 2), (277, 1), (17467, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, trivial⟩

theorem prime_60018716061994831 : Nat.Prime 60018716061994831 :=
  prime_of_lucas 7 [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (777241, 1), (19353437, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_19353437, trivial⟩

theorem prime_4239602065187190872179 : Nat.Prime 4239602065187190872179 :=
  prime_of_lucas 2 [(2, 1), (3, 1), (61, 1), (193, 1), (60018716061994831, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_60018716061994831, trivial⟩

theorem prime_7427946019382605513260578233234962521 : Nat.Prime 7427946019382605513260578233234962521 :=
  prime_of_lucas 3 [(2, 3), (5, 1), (43800962361397, 1), (4239602065187190872179, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, prime_43800962361397, prime_4239602065187190872179, trivial⟩

theorem prime_15994076126984618329123851002118749004583184815459808099 : Nat.Prime 15994076126984618329123851002118749004583184815459808099 :=
  prime_of_lucas 2 [(2, 1), (10577321, 1), (101785224689, 1), (7427946019382605513260578233234962521, 1)]
    (by decide +kernel)
    ⟨by norm_num, prime_10577321, prime_101785224689, prime_7427946019382605513260578233234962521, trivial⟩

theorem prime_3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 : Nat.Prime 3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511 :=
  prime_of_lucas 19 [(2, 1), (5, 1), (19, 1), (263, 1), (5449, 1), (15601, 1), (370471, 1), (144471089338257942164514676806340723, 1), (15994076126984618329123851002118749004583184815459808099, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_144471089338257942164514676806340723, prime_15994076126984618329123851002118749004583184815459808099, trivial⟩

theorem prime_3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 : Nat.Prime 3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943 :=
  prime_of_lucas 3 [(2, 1), (3, 2), (11, 1), (31, 1), (161969, 1), (3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_3636410625392624440351547907325502812950802686368714273274221490761556277859337865760708490235892541081304511, trivial⟩

theorem prime_n521 : Nat.Prime n521 :=
  prime_of_lucas 3 [(2, 3), (7, 1), (11, 1), (1283, 1), (1458105463, 1), (1647781915921980690468599, 1), (3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943, 1)]
    (by decide +kernel)
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, prime_1458105463, prime_1647781915921980690468599, prime_3615194794881930010216942559103847593050265703173292383701371712350878926821661243755933835426896058418509759880171943, trivial⟩

end p521Prime

/-- `PRIME_P521`: 2⁵²¹ - 1 passes the Lucas–Lehmer test, which Mathlib's
`norm_num` extension runs. -/
theorem p521_prime : Nat.Prime p521 := by
  rw [show p521 = mersenne 521 by unfold mersenne p521; decide +kernel]
  exact lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)

/-- `PRIME_N521`. -/
theorem n521_prime : Nat.Prime n521 := p521Prime.prime_n521

instance : Fact (Nat.Prime p521) := ⟨p521_prime⟩

instance : Fact (3 < p521) := ⟨by simp [p521]⟩

instance : Fact (Nat.Prime n521) := ⟨n521_prime⟩

/-- P-521's curve over `ZMod p521`. -/
abbrev p521Curve := nist.curve p521 b521

theorem b521_ne_two : (b521 + 2) % p521 ≠ 0 ∧ (b521 + (p521 - 2)) % p521 ≠ 0 := by
  simp only [b521, p521]; decide

theorem p521OnCurve_G : p521OnCurve p521G := by
  simp only [p521OnCurve, nist.OnCurve, p521G, p521, b521]; decide

/-- n·G is infinity: the kernel computes (n - 1)·G and finds -G. -/
theorem p521_fromM_G : ∃ X : p521Curve.Point, nist.fromM X = p521G ∧ X ≠ 0 ∧ n521 • X = 0 :=
  nist.fromM_G b521_ne_two.1 b521_ne_two.2 (by simp [n521]) p521OnCurve_G (fuel := 521)
    (by decide +kernel)

/-- A multiple of G by a scalar in [1, n) has order n, as G does. -/
theorem p521_g_mult_order (d : Nat) (hd0 : 0 < d) (hd : d < n521) :
    nist.OrderOf p521 n521 (p521Pow p521G d) := by
  obtain ⟨X, hX, hX0, hn⟩ := p521_fromM_G
  rw [← hX]
  exact nist.mult_order X hX0 hn d hd0 hd

/-- A multiple of G by a scalar in [1, n) is a finite point of the curve. -/
theorem p521_g_mult (k : Nat) (hk0 : 0 < k) (hk : k < n521) :
    ∃ x y, p521Pow p521G k = some (x, y) ∧ p521OnCurve (some (x, y)) := by
  obtain ⟨X, hX, hX0, hn⟩ := p521_fromM_G
  rw [← hX]
  exact nist.mult_finite X hX0 hn k hk0 hk

end rind.spec
