module
public import Rind.Exec.Rsa
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.ModEq
@[expose] public section

/-!
# RSA's CRT private operation is `m^d mod n`

RFC 8017 gives the private key two forms: `(n, d)`, and `(p, q, dP, dQ, qInv)`
for the CRT. For prime `p` and `q` and components that meet `CrtRelations`,
the CRT operation, `rsasp1Crt`, is `m^d mod n` for every `m < n`, and `e`
inverts it. By Fermat's little theorem, exponents congruent modulo `p - 1`
agree modulo `p`, a representative divisible by `p` included, and Garner's
recombination is the only value below `n` with both residues.
-/

namespace rind.spec.rsa

/-- RFC 8017's relations between a private key's components, which
`RsaPrivateKey::new` checks: `n = p·q`; `dP` is `d mod (p - 1)` and inverts
`e` modulo `p - 1`, and `dQ` the same for `q`; and `qInv` is below `p` and
inverts `q` modulo `p`. They leave the primality of `p` and `q` out. -/
def CrtRelations (N P Q D DP DQ QINV E : Nat) : Prop :=
  N = P * Q ∧ DP = D % (P - 1) ∧ DP * E % (P - 1) = 1 ∧ DQ = D % (Q - 1) ∧ DQ * E % (Q - 1) = 1 ∧
    QINV < P ∧ QINV * Q % P = 1

/-- Fermat's little theorem for positive exponents congruent modulo `p - 1`,
of any base. -/
theorem pow_modEq_of_prime {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (h : a ≡ b [MOD p - 1]) (m : ℕ) : m ^ a ≡ m ^ b [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  by_cases hm : (m : ZMod p) = 0
  · simp [hm, ha.ne', hb.ne']
  · have h1 := ZMod.pow_card_sub_one_eq_one hm
    rw [pow_eq_pow_mod a h1, pow_eq_pow_mod b h1, h]

/-- One prime's reduced exponent and its inverse: what the relations say of
`(p, dP)` and of `(q, dQ)` alike. -/
theorem reduced_exponent {p d dp e : ℕ} (hdp : dp = d % (p - 1)) (he : dp * e % (p - 1) = 1) :
    0 < dp ∧ 0 < d ∧ 0 < e ∧ dp ≡ d [MOD p - 1] ∧ d * e ≡ 1 [MOD p - 1] := by
  have hpos : 0 < dp * e := Nat.pos_of_ne_zero fun h => by simp [h] at he
  have hdp0 := Nat.pos_of_mul_pos_right hpos
  have hmod : dp ≡ d [MOD p - 1] := by rw [hdp]; exact Nat.mod_modEq _ _
  have h1 : 1 % (p - 1) = 1 := by simpa only [he] using Nat.mod_mod (dp * e) (p - 1)
  refine ⟨hdp0, Nat.pos_of_ne_zero fun h => ?_, Nat.pos_of_mul_pos_left hpos, hmod, ?_⟩
  · simp [hdp, h] at hdp0
  · exact (hmod.symm.mul_right e).trans (he.trans h1.symm)

namespace CrtRelations

variable {N P Q D DP DQ QINV E : ℕ}

theorem d_pos (h : CrtRelations N P Q D DP DQ QINV E) : 0 < D :=
  (reduced_exponent h.2.1 h.2.2.1).2.1

theorem e_pos (h : CrtRelations N P Q D DP DQ QINV E) : 0 < E :=
  (reduced_exponent h.2.1 h.2.2.1).2.2.1

/-- `qInv` exists only for coprime primes, so distinct ones. -/
theorem coprime (h : CrtRelations N P Q D DP DQ QINV E) : P.Coprime Q := by
  obtain ⟨-, -, -, -, -, hi, hinv⟩ := h
  have h1 : 1 % P = 1 := by simpa only [hinv] using Nat.mod_mod (QINV * Q) P
  exact (Nat.coprime_of_mul_modEq_one QINV (by
    rw [mul_comm]; exact hinv.trans h1.symm)).symm

/-- RSASP1's two forms agree: Garner's CRT recombination of the powers modulo
each prime is `m^d mod n`. -/
theorem rsasp1Crt_eq (h : CrtRelations N P Q D DP DQ QINV E) (hP : P.Prime) (hQ : Q.Prime)
    (m : ℕ) : rsasp1Crt P Q DP DQ QINV m = m ^ D % N := by
  have hc := h.coprime
  obtain ⟨rfl, hdp, hep, hdq, heq, -, hinv⟩ := h
  obtain ⟨hdp0, hd0, -, hdpd, -⟩ := reduced_exponent hdp hep
  obtain ⟨hdq0, -, -, hdqd, -⟩ := reduced_exponent hdq heq
  have hP0 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne_zero
  unfold rsasp1Crt
  set s₁ := m ^ DP % P
  set s₂ := m ^ DQ % Q
  set t := (((s₁ : ℤ) - s₂) * QINV % (P : ℤ)).toNat
  have ht : (t : ℤ) = ((s₁ : ℤ) - s₂) * QINV % (P : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hP0)
  have htP : t < P := by
    have := Int.emod_lt_of_pos (((s₁ : ℤ) - s₂) * QINV) (by exact_mod_cast hP.pos : (0 : ℤ) < P)
    omega
  have hs₂ : s₂ < Q := Nat.mod_lt _ hQ.pos
  have hlt : s₂ + Q * t < P * Q := by
    calc s₂ + Q * t < Q * (t + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ Q * P := Nat.mul_le_mul_left _ htP
      _ = P * Q := mul_comm _ _
  have hq : s₂ + Q * t ≡ m ^ D [MOD Q] := by
    have h1 : s₂ + Q * t ≡ s₂ [MOD Q] := by simp [Nat.ModEq]
    exact h1.trans ((Nat.mod_modEq _ _).trans (pow_modEq_of_prime hQ hdq0 hd0 hdqd m))
  have hp : s₂ + Q * t ≡ m ^ D [MOD P] := by
    refine Nat.ModEq.trans ?_ ((Nat.mod_modEq _ _).trans (pow_modEq_of_prime hP hdp0 hd0 hdpd m))
    have hi : (QINV : ZMod P) * Q = 1 := by
      rw [← Nat.cast_mul, ← ZMod.natCast_mod, hinv, Nat.cast_one]
    have htz : (t : ZMod P) = ((s₁ : ZMod P) - s₂) * QINV := by
      have := congrArg (Int.cast : ℤ → ZMod P) ht
      rwa [ZMod.intCast_mod, Int.cast_natCast, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
        Int.cast_natCast, Int.cast_natCast] at this
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [htz]
    linear_combination ((s₁ : ZMod P) - s₂) * hi
  rw [← Nat.mod_eq_of_lt hlt]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hp, hq⟩

/-- `e` inverts the private operation, so rind's fault check passes on every
result a correct computation gives. -/
theorem pow_pow_eq (h : CrtRelations N P Q D DP DQ QINV E) (hP : P.Prime) (hQ : Q.Prime)
    {m : ℕ} (hm : m < N) : (m ^ D % N) ^ E % N = m := by
  have hc := h.coprime
  obtain ⟨rfl, hdp, hep, hdq, heq, -, -⟩ := h
  obtain ⟨-, hd0, he0, -, hdep⟩ := reduced_exponent hdp hep
  obtain ⟨-, -, -, -, hdeq⟩ := reduced_exponent hdq heq
  have hde := Nat.mul_pos hd0 he0
  rw [← Nat.pow_mod, ← pow_mul]
  conv_rhs => rw [← Nat.mod_eq_of_lt hm, ← pow_one m]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
    ⟨pow_modEq_of_prime hP hde one_pos hdep m, pow_modEq_of_prime hQ hde one_pos hdeq m⟩

/-- The fault check, on the CRT form it runs over. -/
theorem rsasp1Crt_pow (h : CrtRelations N P Q D DP DQ QINV E) (hP : P.Prime) (hQ : Q.Prime)
    {m : ℕ} (hm : m < N) : rsasp1Crt P Q DP DQ QINV m ^ E % N = m := by
  rw [h.rsasp1Crt_eq hP hQ, h.pow_pow_eq hP hQ hm]

/-- The modulus is odd: each prime is at least three, since `p - 1` leaves a
remainder of one. -/
theorem odd (h : CrtRelations N P Q D DP DQ QINV E) (hP : P.Prime) (hQ : Q.Prime) : N % 2 = 1 := by
  obtain ⟨rfl, -, hep, -, heq, -, -⟩ := h
  have hp2 : P ≠ 2 := by rintro rfl; simp [Nat.mod_one] at hep
  have hq2 : Q ≠ 2 := by rintro rfl; simp [Nat.mod_one] at heq
  exact Nat.odd_iff.mp ((hP.odd_of_ne_two hp2).mul (hQ.odd_of_ne_two hq2))

end CrtRelations

end rind.spec.rsa
