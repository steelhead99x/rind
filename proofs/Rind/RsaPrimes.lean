module
public import Rind.Pratt
@[expose] public section

/-!
# Primes for the RSA witnesses

RSA's signing and decryption theorems take prime factors, so their hypothesis
witnesses need keys whose factors the kernel accepts as prime: two of 1024
bits and two of 2048. Each is `k·2ᵃ + 1` for a small prime `k`, so Lucas's
test needs only the factors 2 and `k`.
-/

namespace rind.spec.rsa

/-- Lucas's test of `k·2ᵃ + 1`, for a prime `k`, with witness 3. -/
theorem prime_of_factor {p k a : ℕ} (hk : k.Prime) (hp : p = k * 2 ^ a + 1) (hlt : p - 1 < 2 ^ 2048)
    (h : (powMod p 2048 3 (p - 1) == 1 && powMod p 2048 3 ((p - 1) / 2) != 1 &&
      powMod p 2048 3 ((p - 1) / k) != 1) = true) : p.Prime := by
  have hp2 : 2 ≤ p := by
    have := Nat.mul_pos hk.pos (Nat.two_pow_pos a)
    omega
  have hpow (e : ℕ) (he : e ≤ p - 1) : ((3 : ℕ) : ZMod p) ^ e = 1 ↔ powMod p 2048 3 e = 1 := by
    rw [zmod_pow_eq_one hp2, powMod_eq p 2048 3 e (he.trans_lt hlt)]
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine lucas_primality p ((3 : ℕ) : ZMod p) ((hpow _ le_rfl).mpr h1) fun q hq hdvd => ?_
  rw [ne_eq, hpow _ (Nat.div_le_self _ _)]
  rw [hp, Nat.add_sub_cancel] at hdvd
  rcases (Nat.Prime.dvd_mul hq).mp hdvd with hd | hd
  · rwa [(Nat.prime_dvd_prime_iff_eq hq hk).mp hd]
  · rwa [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd)]

/-- A 1024-bit prime. -/
abbrev prime1024P : ℕ := 32429 * 2 ^ 1009 + 1
/-- A 1024-bit prime, whose product with `prime1024P` has 2048 bits. -/
abbrev prime1024Q : ℕ := 32213 * 2 ^ 1009 + 1
/-- A 2048-bit prime. -/
abbrev prime2048P : ℕ := 116009 * 2 ^ 2031 + 1
/-- A 2048-bit prime, whose product with `prime2048P` has 4096 bits. -/
abbrev prime2048Q : ℕ := 112061 * 2 ^ 2031 + 1

theorem prime1024P_prime : prime1024P.Prime :=
  prime_of_factor (k := 32429) (by norm_num) rfl (by decide +kernel) (by decide +kernel)
theorem prime1024Q_prime : prime1024Q.Prime :=
  prime_of_factor (k := 32213) (by norm_num) rfl (by decide +kernel) (by decide +kernel)
theorem prime2048P_prime : prime2048P.Prime :=
  prime_of_factor (k := 116009) (by norm_num) rfl (by decide +kernel) (by decide +kernel)
theorem prime2048Q_prime : prime2048Q.Prime :=
  prime_of_factor (k := 112061) (by norm_num) rfl (by decide +kernel) (by decide +kernel)

end rind.spec.rsa
