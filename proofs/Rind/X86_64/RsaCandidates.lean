module
public import Rind.X86_64.RsaLoad
public import Rind.Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSA prime candidates

Draws may be arbitrary byte strings of the requested length.
Forcing the top two bits makes the product full-width even at the lower
bound, and forcing the bottom bit makes both inputs to derivation odd.
-/

namespace rind.x86_64.rsaGen
open rind.x86_64.rsa PrivKey

abbrev Size := mid.rsa_key_size.RsaKeySize

def Size.words : Size → Usize
  | .Rsa2048 => 16#usize
  | .Rsa3072 => 24#usize
  | .Rsa4096 => 32#usize
  | .Rsa6144 => 48#usize
  | .Rsa8192 => 64#usize

def Size.bits (s : Size) := 64 * s.words.val

theorem Size.bounds (s : Size) : 1024 ≤ s.bits ∧ s.words.val ≤ 64 := by cases s <;> decide

def Full (bits p : Nat) := 6 * 2 ^ (bits - 3) ≤ p ∧ p < 2 ^ bits ∧ p % 2 = 1

theorem full_product {bits p q : Nat} (hb : 3 ≤ bits) (hp : Full bits p) (hq : Full bits q) :
    (p * q).size = 2 * bits := by
  have hlow := Nat.mul_le_mul hp.1 hq.1
  have hhigh := Nat.mul_lt_mul_of_le_of_lt hp.2.1.le hq.2.1 (Nat.two_pow_pos _)
  have hh : (p * q).size ≤ 2 * bits := by
    rw [Nat.size_le, two_mul, pow_add]
    exact hhigh
  have hl : 2 * bits - 1 < (p * q).size := by
    rw [Nat.lt_size, show 2 * bits - 1 = 5 + ((bits - 3) + (bits - 3)) by omega, pow_add, pow_add]
    nlinarith
  omega

abbrev PrimeInt := low.posint.PosInt 64#usize
abbrev number (p : PrimeInt) := wordsNat (lowWords p p.used.val)
def Candidate (s : Size) (p : PrimeInt) := p.used = s.words ∧ Clean p ∧ Full s.bits (number p)

private theorem read_full (s : Size) (b : Slice U8) (hl : b.length = 8 * s.words.val)
    (hf : Full s.bits (beNat b.val)) :
    low.posint.PosInt.from_bytes 64#usize b ⦃ r => ∃ p, r = .Ok p ∧ Candidate s p ⦄ := by
  unfold low.posint.PosInt.from_bytes low.posint.PosInt.zero
  step with trim_leading_zeroes_spec as ⟨t, ht, htl, _⟩
  have hw := s.bounds.2
  have hb : 1024 ≤ 64 * s.words.val := s.bounds.1
  have hlen : t.length = 8 * s.words.val := by
    have h := beNat_lt t.val
    rw [ht, show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul] at h
    have h' : 2 ^ (s.bits - 3) ≤ beNat b.val := by have := hf.1; omega
    have hp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h' h)
    unfold Size.bits at hp
    unfold Slice.length at htl hl ⊢
    omega
  step as ⟨bound,hbound⟩
  rw [ite_eq_right (show ¬ t.len > bound by scalar_tac)]
  step as ⟨n, hn⟩
  have hn' : n.val = t.length / 8 := by rw [hn]; rfl
  step with from_bytes_loop0_spec (N := 64#usize) t (by scalar_tac) ⟨0#usize,n⟩ hn' (by simp)
    ⟨Array.repeat 64#usize 0#u64,0#usize⟩ ⟨rfl, [], rfl, by simp, by simp [wordsNat_nil]⟩ as ⟨r, hr⟩
  obtain ⟨_,ws,hws,hrw,he⟩ := hr
  step as ⟨rem,hrem⟩
  have hrem' : rem.val = 0 := by scalar_tac
  step with from_bytes_loop1_spec t ⟨0#usize,rem⟩ (by simp; omega) (by simp; omega)
    (by simp) 0#u64 (by simp [beNat, leNat]) as ⟨top, htop⟩
  have hzero : top = 0#u64 := UScalar.eq_of_val_eq (by simpa [hrem', beNat, leNat] using htop)
  have hn'' : n = s.words := UScalar.eq_of_val_eq (by omega)
  have he' : beNat b.val = wordsNat ws := by
    rw [ht, show t.val.length - 8 * (t.length/8) = 0 by rw [← Slice.length]; omega] at he
    simpa [beNat,leNat] using he
  have hw' : ws.length = n.val := hws.trans hn'.symm
  simp only [hzero, bne_self_eq_false, Bool.false_eq_true, ite_false, WP.spec_ok]
  refine ⟨_, rfl, hn'', ?_, ?_⟩
  · simp only [Clean, lowWords, hrw, List.take_left' hw', wordsNat_append, wordsNat_replicate_zero, mul_zero, add_zero]
  · simpa only [number, lowWords, hrw, List.take_left' hw', he'] using hf

private theorem forced (s : Size) (b : Slice U8) (hl : b.length = 8 * s.words.val)
    (hhi : 192 ≤ b.val[0]!.val) (hlo : b.val[b.length - 1]!.val % 2 = 1) :
    Full s.bits (beNat b.val) := by
  have hb : 1024 ≤ 64 * s.words.val := s.bounds.1
  have hn : 0 < b.val.length := by rw [← Slice.length]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [beNat_head b.val hn, show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
    have hp : s.bits - 3 = 5 + 8 * (b.val.length - 1) := by unfold Size.bits; rw [← Slice.length]; omega
    rw [hp, pow_add, ← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ hhi) (Nat.le_add_right _ _)
  · have h := beNat_lt b.val
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul, ← Slice.length, hl] at h
    simpa [Size.bits, ← Nat.mul_assoc] using h
  · have he := beNat_append (b.val.take (b.length-1)) (b.val.drop (b.length-1))
    have h : b.length-1 < b.val.length := by rw [← Slice.length]; omega
    rw [List.take_append_drop, List.drop_eq_getElem_cons h,
      List.drop_of_length_le (by rw [← Slice.length]; omega)] at he
    rw [he, List.length_singleton, pow_one, show beNat [b.val[b.length-1]] = b.val[b.length-1].val by simp [beNat,leNat],
      ← getElem!_pos]
    omega

theorem candidate_spec (s : Size) (b : Slice U8) (hl : b.length = 8 * s.words.val) :
    mid.rsa_priv.generate.candidate b ⦃ r _ => ∃ p, r = .Ok p ∧ Candidate s p ⦄ := by
  have hb : 1024 ≤ 64 * s.words.val := s.bounds.1
  unfold mid.rsa_priv.generate.candidate
  simp only [lift,bind_ok]
  step as ⟨u,_⟩
  step as ⟨t,ht⟩
  have htl : t.length = 8 * s.words.val := by simp [ht,hl]
  step as ⟨j,hj⟩
  step as ⟨v,_⟩
  step as ⟨z,hz⟩
  have hzl : z.length = 8 * s.words.val := by simp [hz,htl]
  have hj' : j.val = z.length - 1 := by scalar_tac
  have hhi : 192 ≤ z.val[0]!.val := by
    rw [hz, Slice.set_val_eq, rind.Loop.getElem!_set_ne _ _ _ _ (by omega), ht, Slice.set_val_eq, show (0#usize).val = 0 by rfl,
      rind.Loop.getElem!_set_self _ _ _ (by rw [← Slice.length]; omega), UScalar.val_or]
    exact Nat.right_le_or
  have hlo : z.val[z.length-1]!.val % 2 = 1 := by
    rw [← hj', hz, Slice.set_val_eq, rind.Loop.getElem!_set_self _ _ _ (by rw [← Slice.length]; omega), UScalar.val_or]
    rw [← Nat.and_one_is_mod, Nat.and_or_distrib_right, show (1#u8).val = 1 by rfl, Nat.and_self,
      Nat.and_one_is_mod]
    rcases (show v.val % 2 = 0 ∨ v.val % 2 = 1 by omega) with h | h <;> rw [h] <;> decide
  step with read_full s z hzl (forced s z hzl hhi hlo) as ⟨r,p,hr,hp⟩
  exact ⟨p,hr,hp⟩
end rind.x86_64.rsaGen
