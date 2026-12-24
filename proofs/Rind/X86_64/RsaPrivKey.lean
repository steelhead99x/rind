module
public import Rind.RsaCrt
public import Rind.X86_64.RsaPrivate
public import Rind.X86_64.RsaKey
public import Rind.X86_64.CtEqual
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

-- BEGIN x86_64
/-!
# RSA private key loading on x86_64

`RsaPrivateKey::new` checks a key's components as aws-lc's `RSA_check_key`
does, all but primality, and computes the Montgomery constants the private
operation takes. `rsa_private_key_new_spec` proves that a key it returns
meets `PrivKeyInv`, which `private_op_spec` takes, and holds the values it
was given, and that those meet `CrtRelations`, RFC 8017's relations between
the components: `n = p·q`, `dP = d mod (p - 1)`, `dP·e ≡ 1 (mod p - 1)`, the
same for `q`, and `qInv < p` with `qInv·q ≡ 1 (mod p)`. Beyond the entry
guard and the inputs' representation (each within its width, its words above
that width zero for the primes and CRT parameters), it assumes that
`HaveAvx512ForRsa`'s CPU check returns, for AVX-512 IFMA, and
that `MontProducts` holds at the wider prime's width. Where `IfmaCrt::new`
sets pyca/verified-garbage's AVX-512 IFMA CRT up, `precompute_spec` proves
its Montgomery constants against `CrtTable`, as `IfmaCrtInv` states.
`RsaPrivateKey::new` accepts exactly `PrivKeyOk`. Each prime sets its own width for checking
its exponent. The CRT then uses the wider width, even for unequal primes.
-/
-- END x86_64
-- aarch64: /-! RSA private key loading on aarch64. The constructor checks the CRT relations and prepares the Montgomery constants. -/

namespace rind.x86_64

open rind.x86_64.rsa

namespace PrivKey

/-! ## The `PosInt` helpers key loading runs -/

/-- `p`'s words above its width are zero: the whole array is its value. Every
`PosInt` rind makes keeps this. -/
def Clean {N : Usize} (p : low.posint.PosInt N) : Prop :=
  wordsNat p.words.val = wordsNat (lowWords p p.used)

theorem clean_lowWords {N : Usize} {p : low.posint.PosInt N} (hc : Clean p) (hu : p.used.val ≤ N.val)
    {k : Nat} (hk : p.used.val ≤ k) :
    wordsNat (lowWords p k) = wordsNat (lowWords p p.used) := by
  have hlt := wordsNat_lt' (lowWords p p.used)
  rw [lowWords_length p hu] at hlt
  have h : wordsNat (lowWords p k) = wordsNat p.words.val % 2 ^ (64 * k) := wordsNat_take_mod _ _
  rw [h, hc]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- The words of a clean value above its width are zeros. -/
theorem clean_drop {N : Usize} {p : low.posint.PosInt N} (hc : Clean p) (hu : p.used.val ≤ N.val) :
    p.words.val.drop p.used.val = List.replicate (N.val - p.used.val) 0#u64 := by
  have hsplit := wordsNat_take_drop p.words.val p.used.val
  have hlen : (p.words.val.take p.used.val).length = p.used.val := by simp; omega
  have h0 : wordsNat (p.words.val.drop p.used.val) = 0 := by
    have : wordsNat p.words.val = wordsNat (p.words.val.take p.used.val) := hc
    rw [hlen] at hsplit
    have hpos : 0 < 2 ^ (64 * p.used.val) := by positivity
    rcases Nat.mul_eq_zero.mp (show 2 ^ (64 * p.used.val) * wordsNat (p.words.val.drop p.used.val) = 0 by
      omega) with h | h
    · omega
    · exact h
  apply wordsNat_inj
  · simp
  · rw [h0, wordsNat_replicate_zero]

theorem wordsNat_take_add (l : List U64) (a b : Nat) :
    wordsNat (l.take (a + b)) = wordsNat (l.take a) + 2 ^ (64 * min a l.length) * wordsNat ((l.drop a).take b) := by
  rw [List.take_add, wordsNat_append]
  simp

theorem wordsNat_eq_zero_iff (l : List U64) : wordsNat l = 0 ↔ ∀ x ∈ l, x.val = 0 := by
  induction l with
  | nil => simp [wordsNat_nil]
  | cons y l ih =>
    rw [wordsNat_cons, List.forall_mem_cons, ← ih]
    have : (0 : Nat) < 2 ^ 64 := by norm_num
    constructor
    · intro h
      refine ⟨by omega, ?_⟩
      rcases Nat.mul_eq_zero.mp (show 2 ^ 64 * wordsNat l = 0 by omega) with h' | h'
      · omega
      · exact h'
    · rintro ⟨h1, h2⟩; rw [h1, h2]; simp

/-- `fit`'s loop zeroes the words from `words` to the width, and `high` is zero
just when they all were. -/
theorem fit_loop_spec {N : Usize} (w0 : List U64) (hw0 : w0.length = N.val) (words used : Usize)
    (huN : used.val ≤ N.val) (iter : core.ops.range.Range Usize)
    (a : Std.Array U64 N) (high : U64) (hend : iter.end = used) (hs1 : words.val ≤ iter.start.val)
    (hs2 : iter.start.val ≤ used.val)
    (ha : a.val = w0.take words.val ++ List.replicate (iter.start.val - words.val) 0#u64 ++
      w0.drop iter.start.val)
    (hh : high.val = 0 ↔ ∀ x ∈ (w0.drop words.val).take (iter.start.val - words.val), x.val = 0) :
    low.posint.PosInt.fit_loop iter a high ⦃ r =>
      r.1.val = w0.take words.val ++ List.replicate (used.val - words.val) 0#u64 ++ w0.drop used.val ∧
      (r.2.val = 0 ↔ ∀ x ∈ (w0.drop words.val).take (used.val - words.val), x.val = 0) ⦄ := by
  unfold low.posint.PosInt.fit_loop
  apply loop.spec_decr_nat (fun st => used.val - st.1.start.val)
    (fun st : core.ops.range.Range Usize × Std.Array U64 N × U64 =>
      st.1.end = used ∧ words.val ≤ st.1.start.val ∧ st.1.start.val ≤ used.val ∧
      st.2.1.val = w0.take words.val ++ List.replicate (st.1.start.val - words.val) 0#u64 ++
        w0.drop st.1.start.val ∧
      (st.2.2.val = 0 ↔ ∀ x ∈ (w0.drop words.val).take (st.1.start.val - words.val), x.val = 0))
  · rintro ⟨it, a, h⟩ ⟨he, hs1, hs2, ha, hh⟩
    simp only at he hs1 hs2 ha hh ⊢
    unfold low.posint.PosInt.fit_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      simp only
      rw [he] at hlt hen
      have hj : it.start.val < w0.length := by omega
      set P := w0.take words.val ++ List.replicate (it.start.val - words.val) 0#u64 with hP
      have hpre : P.length = it.start.val := by rw [hP]; simp; omega
      have hav : a.val = P ++ w0[it.start.val]'hj :: w0.drop (it.start.val + 1) := by
        rw [ha, List.drop_eq_getElem_cons hj]
      have hal : it.start.val < a.val.length := by
        rw [hav]; simp only [List.length_append, List.length_cons, List.length_drop, hpre]; omega
      step as ⟨x, hx⟩
      have hxv : x = w0[it.start.val]'hj := by
        rw [hx]
        simp only [List.getElem_of_eq hav]
        rw [List.getElem_append_right (le_of_eq hpre)]
        simp [hpre]
      step as ⟨h1, hh1, _⟩
      step as ⟨a1, ha1⟩
      have hn : it'.start.val - words.val = (it.start.val - words.val) + 1 := by omega
      refine ⟨by rw [hen], by omega, by omega, ?_, ?_, by omega⟩
      · rw [ha1, Std.Array.set_val_eq, hav, List.set_append_right _ _ (le_of_eq hpre), hpre,
          Nat.sub_self, List.set_cons_zero, hn, hst, List.replicate_succ', hP]
        simp
      · rw [hn, List.take_add_one, hh1, UScalar.val_or, Nat.or_eq_zero_iff, hh]
        have hget : (w0.drop words.val)[it.start.val - words.val]? = some (w0[it.start.val]'hj) := by
          rw [List.getElem?_drop]
          simp [show words.val + (it.start.val - words.val) = it.start.val by omega, hj]
        rw [hget, ← hxv]
        simp [or_imp, forall_and]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      have hu : it.start.val = used.val := by rw [he] at hlt; omega
      rw [hu] at ha hh
      exact ⟨ha, hh⟩
  · exact ⟨hend, hs1, hs2, ha, hh⟩

/-- `fit`'s loop over an empty range changes nothing. -/
theorem fit_loop_empty {N : Usize} (iter : core.ops.range.Range Usize) (a : Std.Array U64 N) (high : U64)
    (h : ¬ iter.start.val < iter.end.val) :
    low.posint.PosInt.fit_loop iter a high ⦃ r => r.1 = a ∧ r.2 = high ⦄ := by
  unfold low.posint.PosInt.fit_loop
  apply loop.spec_decr_nat (fun _ => 0)
    (fun st : core.ops.range.Range Usize × Std.Array U64 N × U64 => st = (iter, a, high))
  · rintro ⟨it, a', h'⟩ hst
    simp only [Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl, rfl⟩ := hst
    unfold low.posint.PosInt.fit_loop.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
    subst ho'
    simp [WP.spec_ok]
  · rfl

/-- `fit` sets a clean value's width to `words`, keeping its value modulo
`2^(64·words)`, and returns whether the value fits there. -/
theorem fit_spec {N : Usize} (self : low.posint.PosInt N) (words : Usize) (hw : words.val ≤ N.val)
    (hu : self.used.val ≤ N.val) (hc : Clean self) :
    low.posint.PosInt.fit self words ⦃ r => r.2.used = words ∧ Clean r.2 ∧
      wordsNat (lowWords r.2 words) = wordsNat (lowWords self self.used) % 2 ^ (64 * words.val) ∧
      r.1.val = if wordsNat (lowWords self self.used) < 2 ^ (64 * words.val) then 1 else 0 ⦄ := by
  unfold low.posint.PosInt.fit
  have hwN : (words ≤ N) = true := by simp; scalar_tac
  simp only [massert, hwN, ↓reduceIte, bind_ok]
  have hw0 : self.words.val.length = N.val := by simp
  have hz := clean_drop hc hu
  set V := wordsNat (lowWords self self.used) with hV
  have hVlt : V < 2 ^ (64 * self.used.val) := by
    have := wordsNat_lt' (lowWords self self.used); rwa [lowWords_length self hu] at this
  have htake : wordsNat (self.words.val.take words.val) = V % 2 ^ (64 * words.val) := by
    rw [wordsNat_take_mod, hc]
  by_cases hwu : words.val ≤ self.used.val
  · step with fit_loop_spec self.words.val hw0 words self.used hu
      { start := words, «end» := self.used } self.words 0#u64 rfl le_rfl hwu
      (by simp) (by simp) as ⟨a, high, ha, hh⟩
    step as ⟨z, hzr⟩
    have ha' : a.val = self.words.val.take words.val ++ List.replicate (N.val - words.val) 0#u64 := by
      rw [ha, hz, List.append_assoc, List.replicate_append_replicate]; congr 2; omega
    have hlow : lowWords ({ words := a, used := words } : low.posint.PosInt N) words =
        self.words.val.take words.val := by
      show a.val.take words.val = _
      rw [ha', List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp)]
    have hh0 : high = 0#u64 ↔ high.val = 0 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact (UScalar.eq_equiv high 0#u64).mpr (by rw [h]; rfl)
    refine ⟨?_, by rw [hlow, htake], ?_⟩
    · show wordsNat a.val = wordsNat (lowWords ({ words := a, used := words } : low.posint.PosInt N) words)
      rw [hlow, ha', wordsNat_append, wordsNat_replicate_zero, mul_zero, add_zero]
    · have hsplit := wordsNat_take_add self.words.val words.val (self.used.val - words.val)
      rw [show words.val + (self.used.val - words.val) = self.used.val by omega,
        Nat.min_eq_left (by omega)] at hsplit
      have hVu : V = wordsNat (self.words.val.take self.used.val) := rfl
      rw [← hVu] at hsplit
      have hwlt := wordsNat_lt' (self.words.val.take words.val)
      rw [List.length_take, Nat.min_eq_left (by omega)] at hwlt
      have hiff : high.val = 0 ↔ V < 2 ^ (64 * words.val) := by
        rw [hh, ← wordsNat_eq_zero_iff]
        constructor
        · intro h0; rw [hsplit, h0]; omega
        · intro hlt
          by_contra hne
          have : 2 ^ (64 * words.val) ≤ 2 ^ (64 * words.val) * wordsNat ((self.words.val.drop words.val).take
              (self.used.val - words.val)) := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
          omega
      rw [hzr]
      by_cases hv : V < 2 ^ (64 * words.val)
      · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv]
      · rw [ite_eq_right (fun h => hv (hiff.mp h)), ite_eq_right hv]
  · step with fit_loop_empty { start := words, «end» := self.used } self.words 0#u64 (by simp; omega)
      as ⟨a, high, ha, hh⟩
    subst ha hh
    step as ⟨z, hzr⟩
    have hmod : V % 2 ^ (64 * words.val) = V :=
      Nat.mod_eq_of_lt (lt_of_lt_of_le hVlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    refine ⟨?_, htake, ?_⟩
    · show wordsNat self.words.val = wordsNat (self.words.val.take words.val)
      rw [htake, hmod, hc]
    · have hv : V < 2 ^ (64 * words.val) := by rw [← hmod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      rw [hzr, ite_eq_left trivial, ite_eq_left hv]

/-! ## `reduce_even`: a value modulo an even modulus -/

theorem size_u64 : U64.size = 2 ^ 64 := by
  simp [U64.size, U64.numBits]

/-- A nonzero word or its negation reaches the top bit. -/
theorem nonzero_top (x : BitVec 64) (hx : x.toNat ≠ 0) : (x ||| -x).toNat >>> 63 = 1 := by
  have hlt := x.isLt
  rw [BitVec.toNat_or, BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega : 2 ^ 64 - x.toNat < 2 ^ 64)]
  have h1 : x.toNat ≤ x.toNat ||| (2 ^ 64 - x.toNat) := Nat.left_le_or
  have h2 : 2 ^ 64 - x.toNat ≤ x.toNat ||| (2 ^ 64 - x.toNat) := Nat.right_le_or
  have h3 : x.toNat ||| (2 ^ 64 - x.toNat) < 2 ^ 64 := Nat.or_lt_two_pow hlt (by omega)
  rw [Nat.shiftRight_eq_div_pow]
  omega

/-- The value barrier `low::ct::opaque` on a word, the identity. -/
theorem posint_opaque_eq (x : U64) : low.ct.opaque U64.Insts.RindLowCtOpaque x = ok x := by
  simp [low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]

theorem nonzero_spec (x : U64) :
    low.posint.nonzero x ⦃ r => r.val = if x.val = 0 then 0 else 1 ⦄ := by
  unfold low.posint.nonzero core.num.U64.wrapping_neg
  simp only [lift, bind_ok, posint_opaque_eq]
  step as ⟨r, hr⟩
  rw [hr]
  split
  · rename_i h
    have : x = 0#u64 := UScalar.eq_of_val_eq (by simpa using h)
    subst this
    rfl
  · rename_i h
    show (x.bv ||| -x.bv).toNat >>> 63 = 1
    exact nonzero_top x.bv h

theorem mask_spec (bit : U64) (hb : bit.val ≤ 1) :
    low.posint.mask bit ⦃ r => r.val = if bit.val = 0 then 0 else 2 ^ 64 - 1 ⦄ := by
  unfold low.posint.mask
  simp only [lift, bind_ok, posint_opaque_eq, WP.spec_ok]
  rcases (show bit.val = 0 ∨ bit.val = 1 by omega) with h | h <;>
    simp [core.num.U64.wrapping_sub_val_eq, size_u64, h]

theorem not_val (x : U64) : (~~~x).val = 2 ^ 64 - 1 - x.val := by
  show (~~~x.bv).toNat = _
  rw [BitVec.toNat_not]
  rfl

theorem and_bits (a b : U64) (ha : a.val ≤ 1) (hb : b.val ≤ 1) : (a &&& b).val = a.val * b.val := by
  rw [UScalar.val_and]
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h <;>
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with h' | h' <;> rw [h, h'] <;> decide

theorem and_keep (x keep : U64) (c : Nat) (hc : keep.val = if c = 0 then 0 else 2 ^ 64 - 1) (hc1 : c ≤ 1) :
    (x &&& keep).val = c * x.val := by
  rw [UScalar.val_and, hc]
  rcases (show c = 0 ∨ c = 1 by omega) with h | h
  · simp [h]
  · rw [h, ite_eq_right (by norm_num), Nat.and_two_pow_sub_one_eq_mod, one_mul]
    exact Nat.mod_eq_of_lt (by have := x.hBounds; simpa using this)

theorem from_bool_val (b : Bool) : (core.convert.num.FromU64Bool.from b).val = b.toNat := by
  cases b <;> rfl

/-- A subtraction modulo `S` that does not wrap. -/
theorem wrap_sub_val {x y S : Nat} (hy : y ≤ x) (hx : x < S) : (x + (S - y)) % S = x - y := by
  rw [show x + (S - y) = (x - y) + S by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- `sub_borrow`: `x - y - b` as its difference word less `2^64` times its
borrow, 0 or 1. -/
theorem posint_sub_borrow_spec (x y b : U64) (hb : b.val ≤ 1) :
    low.posint.sub_borrow x y b ⦃ d o => o.val ≤ 1 ∧
      (x.val : Int) - y.val - b.val = d.val - 2 ^ 64 * o.val ⦄ := by
  unfold low.posint.sub_borrow
  step with lift_spec as ⟨diff, b1, h1⟩
  step with lift_spec as ⟨diff1, b2, h2⟩
  step with lift_spec as ⟨i, hi⟩
  simp only [posint_opaque_eq, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  rw [hi, from_bool_val]
  have ho1 := core.num.U64.overflowing_sub_eq x y
  rw [← h1] at ho1
  have ho2 := core.num.U64.overflowing_sub_eq diff b
  rw [← h2] at ho2
  simp only [UScalar.size, UScalarTy.numBits] at ho1 ho2
  have hword := sub_word x.val y.val b.val diff.val diff1.val b1 b2 (by scalar_tac) (by scalar_tac) hb ho1 ho2
  exact ⟨by cases (b1 || b2) <;> simp, hword⟩

/-- `add_carry`: `x + y + c` as its sum word plus `2^64` times its carry, 0
or 1. -/
theorem posint_add_carry_spec (x y c : U64) (hc : c.val ≤ 1) :
    low.posint.add_carry x y c ⦃ s o => o.val ≤ 1 ∧ x.val + y.val + c.val = s.val + 2 ^ 64 * o.val ⦄ := by
  unfold low.posint.add_carry
  step with lift_spec as ⟨sum0, c1, h1⟩
  step with lift_spec as ⟨sum1, c2, h2⟩
  step with lift_spec as ⟨i, hi⟩
  simp only [posint_opaque_eq, bind_ok, WP.spec_ok, WP.uncurry'_pair]
  rw [hi, from_bool_val]
  have ho1 := core.num.U64.overflowing_add_eq x y
  rw [← h1] at ho1
  have ho2 := core.num.U64.overflowing_add_eq sum0 c
  rw [← h2] at ho2
  simp only [UScalar.size, UScalar.max, UScalarTy.numBits] at ho1 ho2
  have hword := add_word x.val y.val c.val sum0.val sum1.val c1 c2 (by scalar_tac) (by scalar_tac) hc ho1 ho2
  exact ⟨by cases (c1 || c2) <;> simp, hword⟩

/-- `borrow_u128`: 1 if `x < y`, else 0, from the two words' borrows. -/
theorem posint_borrow_u128_spec (x y : U128) :
    low.posint.borrow_u128 x y ⦃ r => r.val = if x.val < y.val then 1 else 0 ⦄ := by
  unfold low.posint.borrow_u128
  have hxb : x.val < 2 ^ 128 := x.hBounds
  have hyb : y.val < 2 ^ 128 := y.hBounds
  step with lift_spec as ⟨xl, hxl⟩
  step with lift_spec as ⟨yl, hyl⟩
  step with posint_sub_borrow_spec xl yl 0#u64 (by decide) as ⟨d0, b0, hb0, h0⟩
  step as ⟨xs, hxs, _⟩
  step with lift_spec as ⟨xh, hxh⟩
  step as ⟨ys, hys, _⟩
  step with lift_spec as ⟨yh, hyh⟩
  step with posint_sub_borrow_spec xh yh b0 hb0 as ⟨d1, b1, hb1, h1⟩
  have hxlv : xl.val = x.val % 2 ^ 64 := by rw [hxl, UScalar.cast_val_eq]; rfl
  have hylv : yl.val = y.val % 2 ^ 64 := by rw [hyl, UScalar.cast_val_eq]; rfl
  have hxhv : xh.val = x.val / 2 ^ 64 := by
    rw [hxh, UScalar.cast_val_eq, hxs]
    show (x.val >>> 64) % 2 ^ 64 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
  have hyhv : yh.val = y.val / 2 ^ 64 := by
    rw [hyh, UScalar.cast_val_eq, hys]
    show (y.val >>> 64) % 2 ^ 64 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)
  have hd0 : d0.val < 2 ^ 64 := d0.hBounds
  have hd1 : d1.val < 2 ^ 64 := d1.hBounds
  have hx := Nat.div_add_mod x.val (2 ^ 64)
  have hy := Nat.div_add_mod y.val (2 ^ 64)
  simp only [show (0#u64 : U64).val = 0 from rfl, hxlv, hylv] at h0
  rw [hxhv, hyhv] at h1
  split_ifs with h <;> omega

/-- A step of a `Range<i32>`. -/
theorem next_i32_spec (r : core.ops.range.Range I32) :
    core.iter.range.IteratorRange.next core.iter.range.StepI32 r ⦃ (o : Option I32) (r' : core.ops.range.Range I32) =>
      (if r.start.val < r.end.val then o = some r.start ∧ r'.start.val = r.start.val + 1
       else o = none ∧ r'.start = r.start) ∧ r'.end = r.end ⦄ := by
  unfold core.iter.range.IteratorRange.next
  simp only [core.iter.range.StepI32, core.iter.range.IScalarStep]
  simp [liftFun2, liftFun1, core.cmp.impls.PartialOrdI32.lt, core.clone.impls.CloneI32.clone,
    core.iter.range.IScalarStep.forward_checked]
  by_cases h : r.start.val < r.end.val
  · have hm : r.start.val < I32.max := by scalar_tac
    simp only [h, hm, ↓reduceIte, ↓reduceDIte, bind_ok, WP.spec_ok]
    simp [IScalar.ofInt_val_eq]
  · simp only [h, ↓reduceIte, WP.spec_ok]; simp

theorem shift_in_word_mod_loop0_eq (iter : core.ops.range.Range Usize) (u : Slice U64) (k : Usize) :
    low.posint.shift_in_word_mod_loop0 iter u k = low.posint.mul_word_mod_loop0 iter u k := by
  unfold low.posint.shift_in_word_mod_loop0 low.posint.mul_word_mod_loop0 low.posint.shift_in_word_mod_loop0.body
    low.posint.mul_word_mod_loop0.body
  rfl

/-- `shift_in_word_mod`'s second loop raises the estimate `q` by one while
`rem = num - q·d1` is at least `d1`, short of `2^64 - 1`, which happens
within the steps left. -/
theorem shift_in_word_mod_loop1_spec (d1 : U64) (num : Nat) (hd1 : 0 < d1.val)
    (iter : core.ops.range.Range I32) (q : U64) (rem : U128)
    (hend : iter.end.val = 3) (hs0 : 0 ≤ iter.start.val) (hs3 : iter.start.val ≤ 3)
    (hrem : q.val * d1.val + rem.val = num)
    (hpot : q.val = 2 ^ 64 - 1 ∨ num < (q.val + 1 + (3 - iter.start.val).toNat) * d1.val) :
    low.posint.shift_in_word_mod_loop1 iter d1 q rem ⦃ r =>
      r.1.val * d1.val + r.2.val = num ∧ (r.1.val = 2 ^ 64 - 1 ∨ r.2.val < d1.val) ⦄ := by
  unfold low.posint.shift_in_word_mod_loop1
  have hd1b : d1.val < 2 ^ 64 := by scalar_tac
  apply loop.spec_decr_nat (fun x => (3 - x.1.start.val).toNat)
    (fun x : core.ops.range.Range I32 × U64 × U128 => x.1.end.val = 3 ∧ 0 ≤ x.1.start.val ∧
      x.1.start.val ≤ 3 ∧ x.2.1.val * d1.val + x.2.2.val = num ∧
      (x.2.1.val = 2 ^ 64 - 1 ∨ num < (x.2.1.val + 1 + (3 - x.1.start.val).toNat) * d1.val))
  · rintro ⟨it, q', r'⟩ ⟨he, hs0, hs3, hr, hp⟩
    simp only at he hs0 hs3 hr hp
    unfold low.posint.shift_in_word_mod_loop1.body
    have hqb : q'.val < 2 ^ 64 := by scalar_tac
    have hrb : r'.val < 2 ^ 128 := by scalar_tac
    have hmul : (q'.val + 1) * d1.val = q'.val * d1.val + d1.val := by ring
    step with next_i32_spec it as ⟨op, iter1, hop, hend1⟩
    split_ifs at hop with hlt
    · obtain ⟨rfl, hst⟩ := hop
      step with lift_spec as ⟨i, hi⟩
      step with posint_borrow_u128_spec as ⟨bw, hbw⟩
      step with lift_spec as ⟨i1, hi1⟩
      step with lift_spec as ⟨i2, hi2⟩
      step with nonzero_spec as ⟨i3, hi3⟩
      step with lift_spec as ⟨up, hup⟩
      step with lift_spec as ⟨q1, hq1⟩
      have hiv : i.val = d1.val := by rw [hi, core.convert.num.FromU128U64.from_val_eq]
      rw [hiv] at hbw
      have hi1v : i1.val = if r'.val < d1.val then 0 else 1 := by
        rw [hi1, UScalar.val_xor, hbw]
        by_cases h : r'.val < d1.val <;> simp only [h, ↓reduceIte] <;> decide
      have hi2v : i2.val = 2 ^ 64 - 1 - q'.val := by rw [hi2, not_val]
      have hupv : up.val = if ¬r'.val < d1.val ∧ q'.val ≠ 2 ^ 64 - 1 then 1 else 0 := by
        rw [hup, and_bits i1 i3 (by rw [hi1v]; split <;> omega) (by rw [hi3]; split <;> omega), hi1v, hi3, hi2v]
        split_ifs <;> omega
      have hq1v : q1.val = q'.val + up.val := by
        rw [hq1, core.num.U64.wrapping_add_val_eq]
        simp only [UScalar.size, UScalarTy.numBits]
        apply Nat.mod_eq_of_lt
        rw [hupv]; split_ifs <;> omega
      step with mask_spec up (by rw [hupv]; split <;> omega) as ⟨i4, hi4⟩
      step with lift_spec as ⟨i5, hi5⟩
      step with lift_spec as ⟨i6, hi6⟩
      step with lift_spec as ⟨rem1, hrem1⟩
      have hi5v : i5.val = up.val * d1.val := by
        rw [hi5, and_keep d1 i4 up.val hi4 (by rw [hupv]; split <;> omega), Nat.mul_comm]
      have hupd : up.val * d1.val ≤ r'.val := by
        rw [hupv]; split_ifs with h <;> omega
      have hrem1v : rem1.val = r'.val - up.val * d1.val := by
        rw [hrem1, core.num.U128.wrapping_sub_val_eq, hi6, core.convert.num.FromU128U64.from_val_eq, hi5v]
        simp only [UScalar.size, UScalarTy.numBits]
        exact wrap_sub_val hupd hrb
      refine ⟨by rw [hend1, he], by omega, by omega, ?_, ?_, by omega⟩
      · rw [hq1v, hrem1v, hupv]
        split_ifs with h
        · rw [hmul]; omega
        · simp only [Nat.add_zero, Nat.zero_mul, Nat.sub_zero]; omega
      · rw [hq1v, hupv]
        split_ifs with h
        · right
          rcases hp with hp | hp
          · omega
          · have : q'.val + 1 + (3 - it.start.val).toNat = q'.val + 1 + 1 + (3 - iter1.start.val).toNat := by
              omega
            rw [this] at hp; exact hp
        · rcases hp with hp | hp
          · left; omega
          · by_cases hq : q'.val = 2 ^ 64 - 1
            · left; omega
            · right
              have hr' : r'.val < d1.val := by omega
              have : (q'.val + 1) * d1.val ≤ (q'.val + 0 + 1 + (3 - iter1.start.val).toNat) * d1.val :=
                Nat.mul_le_mul_right _ (by omega)
              omega
    · obtain ⟨rfl, hst⟩ := hop
      simp only [WP.spec_ok]
      have h3 : it.start.val = 3 := by omega
      refine ⟨hr, ?_⟩
      rw [h3] at hp
      rcases hp with hp | hp
      · left; exact hp
      · right
        simp only [sub_self, Int.toNat_zero, Nat.add_zero] at hp
        omega
  · exact ⟨hend, hs0, hs3, hrem, hpot⟩

/-- `shift_in_word_mod`'s third loop subtracts `q·d` from `s0`'s words,
keeping the carry word of `q·d` and the borrow apart. -/
theorem shift_in_word_mod_loop2_spec (s0 d : Slice U64) (q : U64) (k : Usize)
    (hk : k.val = d.length) (hs0 : s0.length = d.length) (iter : core.ops.range.Range Usize)
    (u : Slice U64) (carry borrow : U64) (hend : iter.end = k) (hik : iter.start.val ≤ k.val)
    (hul : u.length = d.length) (hbw : borrow.val ≤ 1)
    (hhi : ∀ p, iter.start.val ≤ p → p < d.length → u.val[p]! = s0.val[p]!)
    (hinv : (wordsNat (s0.val.take iter.start.val) : Int) - q.val * wordsNat (d.val.take iter.start.val) =
      wordsNat (u.val.take iter.start.val) - 2 ^ (64 * iter.start.val) * (carry.val + borrow.val)) :
    low.posint.shift_in_word_mod_loop2 iter u d q carry borrow ⦃ r => r.1.length = d.length ∧
      r.2.2.val ≤ 1 ∧ (wordsNat s0.val : Int) - q.val * wordsNat d.val =
        wordsNat r.1.val - 2 ^ (64 * d.length) * (r.2.1.val + r.2.2.val) ⦄ := by
  unfold low.posint.shift_in_word_mod_loop2
  have hdL : d.length = d.val.length := rfl
  have hs0L : s0.length = s0.val.length := rfl
  have hqb : q.val < 2 ^ 64 := by scalar_tac
  apply loop.spec_decr_nat (fun x => k.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × Slice U64 × U64 × U64 => x.1.end = k ∧
      x.1.start.val ≤ k.val ∧ x.2.1.length = d.length ∧ x.2.2.2.val ≤ 1 ∧
      (∀ p, x.1.start.val ≤ p → p < d.length → x.2.1.val[p]! = s0.val[p]!) ∧
      (wordsNat (s0.val.take x.1.start.val) : Int) - q.val * wordsNat (d.val.take x.1.start.val) =
        wordsNat (x.2.1.val.take x.1.start.val) - 2 ^ (64 * x.1.start.val) * (x.2.2.1.val + x.2.2.2.val))
  · rintro ⟨it, v, c, b⟩ ⟨he, hsk, hvl, hb, hv, hid⟩
    simp only at he hsk hvl hb hv hid
    have hvL : v.length = v.val.length := rfl
    unfold low.posint.shift_in_word_mod_loop2.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = k.val := by
        split at hop
        · simp at hop
        · rw [he] at *; scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hvl, hb, ?_⟩
      rw [this, hk] at hid
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)] at hid
      exact hid
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      rw [he] at hlt
      step with lift_spec as ⟨i1, hi1⟩
      step as ⟨dw, hdw⟩
      have hdwb : dw.val < 2 ^ 64 := by scalar_tac
      have hcb : c.val < 2 ^ 64 := by scalar_tac
      have hmul : q.val * dw.val < 2 ^ 128 - 2 ^ 64 := by
        have : q.val * dw.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
      step with lift_spec as ⟨i3, hi3⟩
      step with lift_spec as ⟨i4, hi4⟩
      step with lift_spec as ⟨i5, hi5⟩
      step with lift_spec as ⟨product, hprod⟩
      step as ⟨i6, hi6, _⟩
      step with lift_spec as ⟨carry1, hcarry1⟩
      step as ⟨sw, hsw⟩
      step with lift_spec as ⟨lo, hlo⟩
      step with posint_sub_borrow_spec sw lo b hb as ⟨diff1, borrow1, hb1b, hword⟩
      step as ⟨s1, hs1⟩
      have hi4v : i4.val = q.val * dw.val := by
        rw [hi4, core.num.U128.wrapping_mul_val_eq, hi1, hi3, core.convert.num.FromU128U64.from_val_eq,
          core.convert.num.FromU128U64.from_val_eq]
        simp only [UScalar.size, UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by omega)
      have hpv : product.val = q.val * dw.val + c.val := by
        rw [hprod, core.num.U128.wrapping_add_val_eq, hi4v, hi5, core.convert.num.FromU128U64.from_val_eq]
        simp only [UScalar.size, UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by omega)
      have hlov : lo.val = product.val % 2 ^ 64 := by rw [hlo, UScalar.cast_val_eq]; rfl
      rw [hlov] at hword
      have hc1 : carry1.val = product.val / 2 ^ 64 := by
        rw [hcarry1, UScalar.cast_val_eq, hi6]
        show (product.val >>> 64) % 2 ^ 64 = _
        rw [Nat.shiftRight_eq_div_pow]
        apply Nat.mod_eq_of_lt
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        omega
      have hsw' : sw.val = (s0.val[it.start.val]!).val := by
        rw [hsw, ← getElem!_pos, hv _ (le_refl _) (by omega)]
      have hdw' : dw.val = (d.val[it.start.val]!).val := by rw [hdw, ← getElem!_pos]
      have hs1v : s1.val = v.val.set it.start.val diff1 := by rw [hs1, Slice.set_val_eq]
      have hs1l : s1.length = d.length := by
        show s1.val.length = _; rw [hs1v, List.length_set]; exact hvl
      have hhi1 : ∀ p, iter1.start.val ≤ p → p < d.length → s1.val[p]! = s0.val[p]! := by
        intro p hp1 hp2
        rw [hs1v, getElem!_set_of_lt _ _ _ _ (by omega), ite_eq_right (by omega)]
        exact hv p (by omega) hp2
      have hid1 : (wordsNat (s0.val.take iter1.start.val) : Int) -
          q.val * wordsNat (d.val.take iter1.start.val) =
          wordsNat (s1.val.take iter1.start.val) -
            2 ^ (64 * iter1.start.val) * (carry1.val + borrow1.val) := by
        rw [hst, wordsNat_take_succ _ _ (by omega), wordsNat_take_succ _ _ (by omega),
          wordsNat_take_succ _ _ (by rw [hs1v, List.length_set]; omega), hs1v,
          List.take_set_of_le (le_refl _), getElem!_set_of_lt _ _ _ _ (by omega), ite_eq_left rfl,
          ← hsw', ← hdw', hc1, hpv]
        have hdm := Nat.div_add_mod product.val (2 ^ 64)
        rw [hpv] at hdm
        have hX : (2 : Int) ^ (64 * (it.start.val + 1)) = 2 ^ (64 * it.start.val) * 2 ^ 64 := by
          rw [Nat.mul_succ, pow_add]
        push_cast
        rw [hX]
        rw [hpv] at hword
        have hdmI : ((2 ^ 64 * ((q.val * dw.val + c.val) / 2 ^ 64) + (q.val * dw.val + c.val) % 2 ^ 64 : Nat) : Int)
            = q.val * dw.val + c.val := by exact_mod_cast hdm
        push_cast at hdmI hword
        linear_combination hid + 2 ^ (64 * it.start.val) * hword + 2 ^ (64 * it.start.val) * hdmI
      refine ⟨by rw [hend1, he], by omega, hs1l, hb1b, hhi1, hid1, by omega⟩
  · exact ⟨hend, hik, hul, hbw, hhi, hinv⟩

/-- `shift_in_word_mod`'s last loop adds `c·d` back to `u0`, for `keep`
masking `d` to `c` times its words, dropping the carry out of the top. -/
theorem shift_in_word_mod_loop3_spec (u0 d : Slice U64) (keep : U64) (c : Nat)
    (hkeep : ∀ x : U64, (x &&& keep).val = c * x.val) (k : Usize) (hk : k.val = d.length)
    (hu0 : u0.length = d.length) (iter : core.ops.range.Range Usize) (u : Slice U64) (carry : U64)
    (hend : iter.end = k) (hik : iter.start.val ≤ k.val) (hul : u.length = d.length) (hc : carry.val ≤ 1)
    (hhi : ∀ p, iter.start.val ≤ p → p < d.length → u.val[p]! = u0.val[p]!)
    (hinv : wordsNat (u.val.take iter.start.val) + 2 ^ (64 * iter.start.val) * carry.val =
      wordsNat (u0.val.take iter.start.val) + c * wordsNat (d.val.take iter.start.val)) :
    low.posint.shift_in_word_mod_loop3 iter u d keep carry ⦃ r => r.length = d.length ∧
      wordsNat r.val = (wordsNat u0.val + c * wordsNat d.val) % 2 ^ (64 * d.length) ⦄ := by
  unfold low.posint.shift_in_word_mod_loop3
  have hdL : d.length = d.val.length := rfl
  have hu0L : u0.length = u0.val.length := rfl
  apply loop.spec_decr_nat (fun x => k.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × Slice U64 × U64 => x.1.end = k ∧
      x.1.start.val ≤ k.val ∧ x.2.1.length = d.length ∧ x.2.2.val ≤ 1 ∧
      (∀ p, x.1.start.val ≤ p → p < d.length → x.2.1.val[p]! = u0.val[p]!) ∧
      wordsNat (x.2.1.val.take x.1.start.val) + 2 ^ (64 * x.1.start.val) * x.2.2.val =
        wordsNat (u0.val.take x.1.start.val) + c * wordsNat (d.val.take x.1.start.val))
  · rintro ⟨it, v, cy⟩ ⟨he, hsk, hvl, hcy, hv, hid⟩
    simp only at he hsk hvl hcy hv hid
    have hvL : v.length = v.val.length := rfl
    unfold low.posint.shift_in_word_mod_loop3.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = k.val := by
        split at hop
        · simp at hop
        · rw [he] at *; scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hvl, ?_⟩
      rw [this, hk] at hid
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)] at hid
      have hlt := wordsNat_lt' v.val
      rw [← hvL, hvl] at hlt
      rw [← hid, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      rw [he] at hlt
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      step with lift_spec as ⟨i3, hi3⟩
      step with posint_add_carry_spec x i3 cy hcy as ⟨sum1, carry1, hc1b, hword⟩
      step as ⟨s1, hs1⟩
      have hi3v : i3.val = c * y.val := by rw [hi3]; exact hkeep y
      have hx' : x.val = (u0.val[it.start.val]!).val := by
        rw [hx, ← getElem!_pos, hv _ (le_refl _) (by omega)]
      have hy' : y.val = (d.val[it.start.val]!).val := by rw [hy, ← getElem!_pos]
      have hs1v : s1.val = v.val.set it.start.val sum1 := by rw [hs1, Slice.set_val_eq]
      have hs1l : s1.length = d.length := by
        show s1.val.length = _; rw [hs1v, List.length_set]; exact hvl
      have hhi1 : ∀ p, iter1.start.val ≤ p → p < d.length → s1.val[p]! = u0.val[p]! := by
        intro p hp1 hp2
        rw [hs1v, getElem!_set_of_lt _ _ _ _ (by omega), ite_eq_right (by omega)]
        exact hv p (by omega) hp2
      have hid1 : wordsNat (s1.val.take iter1.start.val) + 2 ^ (64 * iter1.start.val) * carry1.val =
          wordsNat (u0.val.take iter1.start.val) + c * wordsNat (d.val.take iter1.start.val) := by
        rw [hst, wordsNat_take_succ s1.val _ (by rw [hs1v, List.length_set]; omega),
          wordsNat_take_succ u0.val _ (by omega), wordsNat_take_succ d.val _ (by omega), hs1v,
          List.take_set_of_le (le_refl _), getElem!_set_of_lt _ _ _ _ (by omega), ite_eq_left rfl,
          ← hx', ← hy', Nat.mul_succ, pow_add]
        rw [hi3v] at hword
        zify at hid hword ⊢
        linear_combination hid - 2 ^ (64 * it.start.val) * hword
      refine ⟨by rw [hend1, he], by omega, hs1l, hc1b, hhi1, hid1, by omega⟩
  · exact ⟨hend, hik, hul, hc, hhi, hinv⟩

/-- A value times `2^64` is its top two words over the rest, the second
from the top zero for a single word. -/
theorem wordsNat_top2 (l : List U64) (n : Nat) (hn : l.length = n + 1) :
    ∃ r, r < 2 ^ (64 * n) ∧ wordsNat l * 2 ^ 64 =
      ((l[n]!).val * 2 ^ 64 + (if 1 ≤ n then (l[n - 1]!).val else 0)) * 2 ^ (64 * n) + r := by
  have htop := wordsNat_top l n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · refine ⟨0, by norm_num, ?_⟩
    rw [htop]; simp [wordsNat_nil]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    refine ⟨wordsNat (l.take j) * 2 ^ 64, ?_, ?_⟩
    · have := wordsNat_lt' (l.take j)
      rw [List.length_take, Nat.min_eq_left (by omega)] at this
      rw [Nat.mul_succ, pow_add]
      exact Nat.mul_lt_mul_of_pos_right this (by positivity)
    · rw [htop, wordsNat_take_succ _ _ (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, Nat.mul_succ,
        pow_add]
      ring

set_option maxHeartbeats 2000000 in
/-- `shift_in_word_mod` replaces `u` with `(u·2^64 + w) mod d`, for `u` below
`d`, as wide, `d`'s top word's top bit set, and `v` its reciprocal. -/
theorem shift_in_word_mod_spec (u d : Slice U64) (w v : U64) (hk1 : 1 ≤ d.length) (hu : u.length = d.length)
    (hd1 : 2 ^ 63 ≤ (d.val[d.length - 1]!).val)
    (hv : (2 ^ 64 + v.val) * (d.val[d.length - 1]!).val < 2 ^ 128)
    (hv1 : 2 ^ 128 ≤ (2 ^ 64 + v.val + 1) * (d.val[d.length - 1]!).val)
    (hud : wordsNat u.val < wordsNat d.val) :
    low.posint.shift_in_word_mod u w d v ⦃ r => r.length = d.length ∧
      wordsNat r.val = (wordsNat u.val * 2 ^ 64 + w.val) % wordsNat d.val ⦄ := by
  have hdL : d.length = d.val.length := rfl
  have huL : u.length = u.val.length := rfl
  have hsz : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
  unfold low.posint.shift_in_word_mod
  simp only [shift_in_word_mod_loop0_eq]
  split
  · rename_i h0
    have : d.len.val = 0 := by rw [h0]; rfl
    have : d.len.val = d.length := rfl
    omega
  · have hkv : d.len.val = d.length := rfl
    step as ⟨i, hi⟩
    step as ⟨d1, hd1v⟩
    step with word_below_spec d 2#usize (by decide) as ⟨d0, hd0v⟩
    step with word_below_spec u 1#usize (by decide) as ⟨u2, hu2v⟩
    rw [hkv] at hi
    have hd1' : d1 = d.val[d.length - 1]! := by rw [hd1v, ← getElem!_pos, hi]
    rw [ite_eq_left (by omega)] at hu2v
    step with mul_word_mod_loop0_spec u d.len (by rw [hkv, hu]) { start := 1#usize, «end» := d.len } u rfl
      (by show 1 ≤ 1; omega) (by show 1 ≤ d.len.val; omega) rfl (fun p hp => by
        rw [ite_eq_right (by show ¬ d.len.val - 1 < p; omega)]) as ⟨u3, hu3l, hu3⟩
    step as ⟨s, hs⟩
    have hu3L : u3.length = u3.val.length := rfl
    have hsl : s.val.length = d.length := by
      rw [hs, Slice.set_val_eq, List.length_set, ← hu3L, hu3l, hu]
    have hsv : s.val = w :: u.val.take (d.length - 1) := by
      apply List.ext_getElem
      · rw [hsl, List.length_cons, List.length_take]; omega
      · intro p h1 h2
        rw [← getElem!_pos, ← getElem!_pos, hs, Slice.set_val_eq, getElem!_set_of_lt _ _ _ _ (by omega)]
        cases p with
        | zero => simp
        | succ q =>
          rw [ite_eq_right (by simp), hu3 (q + 1) (by omega), ite_eq_left (by omega)]
          simp only [List.getElem!_cons_succ, Nat.add_sub_cancel]
          rw [List.getElem!_take_of_lt _ _ _ (by omega)]
    have hsL : s.length = s.val.length := rfl
    step with word_below_spec s 1#usize (by decide) as ⟨u1, hu1v⟩
    step with word_below_spec s 2#usize (by decide) as ⟨u0, hu0v⟩
    rw [ite_eq_left (by omega), hsL, hsl] at hu1v
    rw [hsL, hsl] at hu0v
    -- The words, their bounds, and the layouts by the top words.
    have hu2b : u2.val < 2 ^ 64 := by scalar_tac
    have hu1b : u1.val < 2 ^ 64 := by scalar_tac
    have hu0b : u0.val < 2 ^ 64 := by scalar_tac
    have hd1b : d1.val < 2 ^ 64 := by scalar_tac
    have hd0b : d0.val < 2 ^ 64 := by scalar_tac
    have hvb : v.val < 2 ^ 64 := by scalar_tac
    have hwb : w.val < 2 ^ 64 := by scalar_tac
    rw [← hd1'] at hd1 hv hv1
    set K := d.length with hK
    set S := 2 ^ (64 * (K - 1)) with hS
    set W := wordsNat u.val * 2 ^ 64 + w.val with hW
    set D := wordsNat d.val with hD
    have hUtop := wordsNat_top u.val (K - 1) (by omega)
    have hDtop := wordsNat_top d.val (K - 1) (by omega)
    rw [hu] at hu2v
    rw [← hu2v, ← hS] at hUtop
    rw [← hd1', ← hS, ← hD] at hDtop
    have hUlow := wordsNat_lt' (u.val.take (K - 1))
    have hDlow := wordsNat_lt' (d.val.take (K - 1))
    rw [List.length_take, Nat.min_eq_left (by omega), ← hS] at hUlow hDlow
    have hSpos : 0 < S := by rw [hS]; positivity
    have hu2d1 : u2.val ≤ d1.val := by
      by_contra hc
      have : S * (d1.val + 1) ≤ S * u2.val := Nat.mul_le_mul_left _ (by omega)
      have : D < S * (d1.val + 1) := by rw [hDtop]; nlinarith
      omega
    have hsN : wordsNat s.val = w.val + 2 ^ 64 * wordsNat (u.val.take (K - 1)) := by
      rw [hsv, wordsNat_cons]
    have hSK : 2 ^ (64 * K) = S * 2 ^ 64 := by
      rw [hS, ← pow_add]; congr 1; omega
    have hWs : W = wordsNat s.val + 2 ^ (64 * K) * u2.val := by
      rw [hW, hsN, hUtop, hSK]; ring
    obtain ⟨rN, hrN, hrNe⟩ := wordsNat_top2 s.val (K - 1) (by omega)
    obtain ⟨rD, hrD, hrDe⟩ := wordsNat_top2 d.val (K - 1) (by omega)
    have hu1e : (s.val[K - 1]!).val = u1.val := by rw [hu1v]
    have hu0e : (if 1 ≤ K - 1 then (s.val[K - 1 - 1]!).val else 0) = u0.val := by
      rw [hu0v]
      by_cases h2 : 2 ≤ K
      · rw [ite_eq_left (by omega), ite_eq_left h2, show K - 1 - 1 = K - 2 by omega]
      · rw [ite_eq_right (by omega), ite_eq_right h2]; rfl
    have hd0e : (if 1 ≤ K - 1 then (d.val[K - 1 - 1]!).val else 0) = d0.val := by
      rw [hd0v]
      by_cases h2 : 2 ≤ K
      · rw [ite_eq_left (by omega), ite_eq_left h2, show K - 1 - 1 = K - 2 by omega]
      · rw [ite_eq_right (by omega), ite_eq_right h2]; rfl
    rw [hu1e, hu0e, ← hS] at hrNe
    rw [← hd1', hd0e, ← hS] at hrDe
    have hWB : W * 2 ^ 64 = ((u2.val * 2 ^ 64 + u1.val) * 2 ^ 64 + u0.val) * S + rN := by
      rw [hWs, hSK]; linarith [hrNe]
    have hDB : D * 2 ^ 64 = (d1.val * 2 ^ 64 + d0.val) * S + rD := hrDe
    have hWD : W < D * 2 ^ 64 := by
      have : (wordsNat u.val + 1) * 2 ^ 64 ≤ D * 2 ^ 64 := Nat.mul_le_mul_right _ hud
      rw [Nat.add_mul, one_mul] at this
      rw [hW]; omega
    have hDpos : 0 < D := by
      have : 0 < S * d1.val := Nat.mul_pos hSpos (by omega)
      rw [hDtop]; omega
    -- The estimate from the reciprocal.
    obtain ⟨hq0B, hq0le, hq0ge⟩ := recip_estimate (B := 2 ^ 64) (v := v.val) (d1 := d1.val) (u2 := u2.val)
      (u1 := u1.val) (by rw [← hsz]; exact hv) (by rw [← hsz]; exact hv1) hvb hd1b hu2d1 hu1b
    step with lift_spec as ⟨i1, hi1⟩
    step as ⟨i2, hi2, _⟩
    step with lift_spec as ⟨i3, hi3⟩
    step with lift_spec as ⟨num, hnum⟩
    have hnumv : num.val = u2.val * 2 ^ 64 + u1.val := by
      rw [hnum, UScalar.val_or, hi2, hi1, hi3, core.convert.num.FromU128U64.from_val_eq,
        core.convert.num.FromU128U64.from_val_eq]
      simp only [U128.size, U128.numBits]
      exact pair_val _ _ hu2b hu1b
    step with lift_spec as ⟨i4, hi4⟩
    step with lift_spec as ⟨i5, hi5⟩
    step with lift_spec as ⟨i6, hi6⟩
    step as ⟨i7, hi7, _⟩
    step with lift_spec as ⟨i8, hi8⟩
    step with lift_spec as ⟨q, hq⟩
    have hi6v : i6.val = u2.val * v.val := by
      rw [hi6, core.num.U128.wrapping_mul_val_eq, hi4, hi5, core.convert.num.FromU128U64.from_val_eq,
        core.convert.num.FromU128U64.from_val_eq]
      simp only [UScalar.size, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by rw [hsz]; exact Nat.mul_lt_mul'' hu2b hvb)
    have hi8v : i8.val = u2.val * v.val / 2 ^ 64 := by
      rw [hi8, UScalar.cast_val_eq, hi7]
      show (i6.val >>> 64) % 2 ^ 64 = _
      rw [Nat.shiftRight_eq_div_pow, hi6v]
      apply Nat.mod_eq_of_lt
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      exact Nat.mul_lt_mul'' hu2b hvb
    have hqv : q.val = u2.val + u2.val * v.val / 2 ^ 64 := by
      rw [hq, core.num.U64.wrapping_add_val_eq, hi8v]
      simp only [UScalar.size, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt hq0B
    rw [← hqv] at hq0le hq0ge
    step with lift_spec as ⟨i9, hi9⟩
    step with lift_spec as ⟨i10, hi10⟩
    step with lift_spec as ⟨i11, hi11⟩
    step with lift_spec as ⟨rem, hrem⟩
    have hi11v : i11.val = q.val * d1.val := by
      rw [hi11, core.num.U128.wrapping_mul_val_eq, hi9, hi10, core.convert.num.FromU128U64.from_val_eq,
        core.convert.num.FromU128U64.from_val_eq]
      simp only [UScalar.size, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by rw [hsz]; exact Nat.mul_lt_mul'' q.hBounds hd1b)
    have hremv : q.val * d1.val + rem.val = num.val := by
      rw [hrem, core.num.U128.wrapping_sub_val_eq, hi11v]
      simp only [UScalar.size, UScalarTy.numBits]
      rw [wrap_sub_val (y := q.val * d1.val) (by rw [hnumv]; exact hq0le) (show num.val < 2 ^ 128 from num.hBounds)]
      rw [hnumv]; omega
    step with shift_in_word_mod_loop1_spec d1 num.val (by omega) { start := 0#i32, «end» := 3#i32 } q rem
      (by rfl) (by decide) (by decide) hremv (Or.inr (by rw [hnumv]; simpa using hq0ge))
      as ⟨q1, rem1, hq1r, hq1⟩
    rw [hnumv] at hq1r
    have hq1b : q1.val ≤ 2 ^ 64 - 1 := by have : q1.val < 2 ^ 64 := q1.hBounds; omega
    have hrf := recip_refine (B := 2 ^ 64) (S := S) (W := W) (D := D) (u2 := u2.val) (u1 := u1.val)
      (u0 := u0.val) (d1 := d1.val) (d0 := d0.val) (rN := rN) (rD := rD) (q := q1.val) (rem := rem1.val)
      hu1b hu0b hd0b hd1b (by omega) hWB hrN hDB hrD hWD hq1r hq1b hq1
    -- Knuth's test, and the estimate it leaves.
    step as ⟨i12, hi12, _⟩
    step with lift_spec as ⟨i13, hi13⟩
    step with lift_spec as ⟨i14, hi14⟩
    step with lift_spec as ⟨i15, hi15⟩
    step with lift_spec as ⟨i16, hi16⟩
    step with lift_spec as ⟨i17, hi17⟩
    step with posint_borrow_u128_spec as ⟨i18, hi18⟩
    step as ⟨i19, hi19, _⟩
    step with lift_spec as ⟨i19w, hi19w⟩
    step with is_zero_spec as ⟨i20, hi20⟩
    step with lift_spec as ⟨i21, hi21⟩
    step with lift_spec as ⟨q2, hq2⟩
    have hrem1b : rem1.val < 2 ^ 128 := rem1.hBounds
    have hi19v : i19.val = rem1.val / 2 ^ 64 := by rw [hi19, Nat.shiftRight_eq_div_pow]
    have hi19wv : i19w.val = rem1.val / 2 ^ 64 := by
      rw [hi19w, UScalar.cast_val_eq, hi19v]
      exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hrem1b (by norm_num)))
    have hi20v : i20.val = if rem1.val < 2 ^ 64 then 1 else 0 := by
      rw [hi20, hi19wv]
      by_cases h : rem1.val < 2 ^ 64
      · rw [ite_eq_left (Nat.div_eq_of_lt h), ite_eq_left h]
      · rw [ite_eq_right (fun h0 => h ((Nat.div_eq_zero_iff_lt (by positivity)).mp h0)), ite_eq_right h]
    have hi17v : i17.val = q1.val * d0.val := by
      rw [hi17, core.num.U128.wrapping_mul_val_eq, hi15, hi16, core.convert.num.FromU128U64.from_val_eq,
        core.convert.num.FromU128U64.from_val_eq]
      simp only [UScalar.size, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by rw [hsz]; exact Nat.mul_lt_mul'' q1.hBounds hd0b)
    have hi21v : i21.val = if rem1.val < 2 ^ 64 ∧ rem1.val * 2 ^ 64 + u0.val < q1.val * d0.val then 1 else 0 := by
      have hi18b : i18.val ≤ 1 := by rw [hi18]; split <;> omega
      rw [hi21, and_bits i18 i20 hi18b (by rw [hi20v]; split <;> omega), hi20v]
      by_cases h : rem1.val < 2 ^ 64
      · have hi14v : i14.val = rem1.val * 2 ^ 64 + u0.val := by
          rw [hi14, UScalar.val_or, hi12, hi13, core.convert.num.FromU128U64.from_val_eq]
          simp only [U128.size, U128.numBits]
          exact pair_val _ _ h hu0b
        rw [hi18, hi14v, hi17v, ite_eq_left h, mul_one]
        by_cases h' : rem1.val * 2 ^ 64 + u0.val < q1.val * d0.val
        · rw [ite_eq_left h', ite_eq_left ⟨h, h'⟩]
        · rw [ite_eq_right h', ite_eq_right (fun hc => h' hc.2)]
      · rw [ite_eq_right h, mul_zero, ite_eq_right (fun hc => h hc.1)]
    have hq2v : q2.val = if rem1.val < 2 ^ 64 ∧ rem1.val * 2 ^ 64 + u0.val < q1.val * d0.val then q1.val - 1
        else q1.val := by
      rw [hq2, core.num.U64.wrapping_sub_val_eq, hi21v]
      simp only [UScalar.size, UScalarTy.numBits]
      split_ifs with h
      · exact wrap_sub_val (hrf.1 h).1 (by omega)
      · exact wrap_sub_val (Nat.zero_le _) (by omega)
    have hq2Q : W / D ≤ q2.val ∧ q2.val ≤ W / D + 1 := by
      rw [hq2v]
      split_ifs with h
      · exact ⟨(hrf.1 h).2.1, (hrf.1 h).2.2⟩
      · exact hrf.2 h
    -- `(u2, s) - q2·d`, then `d` added back where that went negative.
    have hsl' : s.length = d.length := hsl
    step with shift_in_word_mod_loop2_spec s d q2 d.len hkv hsl' { start := 0#usize, «end» := d.len } s
      0#u64 0#u64 rfl (by show 0 ≤ d.len.val; omega) hsl' (by decide) (fun _ _ _ => rfl) (by simp [wordsNat_nil])
      as ⟨u4, carry, borrow, hu4l, hbw, hsub⟩
    step with posint_sub_borrow_spec u2 carry borrow hbw as ⟨top, neg, hnegb, hnegv⟩
    step with mask_spec neg hnegb as ⟨keep, hkeep⟩
    have hneg : neg.val = 1 ↔ (u2.val < carry.val ∨ (u2.val = carry.val ∧ borrow.val = 1)) := by
      have : top.val < 2 ^ 64 := top.hBounds
      have : u2.val < 2 ^ 64 := u2.hBounds
      have : carry.val < 2 ^ 64 := carry.hBounds
      constructor <;> intro h <;> omega
    have hkeep' : ∀ x : U64, (x &&& keep).val = neg.val * x.val := fun x =>
      and_keep x keep _ hkeep hnegb
    have hu4L : u4.length = u4.val.length := rfl
    step with shift_in_word_mod_loop3_spec u4 d keep neg.val hkeep' d.len hkv hu4l
      { start := 0#usize, «end» := d.len } u4 0#u64 rfl (by show 0 ≤ d.len.val; omega) hu4l (by decide)
      (fun _ _ _ => rfl) (by simp [wordsNat_nil]) as ⟨r, hrl, hrv⟩
    refine ⟨hrl, ?_⟩
    rw [← hK] at hu4l hrv hsub
    rw [← hD] at hrv hsub
    have hlow := wordsNat_lt' u4.val
    rw [← hu4L, hu4l] at hlow
    have hDK := wordsNat_lt' d.val
    rw [← hdL, ← hD] at hDK
    have hms := msub_result (U := W) (D := D) (K := 2 ^ (64 * K)) (q := q2.val) (low := wordsNat u4.val)
      (u2 := u2.val) (cy := carry.val) (bw := borrow.val) hDpos hDK.le hlow hbw hq2Q.1 hq2Q.2
      (by rw [hWs]; push_cast; linear_combination hsub)
    rw [hrv]
    by_cases hc : u2.val < carry.val ∨ (u2.val = carry.val ∧ borrow.val = 1)
    · obtain ⟨hKle, hres⟩ := hms.2 hc
      rw [hneg.mpr hc, one_mul]
      rw [← hres, Nat.mod_eq_sub_mod hKle, Nat.mod_eq_of_lt (by omega)]
    · rw [show neg.val = 0 from by
        rcases (show neg.val = 0 ∨ neg.val = 1 by omega) with h | h
        · exact h
        · exact absurd (hneg.mp h) hc, zero_mul, Nat.add_zero]
      rw [Nat.mod_eq_of_lt hlow]
      exact hms.1 hc

/-- The value of the words of `l` from `j` up. -/
theorem wordsNat_div_pow (l : List U64) (j : Nat) (hj : j ≤ l.length) :
    wordsNat l / 2 ^ (64 * j) = wordsNat (l.drop j) := by
  have h := wordsNat_take_drop l j
  rw [List.length_take, Nat.min_eq_left hj] at h
  have hlt := wordsNat_lt' (l.take j)
  rw [List.length_take, Nat.min_eq_left hj] at hlt
  rw [h, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]

theorem wordsNat_drop_succ (l : List U64) (j : Nat) :
    wordsNat (l.drop j) = (if j < l.length then l[j]!.val else 0) + 2 ^ 64 * wordsNat (l.drop (j + 1)) := by
  split
  · rename_i h
    rw [List.drop_eq_getElem_cons h, wordsNat_cons, getElem!_pos l j h]
  · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega), wordsNat_nil]
    simp

/-- Word `j` of `l` shifted up by `s` bits, from the pair of words `j` and
`j - 1` (each zero past the ends). -/
theorem shifted_word_val (l : List U64) (j s : Nat) (hs : s < 64) (hj : j ≤ l.length) :
    ((if j < l.length then l[j]!.val else 0) * 2 ^ 64 + (if 0 < j then l[j - 1]!.val else 0)) * 2 ^ s
      % 2 ^ 128 / 2 ^ 64 % 2 ^ 64 = wordsNat l * 2 ^ s / 2 ^ (64 * j) % 2 ^ 64 := by
  obtain ⟨wj, hwj⟩ : ∃ x, x = (if j < l.length then l[j]!.val else 0) := ⟨_, rfl⟩
  obtain ⟨wb, hwb⟩ : ∃ x, x = (if 0 < j then l[j - 1]!.val else 0) := ⟨_, rfl⟩
  rw [← hwj, ← hwb]
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
  have hB : (2 : Nat) ^ 64 = 2 ^ (64 - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
  rw [h128, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_refl _)]
  have hL : (wj * 2 ^ 64 + wb) * 2 ^ s / 2 ^ 64 = (wj * 2 ^ 64 + wb) / 2 ^ (64 - s) := by
    calc (wj * 2 ^ 64 + wb) * 2 ^ s / 2 ^ 64 = (wj * 2 ^ 64 + wb) * 2 ^ s / (2 ^ (64 - s) * 2 ^ s) := by
          rw [← hB]
      _ = (wj * 2 ^ 64 + wb) / 2 ^ (64 - s) := Nat.mul_div_mul_right _ _ (by positivity)
  rw [hL]
  have hD2 := wordsNat_drop_succ l j
  rw [← hwj] at hD2
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · have hwb0 : wb = 0 := by simp [hwb]
    rw [hwb0, Nat.add_zero, Nat.mul_zero, pow_zero, Nat.div_one]
    rw [List.drop_zero] at hD2
    have e1 : wj * 2 ^ 64 / 2 ^ (64 - s) = wj * 2 ^ s := by
      rw [hB, show wj * (2 ^ (64 - s) * 2 ^ s) = wj * 2 ^ s * 2 ^ (64 - s) by ring,
        Nat.mul_div_cancel _ (by positivity)]
    rw [e1, hD2, add_mul, show 2 ^ 64 * wordsNat (List.drop (0 + 1) l) * 2 ^ s =
      2 ^ 64 * (wordsNat (List.drop (0 + 1) l) * 2 ^ s) by ring, Nat.add_mul_mod_self_left]
  · have hj1' : j - 1 < l.length := by omega
    have hwb1 : wb = l[j - 1]!.val := by rw [hwb, ite_eq_left hj1]
    have hD1 := wordsNat_drop_succ l (j - 1)
    rw [ite_eq_left hj1', Nat.sub_add_cancel hj1, ← hwb1] at hD1
    obtain ⟨R, hR⟩ : ∃ R, R = wordsNat (l.drop (j + 1)) := ⟨_, rfl⟩
    rw [← hR] at hD2
    have hX : wordsNat l / 2 ^ (64 * (j - 1)) = wj * 2 ^ 64 + wb + 2 ^ (64 - s) * (2 ^ 64 * (2 ^ s * R)) := by
      rw [wordsNat_div_pow l (j - 1) (by omega), hD1, hD2,
        show (2 : Nat) ^ (64 - s) * (2 ^ 64 * (2 ^ s * R)) = (2 ^ (64 - s) * 2 ^ s) * (2 ^ 64 * R) by ring, ← hB]
      ring
    have hRw : wordsNat l * 2 ^ s / 2 ^ (64 * j) = wordsNat l / 2 ^ (64 * (j - 1)) / 2 ^ (64 - s) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      have : 64 * j = (64 * (j - 1) + (64 - s)) + s := by omega
      rw [this, pow_add]
      exact Nat.mul_div_mul_right _ _ (by positivity)
    rw [hRw, hX, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

/-- `shifted_word` reads word `j` of `x` shifted up by `shift` bits. -/
theorem shifted_word_spec (x : Slice U64) (j : Usize) (shift : U32) (hs : shift.val < 64) (hj : j.val ≤ x.length) :
    low.posint.shifted_word x j shift ⦃ r => r.val = wordsNat x.val * 2 ^ shift.val / 2 ^ (64 * j.val) % 2 ^ 64 ⦄ := by
  unfold low.posint.shifted_word
  have hxL : x.length = x.val.length := rfl
  apply WP.spec_bind (Pₘ := fun word : U64 => word.val = if j.val < x.val.length then x.val[j.val]!.val else 0)
  · split
    · rename_i h
      step as ⟨w, hw⟩
      rw [ite_eq_left (by scalar_tac), hw, ← getElem!_pos]
    · rename_i h
      simp only [WP.spec_ok]
      rw [ite_eq_right (by scalar_tac)]; rfl
  intro word hword
  apply WP.spec_bind (Pₘ := fun below : U64 => below.val = if 0 < j.val then x.val[j.val - 1]!.val else 0)
  · split
    · dsimp only
      split
      · step as ⟨i3, hi3⟩
        step as ⟨b, hb⟩
        rw [ite_eq_left (by scalar_tac), hb, ← getElem!_pos, hi3]
      · exfalso; scalar_tac
    · simp only [WP.spec_ok]
      rw [ite_eq_right (by scalar_tac)]; rfl
  intro below hbelow
  simp only [lift, bind_ok]
  step as ⟨i3, hi3, _⟩
  step as ⟨i5, hi5, _⟩
  step as ⟨i6, hi6, _⟩
  have hwb : word.val < 2 ^ 64 := by scalar_tac
  have hbb : below.val < 2 ^ 64 := by scalar_tac
  have hpair : (i3 ||| core.convert.num.FromU128U64.from below).val = word.val * 2 ^ 64 + below.val := by
    rw [UScalar.val_or, hi3, core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U64.from_val_eq]
    simp only [U128.size, U128.numBits]
    exact pair_val _ _ hwb hbb
  rw [UScalar.cast_val_eq, hi6, hi5, hpair, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp only [U128.size, U128.numBits]
  rw [hword, hbelow]
  exact shifted_word_val x.val j.val shift.val hs (by omega)

theorem clz_top (x : U64) (hx : x ≠ 0#u64) :
    2 ^ 63 ≤ x.val * 2 ^ (core.num.U64.leading_zeros x).val := by
  have hx' : x.bv ≠ 0 := by intro h; apply hx; rw [UScalar.eq_equiv]; simp [UScalar.val, h]
  have hv0 : x.val ≠ 0 := by intro h; apply hx; rw [UScalar.eq_equiv]; simpa using h
  have hxb : x.val < 2 ^ 64 := by scalar_tac
  have hlog : Nat.log 2 x.val < 64 := Nat.log_lt_of_lt_pow hv0 hxb
  have hle := Nat.pow_log_le_self 2 hv0
  have hv : (core.num.U64.leading_zeros x).val = 64 - Nat.log 2 x.val - 1 := by
    simp only [core.num.U64.leading_zeros, BitVec.leadingZeros, hx', ↓reduceIte]
    show (BitVec.ofNat 32 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
  rw [hv]
  calc 2 ^ 63 = 2 ^ (Nat.log 2 x.val) * 2 ^ (64 - Nat.log 2 x.val - 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ x.val * 2 ^ (64 - Nat.log 2 x.val - 1) := Nat.mul_le_mul_right _ hle

theorem reduce_even_loop0_eq {M : Usize} (iter : core.ops.range.Range Usize) (a : Std.Array U64 M) (shift : U32)
    (a1 : Std.Array U64 M) :
    low.posint.PosInt.reduce_even_loop0 iter a shift a1 = low.posint.PosInt.pub_montifier_loop0 iter a shift a1 := by
  unfold low.posint.PosInt.reduce_even_loop0 low.posint.PosInt.pub_montifier_loop0
    low.posint.PosInt.reduce_even_loop0.body low.posint.PosInt.pub_montifier_loop0.body
  rfl

theorem reduce_even_loop3_eq {M : Usize} (iter : core.ops.range.Range Usize) (k : Usize) (r : low.posint.PosInt M)
    (shift : U32) :
    low.posint.PosInt.reduce_even_loop3 iter k r shift = low.posint.PosInt.pub_montifier_loop2 iter k shift r := by
  unfold low.posint.PosInt.reduce_even_loop3 low.posint.PosInt.pub_montifier_loop2
    low.posint.PosInt.reduce_even_loop3.body low.posint.PosInt.pub_montifier_loop2.body
  rfl

/-- Words above `t` that are all zero add nothing. -/
theorem wordsNat_zero_above (l : List U64) (t : Nat) (h : ∀ p, t ≤ p → p < l.length → l[p]! = 0#u64) :
    wordsNat l = wordsNat (l.take t) := by
  have hs := wordsNat_take_drop l t
  have h0 : wordsNat (l.drop t) = 0 := by
    rw [wordsNat_eq_zero_iff]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop, ← getElem!_pos, h (t + p) (by omega) (by simp at hp; omega)]
    rfl
  rw [hs, h0, mul_zero, add_zero]

theorem rev_next_spec (r : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r ⦃ o r' =>
      r'.iter.start = r.iter.start ∧
        (if r.iter.start.val < r.iter.end.val then o = some r'.iter.end ∧ r'.iter.end.val + 1 = r.iter.end.val
          else o = none) ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only [
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked]
  by_cases hlt : r.iter.start.val < r.iter.end.val
  · have hb : liftFun2 core.cmp.impls.PartialOrdUsize.lt r.iter.start r.iter.end = ok true := by
      simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hlt]
    have h1 : (1#usize).val ≤ r.iter.end.val := by simp; omega
    simp only [hb, bind_ok, ↓reduceIte, h1, ↓reduceDIte, hlt]
    simp [UScalar.ofNatCore_val_eq]; omega
  · have hb : liftFun2 core.cmp.impls.PartialOrdUsize.lt r.iter.start r.iter.end = ok false := by
      simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hlt]
    simp [hb, hlt, WP.spec_ok]

/-- A value whose words above the first are zero is its first word. -/
theorem wordsNat_first {M : Usize} (p : low.posint.PosInt M) (x : U64) (k : Nat) (hk1 : 1 ≤ k)
    (hp : p.words.val = x :: List.replicate (M.val - 1) 0#u64) :
    wordsNat (lowWords p k) = x.val := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [lowWords, hp, List.take_succ_cons, wordsNat_cons, List.take_replicate, wordsNat_replicate_zero]
  simp

/-- `reduce_even`'s second loop writes the words from `base` up of the
shifted `self` to the bottom of `a`, whose words above stay zero. -/
theorem reduce_even_loop1_spec {N M : Usize} (sw : Std.Array U64 N) (used : Usize) (hu : used.val ≤ N.val)
    (shift : U32) (hs : shift.val < 64) (base E : Usize) (hE : E.val = used.val + 1) (hbE : base.val ≤ E.val)
    (hEM : E.val - base.val ≤ M.val) (iter : core.ops.range.Range Usize) (a : Std.Array U64 M)
    (hend : iter.end = E) (hb : base.val ≤ iter.start.val) (hjE : iter.start.val ≤ E.val)
    (hinv : wordsNat (a.val.take (iter.start.val - base.val)) =
      wordsNat (sw.val.take used.val) * 2 ^ shift.val / 2 ^ (64 * base.val) % 2 ^ (64 * (iter.start.val - base.val)))
    (hz : ∀ p, iter.start.val - base.val ≤ p → p < M.val → a.val[p]! = 0#u64) :
    low.posint.PosInt.reduce_even_loop1 iter sw used a shift base ⦃ r =>
      wordsNat (r.val.take (E.val - base.val)) =
        wordsNat (sw.val.take used.val) * 2 ^ shift.val / 2 ^ (64 * base.val) % 2 ^ (64 * (E.val - base.val)) ∧
      ∀ p, E.val - base.val ≤ p → p < M.val → r.val[p]! = 0#u64 ⦄ := by
  unfold low.posint.PosInt.reduce_even_loop1
  obtain ⟨X, hX⟩ : ∃ X, X = wordsNat (sw.val.take used.val) * 2 ^ shift.val := ⟨_, rfl⟩
  rw [← hX] at hinv ⊢
  apply loop.spec_decr_nat (fun x => E.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × Std.Array U64 M => x.1.end = E ∧ base.val ≤ x.1.start.val ∧
      x.1.start.val ≤ E.val ∧
      wordsNat (x.2.val.take (x.1.start.val - base.val)) = X / 2 ^ (64 * base.val) % 2 ^ (64 * (x.1.start.val - base.val)) ∧
      ∀ p, x.1.start.val - base.val ≤ p → p < M.val → x.2.val[p]! = 0#u64)
  · rintro ⟨it, v⟩ ⟨he, hb, hjE, hv, hz⟩
    simp only at he hb hjE hv hz
    unfold low.posint.PosInt.reduce_even_loop1.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = E.val := by
        split at hop
        · simp at hop
        · rw [he] at *; scalar_tac
      simp only [WP.spec_ok]
      rw [this] at hv hz
      exact ⟨hv, hz⟩
    | some j =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      rw [he] at hlt
      unfold low.posint.PosInt.as_words
      step as ⟨s, hs1, hs2⟩
      have hsv : s.val = sw.val.take used.val := by rw [hs1]; simp [List.slice, Array.val_to_slice]
      have hsl : s.length = used.val := by
        show s.val.length = _; rw [hsv, List.length_take]; simp; omega
      step with shifted_word_spec s it.start shift hs (by omega) as ⟨w, hw⟩
      step as ⟨t, ht⟩
      step as ⟨a2, ha2⟩
      rw [hsv, ← hX] at hw
      have hvl : v.val.length = M.val := by simp
      have ha2v : a2.val = v.val.set (it.start.val - base.val) w := by rw [ha2, Std.Array.set_val_eq, ht]
      have ha2l : it.start.val - base.val < a2.val.length := by rw [ha2v, List.length_set]; omega
      have hdiv : X / 2 ^ (64 * base.val) / 2 ^ (64 * (it.start.val - base.val)) = X / 2 ^ (64 * it.start.val) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
      refine ⟨by rw [hend1, he], by omega, by omega, ?_, ?_, by omega⟩
      · rw [hst, show it.start.val + 1 - base.val = (it.start.val - base.val) + 1 by omega,
          wordsNat_take_succ _ _ ha2l, ha2v, List.take_set_of_le (le_refl _),
          getElem!_set_of_lt _ _ _ _ (by omega), ite_eq_left rfl, hv, hw, ← hdiv, Nat.mul_succ, pow_add,
          Nat.mod_mul]
      · intro p hp hpM
        rw [ha2v, getElem!_set_of_lt _ _ _ _ (by omega), ite_eq_right (by omega)]
        exact hz p (by omega) hpM
  · exact ⟨hend, hb, hjE, hinv, hz⟩

/-- `reduce_even`'s third loop brings in the words of the shifted `self`
below `iter`'s end, one at a time from the top, modulo `d`. -/
theorem reduce_even_loop2_spec {N M : Usize} (sw : Std.Array U64 N) (used : Usize) (hu : used.val ≤ N.val)
    (shift : U32) (hs : shift.val < 64) (dw : Std.Array U64 M) (k : Usize) (hk1 : 1 ≤ k.val) (hkM : k.val ≤ M.val)
    (v : U64) (hd1 : 2 ^ 63 ≤ (dw.val[k.val - 1]!).val)
    (hv : (2 ^ 64 + v.val) * (dw.val[k.val - 1]!).val < 2 ^ 128)
    (hv1 : 2 ^ 128 ≤ (2 ^ 64 + v.val + 1) * (dw.val[k.val - 1]!).val)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) (r : low.posint.PosInt M)
    (hru : r.used = k) (hs0 : iter.iter.start.val = 0) (he : iter.iter.end.val ≤ used.val + 1)
    (hinv : wordsNat (r.words.val.take k.val) =
      wordsNat (sw.val.take used.val) * 2 ^ shift.val / 2 ^ (64 * iter.iter.end.val) %
        wordsNat (dw.val.take k.val)) :
    low.posint.PosInt.reduce_even_loop2 iter sw used r shift dw k v ⦃ r' => r'.used = k ∧
      wordsNat (r'.words.val.take k.val) =
        wordsNat (sw.val.take used.val) * 2 ^ shift.val % wordsNat (dw.val.take k.val) ⦄ := by
  unfold low.posint.PosInt.reduce_even_loop2
  obtain ⟨X, hX⟩ : ∃ X, X = wordsNat (sw.val.take used.val) * 2 ^ shift.val := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = wordsNat (dw.val.take k.val) := ⟨_, rfl⟩
  rw [← hX, ← hD] at hinv ⊢
  have hdwl : dw.val.length = M.val := by simp
  have htk : (dw.val.take k.val)[k.val - 1]! = dw.val[k.val - 1]! := List.getElem!_take_of_lt _ _ _ (by omega)
  have hDpos : 0 < D := by
    have := wordsNat_top (dw.val.take k.val) (k.val - 1) (by simp; omega)
    rw [htk] at this
    have : 0 < 2 ^ (64 * (k.val - 1)) * (dw.val[k.val - 1]!).val := Nat.mul_pos (by positivity) (by omega)
    omega
  apply loop.spec_decr_nat (fun st => st.1.iter.end.val)
    (fun st : core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × low.posint.PosInt M =>
      st.1.iter.start.val = 0 ∧ st.1.iter.end.val ≤ used.val + 1 ∧ st.2.used = k ∧
      wordsNat (st.2.words.val.take k.val) = X / 2 ^ (64 * st.1.iter.end.val) % D)
  · rintro ⟨it, r⟩ ⟨hs0, he, hru, hv0⟩
    simp only at hs0 he hru hv0 ⊢
    unfold low.posint.PosInt.reduce_even_loop2.body
    step with rev_next_spec as ⟨o, it1, hst, ho⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, he1⟩ := ho
      simp only
      unfold low.posint.PosInt.as_mut_words low.posint.PosInt.as_words
      step as ⟨x, hx, hxl, hback⟩
      obtain ⟨s, back⟩ := x
      dsimp only at *
      step as ⟨s1, hs1, hs1l⟩
      have hs1v : s1.val = sw.val.take used.val := by rw [hs1]; simp [List.slice, Array.val_to_slice]
      have hs1L : s1.length = used.val := by
        show s1.val.length = _; rw [hs1v, List.length_take]; simp; omega
      step with shifted_word_spec s1 it1.iter.end shift hs (by omega) as ⟨w, hw⟩
      rw [hs1v, ← hX] at hw
      step as ⟨s2, hs2, hs2l⟩
      have hs2v : s2.val = dw.val.take k.val := by rw [hs2]; simp [List.slice, Array.val_to_slice]
      have hs2L : s2.length = k.val := by
        show s2.val.length = _; rw [hs2v, List.length_take]; simp; omega
      have hsv : s.val = r.words.val.take k.val := by rw [hx, ← hru]; simp [List.slice]
      have hsL : s.length = k.val := by
        show s.val.length = _; rw [hsv, List.length_take]; simp; omega
      have hs2top : s2.val[s2.length - 1]! = dw.val[k.val - 1]! := by rw [hs2L, hs2v, htk]
      step with shift_in_word_mod_spec s s2 w v (by omega) (by omega) (by rw [hs2top]; exact hd1)
        (by rw [hs2top]; exact hv) (by rw [hs2top]; exact hv1)
        (by rw [hsv, hs2v, ← hD, hv0]; exact Nat.mod_lt _ hDpos) as ⟨s3, hs3l, hs3v⟩
      have hs3L : s3.val.length = k.val := by have : s3.val.length = s3.length := rfl; omega
      have hk3 : ((back s3).val).take k.val = s3.val := by
        rw [hback, ← hs3L]
        exact take_setSlice_zero _ _ (by simp; omega)
      refine ⟨by rw [hst]; exact hs0, by omega, hru, ?_, by omega⟩
      rw [hk3, hs3v, hsv, hs2v, ← hD, hv0, ← he1, hw]
      have hsplit : X / 2 ^ (64 * it1.iter.end.val) =
          X / 2 ^ (64 * (it1.iter.end.val + 1)) * 2 ^ 64 + X / 2 ^ (64 * it1.iter.end.val) % 2 ^ 64 := by
        have h := Nat.div_add_mod (X / 2 ^ (64 * it1.iter.end.val)) (2 ^ 64)
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 64 * it1.iter.end.val + 64 = 64 * (it1.iter.end.val + 1) by ring]
          at h
        rw [Nat.mul_comm (X / 2 ^ (64 * (it1.iter.end.val + 1))) (2 ^ 64)]; exact h.symm
      conv_rhs => rw [hsplit]
      exact Nat.ModEq.add_right _ (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _))
    · obtain rfl := ho
      simp only [WP.spec_ok]
      have he0 : it.iter.end.val = 0 := by omega
      rw [he0, Nat.mul_zero, pow_zero, Nat.div_one] at hv0
      exact ⟨hru, hv0⟩
  · exact ⟨hs0, he, hru, hinv⟩

/-- `reduce_even` reduces `self` modulo `m`, which may be even, given `m`'s
top word is nonzero. -/
theorem reduce_even_spec {N M : Usize} (self : low.posint.PosInt N) (m : low.posint.PosInt M)
    (hMN : M.val < N.val) (hN : N.val < Usize.max) (hk1 : 1 ≤ m.used.val) (hk : m.used.val ≤ M.val)
    (hu : self.used.val ≤ N.val) (htop : 2 ^ (64 * (m.used.val - 1)) ≤ wordsNat (lowWords m m.used)) :
    low.posint.PosInt.reduce_even self m ⦃ r => r.used = m.used ∧
      wordsNat (lowWords r m.used) = wordsNat (lowWords self self.used) % wordsNat (lowWords m m.used) ⦄ := by
  unfold low.posint.PosInt.reduce_even low.posint.PosInt.zero
  have hMN' : (M < N) = true := by simp; scalar_tac
  simp only [massert, hMN', ↓reduceIte, bind_ok]
  split
  · rename_i h0
    have : m.used.val = 0 := by rw [h0]; rfl
    omega
  simp only [lift, bind_ok, low.ct.into_public]
  simp only [lowWords] at htop ⊢
  have hwl : m.words.val.length = M.val := by simp
  -- `m`'s top word is nonzero, since the words below it are less than `2^(64(k-1))`.
  have htopw : m.words.val[m.used.val - 1]! ≠ 0#u64 := by
    intro h0
    have := wordsNat_top (m.words.val.take m.used.val) (m.used.val - 1) (by simp; omega)
    rw [List.getElem!_take_of_lt _ _ _ (by omega), h0, List.take_take, Nat.min_eq_left (by omega)] at this
    have hlt := wordsNat_lt' (m.words.val.take (m.used.val - 1))
    simp only [List.length_take, Nat.min_eq_left (show m.used.val - 1 ≤ m.words.val.length by omega)] at hlt
    simp at this
    omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1' : i1 = m.words.val[m.used.val - 1]! := by rw [hi1, ← getElem!_pos, hi]
  obtain ⟨hclz, hs⟩ := clz_bound i1 (by rw [hi1']; exact htopw)
  have hclz2 := clz_top i1 (by rw [hi1']; exact htopw)
  rw [reduce_even_loop0_eq]
  step with pub_montifier_loop0_spec m.words _ hs m.used hk { start := 0#usize, «end» := m.used }
    (Std.Array.repeat M 0#u64) rfl (by simp) (by simp [shlCarry, wordsNat_nil]) as ⟨a, ha⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  obtain ⟨sh, hsh⟩ : ∃ sh, sh = (core.num.U64.leading_zeros i1).val := ⟨_, rfl⟩
  rw [← hsh] at hclz hclz2 ha
  obtain ⟨Mv, hMv⟩ : ∃ x, x = wordsNat (m.words.val.take m.used.val) := ⟨_, rfl⟩
  rw [← hMv] at htop ha ⊢
  have hcar : shlCarry m.words.val sh m.used.val = 0 := by
    unfold shlCarry
    rw [ite_eq_right (by omega), ← hi1']
    exact Nat.div_eq_of_lt hclz
  have hD : wordsNat (a.val.take m.used.val) = Mv * 2 ^ sh := by
    rw [hcar, mul_zero, add_zero] at ha; exact ha
  -- The shifted modulus's top word's top bit is set.
  have hMtop := wordsNat_top (m.words.val.take m.used.val) (m.used.val - 1) (by simp; omega)
  rw [List.take_take, Nat.min_eq_left (by omega), List.getElem!_take_of_lt _ _ _ (by omega), ← hi1', ← hMv]
    at hMtop
  have hal : a.val.length = M.val := by simp
  have hAtop := wordsNat_top (a.val.take m.used.val) (m.used.val - 1) (by simp; omega)
  rw [List.take_take, Nat.min_eq_left (by omega), List.getElem!_take_of_lt _ _ _ (by omega)] at hAtop
  have hAlow := wordsNat_lt' (a.val.take (m.used.val - 1))
  rw [List.length_take, Nat.min_eq_left (by omega)] at hAlow
  have hi4' : i4 = a.val[m.used.val - 1]! := by rw [hi4, ← getElem!_pos, hi3]
  set P := 2 ^ (64 * (m.used.val - 1)) with hP
  have hDge : P * 2 ^ 63 ≤ Mv * 2 ^ sh := by
    rw [hMtop]
    calc P * 2 ^ 63 ≤ P * (i1.val * 2 ^ sh) := Nat.mul_le_mul_left _ hclz2
      _ = P * i1.val * 2 ^ sh := by ring
      _ ≤ (wordsNat (m.words.val.take (m.used.val - 1)) + P * i1.val) * 2 ^ sh :=
          Nat.mul_le_mul_right _ (by omega)
  have hd1 : 2 ^ 63 ≤ i4.val := by
    by_contra hc
    push Not at hc
    have h2 : (a.val[m.used.val - 1]!).val + 1 ≤ 2 ^ 63 := by rw [← hi4']; omega
    have h3 : Mv * 2 ^ sh < P * 2 ^ 63 := by
      rw [← hD, hAtop]
      calc _ < P + P * (a.val[m.used.val - 1]!).val := by omega
        _ = P * ((a.val[m.used.val - 1]!).val + 1) := by ring
        _ ≤ P * 2 ^ 63 := Nat.mul_le_mul_left _ h2
    omega
  step with word_recip_spec i4 hd1 as ⟨v, hv1, hv2⟩
  step as ⟨wide, hwide⟩
  have hi5v : (core.num.Usize.saturating_sub wide i3).val = wide.val - i3.val := usize_saturating_sub_val _ _
  have hi3v : i3.val = m.used.val - 1 := by scalar_tac
  have hwidev : wide.val = self.used.val + 1 := by scalar_tac
  step with reduce_even_loop1_spec self.words self.used hu (core.num.U64.leading_zeros i1) hs
    (core.num.Usize.saturating_sub wide i3) wide hwidev (by omega) (by omega)
    { start := core.num.Usize.saturating_sub wide i3, «end» := wide } (Std.Array.repeat M 0#u64) rfl
    (le_refl _) (by show (core.num.Usize.saturating_sub wide i3).val ≤ wide.val; omega)
    (by simp [wordsNat_nil]; exact Nat.mod_one _)
    (fun p _ hp => by simp [Std.Array.repeat_val, hp]) as ⟨a1, ha1v, ha1z⟩
  rw [← hsh] at ha1v
  step as ⟨iter, hiter⟩
  -- The top words start the remainder, below the shifted modulus.
  obtain ⟨Xs, hXs⟩ : ∃ x, x = wordsNat (self.words.val.take self.used.val) := ⟨_, rfl⟩
  rw [← hXs] at ha1v ⊢
  set i5 := core.num.Usize.saturating_sub wide i3 with hi5
  have hXlt : Xs * 2 ^ sh < 2 ^ (64 * wide.val) := by
    have h1 := wordsNat_lt' (self.words.val.take self.used.val)
    rw [List.length_take, Nat.min_eq_left (by simp; omega), ← hXs] at h1
    have h2 : 2 ^ sh ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc Xs * 2 ^ sh < 2 ^ (64 * self.used.val) * 2 ^ 64 :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
      _ = 2 ^ (64 * wide.val) := by rw [← pow_add, hwidev, Nat.mul_add, Nat.mul_one]
  have hY : Xs * 2 ^ sh / 2 ^ (64 * i5.val) < 2 ^ (64 * (wide.val - i5.val)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    calc Xs * 2 ^ sh < 2 ^ (64 * wide.val) := hXlt
      _ ≤ 2 ^ (64 * (wide.val - i5.val) + 64 * i5.val) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hR0 : wordsNat (a1.val.take m.used.val) = Xs * 2 ^ sh / 2 ^ (64 * i5.val) := by
    have h1 := wordsNat_zero_above (a1.val.take m.used.val) (wide.val - i5.val) (fun p hp hpl => by
      rw [List.getElem!_take_of_lt _ _ _ (by simp at hpl; omega)]
      exact ha1z p hp (by simp at hpl; omega))
    rw [h1, List.take_take, Nat.min_eq_left (by omega), ha1v, Nat.mod_eq_of_lt hY]
  have hR0D : Xs * 2 ^ sh / 2 ^ (64 * i5.val) < Mv * 2 ^ sh := by
    calc _ < 2 ^ (64 * (wide.val - i5.val)) := hY
      _ ≤ P := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ P * 2 ^ 63 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ Mv * 2 ^ sh := hDge
  have hrs : (core.num.U64.leading_zeros i1).val < 64 := hs
  step with reduce_even_loop2_spec self.words self.used hu (core.num.U64.leading_zeros i1) hrs a m.used hk1 hk v
    (by rw [← hi4']; exact hd1) (by rw [← hi4']; exact hv1) (by rw [← hi4']; exact hv2) iter
    { m with words := a1 } rfl (by rw [hiter]; rfl) (by rw [hiter]; show i5.val ≤ _; omega)
    (by
      rw [hiter]
      show wordsNat (a1.val.take m.used.val) = _
      rw [← hsh, ← hXs, hD, hR0]
      exact (Nat.mod_eq_of_lt hR0D).symm)
    as ⟨r1, hr1u, hr1v⟩
  rw [← hsh, ← hXs, hD] at hr1v
  rw [reduce_even_loop3_eq]
  step with pub_montifier_loop2_spec m.used (core.num.U64.leading_zeros i1) hrs r1.words.val (by simp) hk
    { start := 0#usize, «end» := m.used } r1 rfl (by simp) (fun _ _ _ => rfl)
    (by simp [wordsNat_nil, show 0 < m.used.val by omega]) as ⟨r', hr'u, hr'⟩
  rw [← hsh] at hr'
  refine ⟨by rw [hr'u, hr1u], ?_⟩
  have hfin : wordsNat (r1.words.val.take m.used.val) = Xs % Mv * 2 ^ sh := by
    rw [hr1v, Nat.mul_mod_mul_right]
  rw [hfin] at hr'
  have hc : (r1.words.val[0]!).val % 2 ^ sh = 0 := by
    have h1 := congrArg (· % 2 ^ sh) hr'
    simp only [Nat.mul_add_mod, Nat.mod_mod, Nat.mul_mod_left] at h1
    exact h1
  rw [hc, add_zero, mul_comm] at hr'
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hr'

/-! ## The other `PosInt` helpers key loading runs -/

theorem one_spec (N : Usize) (hN : 1 ≤ N.val) :
    low.posint.PosInt.one N ⦃ r => r.used.val = 1 ∧ r.words.val = 1#u64 :: List.replicate (N.val - 1) 0#u64 ⦄ := by
  unfold low.posint.PosInt.one low.posint.PosInt.zero
  step*
  refine ⟨rfl, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, N.val = j + 1 := ⟨N.val - 1, by omega⟩
  simp [a_post, Array.repeat_val, hj, List.replicate_succ]

theorem sub_spec {N : Usize} (self b : low.posint.PosInt N) (hu : self.used.val ≤ N.val)
    (hle : wordsNat (lowWords b self.used) ≤ wordsNat (lowWords self self.used)) :
    low.posint.PosInt.sub self b ⦃ r => r.used = self.used ∧
      wordsNat (lowWords r self.used) = wordsNat (lowWords self self.used) - wordsNat (lowWords b self.used) ⦄ := by
  unfold low.posint.PosInt.sub low.posint.PosInt.zero low.posint.PosInt.as_mut_words
    low.posint.PosInt.as_words low.posint.PosInt.as_words_with_len_of
  step*
  obtain ⟨s, back⟩ := x
  dsimp only at *
  step as ⟨s1, hs1, hs1l⟩
  step as ⟨s2, hs2, hs2l⟩
  have hs1v : s1.val = lowWords self self.used := by simp [lowWords, hs1]
  have hs2v : s2.val = lowWords b self.used := by simp [lowWords, hs2]
  step with bignum_optsub_spec s s1 s2 1#u64 (by rw [hs1l, x_post1]) (by rw [hs2l, x_post1])
    as ⟨s3, hs3l, hs3v⟩
  rw [ite_eq_right Nat.one_ne_zero, ite_eq_left (show wordsNat s2.val ≤ wordsNat s1.val by rw [hs1v, hs2v]; exact hle), hs1v, hs2v]
    at hs3v
  have hlw := (mont_into_post { self with words := Array.repeat N 0#u64 } self back x_post2 hu s3
    (by rw [hs3l, x_post1])).1
  rw [hlw, hs3v]

theorem word_spec (N : Usize) (w : U64) (hN : 1 ≤ N.val) :
    low.posint.PosInt.word N w ⦃ r => r.used.val = 1 ∧ r.words.val = w :: List.replicate (N.val - 1) 0#u64 ⦄ := by
  unfold low.posint.PosInt.word low.posint.PosInt.zero low.posint.PosInt.push_word
  have hN0 : ¬ (0#usize = N) := by intro h; rw [← h] at hN; simp at hN
  simp only [bind_ok, hN0, ↓reduceIte]
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  simp only [bind_ok, core.result.Result.unwrap, WP.spec_ok]
  refine ⟨by rw [hi], ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, N.val = j + 1 := ⟨N.val - 1, by omega⟩
  simp [ha, Array.repeat_val, hj, List.replicate_succ]

theorem montifier_spec {N : Usize} (self : low.posint.PosInt N) (hu : self.used.val ≤ N.val)
    (hodd : wordsNat (lowWords self self.used) % 2 = 1) :
    low.posint.PosInt.montifier self ⦃ r => r.used = self.used ∧
      wordsNat (lowWords r self.used) = 2 ^ (128 * self.used.val) % wordsNat (lowWords self self.used) ⦄ := by
  unfold low.posint.PosInt.montifier low.posint.PosInt.zero low.posint.PosInt.as_mut_words
    low.posint.PosInt.as_words
  step*
  obtain ⟨s, back⟩ := x
  dsimp only at *
  step as ⟨s1, hs1, hs1l⟩
  step as ⟨y, hy, hyl, hyback⟩
  obtain ⟨t, back1⟩ := y
  dsimp only at *
  have hs1v : s1.val = lowWords self self.used := by simp [lowWords, hs1]
  step with bignum_montifier_spec s s1 t (by rw [hs1l, x_post1]) (by rw [hyl, x_post1])
    as ⟨s3, t3, hs3l, hs3v⟩
  have hv := hs3v (by rw [hs1v]; exact hodd)
  rw [hs1v, x_post1] at hv
  have hlw := (mont_into_post { self with words := Array.repeat N 0#u64 } self back x_post2 hu s3
    (by rw [hs3l, x_post1])).1
  rw [hlw, hv]

/-- A value's parity is its low word's. -/
theorem wordsNat_mod_two (l : List U64) (h : 0 < l.length) : wordsNat l % 2 = (l[0]'h).val % 2 := by
  cases l with
  | nil => simp at h
  | cons x l =>
    simp only [List.getElem_cons_zero, wordsNat_cons]
    rw [show (2 : Nat) ^ 64 = 2 * 2 ^ 63 by norm_num, mul_assoc, Nat.add_mul_mod_self_left]

/-- Two words that are each 1 where a proposition holds and 0 otherwise AND
to the word for both. -/
theorem word_and_ite {P Q : Prop} [Decidable P] [Decidable Q] (a b : U64)
    (ha : a.val = if P then 1 else 0) (hb : b.val = if Q then 1 else 0) :
    (a &&& b).val = if P ∧ Q then 1 else 0 := by
  rw [UScalar.val_and, ha, hb]
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem is_even_spec {N : Usize} (self : low.posint.PosInt N) (hN : 1 ≤ N.val) (hc : Clean self) :
    low.posint.PosInt.is_even self ⦃ b =>
      b.val = if wordsNat (lowWords self self.used) % 2 = 0 then 1 else 0 ⦄ := by
  unfold low.posint.PosInt.is_even
  simp only [low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
  step*
  have hl : 0 < self.words.val.length := by have := self.words.property; omega
  have hi1 : i1.val = i.val % 2 := by rw [i1_post, UScalar.val_and]; simp [Nat.and_one_is_mod]
  have hP : wordsNat (lowWords self self.used) % 2 = i.val % 2 := by
    rw [← hc, wordsNat_mod_two _ hl, i_post]
  rw [hP, i2_post, UScalar.val_xor, hi1]
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h]

/-! ## `exponents_agree`: RFC 8017's relations between `d`, `dP`, and `e` -/

/-- `exponents_agree` checks that `dp` is `d mod (p - 1)` and an inverse of
`e` modulo `p - 1`, for a `p` of at least three whose top word is nonzero. -/
theorem exponents_agree_spec (p dp e : low.posint.PosInt 64#usize) (d : low.posint.PosInt 128#usize)
    (hpu1 : 1 ≤ p.used.val) (hpu : p.used.val ≤ 64)
    (htop : 2 ^ (64 * (p.used.val - 1)) < wordsNat (lowWords p p.used))
    (h3 : 3 ≤ wordsNat (lowWords p p.used))
    (hdu : d.used.val ≤ 128) (hdpu : dp.used.val ≤ 64) (heu : e.used.val ≤ 64) :
    mid.rsa_priv.exponents_agree p d dp e ⦃ b =>
      b.val = if
        (wordsNat (lowWords d d.used) % (wordsNat (lowWords p p.used) - 1) = wordsNat (lowWords dp dp.used) ∧
          wordsNat (lowWords d d.used) % (wordsNat (lowWords p p.used) - 1) * wordsNat (lowWords e e.used) %
            (wordsNat (lowWords p p.used) - 1) = 1) then 1 else 0 ⦄ := by
  unfold mid.rsa_priv.exponents_agree
  set P := wordsNat (lowWords p p.used) with hP
  have h64 : (64#usize : Usize).val = 64 := rfl
  have h128 : (128#usize : Usize).val = 128 := rfl
  step with one_spec 64#usize (by rw [h64]; omega) as ⟨o, hou, how⟩
  have hov : wordsNat (lowWords o p.used) = 1 := wordsNat_first o 1#u64 p.used.val hpu1 how
  step with sub_spec p o (by rw [h64]; exact hpu) (by rw [hov]; omega) as ⟨p1, hp1u, hp1v⟩
  rw [hov] at hp1v
  have hp1v' : wordsNat (lowWords p1 p1.used) = P - 1 := by rw [hp1u]; exact hp1v
  step with reduce_even_spec d p1 (by rw [h64, h128]; omega) (by rw [h128]; scalar_tac) (by rw [hp1u]; exact hpu1)
    (by rw [hp1u, h64]; exact hpu) (by rw [h128]; exact hdu) (by rw [hp1v', hp1u]; omega)
    as ⟨dpp, hdppu, hdppv⟩
  rw [hp1v'] at hdppv
  have hdppu' : dpp.used.val = p.used.val := by rw [hdppu, hp1u]
  step with posint_mul_spec 128#usize dpp e (by rw [h64, h128]) (by rw [hdppu', h64]; exact hpu)
    (by rw [h64]; exact heu) as ⟨dpe, hdpeu, hdpev⟩
  step with equals_spec dpp dp (by rw [hdppu', h64]; exact hpu) (by rw [h64]; exact hdpu) as ⟨b, hb⟩
  step with reduce_even_spec dpe p1 (by rw [h64, h128]; omega) (by rw [h128]; scalar_tac) (by rw [hp1u]; exact hpu1)
    (by rw [hp1u, h64]; exact hpu) (by rw [h128, hdpeu]; omega) (by rw [hp1v', hp1u]; omega)
    as ⟨r1, hr1u, hr1v⟩
  rw [hp1v'] at hr1v
  step with fixed_one_spec p1 (by rw [hp1u]; exact hpu1) (by rw [hp1u, h64]; exact hpu) as ⟨o1, ho1u, ho1v⟩
  step with equals_spec r1 o1 (by rw [hr1u, hp1u, h64]; exact hpu) (by rw [ho1u, hp1u, h64]; exact hpu)
    as ⟨b1, hb1⟩
  have hdppv' : wordsNat (lowWords dpp dpp.used) = wordsNat (lowWords d d.used) % (P - 1) := by
    rw [hdppu]; exact hdppv
  rw [word_and_ite b b1 hb hb1, hr1u, ho1u, ho1v, hr1v, hdpev, hdppv']

/-- Fewer than `2 ^ 58` words hold fewer than `2 ^ 64` bits, so `bignum_bitsize`'s
word result is the whole bit length. -/
theorem lowWords_size_lt {N : Usize} (p : low.posint.PosInt N) (k : Nat) (hk : k < 2 ^ 58) :
    (wordsNat (lowWords p k)).size < 2 ^ 64 := by
  have hl : (lowWords p k).length ≤ k := by simp [lowWords]
  have := Nat.size_le.2 (wordsNat_lt' (lowWords p k))
  omega

theorem len_bits_spec {N : Usize} (p : low.posint.PosInt N) (hu : p.used.val ≤ N.val)
    (hs : (wordsNat (lowWords p p.used)).size < 2 ^ 64) :
    low.posint.PosInt.len_bits p ⦃ r => r.val = (wordsNat (lowWords p p.used)).size ⦄ := by
  unfold low.posint.PosInt.len_bits low.posint.PosInt.as_words
  step*
  rw [r_post, s_post]
  simp only [lowWords] at hs
  simp only [lowWords, List.slice, Array.val_to_slice, List.drop_zero]
  exact Nat.mod_eq_of_lt hs

/-- `len_bytes` is RFC 8017's `k` of the value. -/
theorem len_bytes_spec {N : Usize} (p : low.posint.PosInt N) (hu : p.used.val ≤ N.val)
    (hs : (wordsNat (lowWords p p.used)).size ≤ 8192) :
    low.posint.PosInt.len_bytes p ⦃ r => r.val = octetLen (wordsNat (lowWords p p.used)) ⦄ := by
  unfold low.posint.PosInt.len_bytes
  step with len_bits_spec p hu (by omega) as ⟨b, hb⟩
  step as ⟨x, x_post⟩
  step as ⟨k, k_post⟩
  rw [k_post, x_post, core.num.Usize.wrapping_add_val_eq, hb, octetLen]
  congr 1
  rw [Nat.mod_eq_of_lt]
  · rfl
  have : (7#usize).val = 7 := rfl
  have : 2 ^ 32 ≤ UScalar.size UScalarTy.Usize := by
    simp only [UScalar.size, UScalarTy.numBits]
    cases System.Platform.numBits_eq <;> simp_all
  omega

/-! ## `RsaPrivateKey::new` -/

theorem contains_usize (lo hi x : Usize) :
    core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize ⟨lo, hi, false⟩ x = ok (decide (lo.val ≤ x.val ∧ x.val ≤ hi.val)) := by
  by_cases h1 : lo.val ≤ x.val <;>
    simp [core.ops.range.RangeInclusive.contains, core.cmp.impls.PartialOrdUsize.le, liftFun2, h1]

-- BEGIN x86_64
/-! ## `IfmaCrt::new`: pyca/verified-garbage's CRT values -/

/-- `from_words` holds `words`, at most `N` of them, as a clean value of
their width. -/
theorem from_words_spec (N : Usize) (words : Slice U64) (hl : words.length ≤ N.val) :
    low.posint.PosInt.from_words N words ⦃ r => ∃ x, r = .Ok x ∧ x.used.val = words.length ∧
      lowWords x x.used = words.val ∧ Clean x ⦄ := by
  unfold low.posint.PosInt.from_words low.posint.PosInt.zero
  step*
  have hv : (index_mut_back s1).val = words.val ++ List.replicate (N.val - words.length) 0#u64 := by
    rw [s_post2, s1_post, Array.repeat_val]
    have := setSlice!_append [] (List.replicate words.length 0#u64) (List.replicate (N.val - words.length) 0#u64)
      words.val (by simp [Slice.length])
    rw [List.nil_append, ← List.replicate_add, Nat.add_sub_cancel' hl] at this
    simpa [Slice.length] using this
  have hlw : lowWords ({ words := index_mut_back s1, used := words.len } : low.posint.PosInt N)
      (words.len).val = words.val := by
    simp only [lowWords]
    rw [hv, Slice.len_val, List.take_left' rfl]
  refine ⟨_, rfl, by simp, hlw, ?_⟩
  unfold Clean
  rw [hlw]
  simp only
  rw [hv, wordsNat_append, wordsNat_replicate_zero, mul_zero, add_zero]

set_option maxHeartbeats 1000000 in
/-- `IfmaCrt::precompute` lays out pyca/verified-garbage's CRT values for an
odd modulus `n` of `2w` words, its top word nonzero, `R² mod n`'s words
`nm`, and primes `p` and `q` of `w` words each whose product is `n`. -/
theorem precompute_spec (n nm p q : Slice U64) (w : Nat) (hw16 : 16 ≤ w) (hw32 : w ≤ 32)
    (hpw : p.length = w) (hqw : q.length = w) (hn : n.length = 2 * w) (hnm : nm.length = 2 * w)
    (hnmv : wordsNat nm.val = 2 ^ (128 * (2 * w)) % wordsNat n.val)
    (hNo : wordsNat n.val % 2 = 1) (htop : 2 ^ (64 * (2 * w - 1)) ≤ wordsNat n.val)
    (hb1t : wordsNat p.val * wordsNat q.val = wordsNat n.val) :
    low.x86_64.rsa_ifma.IfmaCrt.precompute n nm p q ⦃ r => ∃ c, r = some c ∧
      c.w.val = w ∧ c.pre.val.take (2 * w) = n.val ∧ c.p.val.take w = p.val ∧ c.q.val.take w = q.val ∧
      CrtTable (wordsNat n.val) (wordsNat p.val) (wordsNat q.val) w (c.pre.val.take (6 * w)) ⦄ := by
  unfold low.x86_64.rsa_ifma.IfmaCrt.precompute
  have h64 : (64#usize : Usize).val = 64 := rfl
  have h32 : (32#usize : Usize).val = 32 := rfl
  step with from_words_spec 64#usize n (by rw [h64]; omega) as ⟨r, x, hr, hxu, hxv, hxc⟩
  subst hr
  simp only [core.result.Result.ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
  step with from_words_spec 32#usize p (by rw [h32]; omega) as ⟨r1, y, hr1, hyu, hyv, hyc⟩
  subst hr1
  step with from_words_spec 32#usize q (by rw [h32]; omega) as ⟨r2, z, hr2, hzu, hzv, hzc⟩
  subst hr2
  step with is_even_spec x (by rw [h64]; omega) hxc as ⟨b, hb⟩
  have hbe : b ≠ 1#u64 := by
    rw [hxv, hNo, ite_eq_right (by decide)] at hb
    intro he
    rw [he] at hb
    contradiction
  rw [ite_eq_right hbe]
  unfold low.posint.PosInt.as_words
  step as ⟨s, s_post, _⟩
  step as ⟨i1, i1_post⟩
  step as ⟨i2, i2_post⟩
  step as ⟨i3, i3_post⟩
  have hs : s.val = n.val := by rw [← hxv]; simp [lowWords, s_post]
  have hpl : p.len.val = w := by rw [Slice.len_val]; exact hpw
  have hi3 : i3 ≠ 0#u64 := by
    have hnl : n.val.length = 2 * w := hn
    have ht := wordsNat_top n.val (2 * w - 1) (by omega)
    have hi2v : n.val[2 * w - 1]! = i3 := by
      have hlt : i2.val < s.val.length := by rw [hs, hnl, i2_post, i1_post, hpl]; omega
      rw [i3_post, ← getElem!_pos s.val i2.val hlt, hs, i2_post, i1_post, hpl]
    intro hz
    rw [hi2v, hz, show (0#u64).val = 0 from rfl, mul_zero, add_zero] at ht
    have hlt := wordsNat_lt' (n.val.take (2 * w - 1))
    rw [List.length_take, hnl, Nat.min_eq_left (by omega), ← ht] at hlt
    exact hlt.not_ge htop
  rw [ite_eq_right hi3]
  step with posint_mul_spec 64#usize y z (by rw [h32, h64]) (by rw [hyu, h32]; omega)
    (by rw [hzu, h32]; omega) as ⟨pq, hpqu, hpqv⟩
  step with equals_spec pq x (by rw [hpqu, h64]; omega) (by rw [hxu, h64]; omega) as ⟨b1, hb1⟩
  simp only [low.ct.into_public, bind_ok]
  have hb1eq : b1 = 1#u64 := UScalar.eq_of_val_eq (by
    rw [hb1, hpqv, hyv, hzv, hxv, ite_eq_left hb1t]; rfl)
  simp only [hb1eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hodd2 : Odd (wordsNat p.val * wordsNat q.val) := by rw [hb1t]; exact Nat.odd_iff.mpr hNo
  obtain ⟨hPo, hQo⟩ := Nat.odd_mul.mp hodd2
  rw [Nat.odd_iff] at hPo hQo
  step*
  case h =>
    show i1.val ≤ (index_mut_back3 s9).val.length
    rw [s8_post2, List.length_setSlice!]
    have h1 : pre_n.val.length = i7.val := pre_n_post
    omega
  case h =>
    rw [s10_post1]
    show (index_mut_back3 s9).val.length - i1.val = nm.val.length
    rw [s8_post2, List.length_setSlice!]
    have h1 : pre_n.val.length = i7.val := pre_n_post
    have h2 : nm.val.length = 2 * w := hnm
    omega
  case h =>
    show p.len.val ≤ pre_p.val.length
    have h1 : pre_p.val.length = s7.val.length - i7.val := pre_n_post1
    have h2 : s7.val.length = i6.val := s7_post1
    omega
  step with montifier_spec y (by rw [h32]; omega) (by rw [hyv]; exact hPo) as ⟨pi, hpiu, hpiv⟩
  step*
  case h =>
    show pi.used.val ≤ pi.words.to_slice.val.length
    have h1 : pi.words.to_slice.val.length = 32 := by simp
    rw [hpiu, h1]
    omega
  case h =>
    show p.len.val ≤ (index_mut_back5 s14).val.length
    rw [s12_post2, List.length_setSlice!]
    have h1 : pre_p.val.length = s7.val.length - i7.val := pre_n_post1
    have h2 : s7.val.length = i6.val := s7_post1
    omega
  step with montifier_spec z (by rw [h32]; omega) (by rw [hzv]; exact hQo) as ⟨pi1, hpi1u, hpi1v⟩
  step*
  case h =>
    show pi1.used.val ≤ pi1.words.to_slice.val.length
    have h1 : pi1.words.to_slice.val.length = 32 := by simp
    rw [hpi1u, h1]
    omega
  case h =>
    show s15.val.length = s16.val.length
    rw [s15_post, List.length_drop, s12_post2, List.length_setSlice!]
    have h1 : pre_p.val.length = s7.val.length - i7.val := pre_n_post1
    have h2 : s7.val.length = i6.val := s7_post1
    have h3 : s16.val.length = pi1.used.val := s16_post1
    rw [h3, hpi1u]
    omega
  refine ⟨_, rfl, ?_⟩
  -- The values each write leaves, from zeros.
  have hs7v : s7.val = List.replicate (6 * w) 0#u64 := by
    have h192 : (192#usize : Usize).val = 192 := rfl
    rw [s7_post, i6_post, hpl, List.slice, Array.repeat_val, List.drop_zero, List.take_replicate, h192]
    congr 1
    omega
  have hpn : pre_n.val = List.replicate (2 * w) 0#u64 ++ List.replicate (2 * w) 0#u64 := by
    rw [pre_n_post2, hs7v, i7_post, hpl, List.take_replicate, ← List.replicate_add]; congr 1; omega
  have hpp : pre_p.val = List.replicate w 0#u64 ++ List.replicate w 0#u64 := by
    rw [pre_n_post3, hs7v, i7_post, hpl, List.drop_replicate, ← List.replicate_add]; congr 1; omega
  have hb3 : (index_mut_back3 s9).val = n.val ++ List.replicate (2 * w) 0#u64 := by
    have := setSlice!_append [] (List.replicate (2 * w) 0#u64) (List.replicate (2 * w) 0#u64) n.val
      (by simp only [List.length_replicate]; exact hn)
    rw [s8_post2, s9_post, hs, hpn]
    simpa using this
  have hb4 : (index_mut_back4 s11).val = n.val ++ nm.val := by
    rw [s10_post2, hb3, s11_post, i1_post, hpl,
      setSlice!_end _ _ _ (by simp only [List.length_append, List.length_replicate]; rw [show nm.val.length = 2 * w from hnm, show n.val.length = 2 * w from hn]),
      List.take_left' hn]
  have hs13v : s13.val = lowWords pi y.used := by simp [lowWords, s13_post, hpiu]
  have hs16v : s16.val = lowWords pi1 z.used := by simp [lowWords, s16_post, hpi1u]
  have hs13l : s13.val.length = w := by
    have : s13.length = pi.used.val := s13_post1
    rw [hpiu, hyu, hpw] at this; exact this
  have hs16l : s16.val.length = w := by
    have : s16.length = pi1.used.val := s16_post1
    rw [hpi1u, hzu, hqw] at this; exact this
  have hb5 : (index_mut_back5 s14).val = s13.val ++ List.replicate w 0#u64 := by
    have := setSlice!_append [] (List.replicate w 0#u64) (List.replicate w 0#u64) s13.val
      (by simp only [List.length_replicate]; exact hs13l)
    rw [s12_post2, s14_post, hpp]
    simpa using this
  have hb6 : (index_mut_back6 s17).val = s13.val ++ s16.val := by
    rw [s15_post2, hb5, s17_post, hpl,
      setSlice!_end _ _ _ (by simp only [List.length_append, List.length_replicate]; rw [hs13l, hs16l]),
      List.take_left' hs13l]
  obtain ⟨hsplit, -⟩ := pre_n_post4 (index_mut_back4 s11) (index_mut_back6 s17)
    (by
      show (index_mut_back4 s11).val.length = _
      rw [hb4, i7_post, hpl, List.length_append, show n.val.length = 2 * w from hn,
        show nm.val.length = 2 * w from hnm]
      omega)
    (by
      show (index_mut_back6 s17).val.length = _
      rw [hb6, List.length_append, hs13l, hs16l]
      have h1 : s7.val.length = i6.val := s7_post1
      omega)
  have hpre : (index_mut_back2 (split_at_mut_back (index_mut_back4 s11, index_mut_back6 s17))).val.take (6 * w) =
      n.val ++ nm.val ++ s13.val ++ s16.val := by
    have hl : (split_at_mut_back (index_mut_back4 s11, index_mut_back6 s17)).val.length = 6 * w := by
      rw [hsplit, List.length_append, hb4, hb6, List.length_append, List.length_append, hs13l, hs16l,
        show n.val.length = 2 * w from hn, show nm.val.length = 2 * w from hnm]
      omega
    have h192 : (Array.repeat 192#usize 0#u64).val.length = 192 := (Array.repeat 192#usize 0#u64).property
    have := take_setSlice! (Array.repeat 192#usize 0#u64).val
      (split_at_mut_back (index_mut_back4 s11, index_mut_back6 s17)).val 0 (by rw [h192, hl]; omega)
    rw [List.take_zero, List.nil_append, zero_add, hl] at this
    rw [s7_post2, this, hsplit, hb4, hb6]
    simp only [List.append_assoc]
  have hzero : ∀ (l : List U64) (k : Nat), l.length = k → k ≤ 32 →
      ((Array.repeat 32#usize 0#u64).val.setSlice! 0 l).take k = l := fun l k hl hk => by
    have := take_setSlice! (Array.repeat 32#usize 0#u64).val l 0 (by simp; omega)
    rwa [List.take_zero, List.nil_append, zero_add, hl] at this
  have hs2v : s2.val = p.val := by rw [← hyv]; simp [lowWords, s2_post]
  have hs5v : s5.val = q.val := by rw [← hzv]; simp [lowWords, s5_post]
  have hP : wordsNat p.val < 2 ^ (64 * w) := by have := wordsNat_lt' p.val; rwa [show p.val.length = w from hpw] at this
  have hQ : wordsNat q.val < 2 ^ (64 * w) := by have := wordsNat_lt' q.val; rwa [show q.val.length = w from hqw] at this
  refine ⟨hpl, ?_, ?_, ?_, ?_⟩
  · rw [show 2 * w = min (2 * w) (6 * w) by omega, ← List.take_take, hpre, List.append_assoc,
      List.append_assoc, List.take_left' hn]
  · rw [s1_post2, s3_post, hs2v]; exact hzero _ _ hpw (by omega)
  · rw [s4_post2, s6_post, hs5v]; exact hzero _ _ hqw (by omega)
  · exact ⟨n.val, nm.val, s13.val, s16.val, hpre, rfl, hn, hnm, hs13l, hs16l, hNo, htop,
      hb1t, hP, hQ, hnmv, by rw [hs13v, hpiv, hyv, hyu, hpw], by rw [hs16v, hpi1v, hzv, hzu, hqw]⟩

/-- What `IfmaCrt::new` holds when it sets pyca/verified-garbage's CRT up
for a modulus `n` and primes `p` and `q`: a CPU whose AVX-512 check passes;
the primes' width `w`, 16, 24, or 32 words and half the modulus's; the
modulus's and primes' words; and the Montgomery table. -/
def IfmaCrtSet (n p q : Slice U64) (c : low.x86_64.rsa_ifma.IfmaCrt) : Prop :=
  (∃ t, low.x86_64.cpu.HaveAvx512ForRsa.check = ok (some t)) ∧
    (c.w.val = 16 ∨ c.w.val = 24 ∨ c.w.val = 32) ∧ c.w.val = p.length ∧ n.length = 2 * c.w.val ∧
    c.pre.val.take (2 * c.w.val) = n.val ∧ c.p.val.take c.w.val = p.val ∧ c.q.val.take c.w.val = q.val ∧
    CrtTable (wordsNat n.val) (wordsNat p.val) (wordsNat q.val) c.w.val (c.pre.val.take (6 * c.w.val))

/-- The constructor can skip a supported width only when IFMA is unavailable. -/
theorem ifma_crt_new_spec (hifma : IfmaCheckReturns) (n nm p q : Slice U64)
    (hnmv : wordsNat nm.val = 2 ^ (128 * n.length) % wordsNat n.val)
    (hNo : wordsNat n.val % 2 = 1) (htop : 2 ^ (64 * (n.length - 1)) ≤ wordsNat n.val)
    (hpq : wordsNat p.val * wordsNat q.val = wordsNat n.val)
    (hq : q.length = p.length) (hm : nm.length = n.length) :
    low.x86_64.rsa_ifma.IfmaCrt.new n nm p q ⦃ r =>
      (r.w = 0#usize ∧ (p.length = 32 → n.length = 64 →
        low.x86_64.cpu.HaveAvx512ForRsa.check = ok none)) ∨ IfmaCrtSet n p q r ⦄ := by
  obtain ⟨o, ho⟩ := hifma
  unfold low.x86_64.rsa_ifma.IfmaCrt.new low.x86_64.rsa_ifma.IfmaCrt.try_new
  simp only [ho, bind_ok]
  cases o with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
      core.option.Option.unwrap_or]
  | some t =>
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, Std.bind_assoc]
  refine WP.spec_bind (Pₘ := fun sized : Bool => sized = true ↔
    p.length = 16 ∨ p.length = 24 ∨ p.length = 32) ?_ ?_
  · split <;> simp_all [WP.spec_ok]
  intro sized hsized
  split
  swap
  · rename_i h
    simp only [bind_ok, core.option.Option.unwrap_or]
    exact (WP.spec_ok _).mpr (Or.inl ⟨rfl, fun hp _ => absurd (hsized.mpr (.inr (.inr hp))) h⟩)
  rename_i hst
  have hw := hsized.mp hst
  have he : q.len = p.len := UScalar.eq_of_val_eq hq
  simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_assoc]
  step as ⟨i2, hi2⟩
  case hmax =>
    have : (Slice.len p).val ≤ 32 := by rw [Slice.len_val]; omega
    scalar_tac
  have hv : i2.val = 2 * p.length := by rw [hi2, Slice.len_val]
  split
  · rename_i h
    simp only [bind_ok, core.option.Option.unwrap_or]
    refine (WP.spec_ok _).mpr (Or.inl ⟨rfl, fun hp hn => ?_⟩)
    have he : n.len = i2 := UScalar.eq_of_val_eq (by rw [Slice.len_val, hv, hp, hn])
    simp [he] at h
  rename_i hn
  have hnl : n.len = i2 := by simpa only [bne_iff_ne, ne_eq, not_not] using hn
  have hnm : nm.len = i2 := (UScalar.eq_of_val_eq hm : nm.len = n.len).trans hnl
  have hnl' : n.length = 2 * p.length := by rw [← Slice.len_val n, hnl, hv]
  simp only [hnm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  step with precompute_spec n nm p q p.length (by omega) (by omega) rfl hq hnl' (hm.trans hnl')
    (by rw [hnmv, hnl']) hNo (by rwa [hnl'] at htop) hpq as ⟨r, c, hr, hcw, hpre, hp, hq', hvg⟩
  subst hr
  simp only [core.option.Option.unwrap_or]
  right
  unfold IfmaCrtSet
  rw [hcw]
  exact ⟨⟨t, ho⟩, hw, rfl, hnl', hpre, hp, hq', hvg⟩

-- END x86_64
/-! ## The rest of `RsaPrivateKey::new` -/

theorem secret_from {N : Usize} (pi : low.posint.PosInt N) :
    low.posint.SecretPosInt.Insts.CoreConvertFromPosInt.from pi = ok pi := by
  simp [low.posint.SecretPosInt.Insts.CoreConvertFromPosInt.from, low.ct.into_secret]

theorem secret_deref {N : Usize} (pi : low.posint.SecretPosInt N) :
    low.posint.SecretPosInt.Insts.CoreOpsDerefDerefPosInt.deref pi = ok pi := rfl

/-- A clean value fits the words its bit length needs. -/
theorem fits_size {N : Usize} (p : low.posint.PosInt N) (w : Nat)
    (hw : (wordsNat (lowWords p p.used)).size ≤ 64 * w) :
    wordsNat (lowWords p p.used) < 2 ^ (64 * w) :=
  lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) hw)

/-- An odd value of at least two is above the power of two its top word
starts at, at the width its bit length needs. -/
theorem top_word_lt (X w : Nat) (hw : w = (X.size + 64 - 1) / 64) (hodd : X % 2 = 1) (h2 : 2 ≤ X) :
    2 ^ (64 * (w - 1)) < X := by
  have hs : 1 ≤ X.size := Nat.size_pos.mpr (by omega)
  have hle : 2 ^ (64 * (w - 1)) ≤ X := Nat.lt_size.mp (by omega)
  rcases Nat.lt_or_eq_of_le hle with h | h
  · exact h
  · exfalso
    rcases Nat.eq_zero_or_pos (64 * (w - 1)) with h0 | h0
    · rw [h0] at h; omega
    · rw [← Nat.succ_pred_eq_of_pos h0, Nat.pow_succ] at h; omega

/-- A Montgomery form of `C mod M` is `C·R mod M`. -/
theorem mont_pow_one_eq {M R C : Nat} {a : List U64} (h : MontPow M R (C % M) 1 a) :
    wordsNat a = C * R % M := by
  obtain ⟨hlt, hmod⟩ := h
  rw [pow_one] at hmod
  unfold Nat.ModEq at hmod
  rw [← Nat.mod_eq_of_lt hlt, hmod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- The final Montgomery product checks the ordinary residue of `qInv·q`.
Its bound makes the comparison with one exact in both directions. -/
theorem iqmp_product {P Q IQ k a r : Nat} (hodd : P % 2 = 1) (hr : r < P)
    (ha : a = IQ * 2 ^ k % P) (h : r * 2 ^ k % P = a * (Q % P) % P) : r = IQ * Q % P := by
  have hres : r ≡ IQ * Q [MOD P] := by
    apply mont_cancel (coprime_two_pow_odd hodd k)
    unfold Nat.ModEq
    rw [h, ha, ← Nat.mul_mod, Nat.mul_right_comm]
  rw [← Nat.mod_eq_of_lt hr]
  exact hres

end PrivKey

open PrivKey

/-- The width, in words, a private key works at: its wider prime's. -/
def keyWords (P Q : Nat) : Nat := max ((P.size + 63) / 64) ((Q.size + 63) / 64)

/-- The key's width is its primes' wider, at most 64 words for primes of at
most 4096 bits. -/
theorem keyWords_bounds (P Q pw qw : Nat) (hpw : pw = (P.size + 64 - 1) / 64) (hqw : qw = (Q.size + 64 - 1) / 64)
    (hP : P.size ≤ 4096) (hQ : Q.size ≤ 4096) :
    pw ≤ keyWords P Q ∧ qw ≤ keyWords P Q ∧ keyWords P Q ≤ 64 ∧
      (P.size < Q.size → pw ≤ qw ∧ qw = keyWords P Q) ∧ (¬ P.size < Q.size → qw ≤ pw ∧ pw = keyWords P Q) := by
  unfold keyWords
  refine ⟨?_, ?_, ?_, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> omega

/-- Exactly the numbers RSA private key loading accepts. The lower bound on
`p` is in whole bytes (128), and `q` need only exceed one. Neither primality
nor equal widths are checked. -/
structure PrivKeyOk (N P Q D DP DQ IQ E : Nat) : Prop where
  pub : KeyOk N E
  nMin : 2047 ≤ N.size
  pOdd : P % 2 = 1
  qOdd : Q % 2 = 1
  pMin : 1017 ≤ P.size
  qMin : 2 ≤ Q.size
  pMax : P.size ≤ 4096
  qMax : Q.size ≤ 4096
  dMax : D.size ≤ 8192
  crt : CrtRelations N P Q D DP DQ IQ E

/-- Each reduced exponent fits its own prime, and the inverse fits `p`. -/
theorem PrivKeyOk.fits {N P Q D DP DQ IQ E : Nat} (h : PrivKeyOk N P Q D DP DQ IQ E) :
    DP < P ∧ DQ < Q ∧ IQ < P := by
  obtain ⟨-, hp, -, hq, -, hi, -⟩ := h.crt
  have hp' : 2 ≤ P := Nat.lt_size.mp (lt_of_lt_of_le (by decide : 1 < 1017) h.pMin)
  have hq' : 2 ≤ Q := Nat.lt_size.mp (show 1 < Q.size from h.qMin)
  rw [hp, hq]
  exact ⟨lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.sub_le _ _),
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.sub_le _ _), hi⟩

/-- The returned key meets `PrivKeyInv`, holds the given components at the
wider prime's width, and those components meet `PrivKeyOk`. -/
def PrivKeyLoaded (p q dp dq iqmp : low.posint.PosInt 64#usize) (d n : RsaInt) (e : U64)
    (key : mid.rsa_priv.RsaPrivateKey) : Prop :=
  PrivKeyInv key ∧ wordsNat (lowWords key.public.nInt key.public.nInt.used) = wordsNat (lowWords n n.used) ∧
    key.public.e = e ∧
    key.p.used.val = keyWords (wordsNat (lowWords p p.used)) (wordsNat (lowWords q q.used)) ∧
    wordsNat (lowWords key.p key.p.used) = wordsNat (lowWords p p.used) ∧
    wordsNat (lowWords key.q key.p.used) = wordsNat (lowWords q q.used) ∧
    wordsNat (lowWords key.d key.d.used) = wordsNat (lowWords d d.used) ∧
    wordsNat (lowWords key.dp key.dp.used) = wordsNat (lowWords dp dp.used) ∧
    wordsNat (lowWords key.dq key.dq.used) = wordsNat (lowWords dq dq.used) ∧
    wordsNat (lowWords key.iqmp key.p.used) = wordsNat (lowWords iqmp iqmp.used) ∧
    PrivKeyOk (wordsNat (lowWords n n.used)) (wordsNat (lowWords p p.used)) (wordsNat (lowWords q q.used))
      (wordsNat (lowWords d d.used)) (wordsNat (lowWords dp dp.used)) (wordsNat (lowWords dq dq.used))
      (wordsNat (lowWords iqmp iqmp.used)) e.val

/-- `RsaPrivateKey::new` returns a key holding its inputs exactly when
they meet `PrivKeyOk`, and otherwise returns an error. -/
theorem rsa_private_key_new_spec (hrun : Runs) (h : low.entry.Entry.assert_held = ok ())
-- BEGIN x86_64
    (hifma : IfmaCheckReturns)
-- END x86_64
    (p q dp dq iqmp : low.posint.PosInt 64#usize) (d n : RsaInt) (e : U64)
    (hpu : p.used.val ≤ 64) (hqu : q.used.val ≤ 64) (hdpu : dp.used.val ≤ 64) (hdqu : dq.used.val ≤ 64)
    (hiu : iqmp.used.val ≤ 64) (hdu : d.used.val ≤ 128) (hnu : n.used.val ≤ 128)
    (hpc : Clean p) (hqc : Clean q) (hdpc : Clean dp) (hdqc : Clean dq) (hic : Clean iqmp)
-- BEGIN x86_64
    (hP : MontProducts (keyWords (wordsNat (lowWords p p.used)) (wordsNat (lowWords q q.used)))) :
-- END x86_64
-- aarch64:     :
    mid.rsa_priv.RsaPrivateKey.new p q d dp dq iqmp n e ⦃ r => match r with
      | .Ok key => PrivKeyLoaded p q dp dq iqmp d n e key
      | .Err _ => ¬ PrivKeyOk (wordsNat (lowWords n n.used)) (wordsNat (lowWords p p.used))
          (wordsNat (lowWords q q.used)) (wordsNat (lowWords d d.used)) (wordsNat (lowWords dp dp.used))
          (wordsNat (lowWords dq dq.used)) (wordsNat (lowWords iqmp iqmp.used)) e.val ⦄ := by
  unfold mid.rsa_priv.RsaPrivateKey.new mid.rsa_priv.MIN_MODULUS_BITS
  set P := wordsNat (lowWords p p.used) with hPdef
  set Q := wordsNat (lowWords q q.used) with hQdef
  have h64 : (64#usize : Usize).val = 64 := rfl
  have h128 : (128#usize : Usize).val = 128 := rfl
  step with len_bits_spec n (by rw [h128]; exact hnu) (lowWords_size_lt n _ (by omega)) as ⟨i, hi⟩
  split
  · rename_i hsmall
    simp only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok]
    intro ok
    have : i.val < 2047 := hsmall
    have := ok.nMin
    omega
  rename_i hnbits
  have hmin : 2047 ≤ (wordsNat (lowWords n n.used)).size := by
    have : ¬ i.val < 2047 := fun h' => hnbits h'
    omega
  step with len_bits_spec p (by rw [h64]; exact hpu) (lowWords_size_lt p _ (by omega)) as ⟨i1, hi1⟩
  simp only [low.ct.into_public, bind_ok]
  step with len_bits_spec q (by rw [h64]; exact hqu) (lowWords_size_lt q _ (by omega)) as ⟨i2, hi2⟩
  try simp only [← hPdef] at hi1
  try simp only [← hQdef] at hi2
  have e8 : (8#usize : Usize).val = 8 := rfl
  have e1024 : (1024#usize : Usize).val = 1024 := rfl
  have e4096 : (4096#usize : Usize).val = 4096 := rfl
  step with div_ceil_spec i1 8#usize (by decide) as ⟨plen, hplen⟩
  step with is_even_spec p (by rw [h64]; omega) hpc as ⟨b, hb⟩
  step with is_even_spec q (by rw [h64]; omega) hqc as ⟨b1, hb1⟩
  let valid := PrivKeyOk (wordsNat (lowWords n n.used)) P Q (wordsNat (lowWords d d.used))
    (wordsNat (lowWords dp dp.used)) (wordsNat (lowWords dq dq.used)) (wordsNat (lowWords iqmp iqmp.used)) e.val
  have herr : ∀ k, ¬ valid → (do
      let e1 ← error.Error.Insts.CoreConvertFromKeyFormatError.from k
      ok (core.result.Result.Err e1) : Result (core.result.Result mid.rsa_priv.RsaPrivateKey error.Error)) ⦃ r =>
        match r with
        | .Ok key => PrivKeyLoaded p q dp dq iqmp d n e key
        | .Err _ => ¬ valid ⦄ := by
    intro k hk
    simpa only [error.Error.Insts.CoreConvertFromKeyFormatError.from, bind_ok, WP.spec_ok] using hk
  simp only [lift, bind_ok]
  split
  · rename_i heven
    apply herr
    intro ok
    have hb0 : b = 0#u64 := UScalar.eq_of_val_eq (by rw [hb, ite_eq_right (by have := ok.pOdd; omega)]; rfl)
    have hb10 : b1 = 0#u64 := UScalar.eq_of_val_eq (by rw [hb1, ite_eq_right (by have := ok.qOdd; omega)]; rfl)
    rw [hb0, hb10] at heven
    revert heven; decide
  rename_i hbb
  have hor : ∀ x y : U64, x.val ≤ 1 → y.val ≤ 1 → (x.val = 1 ∨ y.val = 1) → x ||| y = 1#u64 := by
    intro x y hx hy h
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_or]
    rcases (show x.val = 0 ∨ x.val = 1 by omega) with h1 | h1 <;>
      rcases (show y.val = 0 ∨ y.val = 1 by omega) with h2 | h2 <;> simp_all
  have hbl : b.val ≤ 1 := by rw [hb]; split <;> simp
  have hb1l : b1.val ≤ 1 := by rw [hb1]; split <;> simp
  have hPo : P % 2 = 1 := by
    by_contra hne
    exact hbb (hor b b1 hbl hb1l (Or.inl (by rw [hb, ite_eq_left (by omega)])))
  have hQo : Q % 2 = 1 := by
    by_contra hne
    exact hbb (hor b b1 hbl hb1l (Or.inr (by rw [hb1, ite_eq_left (by omega)])))
  clear hor hbl hb1l
  split
  · rename_i hsmall
    apply herr
    intro ok
    have : i2.val < 2 := hsmall
    have := ok.qMin
    omega
  rename_i hq2
  have hq2' : 2 ≤ Q.size := by
    rw [← hi2]; have : ¬ i2.val < 2 := fun h' => hq2 (by scalar_tac); omega
  simp only [mid.rsa_priv.MIN_PRIVATE_MODULUS_BYTES, mid.rsa_priv.MAX_PRIVATE_MODULUS_BYTES,
    mid.rsa_priv.MIN_PRIVATE_MODULUS_BITS, mid.rsa_priv.MAX_PRIVATE_MODULUS_BITS]
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  simp only [core.ops.range.RangeInclusive.new, bind_ok, contains_usize]
  split
  swap
  · rename_i hlen
    apply herr
    intro ok
    apply hlen
    simp only [decide_eq_true_eq, hi3, hi4, hplen, hi1]
    have := ok.pMin
    have := ok.pMax
    constructor <;> omega
  rename_i hlen
  simp only [decide_eq_true_eq] at hlen
  have hPs1 : 1017 ≤ P.size := by
    have := hlen.1; simp only [hi3, hplen, hi1] at this; omega
  have hPs2 : P.size ≤ 4096 := by
    have := hlen.2; simp only [hi4, hplen, hi1] at this; omega
  have hQs2 : Q.size ≤ 4096 := by
    have := Nat.size_le.mpr (lt_of_lt_of_le (wordsNat_lt' (lowWords q q.used))
      (Nat.pow_le_pow_right (by norm_num) (show 64 * (lowWords q q.used).length ≤ 4096 by
        rw [lowWords_length q (by rw [h64]; exact hqu)]; omega)))
    exact this
  step with div_ceil_spec i1 64#usize (by decide) as ⟨pw, hpw⟩
  step with div_ceil_spec i2 64#usize (by decide) as ⟨qw, hqw⟩
  simp only [hi1, hi2] at hpw hqw
  have hpwr : 16 ≤ pw.val ∧ pw.val ≤ 64 := by omega
  have hqwr : 1 ≤ qw.val ∧ qw.val ≤ 64 := by omega
  have hPfit : P < 2 ^ (64 * pw.val) := fits_size p pw.val (by show P.size ≤ _; omega)
  have hQfit : Q < 2 ^ (64 * qw.val) := fits_size q qw.val (by show Q.size ≤ _; omega)
  step with fit_spec p pw (by rw [h64]; omega) (by rw [h64]; exact hpu) hpc as ⟨b4, p1, hp1u, hp1c, hp1v, hb4⟩
  step with fit_spec q qw (by rw [h64]; omega) (by rw [h64]; exact hqu) hqc as ⟨b5, q1, hq1u, hq1c, hq1v, hb5⟩
  step with fit_spec dp pw (by rw [h64]; omega) (by rw [h64]; exact hdpu) hdpc
    as ⟨b6, dp1, hdp1u, hdp1c, hdp1v, hb6⟩
  step with fit_spec dq qw (by rw [h64]; omega) (by rw [h64]; exact hdqu) hdqc
    as ⟨b7, dq1, hdq1u, hdq1c, hdq1v, hb7⟩
  step with fit_spec iqmp pw (by rw [h64]; omega) (by rw [h64]; exact hiu) hic
    as ⟨b8, iqmp1, hi1u, hi1c, hi1v, hb8⟩
  rw [← hPdef, Nat.mod_eq_of_lt hPfit] at hp1v
  rw [← hQdef, Nat.mod_eq_of_lt hQfit] at hq1v
  -- The modulus's `k` bytes, which `RsaPublicKey::new` loads.
  have hNn : wordsNat (lowWords n n.used) < 2 ^ (64 * n.used.val) := by
    have := wordsNat_lt' (lowWords n n.used); rwa [lowWords_length _ (by rw [h128]; exact hnu)] at this
  have hNs := Nat.size_le.mpr hNn
  step with len_bytes_spec n (by rw [h128]; exact hnu) (by omega) as ⟨kb, hkb⟩
  have hkb1024 : kb.val ≤ 1024 := by rw [hkb, octetLen]; omega
  step as ⟨nb1, _b, hnb1, hnb1l, _⟩
  step with to_bytes_fixed_spec n nb1 (by rw [hnb1l, hkb, h128, octetLen]; omega) as ⟨nb2, hnb2l, hnb2v⟩
  have hNb : beNat nb2.val = wordsNat (lowWords n n.used) := by
    have hdvd : 256 ^ nb1.length ∣ 2 ^ (64 * n.used.val) := by
      rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
      exact Nat.pow_dvd_pow 2 (by rw [hnb1l, hkb, octetLen]; omega)
    rw [hnb2v, ← Nat.mod_mod_of_dvd _ hdvd, ← wordsNat_take_mod, ← lowWords, hnb1l, hkb]
    exact Nat.mod_eq_of_lt (lt_256_octetLen _)
  step with rsa_public_key_new_spec hrun h nb2 e as ⟨r, hr⟩
  cases r with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok]
    intro ok
    apply hr
    rw [hNb]
    exact ok.pub
  | Ok val =>
  have hpublic := hr.1.keyOk hr.2.2
  rw [hNb] at hpublic
  obtain ⟨⟨hpub, hvn, -, hvnu⟩, hve, -⟩ := hr
  rw [hNb] at hvn hvnu
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, secret_from, secret_deref]
  have hP2 : 2 ≤ P := Nat.lt_size.mp (show 1 < P.size by omega)
  have hQ2 : 2 ≤ Q := Nat.lt_size.mp (show 1 < Q.size by omega)
  step with word_spec 64#usize e (by rw [h64]; omega) as ⟨e1, he1u, he1w⟩
  have he1v : wordsNat (lowWords e1 e1.used) = e.val := by
    rw [he1u]; exact wordsNat_first e1 e 1 le_rfl he1w
  step with exponents_agree_spec p1 dp1 e1 d (by rw [hp1u]; omega) (by rw [hp1u]; omega)
    (by rw [hp1u, hp1v]; exact top_word_lt P pw.val hpw hPo hP2) (by rw [hp1u, hp1v]; omega) hdu
    (by rw [hdp1u]; omega) (by rw [he1u]; omega) as ⟨b9, hb9⟩
  step with exponents_agree_spec q1 dq1 e1 d (by rw [hq1u]; omega) (by rw [hq1u]; omega)
    (by rw [hq1u, hq1v]; exact top_word_lt Q qw.val hqw hQo hQ2) (by rw [hq1u, hq1v]; omega) hdu
    (by rw [hdq1u]; omega) (by rw [he1u]; omega) as ⟨b10, hb10⟩
  obtain ⟨hKp, hKq, hK64, hKlt, hKge⟩ := keyWords_bounds P Q pw.val qw.val hpw hqw hPs2 hQs2
  -- The narrower prime takes the wider one's width, which its clean words
  -- above its own leave its value at.
  refine WP.spec_bind (Pₘ := fun r : low.posint.PosInt 64#usize × low.posint.PosInt 64#usize =>
    r.1.used.val = keyWords P Q ∧ r.2.used = r.1.used ∧
      wordsNat (lowWords r.1 r.1.used) = P ∧ wordsNat (lowWords r.2 r.1.used) = Q) ?_ ?_
  · split
    · rename_i hlt
      have hlt' : P.size < Q.size := by rw [← hi1, ← hi2]; exact hlt
      simp only [low.posint.SecretPosInt.Insts.CoreOpsDerefDerefMutPosInt.deref_mut, low.posint.PosInt.expand,
        bind_ok]
      apply (WP.spec_ok _).mpr
      refine ⟨?_, rfl, ?_, ?_⟩
      · show q1.used.val = keyWords P Q
        rw [hq1u]; exact (hKlt hlt').2
      · show wordsNat (lowWords p1 q1.used.val) = P
        rw [clean_lowWords hp1c (by rw [hp1u, h64]; omega) (by rw [hp1u, hq1u]; exact (hKlt hlt').1), hp1u, hp1v]
      · show wordsNat (lowWords q1 q1.used.val) = Q
        rw [hq1u, hq1v]
    · rename_i hlt
      have hlt' : ¬ P.size < Q.size := by rw [← hi1, ← hi2]; exact hlt
      simp only [low.posint.SecretPosInt.Insts.CoreOpsDerefDerefMutPosInt.deref_mut, low.posint.PosInt.expand,
        bind_ok]
      apply (WP.spec_ok _).mpr
      refine ⟨?_, rfl, ?_, ?_⟩
      · show p1.used.val = keyWords P Q
        rw [hp1u]; exact (hKge hlt').2
      · show wordsNat (lowWords p1 p1.used.val) = P
        rw [hp1u, hp1v]
      · show wordsNat (lowWords q1 p1.used.val) = Q
        rw [clean_lowWords hq1c (by rw [hq1u, h64]; omega) (by rw [hq1u, hp1u]; exact (hKge hlt').1), hq1u, hq1v]
  rintro ⟨p3, q3⟩ ⟨hp3u, hq3u, hp3v, hq3v⟩
  simp only at hp3u hq3u hp3v hq3v ⊢
  have hk64 : p3.used.val ≤ (64#usize : Usize).val := by rw [hp3u, h64]; exact hK64
  have hq3u' : q3.used.val = p3.used.val := by rw [hq3u]
  have hq3k : q3.used.val ≤ (64#usize : Usize).val := by rw [hq3u']; exact hk64
-- BEGIN x86_64
  have hP' : MontProducts p3.used.val := by rw [hp3u]; exact hP
-- END x86_64
-- aarch64:   have hP' := mont_products p3.used.val
  step with montifier_spec p3 hk64 (by rw [hp3v]; exact hPo) as ⟨pm, hpmu, hpmv⟩
  step with montifier_spec q3 hq3k (by rw [hq3u, hq3v]; exact hQo) as ⟨qm, hqmu, hqmv⟩
  rw [hq3u, hq3v] at hqmv
  step with widen_spec 128#usize iqmp1 (by rw [h64, h128]; omega) (by rw [hi1u, h64]; omega)
    as ⟨iw, hiwu, hiww⟩
  have hiwv : wordsNat (lowWords iw iw.used) = wordsNat (lowWords iqmp1 pw) := by
    have hl : (lowWords iqmp1 iqmp1.used).length = iqmp1.used.val :=
      lowWords_length _ (by rw [hi1u, h64]; omega)
    show wordsNat (iw.words.val.take iw.used.val) = _
    rw [hiww, hiwu, List.take_left' hl, hi1u]
  have hIQ1lt : wordsNat (lowWords iqmp1 pw) < 2 ^ (64 * pw.val) := by
    rw [hi1v]; exact Nat.mod_lt _ (by positivity)
  have hRK : 2 ^ (64 * pw.val) ≤ 2 ^ (64 * p3.used.val) :=
    Nat.pow_le_pow_right (by norm_num) (by rw [hp3u]; omega)
  step with posint_reduce_spec iw p3 pm (by rw [h64, h128]; omega) hP' (by rw [hp3u]; omega) hk64
    (by rw [hp3u]; omega) (by rw [hiwu, hi1u, h128]; omega) (by rw [hiwu, hi1u]; omega)
    (by rw [hp3v]; exact hPo) (by rw [hp3v]; omega) hpmv
    (by
      rw [hiwv, hp3v]
      calc _ < 2 ^ (64 * pw.val) := hIQ1lt
        _ ≤ 2 ^ (64 * p3.used.val) := hRK
        _ ≤ 2 ^ (64 * p3.used.val) * P := Nat.le_mul_of_pos_right _ (by omega))
    as ⟨ir, hiru, hirv⟩
  rw [hiwv, hp3v] at hirv
  step with to_montgomery_spec ir pm p3 hP' (by rw [hp3u]; omega) (by rw [hp3u]; omega) hk64
    (by rw [hp3v]; exact hPo) (by rw [hirv, hp3v]; exact Nat.mod_lt _ (by omega)) hpmv as ⟨im, himu, himv⟩
  step with mont_neg_inverse_spec p3 (by rw [hp3u]; omega) hk64 (by rw [hp3v]; exact hPo) as ⟨p0, hp0⟩
  step with mont_neg_inverse_spec q3 (by rw [hq3u']; rw [hp3u]; omega) hq3k (by rw [hq3u, hq3v]; exact hQo)
    as ⟨q0, hq0⟩
  rw [hq3u, hq3v] at hq0
  step with posint_mul_spec 128#usize p3 q3 (by rw [h64, h128]) hk64 hq3k as ⟨pq, hpqu, hpqv⟩
  rw [hp3v, hq3u, hq3v] at hpqv
  step with widen_spec 128#usize q3 (by rw [h64, h128]; omega) hq3k as ⟨qwide, hqwu, hqww⟩
  have hqwidev : wordsNat (lowWords qwide qwide.used) = Q := by
    have hl : (lowWords q3 q3.used).length = q3.used.val := lowWords_length _ hq3k
    show wordsNat (qwide.words.val.take qwide.used.val) = _
    rw [hqww, hqwu, List.take_left' hl, hq3u, hq3v]
  step with posint_reduce_spec qwide p3 pm (by rw [h64, h128]; omega) hP' (by rw [hp3u]; omega) hk64
    (by rw [hp3u]; omega) (by rw [hqwu, hq3u', h128]; omega) (by rw [hqwu, hq3u', hp3u]; omega)
    (by rw [hp3v]; exact hPo) (by rw [hp3v]; omega) hpmv
    (by
      rw [hqwidev, hp3v]
      calc _ < 2 ^ (64 * qw.val) := hQfit
        _ ≤ 2 ^ (64 * p3.used.val) := Nat.pow_le_pow_right (by norm_num) (by rw [hp3u]; omega)
        _ ≤ 2 ^ (64 * p3.used.val) * P := Nat.le_mul_of_pos_right _ (by omega))
    as ⟨qp, hqpu, hqpv⟩
  rw [hqwidev, hp3v] at hqpv
  step with equals_spec pq n (by rw [hpqu, h128]; omega) (by rw [h128]; exact hnu) as ⟨b11, hb11⟩
  step with less_than_spec iqmp1 p3 (by rw [hi1u, h64]; omega) hk64 as ⟨b12, hb12⟩
  step with posint_mont_mul_spec im qp p3 p0 hP' hk64
    (mont_args_of im qp p3 p0 hk64 (by rw [hp3u]; omega) (by rw [hp3u]; omega) (by rw [hp3v]; exact hPo) hp0
      himv.1 (by rw [hqpv, hp3v]; exact Nat.mod_lt _ (by omega))) as ⟨pi14, h14u, h14v⟩
  step with fixed_one_spec p3 (by rw [hp3u]; omega) hk64 as ⟨one, honeu, honev⟩
  step with equals_spec pi14 one (by rw [h14u]; exact hk64) (by rw [honeu]; exact hk64) as ⟨b13, hb13⟩
  rw [hp3v, hirv] at himv
  have himv' := mont_pow_one_eq himv
  obtain ⟨-, h14lt, h14⟩ := h14v
  rw [lowWords_length p3 hk64, hp3v, hqpv] at h14
  rw [hp3v] at h14lt
  have hprod := iqmp_product hPo h14lt himv' h14
  rw [hp1u, hp1v, hdp1u, hdp1v, he1v] at hb9
  rw [hq1u, hq1v, hdq1u, hdq1v, he1v] at hb10
  rw [hpqv] at hb11
  rw [hi1u, hi1v, hp3v] at hb12
  rw [h14u, honeu, honev, hprod, hi1v] at hb13
  have hw := word_and_ite _ _ (word_and_ite _ _ (word_and_ite _ _ (word_and_ite _ _
    (word_and_ite _ _ (word_and_ite _ _ (word_and_ite _ _ (word_and_ite b4 b5 hb4 hb5) hb6) hb7) hb8)
    (word_and_ite b9 b10 hb9 hb10)) hb11) hb12) hb13
  split
  · rename_i hbad
    apply herr
    intro ok
    obtain ⟨hdp, hdq, hiq⟩ := ok.fits
    have hdp' := hdp.trans hPfit
    have hdq' := hdq.trans hQfit
    have hiq' := hiq.trans hPfit
    obtain ⟨hn, hp, hpe, hq, hqe, -, hi⟩ := ok.crt
    have hone : b4 &&& b5 &&& b6 &&& b7 &&& b8 &&& (b9 &&& b10) &&& b11 &&& b12 &&& b13 = 1#u64 := by
      apply UScalar.eq_of_val_eq
      rw [hw, if_pos]
      · rfl
      simp only [Nat.mod_eq_of_lt hdp', Nat.mod_eq_of_lt hdq', Nat.mod_eq_of_lt hiq']
      exact ⟨⟨⟨⟨⟨⟨⟨⟨hPfit, hQfit⟩, hdp'⟩, hdq'⟩, hiq'⟩, ⟨hp.symm, hp ▸ hpe⟩, ⟨hq.symm, hq ▸ hqe⟩⟩, hn.symm⟩,
        hiq⟩, hi⟩
    rw [hone] at hbad
    revert hbad; decide
  rename_i hall
  have hall : (b4 &&& b5 &&& b6 &&& b7 &&& b8 &&& (b9 &&& b10) &&& b11 &&& b12 &&& b13).val = 1 := by
    simpa using hall
  rw [hw] at hall
  clear hw
  split_ifs at hall with hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hdp⟩, hdq⟩, hiq⟩, ⟨h9a, h9b⟩, ⟨h10a, h10b⟩⟩, hn⟩, hlt⟩, hinv⟩ := hC
  rw [Nat.mod_eq_of_lt hdp] at h9a
  rw [Nat.mod_eq_of_lt hdq] at h10a
  rw [Nat.mod_eq_of_lt hiq] at hlt hinv
  have hDP1 : wordsNat (lowWords dp1 dp1.used) = wordsNat (lowWords dp dp.used) := by
    rw [hdp1u, hdp1v, Nat.mod_eq_of_lt hdp]
  have hDQ1 : wordsNat (lowWords dq1 dq1.used) = wordsNat (lowWords dq dq.used) := by
    rw [hdq1u, hdq1v, Nat.mod_eq_of_lt hdq]
  rw [hi1v, Nat.mod_eq_of_lt hiq] at himv'
  have hIQK : wordsNat (lowWords iqmp1 p3.used) = wordsNat (lowWords iqmp iqmp.used) := by
    rw [clean_lowWords hi1c (by rw [hi1u, h64]; omega) (by rw [hi1u, hp3u]; omega), hi1u, hi1v, Nat.mod_eq_of_lt hiq]
  have hds : (wordsNat (lowWords d d.used)).size ≤ 8192 := by
    have := Nat.size_le.mpr (wordsNat_lt' (lowWords d d.used))
    rw [lowWords_length _ (by rw [h128]; exact hdu)] at this
    omega
-- BEGIN x86_64
  have hvnk : val.wU.val ≤ 128 := hpub.2.1
  step with n_words_spec val hvnk as ⟨s, hsv⟩
  step with montifier_words_spec val hvnk as ⟨s1, hs1v⟩
  unfold low.posint.PosInt.as_words
  step as ⟨s2, hs2, hs2l⟩
  · simpa using hk64
  step as ⟨s3, hs3, hs3l⟩
  · simpa [hq3u] using hk64
  have hsl : s.length = val.nInt.used.val := by
    rw [Slice.length, hsv, lowWords_length _ hvnk]
  have hs2v : s2.val = lowWords p3 p3.used := by simp [lowWords, hs2]
  have hs3v : s3.val = lowWords q3 p3.used := by simp [lowWords, hs3, hq3u]
  have hnmv : wordsNat s1.val = 2 ^ (128 * s.length) % wordsNat s.val := by
    obtain ⟨-, -, -, -, hm, -⟩ := hpub
    rw [hs1v, hsv, hsl]; exact hm
  have hqpl : s3.length = s2.length := by rw [hs3l, hs2l, hq3u]
  have hml : s1.length = s.length := by rw [Slice.length, hs1v, lowWords_length _ hvnk, hsl]
  step with ifma_crt_new_spec hifma s s1 s2 s3 hnmv
    (by rw [hsv]; exact hpub.2.2.1)
    (by rw [hsl, hsv]; exact hpub.2.2.2.2.2.2.2.2.2.1)
    (by rw [hsv, hs2v, hs3v, hp3v, hq3v, hvn]; exact hn) hqpl hml as ⟨ic, hic⟩
-- END x86_64
-- aarch64:   simp only [WP.spec_ok]
  dsimp only [PrivKeyLoaded, PrivKeyInv]
  refine ⟨⟨hpub, hq3u, hk64, by rw [hp3u]; omega, by rw [hp3v]; exact hPo, by rw [hq3v]; exact hQo,
    by rw [hp3v]; omega, by rw [hq3v]; omega, by rw [hvn, hp3v, hq3v]; exact hn.symm, hp0,
    by rw [hq3v]; exact hq0, by rw [hpmv, hp3v], by rw [hq3v]; exact hqmv, by rw [hdp1u]; omega, by rw [hdq1u]; omega,
-- BEGIN x86_64
    by rw [hIQK, hp3v]; exact hlt, by rw [himv', hIQK, hp3v],
    ⟨by rw [hdp1u, hp3u]; omega, clean_lowWords hdp1c (by rw [hdp1u, h64]; omega) (by rw [hdp1u, hp3u]; omega)⟩,
    ⟨by rw [hdq1u, hp3u]; omega, clean_lowWords hdq1c (by rw [hdq1u, h64]; omega) (by rw [hdq1u, hp3u]; omega)⟩, ?_⟩,
-- END x86_64
-- aarch64:     by rw [hIQK, hp3v]; exact hlt, by rw [himv', hIQK, hp3v]⟩,
    hvn, hve, hp3u, hp3v, hq3v, rfl, hDP1, hDQ1, hIQK,
    ⟨hpublic, hmin, hPo, hQo, hPs1, hq2', hPs2, hQs2, hds,
      hn.symm, h9a.symm, by rw [← h9a]; exact h9b, h10a.symm, by rw [← h10a]; exact h10b, hlt, hinv⟩⟩
-- BEGIN x86_64
  -- pyca/verified-garbage's CRT values, where `IfmaCrt::new` set them up.
  dsimp only [IfmaCrtInv]
  rcases hic with hw0 | ⟨hck, hw3, hwp, hnw, hpre, hpp, hqq, hvg⟩
  · exact Or.inl ⟨hw0.1, by rw [hs2l, hsl] at hw0; exact hw0.2⟩
  rw [hsv, hs2v, hs3v] at hvg
  refine Or.inr ⟨UScalar.eq_of_val_eq (by rw [hwp, hs2l]), hck, hw3, by rw [← hsl, hnw], by rw [hpre, hsv],
    by rw [hpp, hs2v], by rw [hqq, hs3v], hvg⟩

-- END x86_64

/-! ## Reading private components -/

/-- A nonzero byte makes the big-endian value positive. -/
theorem beNat_pos (l : List U8) (h : ∃ x ∈ l, x ≠ 0#u8) : 0 < beNat l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [show a :: t = [a] ++ t from rfl, beNat_append]
    by_cases ha : a = 0#u8
    · have : ∃ x ∈ t, x ≠ 0#u8 := by
        obtain ⟨x, hx, hx0⟩ := h
        simp at hx; rcases hx with rfl | hx
        · exact absurd ha hx0
        · exact ⟨x, hx, hx0⟩
      have := ih this; positivity
    · have : 0 < a.val := by
        rcases Nat.eq_zero_or_pos a.val with h0 | h0
        · exact absurd (by simpa [UScalar.eq_equiv] using h0) ha
        · exact h0
      have : beNat [a] = a.val := by simp [beNat, leNat]
      have : 0 < 256 ^ t.length := by positivity
      nlinarith

/-- `from_secret_bytes`'s check of the bytes beyond its width: whether those
read so far are all zero. -/
theorem from_secret_bytes_loop0_spec (bytes : Slice U8) (iter : core.ops.range.Range Usize)
    (hend : iter.end.val ≤ bytes.length) (hstart : iter.start.val ≤ iter.end.val) (high : U8)
    (hhigh : high.val = 0 ↔ ∀ x ∈ bytes.val.take iter.start.val, x = 0#u8) :
    low.posint.PosInt.from_secret_bytes_loop0 iter bytes high ⦃ a =>
      a.val = 0 ↔ ∀ x ∈ bytes.val.take iter.end.val, x = 0#u8 ⦄ := by
  unfold low.posint.PosInt.from_secret_bytes_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × U8 => x.1.end = iter.end ∧ x.1.start.val ≤ x.1.end.val ∧
      (x.2.val = 0 ↔ ∀ y ∈ bytes.val.take x.1.start.val, y = 0#u8))
  · rintro ⟨it, a⟩ ⟨he, hs, ha⟩
    simp only at he hs ha
    have h2 : it.end.val = iter.end.val := by rw [he]
    have hbL : bytes.length = bytes.val.length := rfl
    unfold low.posint.PosInt.from_secret_bytes_loop0.body
    step as ⟨o, iter1, ho, hend1⟩
    cases o with
    | none =>
      have : it.start.val = iter.end.val := by
        split at ho
        · simp at ho
        · omega
      simp only [WP.spec_ok]
      rw [ha, this]
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at ho
      simp only [hlt, ↓reduceIte, Option.some.injEq] at ho
      obtain ⟨rfl, hst⟩ := ho
      have h3 : iter1.end.val = it.end.val := by rw [hend1]
      step as ⟨b, hb⟩
      step as ⟨a1, ha1⟩
      refine ⟨by rw [hend1, he], by omega, ?_, by omega⟩
      rw [ha1, UScalar.val_or, Nat.or_eq_zero_iff, ha, hst, List.take_add_one,
        List.getElem?_eq_getElem (by omega)]
      simp only [Option.toList_some, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩ y (hy | rfl)
        · exact h1 y hy
        · rw [← hb]; simpa [UScalar.eq_equiv] using h2
      · intro h
        refine ⟨fun y hy => h y (Or.inl hy), ?_⟩
        have := h _ (Or.inr rfl)
        rw [← hb] at this
        simpa [UScalar.eq_equiv] using this
  · exact ⟨rfl, hstart, hhigh⟩

/-- A private key's modulus. -/
abbrev keyN (key : mid.rsa_priv.RsaPrivateKey) : Nat := wordsNat (lowWords key.public.nInt key.public.nInt.used)

/-! ## The signing key's public key and width -/

/-- A private key's public key is a copy of its own. -/
theorem priv_public_key_spec (key : mid.rsa_priv.RsaPrivateKey) :
    mid.rsa_priv.RsaPrivateKey.public_key key ⦃ vk => vk = key.public ⦄ := by
  unfold mid.rsa_priv.RsaPrivateKey.public_key mid.rsa_pub.RsaPublicKey.Insts.CoreCloneClone.clone
  step*
  subst a_post
  simp [core.clone.impls.CloneUsize.clone, core.clone.impls.CloneU64.clone, lift, WP.spec_ok]

/-- A signing key's public key is its own. -/
theorem signing_public_key_spec (hrun : Runs) (key : high.rsa.SigningKey) :
    high.rsa.SigningKey.public_key key ⦃ vk => vk = key.public ⦄ := by
  unfold high.rsa.SigningKey.public_key
  step with new_public_spec hrun
  step with priv_public_key_spec key as ⟨vk, hvk⟩
  exact hvk

/-- A signing key's modulus's length in bytes. -/
theorem signing_modulus_len_bytes_spec (hrun : Runs) (key : high.rsa.SigningKey) (hinv : PubKeyInv key.public) :
    high.rsa.SigningKey.modulus_len_bytes key ⦃ k => k.val = octetLen (keyN key) ⦄ := by
  unfold high.rsa.SigningKey.modulus_len_bytes
  step with new_public_spec hrun
  step with priv_public_key_spec key as ⟨vk, hvk⟩
  subst hvk
  exact modulus_len_bytes_spec key.public hinv

end rind.x86_64
