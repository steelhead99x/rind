module
public import Rind.X86_64.Funs
public import Rind.P521Group
@[expose] public section
open Aeneas Aeneas.Std rind.spec

/-!
# rind's P-521 comb tables

`tabulated` proves that the tables `admin/p521-precomp` writes, as Aeneas
translates them, hold the multiples of G that `JacobianPoint::base_multiply`'s
comb looks up: entry d of table j is d·2²⁰ʲ·G, in the reduced affine
coordinates of `p521Affine`. The kernel checks each entry against the one
before it with `addOk`, which needs no inversion, and each table's first
entry against the previous table's by `mulCheck`.
-/

set_option exponentiation.threshold 600

namespace rind.x86_64

namespace P521

/-- Entry `d` of comb table `j`, counting from 1, is d·2^(20j)·G. -/
def CombTabulated (t : Std.Array (Std.Array U64 288#usize) 27#usize) : Prop :=
  ∀ j < 27, ∀ d, 1 ≤ d → d ≤ 16 →
    p521Affine (p521Pow p521G (d * 2 ^ (20 * j))) ((t.val[j]!).val.drop (18 * (d - 1)))

/-- Entry `d` of table `j`, counting entries from 1: its coordinates. -/
def combEntry (t : Std.Array (Std.Array U64 288#usize) 27#usize) (j d : Nat) : Nat × Nat :=
  (wordsNat (((t.val[j]!).val.drop (18 * (d - 1))).take 9),
    wordsNat ((((t.val[j]!).val.drop (18 * (d - 1))).drop 9).take 9))

/-- Table 0's first entry is G, each table's first entry is 2²⁰ times the
last table's, and each table's other entries are the sums of their
predecessor and the first, with every coordinate below `p521`. -/
def combOk (t : Std.Array (Std.Array U64 288#usize) 27#usize) : Bool :=
  some (combEntry t 0 1) == p521G &&
  (List.range 27).all (fun j =>
    (List.range 16).all (fun d => (combEntry t j (d + 1)).1 < p521 && (combEntry t j (d + 1)).2 < p521) &&
    nist.addOk p521 (combEntry t j 1) (combEntry t j 1) (combEntry t j 2) &&
    (List.range 14).all fun d =>
      nist.addOk p521 (combEntry t j (d + 2)) (combEntry t j 1) (combEntry t j (d + 3))) &&
  (List.range 26).all fun j =>
    nist.mulCheck p521 (combEntry t j 1) 21 (2 ^ 20) == some (combEntry t (j + 1) 1)

theorem tabulated_of_ok {t : Std.Array (Std.Array U64 288#usize) 27#usize} (h : combOk t = true) :
    CombTabulated t := by
  simp only [combOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨⟨hG, hrows⟩, hnext⟩ := h
  obtain ⟨g, hg, -, -⟩ := p521_fromM_G
  let A j d := combEntry t j d
  have hrow : ∀ j < 27, nist.fromM ((2 ^ (20 * j)) • g) = some (A j 1) →
      ∀ d, 1 ≤ d → d ≤ 16 → nist.fromM (d • (2 ^ (20 * j)) • g) = some (A j d) := by
    intro j hj hb d hd1 hd
    induction d, hd1 using Nat.le_induction with
    | base => rwa [one_nsmul]
    | succ d hd1 ih =>
      obtain ⟨⟨-, h2⟩, hk⟩ := hrows j hj
      rw [succ_nsmul, ← nist.fromM_add, ih (by omega), hb]
      rcases Nat.eq_or_lt_of_le hd1 with rfl | hd2
      · exact nist.addOk_spec h2
      · have := nist.addOk_spec (hk (d - 2) (by omega))
        rwa [show d - 2 + 2 = d by omega, show d - 2 + 3 = d + 1 by omega] at this
  have hbase : ∀ j < 27, nist.fromM ((2 ^ (20 * j)) • g) = some (A j 1) := by
    intro j hj
    induction j with
    | zero =>
      rw [mul_zero, pow_zero, one_nsmul, hg]
      exact hG.symm
    | succ j ih =>
      have hm := nist.mulCheck_spec _ _ (ih (by omega)) 21 _ _ (hnext j (by omega))
      rwa [← mul_nsmul', ← pow_add, show 20 + 20 * j = 20 * (j + 1) by ring] at hm
  intro j hj d hd1 hd
  obtain ⟨⟨hlt, -⟩, -⟩ := hrows j hj
  obtain ⟨h1, h2⟩ := by simpa using hlt (d - 1) (by omega)
  rw [show d - 1 + 1 = d by omega] at h1 h2
  rw [← hg, p521Pow, nist.pow_fromM, mul_nsmul', hrow j hj (hbase j hj) d hd1 hd]
  exact ⟨h1, h2, rfl⟩

/-- rind's comb tables hold the multiples of G that `base_multiply` looks up. -/
theorem tabulated : CombTabulated mid.p521.precomp.CURVE_GENERATOR_PRECOMP_COMB :=
  tabulated_of_ok (by decide +kernel)

end P521

end rind.x86_64
