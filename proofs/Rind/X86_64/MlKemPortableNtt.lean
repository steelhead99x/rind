module
public import Rind.X86_64.MlKemPortable
public import Rind.X86_64.MlKemCoding
public import Rind.MlKem
@[expose] public section

open Aeneas Aeneas.Std Result Spec.MLKEM Symcrust.Properties.MLKEM.Ntt rind.spec.mlkem rind.x86_64.mlkem

/-!
# The portable NTT and inverse NTT

`low::generic::mlkem_poly`'s NTTs, which x86_64 runs without AVX2, run
FIPS 203's Algorithms 9 and 10 layer by layer in FIPS 203's order, each
butterfly multiplying by a table entry that is `2 ^ 16` times the root
(`zetas_mont`), through a Montgomery multiplication that divides it back out.
Each layer runs its blocks a chunk of them at a time and each block's
butterflies a tile at a time, which change only the order of disjoint
butterflies: the layer lemmas take any chunk of whole blocks dividing 256 and
any tile dividing the block's half, and the NTTs' seven calls discharge them.
Each layer's result is `nttLayer`'s (or `invNttLayer`'s), whose closed forms
`nttLayer_get0` and `invNttLayer_get0` state, and seven of them compose to
`NTT` (`ntt_eq`) and, with the inverse's first scaling by `2 ^ 16 / 128`, to
`NTTInv` (`invNtt_eq_ntt_inv`).

* `mlkem_ntt_spec`: of coefficients below `2 ^ 13` in magnitude, `NTT`, each
  coefficient below 22327 in magnitude, within s2n-bignum's 23594.
* `mlkem_intt_spec`: of coefficients whose values times `2 ^ 16` are `G`,
  `NTTInv G`, each coefficient below `q` in magnitude.
-/

namespace rind.x86_64.MlKemPortable

open mlkem.low.generic.mlkem_poly MlKemCoding
open low.generic.mlkem (MlkemPoly)

/-! ## The table -/

/-- Each table entry is `2 ^ 16` times the root its index names. -/
theorem zetas_mont : ∀ k < 128, ((ZETAS.val[k]!).val : Zq) = 65536 * ζ ^ bitRev 7 k := by
  unfold ZETAS
  decide +kernel

theorem zetas_bound : ∀ k < 128, |(ZETAS.val[k]!).val| ≤ 1659 := by
  unfold ZETAS
  decide +kernel

theorem unit_65536 : IsUnit (65536 : Zq) := ⟨⟨65536, 169, by decide, by decide⟩, rfl⟩

/-- `fqmul` by a table entry multiplies by its root. -/
theorem fqmul_zeta {x z r : I16} {k : ℕ} (hk : k < 128) (hz : z = ZETAS.val[k]!)
    (hr : (65536 : Zq) * (r.val : Zq) = (x.val : Zq) * (z.val : Zq)) :
    (r.val : Zq) = (x.val : Zq) * ζ ^ bitRev 7 k := by
  apply unit_65536.mul_left_cancel
  rw [hr, hz, zetas_mont k hk]
  ring

/-- A coefficient holds `v`, at most `B` in magnitude. -/
def Rep (B : ℤ) (x : I16) (v : Zq) : Prop := |x.val| ≤ B ∧ (x.val : Zq) = v

theorem array_set_get (r : MlkemPoly) (i : Usize) (v : I16) (p : ℕ) (hi : i.val < 256) :
    (r.set i v).val[p]! = if p = i.val then v else r.val[p]! := by
  rw [Array.set_val_eq]
  split_ifs with h
  · subst h; exact getElem!_set_self _ _ _ (by simpa using hi)
  · exact getElem!_set_ne _ _ _ _ (Ne.symm h)

theorem block_mod (len c a : ℕ) (ha : a < 2 * len) :
    (a + 2 * len * c) % (2 * len) = a ∧ (a + 2 * len * c) / (2 * len) = c := by
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]

/-! ## A forward layer -/

/-- The bound one forward layer can grow a coefficient below `B` to. -/
def grow (B : ℤ) : ℤ := B + (B * 1659 + 109084672) / 65536

/-- What a forward layer from root index `k` writes at `p`, by `nttLayer_get0`. -/
def nttCf (G : Polynomial) (k len p : ℕ) : Zq :=
  if p % (2 * len) < len then G[p]! + G[p + len]! * ζ ^ bitRev 7 (k + p / (2 * len))
  else G[p - len]! - G[p]! * ζ ^ bitRev 7 (k + p / (2 * len))

/-- Partway through a forward layer over `r0`, which holds `G`: the positions
below `j`, and those of the block from `s` that lie `len` above one of them,
hold the layer's output; the rest are still `r0`'s. -/
def FwdInv (r0 : MlkemPoly) (G : Polynomial) (B : ℤ) (k len s j : ℕ) (r : MlkemPoly) : Prop :=
  ∀ p < 256, (p < j ∨ (s + len ≤ p ∧ p < j + len) → Rep (grow B) (r.val[p]!) (nttCf G k len p)) ∧
    (¬ (p < j ∨ (s + len ≤ p ∧ p < j + len)) → r.val[p]! = r0.val[p]!)

/-- Butterflies of the block from `2 * len * c`, from the iterator's start
to `e`, at most the block's middle. -/
theorem ntt_inner_spec (r0 : MlkemPoly) (G : Polynomial) (B : ℤ) (hB : 0 ≤ B) (hB' : grow B < 32768)
    (h0 : ∀ p < 256, Rep B (r0.val[p]!) (G[p]!)) (k len c : ℕ) (hlen : 0 < len)
    (hs : 2 * len * c + 2 * len ≤ 256) (hk : k + c < 128)
    (zeta : I16) (hz : zeta = ZETAS.val[k + c]!) (lenu : Usize) (hl : lenu.val = len)
    (iter : core.ops.range.Range Usize) (r : MlkemPoly) (e : ℕ)
    (he : iter.end.val = e) (heb : e ≤ 2 * len * c + len)
    (hj : 2 * len * c ≤ iter.start.val) (hj' : iter.start.val ≤ e)
    (hinv : FwdInv r0 G B k len (2 * len * c) iter.start.val r) :
    ntt_layer_loop0_loop0_loop0_loop0 iter r lenu zeta ⦃ r' =>
      FwdInv r0 G B k len (2 * len * c) e r' ⦄ := by
  have hzb : |zeta.val| ≤ 1659 := by rw [hz]; exact zetas_bound _ hk
  unfold ntt_layer_loop0_loop0_loop0_loop0
  apply range_loop' e (fun j r => 2 * len * c ≤ j ∧ FwdInv r0 G B k len (2 * len * c) j r)
    (fun r' => FwdInv r0 G B k len (2 * len * c) e r') _ _ iter r he hj' ⟨hj, hinv⟩
  intro it r he hle ⟨hsj, hinv⟩
  unfold ntt_layer_loop0_loop0_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only
    set j := it.start.val with hjdef
    step as ⟨i, hi⟩
    have hiv : i.val = j + len := by rw [hi, hl]
    step as ⟨hi0, hhi0⟩
    step with fqmul_spec' as ⟨t, ht1, ht2⟩
    step as ⟨lo0, hlo0⟩
    step as ⟨d, hd⟩
    step as ⟨a1, ha1⟩
    step as ⟨lo1, hlo1⟩
    step as ⟨u, hu⟩
    step as ⟨a2, ha2⟩
    -- The two inputs are still `r0`'s.
    have hhi : hi0 = r0.val[j + len]! := by
      rw [hhi0, ← (hinv (j + len) (by omega)).2 (by omega), ← hiv]
      exact (getElem!_pos _ _ _).symm
    have hlo : lo0 = r0.val[j]! := by
      rw [hlo0, ← (hinv j (by omega)).2 (by omega)]
      exact (getElem!_pos _ _ _).symm
    have hlo1' : lo1 = lo0 := by
      rw [hlo1, ← getElem!_pos, ha1, array_set_get _ _ _ _ (by omega), if_neg (by omega), hlo0]
      exact getElem!_pos _ _ _
    obtain ⟨hhb, hhv⟩ := h0 (j + len) (by omega)
    obtain ⟨hlb, hlv⟩ := h0 j (by omega)
    rw [← hhi] at hhb hhv
    rw [← hlo] at hlb hlv
    have hhb' := abs_le.mp hhb
    have hlb' := abs_le.mp hlb
    have hprod : |hi0.val * zeta.val| ≤ B * 1659 := by
      rw [abs_mul]; exact mul_le_mul hhb hzb (abs_nonneg _) hB
    have hp' := abs_le.mp hprod
    have ht' := abs_le.mp ht1
    have hgrow : grow B = B + (B * 1659 + 109084672) / 65536 := rfl
    have htb : -((B * 1659 + 109084672) / 65536) ≤ t.val ∧ t.val ≤ (B * 1659 + 109084672) / 65536 := by
      constructor <;> omega
    have hdv : d.val = lo0.val - t.val := by
      rw [hd, core.num.I16.wrapping_sub_val_eq]
      exact bmod16_eq (by omega) (by omega)
    have huv : u.val = lo0.val + t.val := by
      rw [hu, hlo1', core.num.I16.wrapping_add_val_eq]
      exact bmod16_eq (by omega) (by omega)
    have htz : (t.val : Zq) = G[j + len]! * ζ ^ bitRev 7 (k + c) := by
      rw [fqmul_zeta hk hz ht2, hhv]
    obtain ⟨hmod, hdiv⟩ := block_mod len c (j - 2 * len * c) (by omega)
    obtain ⟨hmod', hdiv'⟩ := block_mod len c (j - 2 * len * c + len) (by omega)
    rw [show j - 2 * len * c + 2 * len * c = j by omega] at hmod hdiv
    rw [show j - 2 * len * c + len + 2 * len * c = j + len by omega] at hmod' hdiv'
    refine ⟨by rw [he1]; exact he, hst, by omega, by omega, fun p hp => ?_⟩
    rw [hst]
    have hget : a2.val[p]! = if p = j then u else if p = j + len then d else r.val[p]! := by
      rw [ha2, array_set_get _ _ _ _ (by omega), ha1, array_set_get _ _ _ _ (by omega), hiv]
    by_cases hpj : p = j
    · subst hpj
      rw [hget, if_pos rfl]
      refine ⟨fun _ => ⟨abs_le.mpr ⟨by omega, by omega⟩, ?_⟩, fun h => absurd (Or.inl (by omega)) h⟩
      rw [huv, nttCf, hmod, if_pos (by omega), hdiv]
      push_cast
      rw [hlv, htz]
    · by_cases hpl : p = j + len
      · subst hpl
        rw [hget, if_neg hpj, if_pos rfl]
        refine ⟨fun _ => ⟨abs_le.mpr ⟨by omega, by omega⟩, ?_⟩, fun h => absurd (Or.inr ⟨by omega, by omega⟩) h⟩
        rw [hdv, nttCf, hmod', if_neg (by omega), hdiv', Nat.add_sub_cancel]
        push_cast
        rw [hlv, htz]
      · rw [hget, if_neg hpj, if_neg hpl]
        obtain ⟨h1, h2⟩ := hinv p hp
        exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = e := by omega
    rw [this] at hinv
    exact hinv

/-- A block's butterflies, `tile` at a time, from `j0` to the block's middle. -/
theorem ntt_tile_spec (r0 : MlkemPoly) (G : Polynomial) (B : ℤ) (hB : 0 ≤ B) (hB' : grow B < 32768)
    (h0 : ∀ p < 256, Rep B (r0.val[p]!) (G[p]!)) (k len c tile t : ℕ) (hlen : 0 < len)
    (ht : len = tile * t) (hs : 2 * len * c + 2 * len ≤ 256) (hk : k + c < 128)
    (zeta : I16) (hz : zeta = ZETAS.val[k + c]!) (lenu tileu startu : Usize) (hl : lenu.val = len)
    (htu : tileu.val = tile) (hsu : startu.val = 2 * len * c)
    (r : MlkemPoly) (j0 : Usize) (q : ℕ) (hq : q ≤ t) (hj0 : j0.val = 2 * len * c + tile * q)
    (hinv : FwdInv r0 G B k len (2 * len * c) j0.val r) :
    ntt_layer_loop0_loop0_loop0 r lenu tileu startu zeta j0 ⦃ r' =>
      FwdInv r0 G B k len (2 * len * c) (2 * len * c + len) r' ⦄ := by
  have htile : 0 < tile := Nat.pos_of_ne_zero (by rintro rfl; omega)
  unfold ntt_layer_loop0_loop0_loop0
  apply loop.spec_decr_nat (fun x => 2 * len * c + len - x.2.val)
    (fun x => ∃ q ≤ t, x.2.val = 2 * len * c + tile * q ∧ FwdInv r0 G B k len (2 * len * c) x.2.val x.1)
  · rintro ⟨r, j0⟩ ⟨q, hq, hj0, hinv⟩
    simp only at hj0 hinv ⊢
    unfold ntt_layer_loop0_loop0_loop0.body
    step as ⟨mid, hmid⟩
    split_ifs with hlt
    · have hqt : q < t := by
        by_contra h
        have : tile * t ≤ tile * q := Nat.mul_le_mul_left _ (by omega)
        scalar_tac
      have hq1 : tile * (q + 1) ≤ len := by rw [ht]; exact Nat.mul_le_mul_left _ hqt
      step as ⟨e, he⟩
      step with ntt_inner_spec r0 G B hB hB' h0 k len c hlen hs hk zeta hz lenu hl
        { start := j0, «end» := e } r (2 * len * c + tile * (q + 1))
        (by simp only; rw [he, hj0, htu]; ring) (by omega) (by simp only; omega) (by simp only; rw [hj0, Nat.mul_add]; omega)
        (by simp only; exact hinv) as ⟨r1, hr1⟩
      step as ⟨j1, hj1⟩
      refine ⟨⟨q + 1, by omega, by rw [hj1, hj0, htu]; ring, by rw [hj1, hj0, htu]; rw [show 2 * len * c + tile * q + tile = 2 * len * c + tile * (q + 1) by ring]; exact hr1⟩, ?_⟩
      rw [hj1, hj0, htu]
      have e1 : tile * (q + 1) = tile * q + tile := by ring
      omega
    · simp only [WP.spec_ok]
      have : j0.val = 2 * len * c + len := by
        have : tile * q ≤ tile * t := Nat.mul_le_mul_left _ hq
        scalar_tac
      rw [this] at hinv
      exact hinv
  · exact ⟨q, hq, hj0, hinv⟩

/-- The blocks from `b0` to `b1` of a forward layer from root index `k`. -/
theorem ntt_blocks_spec (r0 : MlkemPoly) (G : Polynomial) (B : ℤ) (hB : 0 ≤ B) (hB' : grow B < 32768)
    (h0 : ∀ p < 256, Rep B (r0.val[p]!) (G[p]!)) (k len tile t b0 b1 : ℕ) (hlen : 0 < len)
    (ht : len = tile * t) (hb : b0 ≤ b1) (hb1 : 2 * len * b1 ≤ 256) (hk : k + b1 ≤ 128)
    (lenu tileu cu chunku : Usize) (hl : lenu.val = len) (htu : tileu.val = tile)
    (hcu : cu.val = 2 * len * b0) (hch : cu.val + chunku.val = 2 * len * b1)
    (r : MlkemPoly) (ku : Usize) (hku : ku.val = k + b0)
    (hinv : FwdInv r0 G B k len (2 * len * b0) (2 * len * b0) r) :
    ntt_layer_loop0_loop0 r lenu chunku tileu ku cu cu ⦃ res =>
      res.2.val = k + b1 ∧ FwdInv r0 G B k len (2 * len * b1) (2 * len * b1) res.1 ⦄ := by
  unfold ntt_layer_loop0_loop0
  apply loop.spec_decr_nat (fun x => 256 - x.2.2.val)
    (fun x => ∃ b, x.2.2.val = 2 * len * b ∧ b0 ≤ b ∧ b ≤ b1 ∧ x.2.1.val = k + b ∧
      FwdInv r0 G B k len (2 * len * b) (2 * len * b) x.1)
  · rintro ⟨r, kb, start⟩ ⟨b, hst, hb0, hbb, hkb, hinv⟩
    simp only at hst hkb hinv ⊢
    unfold ntt_layer_loop0_loop0.body
    step as ⟨cend, hcend⟩
    split_ifs with hlt
    · have hbl : b < b1 := by
        by_contra h
        have : 2 * len * b1 ≤ 2 * len * b := Nat.mul_le_mul_left _ (by omega)
        scalar_tac
      have hs2 : 2 * len * b + 2 * len ≤ 256 := by
        have : 2 * len * (b + 1) ≤ 2 * len * b1 := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this; omega
      step as ⟨zeta, hzeta⟩
      step as ⟨k1, hk1⟩
      step with ntt_tile_spec r0 G B hB hB' h0 k len b tile t hlen ht hs2 (by omega) zeta
        (by rw [hzeta, ← hkb]; exact (getElem!_pos _ _ _).symm) lenu tileu start hl htu hst
        r start 0 (by omega) (by rw [hst]; ring) (by rw [hst]; exact hinv) as ⟨r1, hr1⟩
      step as ⟨w, hw⟩
      step as ⟨start1, hstart1⟩
      refine ⟨⟨b + 1, by rw [hstart1, hw, hst, hl]; ring, by omega, by omega, by rw [hk1, hkb]; ring, ?_⟩, ?_⟩
      · intro p hp
        obtain ⟨h1, h2⟩ := hr1 p hp
        rw [show 2 * len * (b + 1) = 2 * len * b + 2 * len by ring]
        exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
      · rw [hstart1, hw, hl]; omega
    · simp only [WP.spec_ok]
      have hbe : b = b1 := by
        by_contra h
        have : 2 * len * (b + 1) ≤ 2 * len * b1 := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this; scalar_tac
      subst hbe
      exact ⟨hkb, hinv⟩
  · exact ⟨b0, by rw [hcu], le_refl _, hb, hku, hinv⟩

/-- The chunks of a forward layer from root index `k`, each of `w` blocks. -/
theorem ntt_chunks_spec (r0 : MlkemPoly) (G : Polynomial) (B : ℤ) (hB : 0 ≤ B) (hB' : grow B < 32768)
    (h0 : ∀ p < 256, Rep B (r0.val[p]!) (G[p]!)) (k len tile t w n : ℕ) (hlen : 0 < len)
    (ht : len = tile * t) (hn : 2 * len * w * n = 256) (hk : k + w * n ≤ 128)
    (ku lenu chunku tileu : Usize) (hku : ku.val = k) (hl : lenu.val = len)
    (hch : chunku.val = 2 * len * w) (htu : tileu.val = tile) :
    ntt_layer_loop0 r0 lenu chunku tileu ku 0#usize ⦃ r' =>
      FwdInv r0 G B k len 256 256 r' ⦄ := by
  unfold ntt_layer_loop0
  apply loop.spec_decr_nat (fun x => 256 - x.2.2.val)
    (fun x => ∃ q, x.2.2.val = 2 * len * (w * q) ∧ q ≤ n ∧ x.2.1.val = k + w * q ∧
      FwdInv r0 G B k len (2 * len * (w * q)) (2 * len * (w * q)) x.1)
  · rintro ⟨r, kc, c⟩ ⟨q, hc, hqn, hkc, hinv⟩
    simp only at hc hkc hinv ⊢
    unfold ntt_layer_loop0.body
    split_ifs with hlt
    · have hqn' : q < n := by
        by_contra h
        have : 2 * len * w * n ≤ 2 * len * w * q := Nat.mul_le_mul_left _ (by omega)
        have : c.val < 256 := by scalar_tac
        rw [hc, ← Nat.mul_assoc] at this; omega
      have hb1 : 2 * len * (w * (q + 1)) ≤ 256 := by
        rw [← hn, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      have hwq : w * q ≤ w * (q + 1) := Nat.mul_le_mul_left _ (by omega)
      have hkq : k + w * (q + 1) ≤ 128 := by
        have : w * (q + 1) ≤ w * n := Nat.mul_le_mul_left _ (by omega)
        omega
      step with ntt_blocks_spec r0 G B hB hB' h0 k len tile t (w * q) (w * (q + 1)) hlen ht hwq hb1 hkq
        lenu tileu c chunku hl htu hc (by rw [hc, hch]; ring) r kc hkc hinv as ⟨r1, k1, hk1, hr1⟩
      step as ⟨c1, hc1⟩
      refine ⟨⟨q + 1, by rw [hc1, hc, hch]; ring, by omega, hk1, hr1⟩, ?_⟩
      rw [hc1, hc, hch]
      have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have : 0 < 2 * len * w := Nat.mul_pos (Nat.mul_pos (by norm_num) hlen) hw
      have e1 : 2 * len * (w * (q + 1)) = 2 * len * (w * q) + 2 * len * w := by ring
      omega
    · simp only [WP.spec_ok]
      have hq : q = n := by
        by_contra h
        have h1 : 2 * len * w * (q + 1) ≤ 2 * len * w * n := Nat.mul_le_mul_left _ (by omega)
        have h2 : 256 ≤ c.val := by scalar_tac
        have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
        have : 0 < 2 * len * w := Nat.mul_pos (Nat.mul_pos (by norm_num) hlen) hw
        have e1 : 2 * len * (w * q) = 2 * len * w * q := by ring
        have e2 : 2 * len * w * (q + 1) = 2 * len * w * q + 2 * len * w := by ring
        omega
      subst hq
      rw [show 2 * len * (w * q) = 256 by rw [← hn]; ring] at hinv
      exact hinv
  · exact ⟨0, by simp, by omega, by rw [hku]; rfl, fun p hp => ⟨fun h => by omega, fun _ => rfl⟩⟩

/-- `nttLayer`'s output, by its closed form. -/
theorem nttCf_eq (G : Polynomial) (k len p m : ℕ) (hlen : 0 < len) (hp : p < 256) (hm : 2 * len * m = 256) :
    nttCf G k len p = (nttLayer G k len 0 hlen)[p]! := by
  rw [nttLayer_get0 len p hlen hp m hm, nttCf]

/-- One forward layer, from root index `k`. -/
theorem ntt_layer_spec (r0 : MlkemPoly) (G : Polynomial) (B : ℤ) (hB : 0 ≤ B) (hB' : grow B < 32768)
    (h0 : ∀ p < 256, Rep B (r0.val[p]!) (G[p]!)) (k len tile t w n : ℕ) (hlen : 0 < len)
    (ht : len = tile * t) (hn : 2 * len * w * n = 256) (hk : k + w * n ≤ 128)
    (ku lenu chunku tileu : Usize) (hku : ku.val = k) (hl : lenu.val = len)
    (hch : chunku.val = 2 * len * w) (htu : tileu.val = tile) :
    ntt_layer r0 ku lenu chunku tileu ⦃ r' =>
      ∀ p < 256, Rep (grow B) (r'.val[p]!) ((nttLayer G k len 0 hlen)[p]!) ⦄ := by
  unfold ntt_layer
  apply WP.spec_mono (ntt_chunks_spec r0 G B hB hB' h0 k len tile t w n hlen ht hn hk
    ku lenu chunku tileu hku hl hch htu)
  intro r hr p hp
  rw [← nttCf_eq G k len p (w * n) hlen hp (by rw [← hn]; ring)]
  exact (hr p hp).1 (by omega)

/-! ## The forward NTT -/

/-- The first `l` of the forward NTT's layers. -/
def nttUpTo : ℕ → Polynomial → Polynomial
  | 0, f => f
  | l + 1, f => nttLayer (nttUpTo l f) (2 ^ l) (2 ^ (7 - l)) 0 (Nat.two_pow_pos _)

theorem nttUpTo_seven (f : Polynomial) : nttUpTo 7 f = NTT f := by
  rw [← ntt_eq]
  rfl

/-- The bound after `l` forward layers of coefficients below `2 ^ 13`. -/
def nttBound : ℕ → ℤ
  | 0 => 8191
  | l + 1 => grow (nttBound l)

theorem nttBound_ok : ∀ l < 7, 0 ≤ nttBound l ∧ grow (nttBound l) < 32768 := by decide

theorem nttBound_seven : nttBound 7 = 22327 := by decide

/-- Forward layer `l`, of blocks of `2 ^ (8 - l)`, `chunk` coefficients and
`tile` butterflies at a time. -/
theorem ntt_layer_step (F : Polynomial) (l : ℕ) (hl : l < 7) (r : MlkemPoly)
    (ku lenu chunku tileu : Usize) (t w n : ℕ) (hku : ku.val = 2 ^ l) (hlen : lenu.val = 2 ^ (7 - l))
    (ht : 2 ^ (7 - l) = tileu.val * t) (hn : 2 * 2 ^ (7 - l) * w * n = 256)
    (hch : chunku.val = 2 * 2 ^ (7 - l) * w) (hk : 2 ^ l + w * n ≤ 128)
    (h : ∀ p < 256, Rep (nttBound l) (r.val[p]!) ((nttUpTo l F)[p]!)) :
    ntt_layer r ku lenu chunku tileu ⦃ r' =>
      ∀ p < 256, Rep (nttBound (l + 1)) (r'.val[p]!) ((nttUpTo (l + 1) F)[p]!) ⦄ := by
  obtain ⟨hB, hB'⟩ := nttBound_ok l hl
  exact ntt_layer_spec r (nttUpTo l F) (nttBound l) hB hB' h (2 ^ l) (2 ^ (7 - l)) tileu.val t w n
    (Nat.two_pow_pos _) ht hn hk ku lenu chunku tileu hku hlen hch rfl

/-- `mlkem_ntt` is FIPS 203's `NTT`, of coefficients below `2 ^ 13` in magnitude. -/
theorem mlkem_ntt_spec (a : MlkemPoly) (F : Polynomial) (h : Holds (-8191) 8191 256 a.val F) :
    mlkem_ntt a ⦃ r => Holds (-22327) 22327 256 r.val (NTT F) ⦄ := by
  unfold mlkem_ntt
  apply WP.spec_bind (ntt_layer_step F 0 (by decide) a _ _ _ _ 8 1 1 rfl rfl rfl (by decide) rfl (by decide)
    fun p hp => ⟨abs_le.mpr ⟨(h p hp).1, (h p hp).2.1⟩, (h p hp).2.2⟩)
  intro r1 h1
  apply WP.spec_bind (ntt_layer_step F 1 (by decide) r1 _ _ _ _ 4 1 2 rfl rfl rfl (by decide) rfl (by decide) h1)
  intro r2 h2
  apply WP.spec_bind (ntt_layer_step F 2 (by decide) r2 _ _ _ _ 2 1 4 rfl rfl rfl (by decide) rfl (by decide) h2)
  intro r3 h3
  apply WP.spec_bind (ntt_layer_step F 3 (by decide) r3 _ _ _ _ 1 1 8 rfl rfl rfl (by decide) rfl (by decide) h3)
  intro r4 h4
  apply WP.spec_bind (ntt_layer_step F 4 (by decide) r4 _ _ _ _ 1 2 8 rfl rfl rfl (by decide) rfl (by decide) h4)
  intro r5 h5
  apply WP.spec_bind (ntt_layer_step F 5 (by decide) r5 _ _ _ _ 1 4 8 rfl rfl rfl (by decide) rfl (by decide) h5)
  intro r6 h6
  apply WP.spec_mono (ntt_layer_step F 6 (by decide) r6 _ _ _ _ 1 8 8 rfl rfl rfl (by decide) rfl (by decide) h6)
  intro r hr p hp
  rw [← nttUpTo_seven]
  obtain ⟨hb, hv⟩ := hr p hp
  rw [show nttBound (6 + 1) = 22327 from nttBound_seven] at hb
  exact ⟨(abs_le.mp hb).1, (abs_le.mp hb).2, hv⟩

/-! ## An inverse layer -/

/-- What an inverse layer from root index `k` writes at `p`, by `invNttLayer_get0`. -/
def invCf (G : Polynomial) (k len p : ℕ) : Zq :=
  if p % (2 * len) < len then G[p]! + G[p + len]!
  else ζ ^ bitRev 7 (k - p / (2 * len)) * (G[p]! - G[p - len]!)

/-- Partway through an inverse layer over `r0`, whose values are `s` times
`G`'s: as `FwdInv`, each coefficient below `q` in magnitude. -/
def InvInv (r0 : MlkemPoly) (s : Zq) (G : Polynomial) (k len b j : ℕ) (r : MlkemPoly) : Prop :=
  ∀ p < 256, (p < j ∨ (b + len ≤ p ∧ p < j + len) → Rep 3328 (r.val[p]!) (s * invCf G k len p)) ∧
    (¬ (p < j ∨ (b + len ≤ p ∧ p < j + len)) → r.val[p]! = r0.val[p]!)

theorem barrett_bound {a r : I16} (h : -1664 ≤ r.val ∧ r.val ≤ 1664 ∧ (r.val : Zq) = (a.val : Zq)) :
    |r.val| ≤ 3328 ∧ (r.val : Zq) = (a.val : Zq) :=
  ⟨abs_le.mpr ⟨by omega, by omega⟩, h.2.2⟩

/-- Inverse butterflies of the block from `2 * len * c`, from the iterator's
start to `e`, at most the block's middle. -/
theorem intt_inner_spec (r0 : MlkemPoly) (s : Zq) (G : Polynomial)
    (h0 : ∀ p < 256, Rep 3328 (r0.val[p]!) (s * G[p]!)) (k len c : ℕ) (hlen : 0 < len)
    (hs : 2 * len * c + 2 * len ≤ 256) (hck : c ≤ k) (hk : k < 128)
    (zeta : I16) (hz : zeta = ZETAS.val[k - c]!) (lenu : Usize) (hl : lenu.val = len)
    (iter : core.ops.range.Range Usize) (r : MlkemPoly) (e : ℕ)
    (he : iter.end.val = e) (heb : e ≤ 2 * len * c + len)
    (hj : 2 * len * c ≤ iter.start.val) (hj' : iter.start.val ≤ e)
    (hinv : InvInv r0 s G k len (2 * len * c) iter.start.val r) :
    intt_layer_loop0_loop0_loop0_loop0 iter r lenu zeta ⦃ r' =>
      InvInv r0 s G k len (2 * len * c) e r' ⦄ := by
  have hzb : |zeta.val| ≤ 1659 := by rw [hz]; exact zetas_bound _ (by omega)
  unfold intt_layer_loop0_loop0_loop0_loop0
  apply range_loop' e (fun j r => 2 * len * c ≤ j ∧ InvInv r0 s G k len (2 * len * c) j r)
    (fun r' => InvInv r0 s G k len (2 * len * c) e r') _ _ iter r he hj' ⟨hj, hinv⟩
  intro it r he hle ⟨hsj, hinv⟩
  unfold intt_layer_loop0_loop0_loop0_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only
    set j := it.start.val with hjdef
    step as ⟨lo0, hlo0⟩
    step as ⟨i, hi⟩
    have hiv : i.val = j + len := by rw [hi, hl]
    step as ⟨hi0, hhi0⟩
    step as ⟨w, hw⟩
    step with barrett_reduce_spec as ⟨u, hu1, hu2, hu3⟩
    step as ⟨a1, ha1⟩
    step as ⟨hi1, hhi1⟩
    step as ⟨d, hd⟩
    step with fqmul_spec' as ⟨v, hv1, hv2⟩
    step as ⟨a2, ha2⟩
    have hhi : hi0 = r0.val[j + len]! := by
      rw [hhi0, ← (hinv (j + len) (by omega)).2 (by omega), ← hiv]
      exact (getElem!_pos _ _ _).symm
    have hlo : lo0 = r0.val[j]! := by
      rw [hlo0, ← (hinv j (by omega)).2 (by omega)]
      exact (getElem!_pos _ _ _).symm
    have hhi1' : hi1 = hi0 := by
      rw [hhi1, ← getElem!_pos, ha1, array_set_get _ _ _ _ (by omega), if_neg (by omega), hhi0]
      exact getElem!_pos _ _ _
    obtain ⟨hhb, hhv⟩ := h0 (j + len) (by omega)
    obtain ⟨hlb, hlv⟩ := h0 j (by omega)
    rw [← hhi] at hhb hhv
    rw [← hlo] at hlb hlv
    have hhb' := abs_le.mp hhb
    have hlb' := abs_le.mp hlb
    have hwv : w.val = lo0.val + hi0.val := by
      rw [hw, core.num.I16.wrapping_add_val_eq]
      exact bmod16_eq (by omega) (by omega)
    have hdv : d.val = hi0.val - lo0.val := by
      rw [hd, hhi1', core.num.I16.wrapping_sub_val_eq]
      exact bmod16_eq (by omega) (by omega)
    have hprod : |d.val * zeta.val| ≤ 6656 * 1659 := by
      rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by omega, by omega⟩) hzb (abs_nonneg _) (by norm_num)
    have hp' := abs_le.mp hprod
    have hv' := abs_le.mp hv1
    have hvz : (v.val : Zq) = (d.val : Zq) * ζ ^ bitRev 7 (k - c) := fqmul_zeta (by omega) hz hv2
    obtain ⟨hmod, hdiv⟩ := block_mod len c (j - 2 * len * c) (by omega)
    obtain ⟨hmod', hdiv'⟩ := block_mod len c (j - 2 * len * c + len) (by omega)
    rw [show j - 2 * len * c + 2 * len * c = j by omega] at hmod hdiv
    rw [show j - 2 * len * c + len + 2 * len * c = j + len by omega] at hmod' hdiv'
    refine ⟨by rw [he1]; exact he, hst, by omega, by omega, fun p hp => ?_⟩
    rw [hst]
    have hget : a2.val[p]! = if p = j + len then v else if p = j then u else r.val[p]! := by
      rw [ha2, array_set_get _ _ _ _ (by omega), ha1, array_set_get _ _ _ _ (by omega), hiv]
    by_cases hpl : p = j + len
    · subst hpl
      rw [hget, if_pos rfl]
      refine ⟨fun _ => ⟨abs_le.mpr ⟨by omega, by omega⟩, ?_⟩, fun h => absurd (Or.inr ⟨by omega, by omega⟩) h⟩
      rw [hvz, hdv, invCf, hmod', if_neg (by omega), hdiv', Nat.add_sub_cancel]
      push_cast
      rw [hlv, hhv]
      ring
    · by_cases hpj : p = j
      · subst hpj
        rw [hget, if_neg hpl, if_pos rfl]
        refine ⟨fun _ => ⟨abs_le.mpr ⟨by omega, by omega⟩, ?_⟩, fun h => absurd (Or.inl (by omega)) h⟩
        rw [hu3, hwv, invCf, hmod, if_pos (by omega)]
        push_cast
        rw [hlv, hhv]
        ring
      · rw [hget, if_neg hpl, if_neg hpj]
        obtain ⟨h1, h2⟩ := hinv p hp
        exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = e := by omega
    rw [this] at hinv
    exact hinv

/-- A block's inverse butterflies, `tile` at a time, from `j0` to the block's middle. -/
theorem intt_tile_spec (r0 : MlkemPoly) (s : Zq) (G : Polynomial)
    (h0 : ∀ p < 256, Rep 3328 (r0.val[p]!) (s * G[p]!)) (k len c tile t : ℕ) (hlen : 0 < len)
    (ht : len = tile * t) (hs : 2 * len * c + 2 * len ≤ 256) (hck : c ≤ k) (hk : k < 128)
    (zeta : I16) (hz : zeta = ZETAS.val[k - c]!) (lenu tileu startu : Usize) (hl : lenu.val = len)
    (htu : tileu.val = tile) (hsu : startu.val = 2 * len * c)
    (r : MlkemPoly) (j0 : Usize) (q : ℕ) (hq : q ≤ t) (hj0 : j0.val = 2 * len * c + tile * q)
    (hinv : InvInv r0 s G k len (2 * len * c) j0.val r) :
    intt_layer_loop0_loop0_loop0 r lenu tileu startu zeta j0 ⦃ r' =>
      InvInv r0 s G k len (2 * len * c) (2 * len * c + len) r' ⦄ := by
  have htile : 0 < tile := Nat.pos_of_ne_zero (by rintro rfl; omega)
  unfold intt_layer_loop0_loop0_loop0
  apply loop.spec_decr_nat (fun x => 2 * len * c + len - x.2.val)
    (fun x => ∃ q ≤ t, x.2.val = 2 * len * c + tile * q ∧ InvInv r0 s G k len (2 * len * c) x.2.val x.1)
  · rintro ⟨r, j0⟩ ⟨q, hq, hj0, hinv⟩
    simp only at hj0 hinv ⊢
    unfold intt_layer_loop0_loop0_loop0.body
    step as ⟨mid, hmid⟩
    split_ifs with hlt
    · have hqt : q < t := by
        by_contra h
        have : tile * t ≤ tile * q := Nat.mul_le_mul_left _ (by omega)
        scalar_tac
      have hq1 : tile * (q + 1) ≤ len := by rw [ht]; exact Nat.mul_le_mul_left _ hqt
      step as ⟨e, he⟩
      step with intt_inner_spec r0 s G h0 k len c hlen hs hck hk zeta hz lenu hl
        { start := j0, «end» := e } r (2 * len * c + tile * (q + 1))
        (by simp only; rw [he, hj0, htu]; ring) (by omega) (by simp only; omega) (by simp only; rw [hj0, Nat.mul_add]; omega)
        (by simp only; exact hinv) as ⟨r1, hr1⟩
      step as ⟨j1, hj1⟩
      refine ⟨⟨q + 1, by omega, by rw [hj1, hj0, htu]; ring, by rw [hj1, hj0, htu]; rw [show 2 * len * c + tile * q + tile = 2 * len * c + tile * (q + 1) by ring]; exact hr1⟩, ?_⟩
      rw [hj1, hj0, htu]
      have e1 : tile * (q + 1) = tile * q + tile := by ring
      omega
    · simp only [WP.spec_ok]
      have : j0.val = 2 * len * c + len := by
        have : tile * q ≤ tile * t := Nat.mul_le_mul_left _ hq
        scalar_tac
      rw [this] at hinv
      exact hinv
  · exact ⟨q, hq, hj0, hinv⟩

/-- The blocks from `b0` to `b1` of an inverse layer from root index `k` down. -/
theorem intt_blocks_spec (r0 : MlkemPoly) (s : Zq) (G : Polynomial)
    (h0 : ∀ p < 256, Rep 3328 (r0.val[p]!) (s * G[p]!)) (k len tile t b0 b1 : ℕ) (hlen : 0 < len)
    (ht : len = tile * t) (hb : b0 ≤ b1) (hb1 : 2 * len * b1 ≤ 256) (hkb : b1 ≤ k) (hk : k < 128)
    (lenu tileu cu chunku : Usize) (hl : lenu.val = len) (htu : tileu.val = tile)
    (hcu : cu.val = 2 * len * b0) (hch : cu.val + chunku.val = 2 * len * b1)
    (r : MlkemPoly) (ku : Usize) (hku : ku.val = k - b0)
    (hinv : InvInv r0 s G k len (2 * len * b0) (2 * len * b0) r) :
    intt_layer_loop0_loop0 r lenu chunku tileu ku cu cu ⦃ res =>
      res.2.val = k - b1 ∧ InvInv r0 s G k len (2 * len * b1) (2 * len * b1) res.1 ⦄ := by
  unfold intt_layer_loop0_loop0
  apply loop.spec_decr_nat (fun x => 256 - x.2.2.val)
    (fun x => ∃ b, x.2.2.val = 2 * len * b ∧ b0 ≤ b ∧ b ≤ b1 ∧ x.2.1.val = k - b ∧
      InvInv r0 s G k len (2 * len * b) (2 * len * b) x.1)
  · rintro ⟨r, kb, start⟩ ⟨b, hst, hb0, hbb, hkb', hinv⟩
    simp only at hst hkb' hinv ⊢
    unfold intt_layer_loop0_loop0.body
    step as ⟨cend, hcend⟩
    split_ifs with hlt
    · have hbl : b < b1 := by
        by_contra h
        have : 2 * len * b1 ≤ 2 * len * b := Nat.mul_le_mul_left _ (by omega)
        scalar_tac
      have hs2 : 2 * len * b + 2 * len ≤ 256 := by
        have : 2 * len * (b + 1) ≤ 2 * len * b1 := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this; omega
      step as ⟨zeta, hzeta⟩
      step as ⟨k1, hk1⟩
      step with intt_tile_spec r0 s G h0 k len b tile t hlen ht hs2 (by omega) hk zeta
        (by rw [hzeta, ← hkb']; exact (getElem!_pos _ _ _).symm) lenu tileu start hl htu hst
        r start 0 (by omega) (by rw [hst]; ring) (by rw [hst]; exact hinv) as ⟨r1, hr1⟩
      step as ⟨w, hw⟩
      step as ⟨start1, hstart1⟩
      refine ⟨⟨b + 1, by rw [hstart1, hw, hst, hl]; ring, by omega, by omega, by rw [hk1, hkb']; omega, ?_⟩, ?_⟩
      · intro p hp
        obtain ⟨h1, h2⟩ := hr1 p hp
        rw [show 2 * len * (b + 1) = 2 * len * b + 2 * len by ring]
        exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
      · rw [hstart1, hw, hl]; omega
    · simp only [WP.spec_ok]
      have hbe : b = b1 := by
        by_contra h
        have : 2 * len * (b + 1) ≤ 2 * len * b1 := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this; scalar_tac
      subst hbe
      exact ⟨hkb', hinv⟩
  · exact ⟨b0, by rw [hcu], le_refl _, hb, hku, hinv⟩

/-- The chunks of an inverse layer from root index `k` down, each of `w` blocks. -/
theorem intt_chunks_spec (r0 : MlkemPoly) (s : Zq) (G : Polynomial)
    (h0 : ∀ p < 256, Rep 3328 (r0.val[p]!) (s * G[p]!)) (k len tile t w n : ℕ) (hlen : 0 < len)
    (ht : len = tile * t) (hn : 2 * len * w * n = 256) (hkm : w * n ≤ k) (hk : k < 128)
    (ku lenu chunku tileu : Usize) (hku : ku.val = k) (hl : lenu.val = len)
    (hch : chunku.val = 2 * len * w) (htu : tileu.val = tile) :
    intt_layer_loop0 r0 lenu chunku tileu ku 0#usize ⦃ r' =>
      InvInv r0 s G k len 256 256 r' ⦄ := by
  unfold intt_layer_loop0
  apply loop.spec_decr_nat (fun x => 256 - x.2.2.val)
    (fun x => ∃ q, x.2.2.val = 2 * len * (w * q) ∧ q ≤ n ∧ x.2.1.val = k - w * q ∧
      InvInv r0 s G k len (2 * len * (w * q)) (2 * len * (w * q)) x.1)
  · rintro ⟨r, kc, c⟩ ⟨q, hc, hqn, hkc, hinv⟩
    simp only at hc hkc hinv ⊢
    unfold intt_layer_loop0.body
    split_ifs with hlt
    · have hqn' : q < n := by
        by_contra h
        have : 2 * len * w * n ≤ 2 * len * w * q := Nat.mul_le_mul_left _ (by omega)
        have : c.val < 256 := by scalar_tac
        rw [hc, ← Nat.mul_assoc] at this; omega
      have hb1 : 2 * len * (w * (q + 1)) ≤ 256 := by
        rw [← hn, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      have hwq : w * q ≤ w * (q + 1) := Nat.mul_le_mul_left _ (by omega)
      have hkq : w * (q + 1) ≤ k := by
        have : w * (q + 1) ≤ w * n := Nat.mul_le_mul_left _ (by omega)
        omega
      step with intt_blocks_spec r0 s G h0 k len tile t (w * q) (w * (q + 1)) hlen ht hwq hb1 hkq hk
        lenu tileu c chunku hl htu hc (by rw [hc, hch]; ring) r kc hkc hinv as ⟨r1, k1, hk1, hr1⟩
      step as ⟨c1, hc1⟩
      refine ⟨⟨q + 1, by rw [hc1, hc, hch]; ring, by omega, hk1, hr1⟩, ?_⟩
      rw [hc1, hc, hch]
      have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have : 0 < 2 * len * w := Nat.mul_pos (Nat.mul_pos (by norm_num) hlen) hw
      have e1 : 2 * len * (w * (q + 1)) = 2 * len * (w * q) + 2 * len * w := by ring
      omega
    · simp only [WP.spec_ok]
      have hq : q = n := by
        by_contra h
        have h1 : 2 * len * w * (q + 1) ≤ 2 * len * w * n := Nat.mul_le_mul_left _ (by omega)
        have h2 : 256 ≤ c.val := by scalar_tac
        have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
        have : 0 < 2 * len * w := Nat.mul_pos (Nat.mul_pos (by norm_num) hlen) hw
        have e1 : 2 * len * (w * q) = 2 * len * w * q := by ring
        have e2 : 2 * len * w * (q + 1) = 2 * len * w * q + 2 * len * w := by ring
        omega
      subst hq
      rw [show 2 * len * (w * q) = 256 by rw [← hn]; ring] at hinv
      exact hinv
  · exact ⟨0, by simp, by omega, by rw [hku]; rfl, fun p hp => ⟨fun h => by omega, fun _ => rfl⟩⟩

theorem invCf_eq (G : Polynomial) (k len p m : ℕ) (hlen : 0 < len) (hp : p < 256) (hm : 2 * len * m = 256) :
    invCf G k len p = (invNttLayer G k len 0 hlen)[p]! := by
  rw [invNttLayer_get0 len p hlen hp m hm, invCf]

/-- One inverse layer, from root index `k` down. -/
theorem intt_layer_spec (r0 : MlkemPoly) (s : Zq) (G : Polynomial)
    (h0 : ∀ p < 256, Rep 3328 (r0.val[p]!) (s * G[p]!)) (k len tile t w n : ℕ) (hlen : 0 < len)
    (ht : len = tile * t) (hn : 2 * len * w * n = 256) (hkm : w * n ≤ k) (hk : k < 128)
    (ku lenu chunku tileu : Usize) (hku : ku.val = k) (hl : lenu.val = len)
    (hch : chunku.val = 2 * len * w) (htu : tileu.val = tile) :
    intt_layer r0 ku lenu chunku tileu ⦃ r' =>
      ∀ p < 256, Rep 3328 (r'.val[p]!) (s * (invNttLayer G k len 0 hlen)[p]!) ⦄ := by
  unfold intt_layer
  apply WP.spec_mono (intt_chunks_spec r0 s G h0 k len tile t w n hlen ht hn hkm hk
    ku lenu chunku tileu hku hl hch htu)
  intro r hr p hp
  rw [← invCf_eq G k len p (w * n) hlen hp (by rw [← hn]; ring)]
  exact (hr p hp).1 (by omega)

/-! ## The inverse NTT -/

/-- The first `l` of the inverse NTT's layers. -/
def invNttUpTo : ℕ → Polynomial → Polynomial
  | 0, f => f
  | l + 1, f => invNttLayer (invNttUpTo l f) (2 ^ (7 - l) - 1) (2 ^ (l + 1)) 0 (Nat.two_pow_pos _)

theorem invNttUpTo_seven (f : Polynomial) : invNttUpTo 7 f = invNtt f := rfl

/-- Inverse layer `l`, of blocks of `2 ^ (l + 2)`, as `ntt_layer_step`. -/
theorem intt_layer_step (s : Zq) (G : Polynomial) (l : ℕ) (r : MlkemPoly)
    (ku lenu chunku tileu : Usize) (t w n : ℕ) (hku : ku.val = 2 ^ (7 - l) - 1)
    (hlen : lenu.val = 2 ^ (l + 1)) (ht : 2 ^ (l + 1) = tileu.val * t)
    (hn : 2 * 2 ^ (l + 1) * w * n = 256) (hch : chunku.val = 2 * 2 ^ (l + 1) * w)
    (hkm : w * n ≤ 2 ^ (7 - l) - 1) (hk : 2 ^ (7 - l) - 1 < 128)
    (h : ∀ p < 256, Rep 3328 (r.val[p]!) (s * (invNttUpTo l G)[p]!)) :
    intt_layer r ku lenu chunku tileu ⦃ r' =>
      ∀ p < 256, Rep 3328 (r'.val[p]!) (s * (invNttUpTo (l + 1) G)[p]!) ⦄ :=
  intt_layer_spec r s (invNttUpTo l G) h (2 ^ (7 - l) - 1) (2 ^ (l + 1)) tileu.val t w n
    (Nat.two_pow_pos _) ht hn hkm hk ku lenu chunku tileu hku hlen hch rfl

/-- `2 ^ 32 / 128`, the inverse NTT's first factor, scaled by `2 ^ -16`. -/
theorem intt_F_scale (x : Zq) : x * 1441 = 65536 * (3303 * (2 ^ 16 * x)) := by
  have : (1441 : Zq) = 65536 * 3303 * 2 ^ 16 := by decide
  rw [this]
  ring

open Aeneas.Std.core.slice in
/-- `mlkem_intt` is FIPS 203's `NTTInv` of `G`, of coefficients `G` times `2 ^ -16`. -/
theorem mlkem_intt_spec (a : MlkemPoly) (G : Polynomial)
    (h : ∀ p < 256, (2 : Zq) ^ 16 * ((a.val[p]!).val : Zq) = G[p]!) :
    mlkem_intt a ⦃ r => Holds (-3328) 3328 256 r.val (NTTInv G) ⦄ := by
  have hF : |mlkem_intt.F.val| ≤ 1664 := by rw [mlkem_intt.F]; decide
  unfold mlkem_intt mlkem_intt_loop
  simp only [lift, Array.to_slice_mut, core.slice.Slice.iter_mut, bind_ok]
  apply WP.spec_bind (iter.IterMut.loop_updateBody.spec (fun x => fqmul x mlkem_intt.F)
    (fun _ x y => -3328 ≤ y.val ∧ y.val ≤ 3328 ∧ (65536 : Zq) * (y.val : Zq) = (x.val : Zq) * (mlkem_intt.F.val : Zq))
    mlkem_intt_loop.body ⟨Array.to_slice a, 0⟩ rfl (fun j _ => fqmul_spec _ _ hF))
  intro res ⟨hlen, hres⟩
  have hr : res.slice.val.length = 256 := by simpa [Slice.length] using hlen
  have hpre : ∀ p < 256, Rep 3328 ((Array.from_slice a res.slice).val[p]!) (3303 * (invNttUpTo 0 G)[p]!) := by
    intro p hp
    rw [Array.from_slice_val a res.slice (by simpa using hr)]
    have := hres p (by simpa [Slice.length] using hp)
    obtain ⟨h1, h2, h3⟩ := this
    have hFv : mlkem_intt.F.val = 1441 := by rw [mlkem_intt.F]; decide
    simp only [Std.Array.val_to_slice, hFv] at h3
    refine ⟨abs_le.mpr ⟨h1, h2⟩, ?_⟩
    apply unit_65536.mul_left_cancel
    rw [h3, invNttUpTo, ← h p hp]
    push_cast
    rw [intt_F_scale, show (65536 : Zq) = 2285 by decide, show (2 : Zq) ^ 16 = 2285 by decide]
  apply WP.spec_bind (intt_layer_step 3303 G 0 _ _ _ _ _ 1 8 8 rfl rfl rfl (by decide) rfl (by decide) (by decide) hpre)
  intro r1 h1
  apply WP.spec_bind (intt_layer_step 3303 G 1 r1 _ _ _ _ 1 4 8 rfl rfl rfl (by decide) rfl (by decide) (by decide) h1)
  intro r2 h2
  apply WP.spec_bind (intt_layer_step 3303 G 2 r2 _ _ _ _ 1 2 8 rfl rfl rfl (by decide) rfl (by decide) (by decide) h2)
  intro r3 h3
  apply WP.spec_bind (intt_layer_step 3303 G 3 r3 _ _ _ _ 1 1 8 rfl rfl rfl (by decide) rfl (by decide) (by decide) h3)
  intro r4 h4
  apply WP.spec_bind (intt_layer_step 3303 G 4 r4 _ _ _ _ 2 1 4 rfl rfl rfl (by decide) rfl (by decide) (by decide) h4)
  intro r5 h5
  apply WP.spec_bind (intt_layer_step 3303 G 5 r5 _ _ _ _ 4 1 2 rfl rfl rfl (by decide) rfl (by decide) (by decide) h5)
  intro r6 h6
  apply WP.spec_mono (intt_layer_step 3303 G 6 r6 _ _ _ _ 8 1 1 rfl rfl rfl (by decide) rfl (by decide) (by decide) h6)
  intro r hr p hp
  obtain ⟨hb, hv⟩ := hr p hp
  refine ⟨(abs_le.mp hb).1, (abs_le.mp hb).2, ?_⟩
  rw [show invNttUpTo (6 + 1) G = invNtt G from rfl] at hv
  rw [hv, invNtt_eq_ntt_inv, Polynomial.getElem!_mul, mul_comm]
end rind.x86_64.MlKemPortable
