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

/-- One block's butterflies, from `j0` to the block's middle. -/
theorem ntt_inner_spec (r0 : MlkemPoly) (G : Polynomial) (B : ℤ) (hB : 0 ≤ B) (hB' : grow B < 32768)
    (h0 : ∀ p < 256, Rep B (r0.val[p]!) (G[p]!)) (k len c : ℕ) (hlen : 0 < len)
    (hs : 2 * len * c + 2 * len ≤ 256) (hk : k + c < 128)
    (zeta : I16) (hz : zeta = ZETAS.val[k + c]!) (lenu : Usize) (hl : lenu.val = len)
    (iter : core.ops.range.Range Usize) (r : MlkemPoly)
    (he : iter.end.val = 2 * len * c + len) (hj : 2 * len * c ≤ iter.start.val) (hj' : iter.start.val ≤ 2 * len * c + len)
    (hinv : FwdInv r0 G B k len (2 * len * c) iter.start.val r) :
    mlkem_ntt_loop0_loop0_loop0 iter r lenu zeta ⦃ r' =>
      FwdInv r0 G B k len (2 * len * c) (2 * len * c + len) r' ⦄ := by
  have hzb : |zeta.val| ≤ 1659 := by rw [hz]; exact zetas_bound _ hk
  unfold mlkem_ntt_loop0_loop0_loop0
  apply range_loop' (2 * len * c + len) (fun j r => 2 * len * c ≤ j ∧ FwdInv r0 G B k len (2 * len * c) j r)
    (fun r' => FwdInv r0 G B k len (2 * len * c) (2 * len * c + len) r') _ _ iter r he hj' ⟨hj, hinv⟩
  intro it r he hle ⟨hsj, hinv⟩
  unfold mlkem_ntt_loop0_loop0_loop0.body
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
    have : it.start.val = 2 * len * c + len := by omega
    rw [this] at hinv
    exact hinv

/-- `nttLayer`'s output, by its closed form. -/
theorem nttCf_eq (G : Polynomial) (k len p m : ℕ) (hlen : 0 < len) (hp : p < 256) (hm : 2 * len * m = 256) :
    nttCf G k len p = (nttLayer G k len 0 hlen)[p]! := by
  rw [nttLayer_get0 len p hlen hp m hm, nttCf]

/-- One forward layer: its blocks' butterflies, from root index `k`. -/
theorem ntt_layer_spec (r0 : MlkemPoly) (G : Polynomial) (B : ℤ) (hB : 0 ≤ B) (hB' : grow B < 32768)
    (h0 : ∀ p < 256, Rep B (r0.val[p]!) (G[p]!)) (k len m : ℕ) (hlen : 0 < len) (hm : 2 * len * m = 256)
    (hk : k + m ≤ 128) (ku lenu : Usize) (hku : ku.val = k) (hl : lenu.val = len) :
    mlkem_ntt_loop0_loop0 r0 ku lenu 0#usize ⦃ res =>
      res.2.val = k + m ∧ ∀ p < 256, Rep (grow B) (res.1.val[p]!) ((nttLayer G k len 0 hlen)[p]!) ⦄ := by
  unfold mlkem_ntt_loop0_loop0
  apply loop.spec_decr_nat (fun x => 256 - x.2.2.val)
    (fun x => ∃ c, x.2.2.val = 2 * len * c ∧ c ≤ m ∧ x.2.1.val = k + c ∧
      FwdInv r0 G B k len (2 * len * c) (2 * len * c) x.1)
  · rintro ⟨r, kc, start⟩ ⟨c, hst, hcm, hkc, hinv⟩
    simp only at hst hkc hinv ⊢
    unfold mlkem_ntt_loop0_loop0.body
    split_ifs with hlt
    · have hlt' : start.val < 256 := by scalar_tac
      have hc : c < m := Nat.lt_of_mul_lt_mul_left (a := 2 * len) (by rw [hm, ← hst]; exact hlt')
      have hs2 : 2 * len * c + 2 * len ≤ 256 := by
        have : 2 * len * (c + 1) ≤ 2 * len * m := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this; omega
      step as ⟨zeta, hzeta⟩
      step as ⟨k1, hk1⟩
      step as ⟨e, he⟩
      step with ntt_inner_spec r0 G B hB hB' h0 k len c hlen hs2 (by omega) zeta
        (by rw [hzeta, ← hkc]; exact (getElem!_pos _ _ _).symm) lenu hl { start := start, «end» := e } r
        (by simp only; rw [he, hst, hl]) (by simp only; omega) (by simp only; omega)
        (by simp only; rw [hst]; exact hinv) as ⟨r1, hr1⟩
      step as ⟨w, hw⟩
      step as ⟨start1, hstart1⟩
      refine ⟨⟨c + 1, by rw [hstart1, hw, hst, hl]; ring, by omega, by rw [hk1, hkc]; ring, ?_⟩, ?_⟩
      · intro p hp
        obtain ⟨h1, h2⟩ := hr1 p hp
        rw [show 2 * len * (c + 1) = 2 * len * c + 2 * len by ring]
        exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
      · rw [hstart1, hw, hl]; omega
    · simp only [WP.spec_ok]
      have hcm' : c = m := by
        by_contra hc
        have : 2 * len * (c + 1) ≤ 2 * len * m := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this; simp at hlt; omega
      subst hcm'
      refine ⟨hkc, fun p hp => ?_⟩
      rw [← nttCf_eq G k len p c hlen hp hm]
      exact (hinv p hp).1 (by omega)
  · exact ⟨0, by simp, by omega, by rw [hku]; rfl, fun p hp => ⟨fun h => by omega, fun _ => rfl⟩⟩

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

theorem ntt_loop_spec (F : Polynomial) (r : MlkemPoly) (ku lenu : Usize) (l : ℕ) (hl : l ≤ 7)
    (hk : ku.val = 2 ^ l) (hlen : lenu.val = 2 ^ (7 - l))
    (h : ∀ p < 256, Rep (nttBound l) (r.val[p]!) ((nttUpTo l F)[p]!)) :
    mlkem_ntt_loop0 r ku lenu ⦃ r' => ∀ p < 256, Rep 22327 (r'.val[p]!) ((NTT F)[p]!) ⦄ := by
  unfold mlkem_ntt_loop0
  apply loop.spec_decr_nat (fun x => x.2.2.val)
    (fun x => ∃ l ≤ 7, x.2.1.val = 2 ^ l ∧ x.2.2.val = 2 ^ (7 - l) ∧
      ∀ p < 256, Rep (nttBound l) (x.1.val[p]!) ((nttUpTo l F)[p]!))
  · rintro ⟨r, ku, lenu⟩ ⟨l, hl, hk, hlen, h⟩
    simp only at hk hlen h ⊢
    unfold mlkem_ntt_loop0.body
    split_ifs with hge
    · have hl7 : l < 7 := by
        by_contra hl7
        have : l = 7 := by omega
        subst this; simp at hlen; scalar_tac
      obtain ⟨hB, hB'⟩ := nttBound_ok l hl7
      step with ntt_layer_spec r (nttUpTo l F) (nttBound l) hB hB' h (2 ^ l) (2 ^ (7 - l)) (2 ^ l)
        (Nat.two_pow_pos _) (by interval_cases l <;> decide) (by interval_cases l <;> decide)
        ku lenu hk hlen as ⟨r1, k1, hk1, hr1⟩
      step as ⟨len1, hlen1⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      refine ⟨⟨l + 1, by omega, by rw [hk1]; ring, ?_, hr1⟩, ?_⟩
      · rw [hlen1, hlen]; interval_cases l <;> decide
      · rw [hlen1, hlen]; interval_cases l <;> decide
    · have : l = 7 := by
        by_contra hl7
        have : 2 ≤ 2 ^ (7 - l) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (7 - l) := Nat.pow_le_pow_right (by norm_num) (by omega)
        scalar_tac
      subst this
      simp only [WP.spec_ok]
      intro p hp
      rw [← nttUpTo_seven, ← nttBound_seven]
      exact h p hp
  · exact ⟨l, hl, hk, hlen, h⟩

/-- `mlkem_ntt` is FIPS 203's `NTT`, of coefficients below `2 ^ 13` in magnitude. -/
theorem mlkem_ntt_spec (a : MlkemPoly) (F : Polynomial) (h : Holds (-8191) 8191 256 a.val F) :
    mlkem_ntt a ⦃ r => Holds (-22327) 22327 256 r.val (NTT F) ⦄ := by
  unfold mlkem_ntt
  apply WP.spec_mono (ntt_loop_spec F a 1#usize 128#usize 0 (by omega) rfl rfl fun p hp =>
    ⟨abs_le.mpr ⟨(h p hp).1, (h p hp).2.1⟩, (h p hp).2.2⟩)
  intro r hr p hp
  obtain ⟨hb, hv⟩ := hr p hp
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

/-- One block's inverse butterflies, from `j0` to the block's middle. -/
theorem intt_inner_spec (r0 : MlkemPoly) (s : Zq) (G : Polynomial)
    (h0 : ∀ p < 256, Rep 3328 (r0.val[p]!) (s * G[p]!)) (k len c : ℕ) (hlen : 0 < len)
    (hs : 2 * len * c + 2 * len ≤ 256) (hck : c ≤ k) (hk : k < 128)
    (zeta : I16) (hz : zeta = ZETAS.val[k - c]!) (lenu : Usize) (hl : lenu.val = len)
    (iter : core.ops.range.Range Usize) (r : MlkemPoly)
    (he : iter.end.val = 2 * len * c + len) (hj : 2 * len * c ≤ iter.start.val) (hj' : iter.start.val ≤ 2 * len * c + len)
    (hinv : InvInv r0 s G k len (2 * len * c) iter.start.val r) :
    mlkem_intt_loop1_loop0_loop0 iter r lenu zeta ⦃ r' =>
      InvInv r0 s G k len (2 * len * c) (2 * len * c + len) r' ⦄ := by
  have hzb : |zeta.val| ≤ 1659 := by rw [hz]; exact zetas_bound _ (by omega)
  unfold mlkem_intt_loop1_loop0_loop0
  apply range_loop' (2 * len * c + len) (fun j r => 2 * len * c ≤ j ∧ InvInv r0 s G k len (2 * len * c) j r)
    (fun r' => InvInv r0 s G k len (2 * len * c) (2 * len * c + len) r') _ _ iter r he hj' ⟨hj, hinv⟩
  intro it r he hle ⟨hsj, hinv⟩
  unfold mlkem_intt_loop1_loop0_loop0.body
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
    have : it.start.val = 2 * len * c + len := by omega
    rw [this] at hinv
    exact hinv

theorem invCf_eq (G : Polynomial) (k len p m : ℕ) (hlen : 0 < len) (hp : p < 256) (hm : 2 * len * m = 256) :
    invCf G k len p = (invNttLayer G k len 0 hlen)[p]! := by
  rw [invNttLayer_get0 len p hlen hp m hm, invCf]

/-- One inverse layer: its blocks' butterflies, from root index `k` down. -/
theorem intt_layer_spec (r0 : MlkemPoly) (s : Zq) (G : Polynomial)
    (h0 : ∀ p < 256, Rep 3328 (r0.val[p]!) (s * G[p]!)) (k len m : ℕ) (hlen : 0 < len) (hm : 2 * len * m = 256)
    (hk : m ≤ k) (hk' : k < 128) (ku lenu : Usize) (hku : ku.val = k) (hl : lenu.val = len) :
    mlkem_intt_loop1_loop0 r0 ku lenu 0#usize ⦃ res =>
      res.2.val = k - m ∧ ∀ p < 256, Rep 3328 (res.1.val[p]!) (s * (invNttLayer G k len 0 hlen)[p]!) ⦄ := by
  unfold mlkem_intt_loop1_loop0
  apply loop.spec_decr_nat (fun x => 256 - x.2.2.val)
    (fun x => ∃ c, x.2.2.val = 2 * len * c ∧ c ≤ m ∧ x.2.1.val = k - c ∧
      InvInv r0 s G k len (2 * len * c) (2 * len * c) x.1)
  · rintro ⟨r, kc, start⟩ ⟨c, hst, hcm, hkc, hinv⟩
    simp only at hst hkc hinv ⊢
    unfold mlkem_intt_loop1_loop0.body
    split_ifs with hlt
    · have hlt' : start.val < 256 := by scalar_tac
      have hc : c < m := Nat.lt_of_mul_lt_mul_left (a := 2 * len) (by rw [hm, ← hst]; exact hlt')
      have hs2 : 2 * len * c + 2 * len ≤ 256 := by
        have : 2 * len * (c + 1) ≤ 2 * len * m := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this; omega
      step as ⟨zeta, hzeta⟩
      step as ⟨k1, hk1⟩
      step as ⟨e, he⟩
      step with intt_inner_spec r0 s G h0 k len c hlen hs2 (by omega) hk' zeta
        (by rw [hzeta, ← hkc]; exact (getElem!_pos _ _ _).symm) lenu hl { start := start, «end» := e } r
        (by simp only; rw [he, hst, hl]) (by simp only; omega) (by simp only; omega)
        (by simp only; rw [hst]; exact hinv) as ⟨r1, hr1⟩
      step as ⟨w, hw⟩
      step as ⟨start1, hstart1⟩
      refine ⟨⟨c + 1, by rw [hstart1, hw, hst, hl]; ring, by omega, by rw [hk1, hkc]; omega, ?_⟩, ?_⟩
      · intro p hp
        obtain ⟨h1, h2⟩ := hr1 p hp
        rw [show 2 * len * (c + 1) = 2 * len * c + 2 * len by ring]
        exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
      · rw [hstart1, hw, hl]; omega
    · simp only [WP.spec_ok]
      have hcm' : c = m := by
        by_contra hc
        have : 2 * len * (c + 1) ≤ 2 * len * m := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_add] at this; simp at hlt; omega
      subst hcm'
      refine ⟨hkc, fun p hp => ?_⟩
      rw [← invCf_eq G k len p c hlen hp hm]
      exact (hinv p hp).1 (by omega)
  · exact ⟨0, by simp, by omega, by rw [hku]; rfl, fun p hp => ⟨fun h => by omega, fun _ => rfl⟩⟩

/-! ## The inverse NTT -/

/-- The first `l` of the inverse NTT's layers. -/
def invNttUpTo : ℕ → Polynomial → Polynomial
  | 0, f => f
  | l + 1, f => invNttLayer (invNttUpTo l f) (2 ^ (7 - l) - 1) (2 ^ (l + 1)) 0 (Nat.two_pow_pos _)

theorem invNttUpTo_seven (f : Polynomial) : invNttUpTo 7 f = invNtt f := rfl

theorem intt_loop_spec (s : Zq) (G : Polynomial) (r : MlkemPoly) (ku lenu : Usize) (l : ℕ) (hl : l ≤ 7)
    (hk : ku.val = 2 ^ (7 - l) - 1) (hlen : lenu.val = 2 ^ (l + 1))
    (h : ∀ p < 256, Rep 3328 (r.val[p]!) (s * (invNttUpTo l G)[p]!)) :
    mlkem_intt_loop1 r ku lenu ⦃ r' => ∀ p < 256, Rep 3328 (r'.val[p]!) (s * (invNtt G)[p]!) ⦄ := by
  unfold mlkem_intt_loop1
  apply loop.spec_decr_nat (fun x => 256 - x.2.2.val)
    (fun x => ∃ l ≤ 7, x.2.1.val = 2 ^ (7 - l) - 1 ∧ x.2.2.val = 2 ^ (l + 1) ∧
      ∀ p < 256, Rep 3328 (x.1.val[p]!) (s * (invNttUpTo l G)[p]!))
  · rintro ⟨r, ku, lenu⟩ ⟨l, hl, hk, hlen, h⟩
    simp only at hk hlen h ⊢
    unfold mlkem_intt_loop1.body
    split_ifs with hle
    · have hl7 : l < 7 := by
        by_contra hl7
        have : l = 7 := by omega
        subst this; simp at hlen; scalar_tac
      step with intt_layer_spec r s (invNttUpTo l G) h (2 ^ (7 - l) - 1) (2 ^ (l + 1)) (2 ^ (6 - l))
        (Nat.two_pow_pos _) (by interval_cases l <;> decide) (by interval_cases l <;> decide)
        (by interval_cases l <;> decide) ku lenu hk hlen as ⟨r1, k1, hk1, hr1⟩
      step as ⟨len1, hlen1⟩
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      have hlen1' : len1.val = 2 ^ (l + 2) := by
        rw [hlen1, hlen, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
        · ring
        · have : 2 ^ (l + 1) * 2 ^ 1 ≤ 256 := by interval_cases l <;> decide
          scalar_tac
      refine ⟨⟨l + 1, by omega, by rw [hk1]; interval_cases l <;> decide, hlen1', hr1⟩, ?_⟩
      rw [hlen1', hlen]; interval_cases l <;> decide
    · have : l = 7 := by
        by_contra hl7
        have : 2 ^ (l + 1) ≤ 128 := by
          calc 2 ^ (l + 1) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ = 128 := rfl
        scalar_tac
      subst this
      simp only [WP.spec_ok]
      intro p hp
      rw [← invNttUpTo_seven]
      exact h p hp
  · exact ⟨l, hl, hk, hlen, h⟩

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
  unfold mlkem_intt mlkem_intt_loop0
  simp only [lift, Array.to_slice_mut, core.slice.Slice.iter_mut, bind_ok]
  apply WP.spec_bind (iter.IterMut.loop_updateBody.spec (fun x => fqmul x mlkem_intt.F)
    (fun _ x y => -3328 ≤ y.val ∧ y.val ≤ 3328 ∧ (65536 : Zq) * (y.val : Zq) = (x.val : Zq) * (mlkem_intt.F.val : Zq))
    mlkem_intt_loop0.body ⟨Array.to_slice a, 0⟩ rfl (fun j _ => fqmul_spec _ _ hF))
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
  apply WP.spec_bind (intt_loop_spec 3303 G _ 127#usize 2#usize 0 (by omega) rfl rfl hpre)
  intro r hr
  simp only [WP.spec_ok]
  intro p hp
  obtain ⟨hb, hv⟩ := hr p hp
  refine ⟨(abs_le.mp hb).1, (abs_le.mp hb).2, ?_⟩
  rw [hv, invNtt_eq_ntt_inv, Polynomial.getElem!_mul, mul_comm]

end rind.x86_64.MlKemPortable
