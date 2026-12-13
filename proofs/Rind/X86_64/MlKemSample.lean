module
public import Rind.X86_64.MlKemEncrypt
public import Rind.X86_64.Sha3
public import Rind.X86_64.MlKemTail
-- BEGIN x86_64
public import Rind.X86_64.MlKemSample8x
-- END x86_64
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-!
# ML-KEM's matrix sampling on x86_64

`sample_ntt` over the four-way SHAKE128 (`shake128x4_squeeze_spec`), the
sponge (`squeezing_squeeze_spec`), and s2n-bignum's rejection sampling
(`poly_rej_spec`) writes each polynomial of a `k` by `k` matrix as SHAKE128's
first 256 candidates below `q` on its input (`Sampled`), which
`sampleNTT_sampled` shows is FIPS 203's `SampleNTT`, for each rank.
`sample_transposed_spec` states `Coeffs::sample`
for each set's transposed matrix, and `decoded_new_spec` `Decoded::new`,
whose result `kpke_encrypt_fips` takes. Each returns FIPS 203's result when
`SampleNTT` finishes on every matrix input (`Halts`), and diverges without
failing or panicking otherwise.
-/

namespace rind.x86_64

namespace MlKemSample

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemTail
open MlKemRoutines (rejOut)
open MlKemCbd (try_from_mut_spec unwrap_mut_spec)
open low.generic.mlkem (MlkemPoly)

/-! ## s2n-bignum's rejection sampling keeps `accepted`'s candidates -/

theorem leNat_cons3 (b0 b1 b2 : U8) (rest : List U8) :
    leNat (b0 :: b1 :: b2 :: rest) = b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest := by
  simp only [leNat, List.map_cons, Nat.ofDigits_cons]
  ring

theorem wordsOfNum_add2 (n x : ℕ) :
    wordsOfNum 12 (n + 2) x = x % 4096 :: x / 4096 % 4096 :: wordsOfNum 12 n (x / 16777216) := by
  unfold wordsOfNum
  rw [List.range_succ_eq_map, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Function.comp_def, List.cons.injEq]
  refine ⟨by norm_num, by norm_num, List.map_congr_left fun i _ => ?_⟩
  rw [show 12 * (i + 1 + 1) = 24 + 12 * i by ring, pow_add, ← Nat.div_div_eq_div_mul]
  norm_num

/-- The 12-bit words of whole three-byte groups that are below `q` are
`accepted`'s. -/
theorem filter_words (T : ℕ) : ∀ (l : List U8), l.length = 3 * T →
    (wordsOfNum 12 (2 * T) (leNat l)).filter (· < 3329) = accepted (bv l) := by
  induction T with
  | zero =>
    intro l hl
    have : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    subst this
    simp [wordsOfNum, accepted, bv]
  | succ T ih =>
    intro l hl
    match l, hl with
    | b0 :: b1 :: b2 :: rest, hl =>
      have hr : rest.length = 3 * T := by simp at hl; omega
      have h0 : b0.val < 256 := b0.hBounds
      have h1 : b1.val < 256 := b1.hBounds
      have h2 : b2.val < 256 := b2.hBounds
      rw [show 2 * (T + 1) = 2 * T + 2 by ring, wordsOfNum_add2, leNat_cons3,
        show (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest) % 4096 =
          b0.val + 256 * (b1.val % 16) by omega,
        show (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest) / 4096 % 4096 =
          b1.val / 16 + 16 * b2.val by omega,
        show (b0.val + 256 * b1.val + 65536 * b2.val + 16777216 * leNat rest) / 16777216 = leNat rest by omega,
        List.filter_cons, List.filter_cons, ih rest hr]
      simp only [bv, List.map_cons, accepted, keep, Byte.val, UScalar.bv_toNat, q]
      split_ifs <;> simp_all

/-- What `mlkem_rej_uniform_vartime` keeps of a whole number of three-byte
groups is their first 256 candidates below `q`. -/
theorem rejOut_eq (l : List U8) (hl : l.length % 3 = 0) : rejOut l = (accepted (bv l)).take 256 := by
  unfold rejOut
  rw [show 2 * l.length / 3 = 2 * (l.length / 3) by omega, filter_words _ l (by omega)]

/-! ## `sample_from`, `sample_into`, and `sample_poly_ntt_4x` -/


/-- `sample_from` writes SHAKE128's first 256 candidates on `M`, from
`samples`, its first three blocks, then from `sponge`, which continues after
them. -/
theorem sample_from_spec (hv : Simd) (h : RunsSha3) (M : List Byte) (hH : Halts M)
    (samples : Std.Array U8 504#usize) (hsm : bv samples.val = shake128 M 504)
    (sponge : mid.sha3.SqueezingSponge 168#usize) (hs : Squeezing sponge shakePad M 3)
    (output : MlkemPoly) :
    mid.mlkem.sample_ntt.sample_from samples sponge output ⦃ r => Sampled M r.2.val ⦄ := by
  obtain ⟨T, hT⟩ := hH
  unfold mid.mlkem.sample_ntt.sample_from
  step as ⟨s, hsv⟩
  have hsl : s.val.length = 504 := by simp [hsv]
  have hrej : rejOut s.val = (acc M 504).take 256 := by
    rw [rejOut_eq _ (by rw [hsl]), hsv, Std.Array.val_to_slice, hsm]
  step with poly_rej_spec hv output s (by simp [Slice.length, hsl]) as ⟨i, out1, hi, hout1⟩
  rw [hrej] at hi hout1
  step as ⟨used, hused⟩
  have hlen : ((acc M 504).take 256).length = min 256 (acc M 504).length := by simp
  have hused' : used.val = i.val := by
    have : i.val ≤ 256 := by omega
    rw [hused, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have hfirst (k : ℕ) (hk : k < ((acc M 504).take 256).length) :
      (out1.val[k]!).val = (((acc M (3 * T))[k]! : ℕ) : ℤ) := by
    rw [hout1 k hk, take_getElem! _ _ _ (by omega), acc_agree M 504 (3 * T) k (by omega) (by omega)]
  unfold Sampled
  split
  · rename_i hu
    rw [N_eq] at hu
    have hu' : used.val < 256 := by scalar_tac
    have h504 : (acc M (168 * 3)).length = used.val := by
      rw [show 168 * 3 = 504 from rfl]; omega
    step as ⟨s1, back, hs1, hs1l, hback⟩
    have hs1l' : s1.length = 256 - used.val := by rw [hs1l]
    step with tail_case_spec h M T 3 sponge hs s1 (by rw [h504, hs1l']; omega) as ⟨sp2, s2, hl2, hv2⟩
    intro k hk
    rw [hback, sampled_getElem! M T hT k hk]
    by_cases hku : k < used.val
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ hku]
      exact hfirst k (by omega)
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [← Slice.length, hl2, hs1l']; omega,
        by simp; omega⟩, hv2 (k - used.val) (by rw [hs1l']; omega), h504,
        show used.val + (k - used.val) = k by omega]
  · rename_i hu
    rw [N_eq] at hu
    have hu' : ¬ used.val < 256 := by scalar_tac
    apply (WP.spec_ok _).2
    intro k hk
    rw [sampled_getElem! M T hT k hk]
    exact hfirst k (by omega)

/-- `sample_from` without a termination hypothesis: it never fails, and if it
returns, `SampleNTT` finishes on `M`. -/
theorem sample_from_dspec (hv : Simd) (h : RunsSha3) (M : List Byte)
    (samples : Std.Array U8 504#usize) (hsm : bv samples.val = shake128 M 504)
    (sponge : mid.sha3.SqueezingSponge 168#usize) (hs : Squeezing sponge shakePad M 3)
    (output : MlkemPoly) :
    mid.mlkem.sample_ntt.sample_from samples sponge output ⦃ _ => Halts M ⦄div := by
  unfold mid.mlkem.sample_ntt.sample_from
  step as ⟨s, hsv⟩
  have hsl : s.val.length = 504 := by simp [hsv]
  have hrej : rejOut s.val = (acc M 504).take 256 := by
    rw [rejOut_eq _ (by rw [hsl]), hsv, Std.Array.val_to_slice, hsm]
  step with poly_rej_spec hv output s (by simp [Slice.length, hsl]) as ⟨i, out1, hi, _⟩
  rw [hrej] at hi
  step as ⟨used, hused⟩
  have hlen : ((acc M 504).take 256).length = min 256 (acc M 504).length := by simp
  have hused' : used.val = i.val := by
    have : i.val ≤ 256 := by omega
    rw [hused, UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  split
  · rename_i hu
    rw [N_eq] at hu
    have hu' : used.val < 256 := by scalar_tac
    have h504 : (acc M (168 * 3)).length = used.val := by
      rw [show 168 * 3 = 504 from rfl]; omega
    step as ⟨s1, back, _, hs1l, _⟩
    have hs1l' : s1.length = 256 - used.val := by rw [hs1l]
    step with tail_case_dspec h M 3 sponge hs s1 as ⟨sp2, s2, _, T, hT⟩
    apply (WP.dspec_ok _).2
    exact ⟨T, by rw [h504, hs1l'] at hT; omega⟩
  · rename_i hu
    rw [N_eq] at hu
    have hu' : ¬ used.val < 256 := by scalar_tac
    apply (WP.dspec_ok _).2
    exact ⟨168, by rw [show 3 * 168 = 504 from rfl]; omega⟩

/-- `sample_into` writes SHAKE128's first 256 candidates on `M`, from a
sponge that has absorbed it. -/
theorem sample_into_spec (hv : Simd) (h : RunsSha3) (M : List Byte) (hH : Halts M)
    (sponge : mid.sha3.SqueezingSponge 168#usize) (hs : Squeezing sponge shakePad M 0)
    (output : MlkemPoly) :
    mid.mlkem.sample_ntt.sample_into sponge output ⦃ r => Sampled M r.val ⦄ := by
  unfold mid.mlkem.sample_ntt.sample_into
  step with Std.Array.to_slice_mut_spec as ⟨s, back, hsv, hback⟩
  have hsl : s.length = 504 := by
    show s.val.length = 504
    rw [hsv]
    exact (Std.Array.repeat 504#usize 0#u8).property
  step with squeezing_squeeze_spec h (R := 168#usize) (by decide) sponge shakePad M 0 hs s
    as ⟨sp1, s1, hl1, hout1, hsq1⟩
  have hbv : (back s1).val = s1.val := by
    rw [hback, Std.Array.from_slice_val _ _ (by rw [← Slice.length, hl1, hsl]; rfl)]
  rw [hsl] at hsq1
  step with sample_from_spec hv h M hH (back s1) (by rw [hbv, hout1, hsl]; rfl) sp1 hsq1 output
    as ⟨sp2, out2, hv⟩
  exact hv

/-- `sample_into` without a termination hypothesis: it never fails, and if it
returns, `SampleNTT` finishes on `M`. -/
theorem sample_into_dspec (hv : Simd) (h : RunsSha3) (M : List Byte)
    (sponge : mid.sha3.SqueezingSponge 168#usize) (hs : Squeezing sponge shakePad M 0)
    (output : MlkemPoly) :
    mid.mlkem.sample_ntt.sample_into sponge output ⦃ _ => Halts M ⦄div := by
  unfold mid.mlkem.sample_ntt.sample_into
  step with Std.Array.to_slice_mut_spec as ⟨s, back, hsv, hback⟩
  have hsl : s.length = 504 := by
    show s.val.length = 504
    rw [hsv]
    exact (Std.Array.repeat 504#usize 0#u8).property
  step with squeezing_squeeze_spec h (R := 168#usize) (by decide) sponge shakePad M 0 hs s
    as ⟨sp1, s1, hl1, hout1, hsq1⟩
  have hbv : (back s1).val = s1.val := by
    rw [hback, Std.Array.from_slice_val _ _ (by rw [← Slice.length, hl1, hsl]; rfl)]
  rw [hsl] at hsq1
  step with sample_from_dspec hv h M (back s1) (by rw [hbv, hout1, hsl]; rfl) sp1 hsq1 output as ⟨_, _, hH⟩
  exact (WP.dspec_ok _).2 hH

/-- `sample_poly_ntt_4x` writes SHAKE128's first 256 candidates on each of
its four inputs. -/
theorem sample_poly_ntt_4x_spec (hv : Simd) (h : RunsSha3) (M : ℕ → List Byte) (hH : ∀ j < 4, Halts (M j))
    (inputs : Std.Array (Std.Array U8 40#usize) 4#usize) (hin : Shake128Inputs inputs M)
    (outputs : Std.Array MlkemPoly 4#usize) :
    mid.mlkem.sample_ntt.sample_poly_ntt_4x inputs outputs ⦃ r =>
      ∀ j < 4, Sampled (M j) (r.val[j]!).val ⦄ := by
  unfold mid.mlkem.sample_ntt.sample_poly_ntt_4x
  step with shake128x4_new_spec h M inputs hin as ⟨x, hx⟩
  step with shake128x4_squeeze_spec h x M hx as ⟨sp, smp, hsq⟩
  unfold mid.mlkem.sample_ntt.sample_poly_ntt_4x_loop
  apply WP.spec_mono (range_loop' 4 (fun i (s : Std.Array MlkemPoly 4#usize ×
      Std.Array (mid.sha3.SqueezingSponge 168#usize) 4#usize) =>
      (∀ j < i, Sampled (M j) (s.1.val[j]!).val) ∧ ∀ j, i ≤ j → j < 4 → Squeezing (s.2.val[j]!) shakePad (M j) 3)
    (fun r => ∀ j < 4, Sampled (M j) (r.val[j]!).val) _ ?_ { start := 0#usize, «end» := 4#usize } (outputs, sp) (by simp) (by simp)
    ⟨fun j hj => absurd hj (by simp), fun j _ hj => (hsq j hj).2⟩)
  · intro r hr; exact hr
  · rintro it ⟨outs, sps⟩ he hs ⟨hdone, hsps⟩
    simp only at hdone hsps ⊢
    unfold mid.mlkem.sample_ntt.sample_poly_ntt_4x_loop.body
    step as ⟨o, it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have ht : it.start.val < 4 := by omega
      step as ⟨a, ha⟩
      step as ⟨ss, back, hss, hback⟩
      step as ⟨a1, back1, ha1, hback1⟩
      have hsm : bv a.val = shake128 (M it.start.val) 504 := by
        rw [ha, ← getElem!_pos smp.val it.start.val (by simp; omega)]
        exact (hsq _ ht).1
      have hss' : Squeezing ss shakePad (M it.start.val) 3 := by
        rw [hss, ← getElem!_pos sps.val it.start.val (by simp; omega)]
        exact hsps _ le_rfl ht
      step with sample_from_spec hv h (M it.start.val) (hH _ ht) a hsm ss hss' a1
        as ⟨ss1, a2, hv⟩
      refine ⟨by rw [he1]; exact he, hst, ht, ?_, ?_⟩
      · intro j hj
        rw [hback1, hst] at *
        rw [Std.Array.set_val_eq]
        by_cases hji : j = it.start.val
        · subst hji
          rw [getElem!_set_self _ _ _ (by simp; omega)]
          exact hv
        · rw [getElem!_set_ne _ _ _ _ (Ne.symm hji)]
          exact hdone j (by omega)
      · intro j hj hj4
        rw [hback, Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
        exact hsps j (by omega) hj4
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      have : it.start.val = 4 := by omega
      rw [this] at hdone
      exact hdone

/-- `sample_poly_ntt_4x` without a termination hypothesis: it never fails, and
if it returns, `SampleNTT` finishes on each of its four inputs. -/
theorem sample_poly_ntt_4x_dspec (hv : Simd) (h : RunsSha3) (M : ℕ → List Byte)
    (inputs : Std.Array (Std.Array U8 40#usize) 4#usize) (hin : Shake128Inputs inputs M)
    (outputs : Std.Array MlkemPoly 4#usize) :
    mid.mlkem.sample_ntt.sample_poly_ntt_4x inputs outputs ⦃ _ => ∀ j < 4, Halts (M j) ⦄div := by
  unfold mid.mlkem.sample_ntt.sample_poly_ntt_4x
  step with shake128x4_new_spec h M inputs hin as ⟨x, hx⟩
  step with shake128x4_squeeze_spec h x M hx as ⟨sp, smp, hsq⟩
  unfold mid.mlkem.sample_ntt.sample_poly_ntt_4x_loop
  refine range_loop_dspec 4 (fun i (s : Std.Array MlkemPoly 4#usize ×
      Std.Array (mid.sha3.SqueezingSponge 168#usize) 4#usize) =>
      (∀ j < i, Halts (M j)) ∧ ∀ j, i ≤ j → j < 4 → Squeezing (s.2.val[j]!) shakePad (M j) 3)
    (fun _ => ∀ j < 4, Halts (M j)) _ ?_ { start := 0#usize, «end» := 4#usize } (outputs, sp) (by simp) (by simp)
    ⟨fun j hj => absurd hj (by simp), fun j _ hj => (hsq j hj).2⟩
  rintro it ⟨outs, sps⟩ he hs ⟨hdone, hsps⟩
  simp only at hdone hsps ⊢
  unfold mid.mlkem.sample_ntt.sample_poly_ntt_4x_loop.body
  step as ⟨o, it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only
    have ht : it.start.val < 4 := by omega
    step as ⟨a, ha⟩
    step as ⟨ss, back, hss, hback⟩
    step as ⟨a1, back1, ha1, hback1⟩
    have hsm : bv a.val = shake128 (M it.start.val) 504 := by
      rw [ha, ← getElem!_pos smp.val it.start.val (by simp; omega)]
      exact (hsq _ ht).1
    have hss' : Squeezing ss shakePad (M it.start.val) 3 := by
      rw [hss, ← getElem!_pos sps.val it.start.val (by simp; omega)]
      exact hsps _ le_rfl ht
    step with sample_from_dspec hv h (M it.start.val) a hsm ss hss' a1 as ⟨ss1, a2, hHi⟩
    apply (WP.dspec_ok _).2; dsimp only
    refine ⟨by rw [he1]; exact he, hst, ht, fun j hj => ?_, fun j hj hj4 => ?_⟩
    · by_cases hji : j = it.start.val
      · subst hji; exact hHi
      · exact hdone j (by omega)
    · rw [hback, Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
      exact hsps j (by omega) hj4
  · obtain ⟨rfl, _⟩ := ho
    apply (WP.dspec_ok _).2
    have : it.start.val = 4 := by omega
    rwa [this] at hdone

/-! ## `sample_ntt` -/


/-- The inputs `sample_ntt` builds for four polynomials from position `p0`. -/
def Inputs4 (rho : List Byte) (transposed : Bool) (k p0 n : ℕ) (inputs : Std.Array (Std.Array U8 40#usize) 4#usize) :
    Prop :=
  ∀ u < n, bv (inputs.val[u]!).val = matMsg rho transposed k (p0 + u) ++ shakePad :: List.replicate 5 0

/-- `sample_ntt`'s inner loop lays out four polynomials' inputs from
position `p0`. -/
theorem inputs_loop_spec (rho : Std.Array U8 32#usize) (transposed : Bool) (k : Usize)
    (hk : 0 < k.val ∧ k.val ≤ 4) (p0 : ℕ) (hp0 : p0 + 4 ≤ k.val * k.val)
    (iter : core.ops.range.Range Usize) (he : iter.end.val = 4) (hs : iter.start.val ≤ 4)
    (i j : U8) (hi : i.val = (p0 + iter.start.val) / k.val) (hj : j.val = (p0 + iter.start.val) % k.val)
    (inputs : Std.Array (Std.Array U8 40#usize) 4#usize)
    (hin : Inputs4 (bv rho.val) transposed k.val p0 iter.start.val inputs) :
    mid.mlkem.sample_ntt.sample_ntt_loop0_loop0 iter rho transposed k i j inputs ⦃ r =>
      r.1.val = (p0 + 4) / k.val ∧ r.2.1.val = (p0 + 4) % k.val ∧
        Inputs4 (bv rho.val) transposed k.val p0 4 r.2.2 ⦄ := by
  unfold mid.mlkem.sample_ntt.sample_ntt_loop0_loop0
  apply WP.spec_mono (range_loop 4 (fun t (s : U8 × U8 × Std.Array (Std.Array U8 40#usize) 4#usize) =>
    s.1.val = (p0 + t) / k.val ∧ s.2.1.val = (p0 + t) % k.val ∧
      Inputs4 (bv rho.val) transposed k.val p0 t s.2.2) _ ?_ iter (i, j, inputs) he hs ⟨hi, hj, hin⟩)
  · intro r hr; exact hr
  · rintro it ⟨i', j', ins⟩ he' hs' ⟨hi', hj', hin'⟩
    simp only at hi' hj' hin' ⊢
    unfold mid.mlkem.sample_ntt.sample_ntt_loop0_loop0.body
    step as ⟨o, it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step with shake_input_pos rho transposed k.val (p0 + it.start.val) i' j' hi' hj' as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step with next_index_spec k hk (p0 + it.start.val) (by omega) i' j' hi' hj' as ⟨i2, j2, hi2, hj2⟩
      refine ⟨by rw [he1]; exact he', hst, by omega, ?_, ?_, ?_⟩
      · rw [hi2, hst]; rfl
      · rw [hj2, hst]; rfl
      · intro u hu
        rw [ha1, Std.Array.set_val_eq]
        by_cases hu' : u = it.start.val
        · subst hu'
          rw [getElem!_set_self _ _ _ (by simp; omega)]
          exact ha
        · rw [getElem!_set_ne _ _ _ _ (Ne.symm hu')]
          exact hin' u (by omega)
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      have : it.start.val = 4 := by omega
      rw [this] at hi' hj' hin'
      exact ⟨hi', hj', hin'⟩


/-- `sample_ntt`'s loop state: `done` polynomials sampled, at the row and
column of the next. -/
def MatInv (rho : Std.Array U8 32#usize) (transposed : Bool) (k : Usize)
    (s : Slice Poly × U8 × U8 × Usize) : Prop :=
  s.1.length = k.val * k.val ∧ s.2.2.2.val ≤ k.val * k.val ∧ s.2.1.val = s.2.2.2.val / k.val ∧
    s.2.2.1.val = s.2.2.2.val % k.val ∧ MatSampled (bv rho.val) transposed k.val s.2.2.2.val s.1.val

/-- `sample_ntt`'s first loop samples four polynomials at a time while four
remain. -/
theorem batches_spec (hv : Simd) (h : RunsSha3) (rho : Std.Array U8 32#usize) (transposed : Bool) (k : Usize)
    (hk : 0 < k.val ∧ k.val ≤ 4)
    (hH : ∀ p < k.val * k.val, Halts (matMsg (bv rho.val) transposed k.val p))
    (out : Slice Poly) (i j : U8) (done : Usize) (hinv : MatInv rho transposed k (out, i, j, done)) :
    mid.mlkem.sample_ntt.sample_ntt_loop0 rho transposed out k i j done ⦃ r =>
      MatInv rho transposed k r ∧ k.val * k.val < r.2.2.2.val + 4 ⦄ := by
  unfold mid.mlkem.sample_ntt.sample_ntt_loop0
  apply loop.spec_decr_nat (fun x => k.val * k.val - x.2.2.2.val) (MatInv rho transposed k) _ _ _ ?_ hinv
  rintro ⟨o, i', j', d⟩ ⟨hl', hd', hi', hj', hs'⟩
  simp only at hl' hd' hi' hj' hs' ⊢
  unfold mid.mlkem.sample_ntt.sample_ntt_loop0.body
  have hK : k.val * k.val ≤ 16 := Nat.mul_le_mul hk.2 hk.2 |>.trans (by norm_num)
  step as ⟨i1, hi1⟩
  split
  · rename_i hle
    have hle' : d.val + 4 ≤ k.val * k.val := by
      have : i1.val ≤ o.length := by scalar_tac
      omega
    step with inputs_loop_spec rho transposed k hk d.val hle' { start := 0#usize, «end» := 4#usize }
      (by simp) (by simp) i' j' (by simpa using hi') (by simpa using hj') _
      (fun u hu => absurd hu (by simp)) as ⟨i3, j1, ins, hi3, hj1, hins⟩
    step as ⟨i4, hi4⟩
    step as ⟨s, back, hsv, hsl, hback⟩
    step with try_from_mut_spec 4#usize s (by rw [hsl]; scalar_tac) as ⟨r1, tback, hr1, htback⟩
    subst hr1
    step with unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨outs, uback, houts, huback⟩
    subst houts
    have hrl : (bv rho.val).length = 32 := by rw [bv_length]; exact rho.property
    step with sample_poly_ntt_4x_spec hv h (fun u => matMsg (bv rho.val) transposed k.val (d.val + u))
      (fun u hu => hH _ (by omega)) ins
      (fun u hu => ⟨by rw [matMsg_length, hrl], hins u hu⟩) _ as ⟨outs1, hv⟩
    have hval : (back (tback (uback outs1))).val = o.val.setSlice! d.val outs1.val := by
      rw [hback, Slice.setSlice!_val, huback, htback]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> try dsimp only
    · rw [hback, Slice.setSlice!_length]; exact hl'
    · omega
    · rw [hi3, hi4]
    · rw [hj1, hi4]
    · intro p hp
      rw [hval]
      by_cases hpd : p < d.val
      · rw [List.getElem!_setSlice!_prefix _ _ _ _ hpd]
        exact hs' p hpd
      · have hol : outs1.val.length = 4 := outs1.property
        rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by
          have : o.val.length = k.val * k.val := hl'
          omega⟩]
        have := hv (p - d.val) (by omega)
        rwa [show d.val + (p - d.val) = p by omega] at this
    · omega
  · rename_i hle
    apply (WP.spec_ok _).2
    exact ⟨⟨hl', hd', hi', hj', hs'⟩, by scalar_tac⟩

/-- `sample_ntt`'s second loop samples the polynomials left one at a time. -/
theorem singles_spec (hv : Simd) (h : RunsSha3) (rho : Std.Array U8 32#usize) (transposed : Bool) (k : Usize)
    (hk : 0 < k.val ∧ k.val ≤ 4)
    (hH : ∀ p < k.val * k.val, Halts (matMsg (bv rho.val) transposed k.val p))
    (out : Slice Poly) (i j : U8) (done : Usize) (hinv : MatInv rho transposed k (out, i, j, done)) :
    mid.mlkem.sample_ntt.sample_ntt_loop1 rho transposed out k i j done ⦃ r =>
      r.length = k.val * k.val ∧ MatSampled (bv rho.val) transposed k.val (k.val * k.val) r.val ⦄ := by
  unfold mid.mlkem.sample_ntt.sample_ntt_loop1
  apply loop.spec_decr_nat (fun x => k.val * k.val - x.2.2.2.val) (MatInv rho transposed k) _ _ _ ?_ hinv
  rintro ⟨o, i', j', d⟩ ⟨hl', hd', hi', hj', hs'⟩
  simp only at hl' hd' hi' hj' hs' ⊢
  unfold mid.mlkem.sample_ntt.sample_ntt_loop1.body
  have hK : k.val * k.val ≤ 16 := Nat.mul_le_mul hk.2 hk.2 |>.trans (by norm_num)
  dsimp only
  split
  · rename_i hlt
    have hlt' : d.val < k.val * k.val := by
      have : d.val < o.length := by scalar_tac
      omega
    step with shake_input_pos rho transposed k.val d.val i' j' hi' hj' as ⟨input, hin⟩
    step with next_index_spec k hk d.val hlt' i' j' hi' hj' as ⟨i2, j1, hi2, hj1⟩
    step with sponge_new_spec 168#usize (by decide) 31#u8 as ⟨sp, hsp⟩
    step as ⟨s, hsv, hsl⟩
    step with sponge_absorb_spec h (R := 168#usize) (by decide) sp [] hsp s as ⟨sp1, hsp1⟩
    step with sponge_finish_spec (R := 168#usize) (by decide) sp1 _ hsp1 as ⟨ss, hss⟩
    have hrl : (bv rho.val).length = 32 := by rw [bv_length]; exact rho.property
    have hm : [] ++ bv s.val = matMsg (bv rho.val) transposed k.val d.val := by
      rw [List.nil_append, hsv, Std.Array.val_to_slice]
      simp only [List.slice, List.drop_zero, Nat.sub_zero]
      have ht : bv (List.take 34 input.val) = (bv input.val).take 34 := by simp [bv, List.map_take]
      rw [ht, hin, List.take_append_of_le_length (by rw [matMsg_length, hrl]),
        List.take_of_length_le (by rw [matMsg_length, hrl])]
    rw [hm] at hss
    replace hss : Squeezing ss shakePad (matMsg (bv rho.val) transposed k.val d.val) 0 := hss
    step as ⟨a, back, ha, hback⟩
    step with sample_into_spec hv h _ (hH d.val hlt') ss hss a as ⟨a1, ha1⟩
    step as ⟨d1, hd1⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> try dsimp only
    · rw [hback, Slice.set_length]; exact hl'
    · omega
    · rw [hi2, hd1]
    · rw [hj1, hd1]
    · intro p hp
      rw [hback, Slice.set_val_eq]
      by_cases hpd : p = d.val
      · subst hpd
        rw [getElem!_set_self _ _ _ (by
          have : o.val.length = k.val * k.val := hl'
          omega)]
        exact ha1
      · rw [getElem!_set_ne _ _ _ _ (Ne.symm hpd)]
        exact hs' p (by omega)
    · omega
  · rename_i hlt
    apply (WP.spec_ok _).2
    have : d.val = k.val * k.val := by
      have : ¬ d.val < o.length := by scalar_tac
      have : o.val.length = k.val * k.val := hl'
      simp only [Slice.length] at *
      omega
    rw [this] at hs'
    exact ⟨hl', hs'⟩

/-- `sample_ntt`'s loop state without termination: `done` polynomials sampled,
each halting. -/
def MatInvHalts (rho : Std.Array U8 32#usize) (transposed : Bool) (k : Usize)
    (s : Slice Poly × U8 × U8 × Usize) : Prop :=
  s.1.length = k.val * k.val ∧ s.2.2.2.val ≤ k.val * k.val ∧ s.2.1.val = s.2.2.2.val / k.val ∧
    s.2.2.1.val = s.2.2.2.val % k.val ∧ ∀ p < s.2.2.2.val, Halts (matMsg (bv rho.val) transposed k.val p)

/-- `sample_ntt`'s first loop without a termination hypothesis. -/
theorem batches_dspec (hv : Simd) (h : RunsSha3) (rho : Std.Array U8 32#usize) (transposed : Bool) (k : Usize)
    (hk : 0 < k.val ∧ k.val ≤ 4) (out : Slice Poly) (i j : U8) (done : Usize)
    (hinv : MatInvHalts rho transposed k (out, i, j, done)) :
    mid.mlkem.sample_ntt.sample_ntt_loop0 rho transposed out k i j done ⦃ r =>
      MatInvHalts rho transposed k r ∧ k.val * k.val < r.2.2.2.val + 4 ⦄div := by
  unfold mid.mlkem.sample_ntt.sample_ntt_loop0
  refine loop_dspec (MatInvHalts rho transposed k)
    (fun r => MatInvHalts rho transposed k r ∧ k.val * k.val < r.2.2.2.val + 4) _ ?_ (out, i, j, done) hinv
  rintro ⟨o, i', j', d⟩ ⟨hl', hd', hi', hj', hs'⟩
  simp only at hl' hd' hi' hj' hs' ⊢
  unfold mid.mlkem.sample_ntt.sample_ntt_loop0.body
  have hK : k.val * k.val ≤ 16 := Nat.mul_le_mul hk.2 hk.2 |>.trans (by norm_num)
  step as ⟨i1, hi1⟩
  split
  · rename_i hle
    have hle' : d.val + 4 ≤ k.val * k.val := by
      have : i1.val ≤ o.length := by scalar_tac
      omega
    step with inputs_loop_spec rho transposed k hk d.val hle' { start := 0#usize, «end» := 4#usize }
      (by simp) (by simp) i' j' (by simpa using hi') (by simpa using hj') _
      (fun u hu => absurd hu (by simp)) as ⟨i3, j1, ins, hi3, hj1, hins⟩
    step as ⟨i4, hi4⟩
    step as ⟨s, back, _, hsl, hback⟩
    step with try_from_mut_spec 4#usize s (by rw [hsl]; scalar_tac) as ⟨r1, tback, hr1, _⟩
    subst hr1
    step with unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨outs, uback, houts, _⟩
    subst houts
    have hrl : (bv rho.val).length = 32 := by rw [bv_length]; exact rho.property
    step with sample_poly_ntt_4x_dspec hv h (fun u => matMsg (bv rho.val) transposed k.val (d.val + u))
      ins (fun u hu => ⟨by rw [matMsg_length, hrl], hins u hu⟩) _ as ⟨outs1, hv4⟩
    apply (WP.dspec_ok _).2; dsimp only [MatInvHalts]
    refine ⟨by rw [hback, Slice.setSlice!_length]; exact hl', by omega, by rw [hi3, hi4], by rw [hj1, hi4],
      fun p hp => ?_⟩
    by_cases hpd : p < d.val
    · exact hs' p hpd
    · have := hv4 (p - d.val) (by omega)
      rwa [show d.val + (p - d.val) = p by omega] at this
  · rename_i hle
    apply (WP.dspec_ok _).2; dsimp only [MatInvHalts]
    exact ⟨⟨hl', hd', hi', hj', hs'⟩, by scalar_tac⟩

/-- `sample_ntt`'s second loop without a termination hypothesis. -/
theorem singles_dspec (hv : Simd) (h : RunsSha3) (rho : Std.Array U8 32#usize) (transposed : Bool) (k : Usize)
    (hk : 0 < k.val ∧ k.val ≤ 4) (out : Slice Poly) (i j : U8) (done : Usize)
    (hinv : MatInvHalts rho transposed k (out, i, j, done)) :
    mid.mlkem.sample_ntt.sample_ntt_loop1 rho transposed out k i j done ⦃ r =>
      r.length = k.val * k.val ∧ ∀ p < k.val * k.val, Halts (matMsg (bv rho.val) transposed k.val p) ⦄div := by
  unfold mid.mlkem.sample_ntt.sample_ntt_loop1
  refine loop_dspec (MatInvHalts rho transposed k)
    (fun (r : Slice Poly) => r.length = k.val * k.val ∧ ∀ p < k.val * k.val, Halts (matMsg (bv rho.val) transposed k.val p)) _ ?_
    (out, i, j, done) hinv
  rintro ⟨o, i', j', d⟩ ⟨hl', hd', hi', hj', hs'⟩
  simp only at hl' hd' hi' hj' hs' ⊢
  unfold mid.mlkem.sample_ntt.sample_ntt_loop1.body
  have hK : k.val * k.val ≤ 16 := Nat.mul_le_mul hk.2 hk.2 |>.trans (by norm_num)
  dsimp only
  split
  · rename_i hlt
    have hlt' : d.val < k.val * k.val := by
      have : d.val < o.length := by scalar_tac
      omega
    step with shake_input_pos rho transposed k.val d.val i' j' hi' hj' as ⟨input, hin⟩
    step with next_index_spec k hk d.val hlt' i' j' hi' hj' as ⟨i2, j1, hi2, hj1⟩
    step with sponge_new_spec 168#usize (by decide) 31#u8 as ⟨sp, hsp⟩
    step as ⟨s, hsv, hsl⟩
    step with sponge_absorb_spec h (R := 168#usize) (by decide) sp [] hsp s as ⟨sp1, hsp1⟩
    step with sponge_finish_spec (R := 168#usize) (by decide) sp1 _ hsp1 as ⟨ss, hss⟩
    have hrl : (bv rho.val).length = 32 := by rw [bv_length]; exact rho.property
    have hm : [] ++ bv s.val = matMsg (bv rho.val) transposed k.val d.val := by
      rw [List.nil_append, hsv, Std.Array.val_to_slice]
      simp only [List.slice, List.drop_zero, Nat.sub_zero]
      have ht : bv (List.take 34 input.val) = (bv input.val).take 34 := by simp [bv, List.map_take]
      rw [ht, hin, List.take_append_of_le_length (by rw [matMsg_length, hrl]),
        List.take_of_length_le (by rw [matMsg_length, hrl])]
    rw [hm] at hss
    replace hss : Squeezing ss shakePad (matMsg (bv rho.val) transposed k.val d.val) 0 := hss
    step as ⟨a, back, _, hback⟩
    step with sample_into_dspec hv h _ ss hss a as ⟨a1, ha1⟩
    step as ⟨d1, hd1⟩
    apply (WP.dspec_ok _).2; dsimp only [MatInvHalts]
    refine ⟨by rw [hback, Slice.set_length]; exact hl', by omega, by rw [hi2, hd1], by rw [hj1, hd1],
      fun p hp => ?_⟩
    by_cases hpd : p = d.val
    · subst hpd; exact ha1
    · exact hs' p (by omega)
  · rename_i hlt
    apply (WP.dspec_ok _).2
    have : d.val = k.val * k.val := by
      have : ¬ d.val < o.length := by scalar_tac
      have : o.val.length = k.val * k.val := hl'
      simp only [Slice.length] at *
      omega
    rw [this] at hs'
    exact ⟨hl', hs'⟩

-- BEGIN x86_64
/-! ## x86_64's eight-way sampler

On x86_64, a rank-4 matrix runs `sample_poly_ntt_8x`, which
`Rind.X86_64.MlKemSample8x` proves where the CPU has AVX-512 and
`samples8x_fallback` where it does not, so `sample_ntt_spec` there assumes
the CPU's AVX-512 probe answers (`MlKemLayout.Probes8x`). -/

/-- Without the eight-way sampler, `sample_poly_ntt_8x` runs the four-way one
on each half of its inputs. -/
theorem samples8x_fallback (hv : Simd) (h : RunsSha3)
    (hn : low.x86_64.cpu.HaveAvx512ForMlKem.check = ok none) : MlKemSample8x.Samples8x := by
  intro M inputs hin outputs
  have hil : inputs.val.length = 8 := inputs.property
  have hol : outputs.val.length = 8 := outputs.property
  constructor
  · intro hH
    unfold mid.mlkem.sample_ntt.sample_poly_ntt_8x low.x86_64.mlkem_sample_poly_ntt_8x.mlkem_sample_poly_ntt_8x
    simp only [hn, bind_ok]
    step as ⟨s, hsv, hsl⟩
    rw [MlKemCbd.try_from_eq 4#usize s hsl]
    simp only [core.result.Result.unwrap, bind_ok]
    step as ⟨s1, hs1v, hs1l⟩
    have hs1l' : s1.length = (4#usize).val := by rw [hs1l]; simp [hil]
    rw [MlKemCbd.try_from_eq 4#usize s1 hs1l']
    simp only [bind_ok]
    step as ⟨s2, back, hs2v, hs2l, hback⟩
    step with try_from_mut_spec 4#usize s2 hs2l as ⟨r2, tback, hr2, htback⟩
    subst hr2
    step with unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a2, uback, ha2, huback⟩
    subst ha2
    step with sample_poly_ntt_4x_spec hv h M (fun j hj => hH j (by omega)) (Std.Array.from s.val hsl)
      (fun j hj => by
        refine ⟨(hin j (by omega)).1, ?_⟩
        rw [Std.Array.from_val, hsv]
        simp only [Std.Array.val_to_slice]
        rw [List.getElem!_slice _ _ _ _ ⟨by simp, by simp; omega⟩, Nat.zero_add]
        exact (hin j (by omega)).2) _ as ⟨a3, ha3⟩
    step as ⟨s4, back1, hs4v, hs4l, hback1⟩
    step with try_from_mut_spec 4#usize s4 (by rw [hs4l]; simp)
      as ⟨r4, tback1, hr4, htback1⟩
    subst hr4
    step with unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a4, uback1, ha4, huback1⟩
    subst ha4
    step with sample_poly_ntt_4x_spec hv h (fun j => M (4 + j)) (fun j hj => hH _ (by omega))
      (Std.Array.from s1.val hs1l')
      (fun j hj => by
        refine ⟨(hin (4 + j) (by omega)).1, ?_⟩
        rw [Std.Array.from_val, hs1v]
        simp only [Std.Array.val_to_slice]
        rw [show (List.drop 4 inputs.val)[j]! = inputs.val[4 + j]! by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]]
        exact (hin (4 + j) (by omega)).2) _ as ⟨a5, ha5⟩
    intro p hp
    have ha3l : a3.val.length = 4 := a3.property
    have ha5l : a5.val.length = 4 := a5.property
    have hmid : ((back (tback (uback a3))).val).length = 8 := by
      rw [hback, huback, htback]; simp [hol]
    rw [hback1, huback1, htback1]
    by_cases hp4 : p < 4
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ hp4, hback, huback, htback,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, Nat.sub_zero]
      exact ha3 p hp4
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩]
      have := ha5 (p - 4) (by omega)
      rwa [show 4 + (p - 4) = p by omega] at this
  · unfold mid.mlkem.sample_ntt.sample_poly_ntt_8x low.x86_64.mlkem_sample_poly_ntt_8x.mlkem_sample_poly_ntt_8x
    simp only [hn, bind_ok]
    step as ⟨s, hsv, hsl⟩
    rw [MlKemCbd.try_from_eq 4#usize s hsl]
    simp only [core.result.Result.unwrap, bind_ok]
    step as ⟨s1, hs1v, hs1l⟩
    have hs1l' : s1.length = (4#usize).val := by rw [hs1l]; simp [hil]
    rw [MlKemCbd.try_from_eq 4#usize s1 hs1l']
    simp only [bind_ok]
    step as ⟨s2, back, _, hs2l, _⟩
    step with try_from_mut_spec 4#usize s2 hs2l as ⟨r2, tback, hr2, _⟩
    subst hr2
    step with unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a2, uback, ha2, _⟩
    subst ha2
    step with sample_poly_ntt_4x_dspec hv h M (Std.Array.from s.val hsl)
      (fun j hj => by
        refine ⟨(hin j (by omega)).1, ?_⟩
        rw [Std.Array.from_val, hsv]
        simp only [Std.Array.val_to_slice]
        rw [List.getElem!_slice _ _ _ _ ⟨by simp, by simp; omega⟩, Nat.zero_add]
        exact (hin j (by omega)).2) _ as ⟨a3, ha3⟩
    step as ⟨s4, back1, _, hs4l, _⟩
    step with try_from_mut_spec 4#usize s4 (by rw [hs4l]; simp) as ⟨r4, tback1, hr4, _⟩
    subst hr4
    step with unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a4, uback1, ha4, _⟩
    subst ha4
    step with sample_poly_ntt_4x_dspec hv h (fun j => M (4 + j)) (Std.Array.from s1.val hs1l')
      (fun j hj => by
        refine ⟨(hin (4 + j) (by omega)).1, ?_⟩
        rw [Std.Array.from_val, hs1v]
        simp only [Std.Array.val_to_slice]
        rw [show (List.drop 4 inputs.val)[j]! = inputs.val[4 + j]! by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]]
        exact (hin (4 + j) (by omega)).2) _ as ⟨a5, ha5⟩
    apply (WP.dspec_ok _).2
    intro p hp
    by_cases hp4 : p < 4
    · exact ha3 p hp4
    · have := ha5 (p - 4) (by omega)
      rwa [show 4 + (p - 4) = p by omega] at this

/-- Where the CPU's AVX-512 probe answers, `sample_poly_ntt_8x` samples. -/
theorem samples8x_any (hv : Simd) (h : RunsSha3)
    (hp : ∃ o, low.x86_64.cpu.HaveAvx512ForMlKem.check = ok o) : MlKemSample8x.Samples8x := by
  obtain ⟨o, ho⟩ := hp
  cases o with
  | some t => exact MlKemSample8x.samples8x h ⟨t, ho⟩
  | none => exact samples8x_fallback hv h ho
-- END x86_64

/-- `sample_ntt` writes each polynomial of a `k` by `k` matrix, row by row,
or of its transpose: those `SampleNTT` gives, as SHAKE128's first 256
candidates below `q`. -/
theorem sample_ntt_spec (hv : Simd) (h : RunsSha3) (rho : Std.Array U8 32#usize) (transposed : Bool) (k : ℕ)
    (h8x : Probes8x k) (out : Slice Poly) (hl : out.length = k * k) (hk : Rank k)
    (hH : ∀ p < k * k, Halts (matMsg (bv rho.val) transposed k p)) :
    mid.mlkem.sample_ntt.sample_ntt rho transposed out ⦃ r =>
      r.length = k * k ∧ MatSampled (bv rho.val) transposed k (k * k) r.val ⦄ := by
  unfold mid.mlkem.sample_ntt.sample_ntt
  unfold Rank at hk
  have hk4 : k = 2 ∨ k = 3 ∨ k = 4 := hk
  have hlen : (Slice.len out).val = k * k := by rw [Slice.len_val]; exact hl
  have hrank : ∃ kk : Usize, mid.mlkem.rank (Slice.len out) = ok kk ∧ kk.val = k := by
    unfold mid.mlkem.rank
    rw [hlen]
    rcases hk4 with rfl | rfl | rfl
    · exact ⟨2#usize, rfl, rfl⟩
    · exact ⟨3#usize, rfl, rfl⟩
    · exact ⟨4#usize, rfl, rfl⟩
  obtain ⟨kk, hrank, hkv⟩ := hrank
  simp only [hrank, bind_ok]
  -- BEGIN x86_64
  by_cases h4 : k = 4
  · subst h4
    have hkk : kk = 4#usize := UScalar.eq_of_val_eq hkv
    simp only [hkk, ite_true]
    exact MlKemSample8x.sample_ntt_8x_spec (samples8x_any hv h (h8x rfl)) rho transposed hH out 0#u8 0#u8 0#usize
      ⟨hl, by simp, by simp, by simp, by simp, fun p hp => absurd hp (by simp)⟩
  rw [ite_eq_right (fun h4' => by subst h4'; simp at hkv; omega)]
  -- END x86_64
  have hk' : 0 < kk.val ∧ kk.val ≤ 4 := by rw [hkv]; omega
  step with batches_spec hv h rho transposed kk hk' (by rw [hkv]; exact hH) out 0#u8 0#u8 0#usize
    ⟨by rw [hkv]; exact hl, by simp, by simp, by simp, fun p hp => absurd hp (by simp)⟩
    as ⟨o1, i1, j1, d1, hinv, _⟩
  step with singles_spec hv h rho transposed kk hk' (by rw [hkv]; exact hH) o1 i1 j1 d1 hinv
    as ⟨r, hr, hs⟩
  rw [hkv] at hr hs
  exact ⟨hr, hs⟩

/-- `sample_ntt` without a termination hypothesis: it never fails, and if it
returns, `SampleNTT` finishes on every matrix input. -/
theorem sample_ntt_dspec (hv : Simd) (h : RunsSha3) (rho : Std.Array U8 32#usize) (transposed : Bool) (k : ℕ)
    (h8x : Probes8x k) (out : Slice Poly) (hl : out.length = k * k) (hk : Rank k) :
    mid.mlkem.sample_ntt.sample_ntt rho transposed out ⦃ r =>
      r.length = k * k ∧ ∀ p < k * k, Halts (matMsg (bv rho.val) transposed k p) ⦄div := by
  unfold mid.mlkem.sample_ntt.sample_ntt
  unfold Rank at hk
  have hk4 : k = 2 ∨ k = 3 ∨ k = 4 := hk
  have hlen : (Slice.len out).val = k * k := by rw [Slice.len_val]; exact hl
  have hrank : ∃ kk : Usize, mid.mlkem.rank (Slice.len out) = ok kk ∧ kk.val = k := by
    unfold mid.mlkem.rank
    rw [hlen]
    rcases hk4 with rfl | rfl | rfl
    · exact ⟨2#usize, rfl, rfl⟩
    · exact ⟨3#usize, rfl, rfl⟩
    · exact ⟨4#usize, rfl, rfl⟩
  obtain ⟨kk, hrank, hkv⟩ := hrank
  simp only [hrank, bind_ok]
  -- BEGIN x86_64
  by_cases h4 : k = 4
  · subst h4
    have hkk : kk = 4#usize := UScalar.eq_of_val_eq hkv
    simp only [hkk, ite_true]
    exact MlKemSample8x.sample_ntt_8x_dspec (samples8x_any hv h (h8x rfl)) rho transposed out 0#u8 0#u8 0#usize
      ⟨hl, by simp, by simp, by simp, by simp, fun p hp => absurd hp (by simp)⟩
  rw [ite_eq_right (fun h4' => by subst h4'; simp at hkv; omega)]
  -- END x86_64
  have hk' : 0 < kk.val ∧ kk.val ≤ 4 := by rw [hkv]; omega
  refine WP.dspec_bind (batches_dspec hv h rho transposed kk hk' out 0#u8 0#u8 0#usize
    ⟨by rw [hkv]; exact hl, by simp, by simp, by simp, fun p hp => absurd hp (by simp)⟩) ?_
  rintro ⟨o1, i1, j1, d1⟩ ⟨hinv, _⟩
  refine WP.dspec_mono (singles_dspec hv h rho transposed kk hk' o1 i1 j1 d1 hinv) ?_
  rintro r ⟨hr, hs⟩
  rw [hkv] at hr hs
  exact ⟨hr, hs⟩

/-! ## `Coeffs::sample` -/

/-- `Coeffs::sample`'s unpacking moves each polynomial into the NTT domain's
order. -/
theorem unpack_loop_spec (hv : Simd) (n : ℕ) (F : ℕ → Polynomial) (polys : Slice Poly) (hl : polys.length = n)
    (hpre : ∀ j < n, Holds 0 3328 256 (polys.val[j]!).val (F j))
    (it : core.ops.range.Range Usize) (hs : it.start.val = 0) (he : it.end.val = n) :
    mid.mlkem.CoeffsMNtt.sample_loop it polys ⦃ y =>
      y.length = n ∧ NVHolds 0 3328 n y.val F ⦄ := by
  unfold mid.mlkem.CoeffsMNtt.sample_loop
  apply WP.spec_mono (slice_loop (α := Poly) n (fun j a _ => Holds 0 3328 256 a.val (F j)) (fun j _ b => NHolds 0 3328 b.val (F j))
    _ ?_ polys hl hpre it hs he)
  · intro y hy
    exact hy
  · intro it s he hs hl' hp
    simp only
    unfold mid.mlkem.CoeffsMNtt.sample_loop.body
    step as ⟨o', it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨a, back', ha, hb⟩
      subst hb
      step with poly_unpack_spec hv a 0 3328 (F it.start.val) (by rw [ha, ← getElem!_pos]; exact hp (by omega))
        as ⟨a1, ha1⟩
      refine ⟨by rw [he1]; exact he, hst, by omega, by rw [set_length]; exact hl',
        by rw [set_getElem!_self _ _ _ (by omega)]; exact ha1, fun j hj => set_getElem!_ne _ _ _ _ hj⟩
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      exact ⟨by omega, rfl⟩

/-- `Coeffs::sample` of a set's matrix, or its transpose, of polynomials `F`:
each `F p` is what SHAKE128's first 256 candidates below `q` on its input
hold. -/
theorem coeffs_sample_spec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (inst : mid.mlkem.FixedArray (Mat ps) Poly) (hi : IsArray inst) (self : Mat ps × core.marker.PhantomData mid.mlkem.Ntt)
    (rho : Std.Array U8 32#usize) (transposed : Bool) (F : ℕ → Polynomial)
    (hF : ∀ p < (k ps : ℕ) * k ps, ∀ out : List I16, Sampled (matMsg (bv rho.val) transposed (k ps) p) out →
      Holds 0 3328 256 out (F p))
    (hH : ∀ p < (k ps : ℕ) * k ps, Halts (matMsg (bv rho.val) transposed (k ps) p)) :
    mid.mlkem.CoeffsMNtt.sample inst self rho transposed ⦃ r => NVHolds 0 3328 ((k ps : ℕ) * k ps) r.1.val F ⦄ := by
  obtain ⟨t, pd⟩ := self
  unfold mid.mlkem.CoeffsMNtt.sample
  simp only [hi.as_mut]
  step as ⟨polys, back, hpv, hpl, hback⟩
  have hpl' : polys.length = (k ps : ℕ) * k ps := by rw [hpl, kkU_val]
  step with sample_ntt_spec hv h rho transposed (k ps) h8x polys hpl' (rank_k ps) hH as ⟨polys1, hl1, hs1⟩
  step with unpack_loop_spec hv ((k ps : ℕ) * k ps) F polys1 hl1 (fun p hp => hF p hp _ (hs1 p hp))
    { start := 0#usize, «end» := Slice.len polys1 } rfl (by rw [Slice.len_val]; exact hl1) as ⟨polys2, hl2, hq2⟩
  apply (WP.spec_ok _).2
  intro p hp
  rw [hback _ (by rw [hl2, kkU_val])]
  exact hq2 p hp

/-- SHAKE128's first 256 candidates below `q` on `B` are `SampleNTT(B)`. -/
theorem sampled_holds (B : 𝔹 34) (hH : Halts B.toList) (out : List I16) (hs : Sampled B.toList out) :
    Holds 0 3328 256 out (SampleNTT B) := by
  intro c hc
  have hlt := sampled_lt _ c hc hH
  refine ⟨by rw [hs c hc]; omega, by rw [hs c hc]; omega, ?_⟩
  rw [hs c hc, getElem!_pos (SampleNTT _) c hc, sampleNTT_sampled _ hH c hc]
  simp

/-- `Coeffs::sample` without a termination hypothesis: it never fails, and if
it returns, `SampleNTT` finishes on every matrix input. -/
theorem coeffs_sample_dspec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (inst : mid.mlkem.FixedArray (Mat ps) Poly) (hi : IsArray inst) (self : Mat ps × core.marker.PhantomData mid.mlkem.Ntt)
    (rho : Std.Array U8 32#usize) (transposed : Bool) :
    mid.mlkem.CoeffsMNtt.sample inst self rho transposed ⦃ _ =>
      ∀ p < (k ps : ℕ) * k ps, Halts (matMsg (bv rho.val) transposed (k ps) p) ⦄div := by
  by_cases hH : ∀ p < (k ps : ℕ) * k ps, Halts (matMsg (bv rho.val) transposed (k ps) p)
  · have hlen (p : ℕ) : (matMsg (bv rho.val) transposed (k ps) p).length = 34 := by
      rw [matMsg_length, bv_length, rho.property]; rfl
    refine WP.dspec_mono (WP.spec_dspec _ _ _
      (coeffs_sample_spec hv h ps h8x inst hi self rho transposed
        (fun p => SampleNTT ((toB (matMsg (bv rho.val) transposed (k ps) p)).cast (hlen p)))
        (fun p hp out hs => by
          have hL : ((toB (matMsg (bv rho.val) transposed (k ps) p)).cast (hlen p)).toList =
              matMsg (bv rho.val) transposed (k ps) p := by simp [toB]
          exact sampled_holds _ (by rw [hL]; exact hH p hp) out (by rw [hL]; exact hs))
        hH)) (fun _ _ => hH)
  · obtain ⟨t, pd⟩ := self
    unfold mid.mlkem.CoeffsMNtt.sample
    simp only [hi.as_mut]
    step as ⟨polys, back, _, hpl, _⟩
    have hpl' : polys.length = (k ps : ℕ) * k ps := by rw [hpl, kkU_val]
    step with sample_ntt_dspec hv h rho transposed (k ps) h8x polys hpl' (rank_k ps) as ⟨polys1, _, hs1⟩
    exact absurd hs1 hH

/-- Polynomial `k i + j` of a rank-`k` transposed matrix is SHAKE128's on
`ρ ‖ i ‖ j`. -/
theorem matMsg_transposed (rho : List Byte) (K i j : ℕ) (hj : j < K) :
    matMsg rho true K (K * i + j) = rho ++ [(i : Byte), (j : Byte)] := by
  unfold matMsg
  have hK : 0 < K := by omega
  rw [show (K * i + j) / K = i by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hj, Nat.zero_add],
    show (K * i + j) % K = j by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]]
  rfl

theorem vappend_toList {α : Type} {m n : ℕ} (a : Vector α m) (b : Vector α n) :
    (Vector.append a b).toList = a.toList ++ b.toList :=
  Vector.toList_append

open scoped Spec.Notations in
/-- `Coeffs::sample` of a set's transposed matrix: polynomial `k i + j` is
FIPS 203's `SampleNTT(ρ ‖ i ‖ j)`, the matrix's entry in row `j` and column
`i`, given that `SampleNTT` finishes on each. -/
theorem sample_transposed_spec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (inst : mid.mlkem.FixedArray (Mat ps) Poly) (hi : IsArray inst) (self : Mat ps × core.marker.PhantomData mid.mlkem.Ntt)
    (rho : Std.Array U8 32#usize) (ρ : 𝔹 32) (hρ : bv rho.val = ρ.toList)
    (hH : ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps → Halts (ρ ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    mid.mlkem.CoeffsMNtt.sample inst self rho true ⦃ r =>
      ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        NHolds 0 3328 (r.1.val[(k ps : ℕ) * i + j]!).val (SampleNTT (ρ ‖ #v[(i : Byte)] ‖ #v[(j : Byte)])) ⦄ := by
  have hk := k_bounds ps
  have hK : 0 < (k ps : ℕ) := by omega
  have hdm (p : ℕ) : (k ps : ℕ) * (p / k ps) + p % k ps = p := Nat.div_add_mod p (k ps)
  have hmsg (p : ℕ) :
      matMsg (bv rho.val) true (k ps) p =
        (ρ ‖ #v[((p / k ps : ℕ) : Byte)] ‖ #v[((p % k ps : ℕ) : Byte)]).toList := by
    have := matMsg_transposed (bv rho.val) (k ps) (p / k ps) (p % k ps) (Nat.mod_lt _ hK)
    rw [hdm p] at this
    rw [this, hρ, vappend_toList, vappend_toList, List.append_assoc]
    rfl
  have hdiv (p : ℕ) (hp : p < (k ps : ℕ) * k ps) : p / k ps < k ps := by
    rw [Nat.div_lt_iff_lt_mul hK]; exact hp
  apply WP.spec_mono (coeffs_sample_spec hv h ps h8x inst hi self rho true
    (fun p => SampleNTT (ρ ‖ #v[((p / k ps : ℕ) : Byte)] ‖ #v[((p % k ps : ℕ) : Byte)]))
    (fun p hp out hs => sampled_holds _ (hH _ (hdiv p hp) _ (Nat.mod_lt _ hK)) out (by rw [← hmsg]; exact hs))
    (fun p hp => by rw [hmsg]; exact hH _ (hdiv p hp) _ (Nat.mod_lt _ hK)))
  intro r hr i hik j hjk
  have hij := mul_succ_le (k ps) i (k ps) hik
  have := hr ((k ps : ℕ) * i + j) (by omega)
  dsimp only at this
  have h1 : ((k ps : ℕ) * i + j) / k ps = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hjk, Nat.zero_add]
  have h2 : ((k ps : ℕ) * i + j) % k ps = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjk]
  rwa [h1, h2] at this

open scoped Spec.Notations in
/-- `Coeffs::sample` of a set's transposed matrix without a termination
hypothesis: it never fails, and if it returns, `SampleNTT` finishes on every
input. -/
theorem sample_transposed_dspec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps))
    (inst : mid.mlkem.FixedArray (Mat ps) Poly) (hi : IsArray inst) (self : Mat ps × core.marker.PhantomData mid.mlkem.Ntt)
    (rho : Std.Array U8 32#usize) (ρ : 𝔹 32) (hρ : bv rho.val = ρ.toList) :
    mid.mlkem.CoeffsMNtt.sample inst self rho true ⦃ _ =>
      ∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps → Halts (ρ ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList ⦄div := by
  have hk := k_bounds ps
  have hK : 0 < (k ps : ℕ) := by omega
  refine WP.dspec_mono (coeffs_sample_dspec hv h ps h8x inst hi self rho true) ?_
  intro _ hr i hi' j hj'
  have hij := mul_succ_le (k ps) i (k ps) hi'
  have := hr ((k ps : ℕ) * i + j) (by omega)
  rw [matMsg_transposed (bv rho.val) (k ps) i j hj', hρ] at this
  rwa [vappend_toList, vappend_toList, List.append_assoc]

/-! ## `Decoded::decode_t_hat` and `Decoded::new` -/

/-- `as_flattened_mut` views arrays as their bytes in order, and writes back
array `j` from bytes `N j` to `N (j + 1)`. -/
theorem as_flattened_mut_back_spec {N : Usize} (s : Slice (Std.Array U8 N))
    (h : (s.val.flatMap (·.val)).length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut s ⦃ f back => f.val = s.val.flatMap (·.val) ∧
      ∀ t : Slice U8, t.length = s.length * N.val → (back t).length = s.length ∧
        ∀ j < s.length, ((back t).val[j]!).val = sub t.val (N.val * j) N.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  simp only
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨by simp, fun t ht => ⟨by simp [Slice.length], fun j hj => ?_⟩⟩
  have hj' : j < s.val.length := hj
  simp only [Slice.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx,
    List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
  rw [Std.Array.from_slice_val _ _ (by
    simp only [Slice.from_val, List.length_take, List.length_drop]
    have : t.val.length = s.val.length * N.val := ht
    have : (j + 1) * N.val ≤ s.val.length * N.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    omega)]
  simp only [Slice.from_val, sub, Nat.mul_comm j]

theorem toVec_congr (n : ℕ) (l l' : List U8) (h : l.length = n) (h' : l'.length = n) (e : l = l') :
    toVec n l h = toVec n l' h' := by
  subst e; rfl

/-- `Decoded::decode_t_hat` decodes the `384 k` bytes of `t̂`, reducing each
coefficient mod `q`. -/
theorem decode_t_hat_spec (hv : Simd) (ps : ParameterSet) {X : Type} (P : Params ps X) (hP : IsSet ps P)
    (t_hat : Slice U8) (htl : t_hat.length = 384 * k ps) :
    mid.mlkem.Decoded.decode_t_hat P t_hat ⦃ c =>
      ∀ j < (k ps : ℕ), NHolds 0 3328 (c.1.val[j]!).val
        ((PolyVector.ByteDecode (k := k ps) 12 (toVec _ t_hat.val htl))[j]!) ⦄ := by
  have hkU : (kU ps).val = k ps := kU_val ps
  have hk := k_bounds ps
  unfold mid.mlkem.Decoded.decode_t_hat
  simp only [hP.enc.filled, hP.enc.as_mut, bind_ok]
  step as ⟨s1, back, hs1v, hs1l, hback⟩
  have hs1l' : s1.length = k ps := by rw [hs1l, hkU]
  have hfl : (s1.val.flatMap (·.val)).length = 384 * k ps := by
    rw [flat_length]
    show s1.length * 384 = _
    rw [hs1l']
    exact Nat.mul_comm _ _
  step with as_flattened_mut_back_spec s1 (by rw [hfl]; scalar_tac) as ⟨s2, fback, hs2v, hfback⟩
  have hs2l : s2.length = 384 * k ps := by show s2.val.length = _; rw [hs2v, hfl]
  step as ⟨s3, hs3⟩
  obtain ⟨hl4, hc4⟩ := hfback s3 (by rw [hs3, htl, hs1l']; exact Nat.mul_comm _ _)
  apply WP.spec_mono (from_bytes_spec hv P.VectorInst hP.vec hP.enc (back (fback s3)))
  intro c hc j hj
  have hj' : j < (kU ps).val := by rw [hkU]; exact hj
  have hjl := mul_succ_le 384 j (k ps) hj
  have hbj : ((back (fback s3)).val[j]!).val = sub t_hat.val (384 * j) 384 := by
    rw [hback _ (by rw [hl4, hs1l]), hc4 j (by rw [hs1l]; exact hj'), hs3]
  have hdec : decode12 ((back (fback s3)).val[j]!) =
      (PolyVector.ByteDecode (k := k ps) 12 (toVec _ t_hat.val htl))[j]! := by
    unfold decode12 PolyVector.ByteDecode
    rw [vget! _ _ hj, Vector.getElem_ofFn]
    simp (disch := omega) only [slice_toVec]
    congr 1
    apply toVec_congr
    rw [hbj]
  rw [← hdec]
  exact hc j hj'

theorem try_from32 (s : Slice U8) (h : s.length = 32) :
    ∃ a : Std.Array U8 32#usize, core.array.TryFromSharedArraySlice.try_from 32#usize s = ok (.Ok a) ∧
      a.val = s.val := by
  have hs : s.len = 32#usize := by scalar_tac
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dite_eq_left hs]
  exact ⟨_, rfl, by simp [Std.Array.from_val]⟩

theorem ek_length (ps : ParameterSet) (ek : EkBytes ps) : ek.val.length = 384 * k ps + 32 := by
  rw [ek.property, ekU_val]

/-- `t̂`'s polynomial `j`, as `K-PKE.Encrypt` decodes it from `ek`, is the
12-bit decoding of `ek`'s 384 bytes from `384 j`. -/
theorem decode_t_hat (ps : ParameterSet) (ek : EkBytes ps) (b : Std.Array U8 384#usize) (j : ℕ) (hj : j < k ps)
    (hb : b.val = sub ek.val (384 * j) 384) :
    decode12 b = (PolyVector.ByteDecode (k := k ps) 12
      (slice (toVec _ ek.val (ek_length ps ek)) 0 (384 * k ps)))[j]! := by
  have hek := ek_length ps ek
  have hjl := mul_succ_le 384 j (k ps) hj
  unfold decode12 PolyVector.ByteDecode
  rw [vget! _ _ hj, Vector.getElem_ofFn]
  simp (disch := omega) only [slice_toVec]
  congr 1
  apply toVec_congr
  rw [hb, sub_sub0 _ _ _ _ (by omega)]

/-- `Decoded::boxed`: both fields zero, for their owner to fill in place. -/
theorem boxed_eq {ps : ParameterSet} {X : Type} (P : Params ps X) (hP : IsSet ps P) :
    mid.mlkem.Decoded.boxed P = ok {
      t_hat_coeffs := (Std.Array.repeat (kU ps) (Std.Array.repeat 256#usize 0#i16), ()),
      transpose_a_hat := (Std.Array.repeat (kkU ps) (Std.Array.repeat 256#usize 0#i16), ()) } := by
  unfold mid.mlkem.Decoded.boxed
  rw [zero_eq _ hP.vec, zero_eq _ hP.mat]
  simp only [bind_ok, mid.mlkem.Coeffs]

open scoped Spec.Notations in
/-- `Decoded::new` of an encapsulation key decodes `t̂` and samples the
transposed matrix, as `K-PKE.Encrypt` reads them from `ek`, exactly when
`SampleNTT` finishes on each of the matrix's inputs, and diverges otherwise
without failing or panicking. -/
theorem decoded_new_spec (hv : Simd) (h : RunsSha3) (ps : ParameterSet) (h8x : Probes8x (k ps)) {X : Type}
    (P : Params ps X) (hP : IsSet ps P) (ek : EkBytes ps) :
    ((∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (toVec _ ek.val (ek_length ps ek)) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.Decoded.new P ek ⦃ d => DecodedHolds ps d
        (fun j => (PolyVector.ByteDecode (k := k ps) 12 (slice (toVec _ ek.val (ek_length ps ek)) 0 (384 * k ps)))[j]!)
        (fun i j => SampleNTT (slice (toVec _ ek.val (ek_length ps ek)) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖
          #v[(j : Byte)])) ⦄) ∧
    (¬ (∀ i : ℕ, i < k ps → ∀ j : ℕ, j < k ps →
        Halts (slice (toVec _ ek.val (ek_length ps ek)) (384 * k ps) 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) →
      mid.mlkem.Decoded.new P ek ⦃ _ => False ⦄div) := by
  have hek := ek_length ps ek
  have hk := k_bounds ps
  have hkU : (kU ps).val = k ps := kU_val ps
  have hkU4 : (kU ps).val ≤ 4 := by omega
  constructor
  · intro hH
    unfold mid.mlkem.Decoded.new
    simp only [hP.ek.as_ref, hP.K, bind_ok]
    step as ⟨s, hs⟩
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
    step as ⟨t_hat, rho, htl, hrl, htv, hrv⟩
    have htl' : t_hat.length = 384 * k ps := by rw [htl, hi1v]
    rw [boxed_eq P hP, bind_ok]
    step with decode_t_hat_spec hv ps P hP t_hat htl' as ⟨c, hc⟩
    obtain ⟨a1, ha1, ha1v⟩ := try_from32 rho (by rw [hrl, hi1v]; simp [Slice.length, hs, hek])
    rw [ha1]
    simp only [core.result.Result.unwrap, bind_ok]
    have hρ : bv a1.val = (slice (toVec _ ek.val hek) (384 * k ps) 32).toList := by
      rw [ha1v, hrv, hs, hi1v, slice_toVec, MlKemCbd.toVec_toList, sub,
        List.take_of_length_le (by simp [hek])]
    step with sample_transposed_spec hv h ps h8x P.FixedArraySelf_MatrixMlkemPolyInst hP.mat (Std.Array.repeat (kkU ps) (Std.Array.repeat 256#usize 0#i16), ()) a1 _ hρ hH
      as ⟨c1, hc1⟩
    refine ⟨fun j hj => ?_, hc1⟩
    have htv' : toVec _ t_hat.val htl' = slice (toVec _ ek.val hek) 0 (384 * k ps) := by
      rw [slice_toVec]
      exact toVec_congr _ _ _ _ _ (by rw [htv, hi1v, hs]; simp [sub])
    rw [← htv']
    exact hc j hj
  · intro hn
    refine dspec_false_of_not ?_ hn
    unfold mid.mlkem.Decoded.new
    simp only [hP.ek.as_ref, hP.K, bind_ok]
    step as ⟨s, hs⟩
    step as ⟨i1, hi1⟩
    have hi1v : i1.val = 384 * k ps := by rw [hi1, hkU, Nat.mul_comm]
    step as ⟨t_hat, rho, htl, hrl, htv, hrv⟩
    have htl' : t_hat.length = 384 * k ps := by rw [htl, hi1v]
    rw [boxed_eq P hP, bind_ok]
    step with decode_t_hat_spec hv ps P hP t_hat htl' as ⟨c, _⟩
    obtain ⟨a1, ha1, ha1v⟩ := try_from32 rho (by rw [hrl, hi1v]; simp [Slice.length, hs, hek])
    rw [ha1]
    simp only [core.result.Result.unwrap, bind_ok]
    have hρ : bv a1.val = (slice (toVec _ ek.val hek) (384 * k ps) 32).toList := by
      rw [ha1v, hrv, hs, hi1v, slice_toVec, MlKemCbd.toVec_toList, sub,
        List.take_of_length_le (by simp [hek])]
    step with sample_transposed_dspec hv h ps h8x P.FixedArraySelf_MatrixMlkemPolyInst hP.mat (Std.Array.repeat (kkU ps) (Std.Array.repeat 256#usize 0#i16), ()) a1 _ hρ as ⟨_, hH⟩
    exact (WP.dspec_ok _).2 hH

end MlKemSample

end rind.x86_64
