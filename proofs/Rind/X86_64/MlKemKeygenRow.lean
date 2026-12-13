module
public import Rind.X86_64.MlKemSample
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n rind.x86_64.mlkem

/-!
# x86_64's interleaved ML-KEM-768 key generation: the rows

On a CPU with AVX2 but not AVX-512 VL (`HaveAvx512Vl`), `kpke_keygen` runs
`kpke_keygen_interleaved`, which squeezes each row of the matrix's three
SHAKE128 sponges in a four-way Keccak-f whose fourth lane does other work:
for row 0, keygen's two remaining SHAKE256 noise samples, and for rows 1 and
2, absorbing the encapsulation key's already-encoded rows into `H(ek)`.

`shake128_keygen_row_noise_spec` and `shake128_keygen_row_hash_spec` state
both lanes in FIPS 202's terms, over the four-way Keccak-f's contract
(`keccak_nof4_f1600_spec`), and `keygen_row_noise_spec` and
`keygen_row_hash_spec` and `keygen_row_noise_dspec` / `keygen_row_hash_dspec`
the row's polynomials: each returns FIPS 203's `SampleNTT` of its inputs when
`SampleNTT` finishes on them (`Halts`), and diverges without failing or
panicking otherwise.
-/

namespace rind.x86_64

namespace MlKemKeygenRow

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample MlKemTail
open MlKemCbd (prfInput)
open scoped Spec.Notations

theorem bv_app (x y : List U8) : bv (x ++ y) = bv x ++ bv y := List.map_append

/-! ## The four-way Keccak-f's lanes -/

/-- `states4[j]` of a Keccak-f of four states is the Keccak-f of `a[j]`. -/
theorem sbl_states4 (a r : Std.Array (Std.Array U64 25#usize) 4#usize)
    (h : (states r).take 4 = ((states a).take 4).map (keccak 24)) (j : Nat) (hj : j < 4) :
    sbl (r.val[j]!).val = keccakF (sbl (a.val[j]!).val) := by
  apply keccakF_sbl
  have := congrArg (·[j]?) h
  simp only [List.getElem?_take, List.getElem?_map, ite_eq_left hj, states,
    List.getElem?_eq_getElem (show j < r.val.length by simp; omega),
    List.getElem?_eq_getElem (show j < a.val.length by simp; omega), Option.map_some,
    Option.some.injEq] at this
  rw [getElem!_pos r.val j (by simp; omega), getElem!_pos a.val j (by simp; omega), this]

/-- A four-way Keccak-f's states. -/
abbrev States4 := Std.Array (Std.Array U64 25#usize) 4#usize

/-- The three matrix sponges of `s` have absorbed `M j` and squeezed `k`
blocks: the Keccak-f each owes yields block `k`. -/
def RowStates (s : Std.Array (Std.Array U64 25#usize) 4#usize) (M : ℕ → List Byte) (k : ℕ) : Prop :=
  ∀ j < 3, keccakF (sbl (s.val[j]!).val) = keccakF^[k] (shake128Absorbed (M j))

/-- Each of `out`'s three rows begins with the first `n` bytes of SHAKE128 on `M j`. -/
def RowOut (out : Std.Array (Std.Array U8 504#usize) 3#usize) (M : ℕ → List Byte) (n : ℕ) : Prop :=
  ∀ j < 3, (bv (out.val[j]!).val).take n = squeeze 168 n (shake128Absorbed (M j))

/-- A row's SHAKE128 inputs: messages `M j` of 34 bytes, padded. -/
def RowInputs (inputs : Std.Array (Std.Array U8 40#usize) 3#usize) (M : ℕ → List Byte) : Prop :=
  ∀ j < 3, (M j).length = 34 ∧ bv (inputs.val[j]!).val = M j ++ shakePad :: List.replicate 5 0

/-- `keygen_row_states` absorbs the three SHAKE128 inputs beside the fourth lane `lane`. -/
theorem keygen_row_states_spec (M : ℕ → List Byte) (inputs : Std.Array (Std.Array U8 40#usize) 3#usize)
    (hin : RowInputs inputs M) (lane : Std.Array U64 25#usize) :
    mid.sha3.keygen_row_states inputs lane ⦃ s => RowStates s M 0 ∧ s.val[3]! = lane ⦄ := by
  unfold mid.sha3.keygen_row_states
  have hb (j : ℕ) (hj : j < 3) : bv (inputs.val[j]!).val = M j ++ shakePad ::
      List.replicate (39 - (M j).length) 0 := by
    rw [(hin j hj).2, (hin j hj).1]
  step as ⟨x0, hx0⟩
  step with padded_block_spec 168#usize (by decide) x0 shakePad (M 0) (by rw [(hin 0 (by omega)).1]; omega)
    (by rw [hx0, ← getElem!_pos inputs.val 0 (by simp)]; exact hb 0 (by omega)) as ⟨y0, hy0⟩
  step as ⟨x1, hx1⟩
  step with padded_block_spec 168#usize (by decide) x1 shakePad (M 1) (by rw [(hin 1 (by omega)).1]; omega)
    (by rw [hx1, ← getElem!_pos inputs.val 1 (by simp)]; exact hb 1 (by omega)) as ⟨y1, hy1⟩
  step as ⟨x2, hx2⟩
  step with padded_block_spec 168#usize (by decide) x2 shakePad (M 2) (by rw [(hin 2 (by omega)).1]; omega)
    (by rw [hx2, ← getElem!_pos inputs.val 2 (by simp)]; exact hb 2 (by omega)) as ⟨y2, hy2⟩
  refine ⟨?_, by simp⟩
  intro j hj
  rw [Function.iterate_zero_apply]
  interval_cases j
  · simpa using hy0
  · simpa using hy1
  · simpa using hy2

/-- The store loop of `keygen_row_block`: block `b` of each matrix sponge's output. -/
theorem keygen_row_block_loop_spec (M : ℕ → List Byte) (states : Std.Array (Std.Array U64 25#usize) 4#usize)
    (b : ℕ) (hb : b < 3) (hs : ∀ j < 3, sbl (states.val[j]!).val = keccakF^[b] (shake128Absorbed (M j)))
    (i start : Usize) (hi : i.val = 168) (hstart : start.val = 168 * b)
    (iter : core.ops.range.Range Usize) (output : Std.Array (Std.Array U8 504#usize) 3#usize)
    (hit : iter.start.val ≤ 3) (he : iter.end.val = 3)
    (ho : ∀ j < 3, (bv (output.val[j]!).val).take (168 * b + if j < iter.start.val then 168 else 0) =
      squeeze 168 (168 * b + if j < iter.start.val then 168 else 0) (shake128Absorbed (M j))) :
    mid.sha3.keygen_row_block_loop i iter states output start ⦃ r => RowOut r M (168 * b + 168) ⦄ := by
  unfold mid.sha3.keygen_row_block_loop
  apply loop.spec_decr_nat (fun y => 3 - y.1.start.val)
    (fun y => y.1.start.val ≤ 3 ∧ y.1.end.val = 3 ∧
      ∀ j < 3, (bv (y.2.val[j]!).val).take (168 * b + if j < y.1.start.val then 168 else 0) =
        squeeze 168 (168 * b + if j < y.1.start.val then 168 else 0) (shake128Absorbed (M j)))
  · rintro ⟨it, out⟩ ⟨hs', he', hst⟩
    simp only at hs' he' hst ⊢
    unfold mid.sha3.keygen_row_block_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      have hen' : it'.end.val = it.end.val := by rw [hen]
      step as ⟨st, hst_⟩
      step as ⟨a1, back, ha1, hback⟩
      step as ⟨i1, hi1⟩
      step with Array.index_mut_SliceIndexRangeUsizeSlice.step a1 { start, «end» := i1 }
        (by simp only; scalar_tac) (by simp only; scalar_tac) as ⟨sl, back1, hsl, hsll, hback1⟩
      have hsl168 : sl.length = 168 := by omega
      step with store_bytes_spec st sl (by omega) as ⟨s1, hs1l, hs1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro j hj
      rw [hback, array_set_getElem! _ _ _ _ (by simp; omega)]
      have hj' := hst j hj
      by_cases hji : j = it.start.val
      · subst_vars
        simp only [hst', show it.start.val < it.start.val + 1 by omega, ↓reduceIte,
          show ¬ it.start.val < it.start.val by omega, Nat.add_zero] at hj' ⊢
        have hl : (bv s1.val).length = 168 := by
          simp only [bv, List.length_map]; rw [show s1.val.length = s1.length from rfl, hs1l]
          omega
        have hl' : (bv (out.val[it.start.val]'(by simp; omega)).val).length = 504 := by simp [bv]
        rw [hback1, bv_setSlice!, show (168 * b + 168) = start.val + (bv s1.val).length by omega,
          take_setSlice! _ _ _ (by rw [hl, hl']; omega), hstart,
          ← getElem!_pos out.val _ (by simp; omega), hj', hl, squeeze_append 168 b 168 (by omega),
          hs1, hsl168, ← getElem!_pos states.val _ (by simp; omega), ← hs it.start.val hj,
          squeeze_block 168 168 _ (le_refl _) (by simp)]
      · have e1 : (j < it'.start.val) = (j < it.start.val) := by
          apply propext; omega
        simp only [hji, ↓reduceIte, e1]
        exact hj'
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      intro j hj
      have := hst j hj
      simp only [show j < it.start.val by omega, ↓reduceIte] at this
      exact this
  · exact ⟨hit, he, ho⟩

/-- `keygen_row_block` permutes the four states, then stores block `b` of
each matrix sponge's output. -/
theorem keygen_row_block_spec (h : RunsSha3) (M : ℕ → List Byte)
    (states : Std.Array (Std.Array U64 25#usize) 4#usize) (b : Usize) (hb : b.val < 3)
    (hs : RowStates states M b.val) (output : Std.Array (Std.Array U8 504#usize) 3#usize)
    (ho : RowOut output M (168 * b.val)) :
    mid.sha3.keygen_row_block states b output ⦃ r =>
      RowStates r.1 M (b.val + 1) ∧ RowOut r.2 M (168 * b.val + 168) ∧
        sbl (r.1.val[3]!).val = keccakF (sbl (states.val[3]!).val) ⦄ := by
  unfold mid.sha3.keygen_row_block
  step with keccak_nof4_f1600_spec h 4#usize (by decide) states as ⟨r, hr⟩
  step with shake128_r_bytes as ⟨i, hi⟩
  step as ⟨start, hstart⟩
  have hk (j : ℕ) (hj : j < 4) := sbl_states4 states r hr j hj
  have hrs : ∀ j < 3, sbl (r.val[j]!).val = keccakF^[b.val] (shake128Absorbed (M j)) := by
    intro j hj
    rw [hk j (by omega), hs j hj]
  step with keygen_row_block_loop_spec M r b.val hb hrs i start hi (by rw [hstart, hi, Nat.mul_comm])
    { start := 0#usize, «end» := 3#usize } output (by simp) (by simp)
    (by intro j hj; simpa using ho j hj) as ⟨out, hout⟩
  refine ⟨?_, hout, hk 3 (by omega)⟩
  intro j hj
  rw [hrs j hj, Function.iterate_succ_apply']

/-- Three sponges that have absorbed `M j`, squeezed three blocks of 168
bytes, and are wrapped as `SqueezingSponge`s. -/
theorem keygen_row_tails_spec (M : ℕ → List Byte) (states : Std.Array (Std.Array U64 25#usize) 4#usize)
    (hs : RowStates states M 3) (a1 a2 a3 : Std.Array U64 25#usize)
    (h1 : a1 = states.val[0]!) (h2 : a2 = states.val[1]!) (h3 : a3 = states.val[2]!) :
    core.array.Array.map (P.Insts.CoreOpsFunctionFnMutTupleArrayU6425SqueezingSponge 168#usize)
      (Std.Array.make 3#usize [a1, a2, a3]) (mid.sha3.SqueezingSponge.new 168#usize) ⦃ t =>
        ∀ j < 3, Squeezing (t.val[j]!) shakePad (M j) 3 ⦄ := by
  apply WP.spec_mono (map_squeezing_new 168#usize 3#usize (Std.Array.make 3#usize [a1, a2, a3]))
  intro t ht j hj
  unfold Squeezing
  rw [ht, getElem!_pos _ j (by simp; omega), List.getElem_map]
  have : (Std.Array.make 3#usize [a1, a2, a3]).val[j] = states.val[j]! := by
    interval_cases j <;> simp_all
  simp only [this]
  exact hs j hj

/-- Three rows of 504 bytes that hold SHAKE128's first 504 on `M j` hold
`shake128 (M j) 504`. -/
theorem rowOut_full (out : Std.Array (Std.Array U8 504#usize) 3#usize) (M : ℕ → List Byte)
    (h : RowOut out M 504) (j : ℕ) (hj : j < 3) : bv (out.val[j]!).val = shake128 (M j) 504 := by
  have := h j hj
  rw [List.take_of_length_le (by simp [bv])] at this
  rw [this]; rfl

/-! ## The noise lane -/

/-- The noise loop's input is `PRF_2`'s padded SHAKE256 input. -/
theorem noise_input (seed : Std.Array U8 32#usize) (nonce : ℕ) (x : U8) (hx : x.val = nonce) :
    bv ((((List.replicate 40 0#u8).setSlice! 0 seed.val).set 32 x).set 33 mid.sha3.SHAKE_PAD_BYTE) =
      prfInput seed nonce ++ shakePad :: List.replicate (39 - (prfInput seed nonce).length) 0 := by
  rw [MlKemCbd.prf_block seed nonce x hx, MlKemCbd.prfInput_length]

/-- The noise loop: sample `n` is SHAKE256's first 128 bytes on `σ ‖ n`. -/
theorem noise_loop_spec (h : RunsSha3) (M : ℕ → List Byte) (seed : Std.Array U8 32#usize)
    (iter : core.ops.range.Range Usize) (samples : Std.Array (Std.Array U8 128#usize) 2#usize)
    (output : Std.Array (Std.Array U8 504#usize) 3#usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize)
    (hit : iter.start.val ≤ 2) (he : iter.end.val = 2) (hs : RowStates states M iter.start.val)
    (ho : RowOut output M (168 * iter.start.val))
    (hn : ∀ n < iter.start.val, bv (samples.val[n]!).val = shake256 (prfInput seed n) 128) :
    mid.sha3.shake128_keygen_row_noise_loop iter seed samples output states ⦃ r =>
      RowStates r.2.2 M 2 ∧ RowOut r.2.1 M 336 ∧
        ∀ n < 2, bv (r.1.val[n]!).val = shake256 (prfInput seed n) 128 ⦄ := by
  unfold mid.sha3.shake128_keygen_row_noise_loop
  apply loop.spec_decr_nat (fun y => 2 - y.1.start.val)
    (fun y => y.1.start.val ≤ 2 ∧ y.1.end.val = 2 ∧ RowStates y.2.2.2 M y.1.start.val ∧
      RowOut y.2.2.1 M (168 * y.1.start.val) ∧
      ∀ n < y.1.start.val, bv (y.2.1.val[n]!).val = shake256 (prfInput seed n) 128)
  · rintro ⟨it, smp, out, st⟩ ⟨hs', he', hst, hout, hsmp⟩
    simp only at hs' he' hst hout hsmp ⊢
    unfold mid.sha3.shake128_keygen_row_noise_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      have hen' : it'.end.val = it.end.val := by rw [hen]
      step as ⟨s, back, hs, hsl, hback⟩
      step as ⟨s1, hs1⟩
      step as ⟨s2, hs2⟩
      step as ⟨x, hx⟩
      step as ⟨input2, hi2⟩
      step as ⟨input3, hi3⟩
      have hxv : x.val = it.start.val := by
        rw [hx, UScalar.cast_val_eq]; simp; omega
      have hin : bv input3.val = prfInput seed it.start.val ++ shakePad ::
          List.replicate (39 - (prfInput seed it.start.val).length) 0 := by
        rw [← noise_input seed it.start.val x hxv, hi3, hi2, Std.Array.set_val_eq, Std.Array.set_val_eq, hback,
          hs2, hs1, Std.Array.val_to_slice]
        rfl
      step with padded_block_spec 136#usize (by decide) input3 shakePad (prfInput seed it.start.val)
        (by rw [MlKemCbd.prfInput_length]; omega) hin as ⟨y, hy⟩
      step as ⟨st1, hst1⟩
      have hst1j : ∀ j < 3, st1.val[j]! = st.val[j]! := by
        intro j hj
        rw [hst1, array_set_getElem! _ _ _ _ (by simp), ite_eq_right (by scalar_tac)]
      have hst13 : st1.val[3]! = y := by
        rw [hst1, array_set_getElem! _ _ _ _ (by simp), ite_eq_left (by simp)]
      step with keygen_row_block_spec h M st1 it.start (by omega)
        (fun j hj => by rw [hst1j j hj]; exact hst j hj) out hout as ⟨st2, out2, hst2, hout2, h3⟩
      step as ⟨a1, ha1⟩
      step as ⟨a2, back1, ha2, hback1⟩
      step with Std.Array.to_slice_mut_spec as ⟨s3, back2, hs3, hback2⟩
      have hs3l : s3.length = 128 := by
        rw [show s3.length = s3.val.length from rfl, hs3]; simp
      step with store_bytes_spec a1 s3 (by omega) as ⟨s4, hs4l, hs4⟩
      refine ⟨by omega, by omega, by rw [hst']; exact hst2, by rw [hst', Nat.mul_succ]; exact hout2, ?_, by omega⟩
      intro n hn'
      rw [hback1, array_set_getElem! _ _ _ _ (by simp; omega)]
      split
      · rename_i hnt
        subst hnt
        rw [hback2, Std.Array.from_slice_val _ _ (by
            rw [show s4.val.length = s4.length from rfl, hs4l, hs3l]; rfl), hs4, hs3l, ha1,
          ← getElem!_pos st2.val 3 (by simp), h3, hst13, hy,
          shake256, sponge, squeeze_block 136 128 _ (by omega)
            (by rw [length_absorb 136 zeros _ (List.length_replicate ..)]; omega)]
      · exact hsmp n (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have h2 : it.start.val = 2 := by omega
      rw [h2] at hst hout hsmp
      simp only [WP.spec_ok]
      exact ⟨hst, hout, hsmp⟩
  · exact ⟨hit, he, hs, ho, hn⟩

/-- `shake128_keygen_row_noise` squeezes the first three blocks of each
matrix sponge, returning the sponges having squeezed them, and computes
SHAKE256's first 128 bytes on `σ ‖ 0` and `σ ‖ 1`. -/
theorem shake128_keygen_row_noise_spec (h : RunsSha3) (M : ℕ → List Byte)
    (inputs : Std.Array (Std.Array U8 40#usize) 3#usize) (hin : RowInputs inputs M)
    (seed : Std.Array U8 32#usize) (samples : Std.Array (Std.Array U8 128#usize) 2#usize)
    (output : Std.Array (Std.Array U8 504#usize) 3#usize) :
    mid.sha3.shake128_keygen_row_noise inputs seed samples output ⦃ r =>
      (∀ j < 3, Squeezing (r.1.val[j]!) shakePad (M j) 3) ∧
        (∀ n < 2, bv (r.2.1.val[n]!).val = shake256 (prfInput seed n) 128) ∧
        ∀ j < 3, bv (r.2.2.val[j]!).val = shake128 (M j) 504 ⦄ := by
  unfold mid.sha3.shake128_keygen_row_noise
  step with keygen_row_states_spec M inputs hin _ as ⟨st, hst, _hst3⟩
  step with noise_loop_spec h M seed { start := 0#usize, «end» := 2#usize } samples output st
    (by simp) (by simp) hst (by intro j hj; simp [squeeze]) (fun n hn => absurd hn (by simp))
    as ⟨smp, out, st1, hst1, hout1, hsmp⟩
  step with keygen_row_block_spec h M st1 2#usize (by decide) hst1 out hout1 as ⟨st2, out2, hst2, hout2, _h3⟩
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step with keygen_row_tails_spec M st2 hst2 a1 a2 a3 (by rw [ha1, getElem!_pos]) (by rw [ha2, getElem!_pos])
    (by rw [ha3, getElem!_pos]) as ⟨t, ht⟩
  exact ⟨ht, hsmp, rowOut_full out2 M hout2⟩

/-! ## The hash lane -/

/-- The bytes of the first `n` of `blocks`. -/
abbrev flatBlocks (blocks : List (Std.Array U8 136#usize)) (n : ℕ) : List U8 :=
  (blocks.take n).flatMap (·.val)

theorem flatBlocks_succ (blocks : List (Std.Array U8 136#usize)) (n : ℕ) (hn : n < blocks.length) :
    flatBlocks blocks (n + 1) = flatBlocks blocks n ++ (blocks[n]!).val := by
  unfold flatBlocks
  rw [List.take_add_one, List.getElem?_eq_getElem hn, List.flatMap_append, getElem!_pos blocks n hn]
  simp

theorem flatBlocks_length (blocks : List (Std.Array U8 136#usize)) (n : ℕ) :
    (flatBlocks blocks n).length = 136 * min n blocks.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n < blocks.length
    · rw [flatBlocks_succ _ _ hn, List.length_append, ih, (blocks[n]!).property]
      rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      simp; ring
    · rw [show flatBlocks blocks (n + 1) = flatBlocks blocks n by
        simp [flatBlocks, List.take_of_length_le (show blocks.length ≤ n + 1 by omega),
          List.take_of_length_le (show blocks.length ≤ n by omega)], ih]
      rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

theorem flatBlocks_all (blocks : List (Std.Array U8 136#usize)) (n : ℕ) (hn : blocks.length ≤ n) :
    flatBlocks blocks n = blocks.flatMap (·.val) := by
  unfold flatBlocks
  rw [List.take_of_length_le hn]

/-- The hash loop: the fourth lane absorbs `blocks`, one a permutation, and
`a` takes it once the last is in. -/
theorem hash_loop_spec (h : RunsSha3) (M : ℕ → List Byte) (m : List U8) (hm : m.length % 136 = 0)
    (blocks : Slice (Std.Array U8 136#usize)) (hbl : blocks.length ≤ 3) (a0 : Std.Array U64 25#usize)
    (iter : core.ops.range.Range Usize) (a : Std.Array U64 25#usize)
    (output : Std.Array (Std.Array U8 504#usize) 3#usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize)
    (hit : iter.start.val ≤ 3) (he : iter.end.val = 3) (hs : RowStates states M iter.start.val)
    (ho : RowOut output M (168 * iter.start.val))
    (hl : iter.start.val ≤ blocks.length →
      sbl (states.val[3]!).val = absorb 136 zeros (bv (m ++ flatBlocks blocks.val iter.start.val)))
    (ha : (iter.start.val < blocks.length → a = a0) ∧
      (blocks.length ≤ iter.start.val → sbl a.val = absorb 136 zeros (bv (m ++ flatBlocks blocks.val 3)))) :
    mid.sha3.shake128_keygen_row_hash_loop iter a blocks output states ⦃ r =>
      RowStates r.2.2 M 3 ∧ RowOut r.2.1 M 504 ∧
        sbl r.1.val = absorb 136 zeros (bv (m ++ flatBlocks blocks.val 3)) ⦄ := by
  unfold mid.sha3.shake128_keygen_row_hash_loop
  apply loop.spec_decr_nat (fun y => 3 - y.1.start.val)
    (fun y => y.1.start.val ≤ 3 ∧ y.1.end.val = 3 ∧ RowStates y.2.2.2 M y.1.start.val ∧
      RowOut y.2.2.1 M (168 * y.1.start.val) ∧
      (y.1.start.val ≤ blocks.length →
        sbl (y.2.2.2.val[3]!).val = absorb 136 zeros (bv (m ++ flatBlocks blocks.val y.1.start.val))) ∧
      (y.1.start.val < blocks.length → y.2.1 = a0) ∧
      (blocks.length ≤ y.1.start.val → sbl y.2.1.val = absorb 136 zeros (bv (m ++ flatBlocks blocks.val 3))))
  · rintro ⟨it, a', out, st⟩ ⟨hs', he', hst, hout, hlane, ha1, ha2⟩
    simp only at hs' he' hst hout hlane ha1 ha2 ⊢
    unfold mid.sha3.shake128_keygen_row_hash_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      have hen' : it'.end.val = it.end.val := by rw [hen]
      have hlen : (Slice.len blocks).val = blocks.length := Slice.len_val blocks
      -- The lane before the permutation: the block XORed in, or untouched.
      apply WP.spec_bind (Pₘ := fun st1 : States4 =>
        (∀ j < 3, st1.val[j]! = st.val[j]!) ∧
          (it.start.val < blocks.length → keccakF (sbl (st1.val[3]!).val) =
            absorb 136 zeros (bv (m ++ flatBlocks blocks.val (it.start.val + 1)))))
      · split
        · rename_i hb
          have hb' : it.start.val < blocks.length := by scalar_tac
          step as ⟨a1, back, ha1', hback⟩
          step as ⟨a2, ha2'⟩
          step as ⟨s, hs⟩
          have hsl : s.length = 136 := by
            rw [show s.length = s.val.length from rfl, hs, Std.Array.val_to_slice]; simp
          step with add_bytes_spec a1 0#usize s (by simp [hsl]) as ⟨a3, ha3⟩
          refine ⟨fun j hj => by rw [hback, array_set_getElem! _ _ _ _ (by simp), ite_eq_right (by scalar_tac)],
            fun _ => ?_⟩
          have hbl' : it.start.val < blocks.val.length := hb'
          have hP : (bv (m ++ flatBlocks blocks.val it.start.val)).length % 136 = 0 := by
            rw [bv_length, List.length_append, flatBlocks_length, Nat.min_eq_left (by omega)]
            omega
          have hB : (bv (blocks.val[it.start.val]!).val).length = 136 := by
            rw [bv_length]; exact (blocks.val[it.start.val]!).property
          rw [hback, array_set_getElem! _ _ _ _ (by simp), ite_eq_left (by simp), ha3, ha1',
            ← getElem!_pos st.val 3 (by simp), hlane (by omega), hs, Std.Array.val_to_slice, ha2',
            ← getElem!_pos blocks.val it.start.val hbl', flatBlocks_succ _ _ hb', ← List.append_assoc,
            bv_app (m ++ flatBlocks blocks.val it.start.val) (blocks.val[it.start.val]!).val,
            absorb_append_block 136 (by omega) _ _ _ hP hB]
        · rename_i hb
          have hb' : ¬ it.start.val < blocks.length := by scalar_tac
          exact (WP.spec_ok _).2 ⟨fun _ _ => rfl, fun h' => absurd h' hb'⟩
      · rintro st1 ⟨hst1j, hst13⟩
        step with keygen_row_block_spec h M st1 it.start (by omega)
          (fun j hj => by rw [hst1j j hj]; exact hst j hj) out hout as ⟨st2, out2, hst2, hout2, h3⟩
        step as ⟨i1, hi1⟩
        have hfin : ∀ a'' : Std.Array U64 25#usize,
            (it'.start.val < blocks.length → a'' = a0) →
            (blocks.length ≤ it'.start.val → sbl a''.val = absorb 136 zeros (bv (m ++ flatBlocks blocks.val 3))) →
            it'.start.val ≤ 3 ∧ it'.end.val = 3 ∧ RowStates st2 M it'.start.val ∧
              RowOut out2 M (168 * it'.start.val) ∧
              (it'.start.val ≤ blocks.length →
                sbl (st2.val[3]!).val = absorb 136 zeros (bv (m ++ flatBlocks blocks.val it'.start.val))) ∧
              (it'.start.val < blocks.length → a'' = a0) ∧
              (blocks.length ≤ it'.start.val → sbl a''.val = absorb 136 zeros (bv (m ++ flatBlocks blocks.val 3))) ∧
            3 - it'.start.val < 3 - it.start.val := by
          intro a'' h1 h2
          refine ⟨by omega, by omega, by rw [hst']; exact hst2, by rw [hst', Nat.mul_succ]; exact hout2,
            fun hle => ?_, h1, h2, by omega⟩
          rw [h3, hst13 (by omega), hst']
        split
        · rename_i heq
          have heq' : it.start.val + 1 = blocks.length := by scalar_tac
          step as ⟨a4, ha4⟩
          apply hfin
          · intro h'; omega
          · intro _
            rw [ha4, ← getElem!_pos st2.val 3 (by simp), h3, hst13 (by omega), heq']
            rw [flatBlocks_all blocks.val blocks.length le_rfl,
              flatBlocks_all blocks.val 3 (by show blocks.length ≤ 3; exact hbl)]
        · rename_i hne
          have hne' : it.start.val + 1 ≠ blocks.length := by scalar_tac
          exact (WP.spec_ok _).2 (hfin a' (fun h' => ha1 (by omega)) (fun h' => ha2 (by omega)))
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have h3 : it.start.val = 3 := by omega
      rw [h3] at hst hout ha2
      simp only [WP.spec_ok]
      exact ⟨hst, hout, ha2 hbl⟩
  · exact ⟨hit, he, hs, ho, hl, ha.1, ha.2⟩

/-- `shake128_keygen_row_hash` squeezes the first three blocks of each matrix
sponge, returning the sponges having squeezed them, and its context, which
had hashed `m`, a whole number of blocks, has then hashed `blocks` too. -/
theorem shake128_keygen_row_hash_spec (h : RunsSha3) (M : ℕ → List Byte)
    (inputs : Std.Array (Std.Array U8 40#usize) 3#usize) (hin : RowInputs inputs M)
    (hash : mid.sha3.Sha3Context 136#usize 32#usize) (m : List U8) (hc : Sha3Hashed hash m)
    (hm : m.length % 136 = 0) (blocks : Slice (Std.Array U8 136#usize)) (hbl : blocks.length ≤ 3)
    (output : Std.Array (Std.Array U8 504#usize) 3#usize) :
    mid.sha3.shake128_keygen_row_hash inputs hash blocks output ⦃ r =>
      (∀ j < 3, Squeezing (r.1.val[j]!) shakePad (M j) 3) ∧
        Sha3Hashed r.2.1 (m ++ blocks.val.flatMap (·.val)) ∧
        ∀ j < 3, bv (r.2.2.val[j]!).val = shake128 (M j) 504 ⦄ := by
  obtain ⟨P, r, hPr, hP, hr, hu, hs⟩ := hc
  have h136 : (136#usize).val = 136 := rfl
  rw [h136] at hP hr hs
  have hr0 : r = [] := by
    apply List.eq_nil_of_length_eq_zero
    have : (bv m).length % 136 = 0 := by rw [bv_length]; exact hm
    rw [hPr, List.length_append] at this
    omega
  subst hr0
  rw [List.append_nil] at hPr
  have hused : hash.sponge.used = 0#usize := by
    simp only [List.length_nil] at hu
    scalar_tac
  have hs' : sbl hash.sponge.s.val = absorb 136 zeros (bv m) := by
    rw [hs, ← hPr, xorAt_nil]
  unfold mid.sha3.shake128_keygen_row_hash
  step with massert_spec _ hused
  have hlen : (Slice.len blocks).val = blocks.length := Slice.len_val blocks
  step with massert_spec _ (by show (Slice.len blocks).val ≤ (3#usize).val; rw [hlen]; exact hbl)
  step with keygen_row_states_spec M inputs hin _ as ⟨st, hst, hst3⟩
  step with hash_loop_spec h M m hm blocks hbl hash.sponge.s { start := 0#usize, «end» := 3#usize }
    hash.sponge.s output st (by simp) (by simp) hst (by intro j hj; simp [squeeze])
    (fun _ => by rw [hst3]; simp [flatBlocks, hs']) ⟨fun _ => rfl, fun h0 => by
      have h00 : ({ start := 0#usize, «end» := 3#usize } : core.ops.range.Range Usize).start.val = 0 := rfl
      have : blocks.val = [] := List.eq_nil_of_length_eq_zero (by
        rw [show blocks.val.length = blocks.length from rfl]; omega)
      unfold flatBlocks
      rw [this, List.take_nil, List.flatMap_nil, List.append_nil]
      exact hs'⟩
    as ⟨a, out, st1, hst1, hout1, ha⟩
  step as ⟨a1, ha1⟩
  step as ⟨a2, ha2⟩
  step as ⟨a3, ha3⟩
  step with keygen_row_tails_spec M st1 hst1 a1 a2 a3 (by rw [ha1, getElem!_pos]) (by rw [ha2, getElem!_pos])
    (by rw [ha3, getElem!_pos]) as ⟨t, ht⟩
  refine ⟨ht, ?_, rowOut_full out M hout1⟩
  have hfl : (blocks.val.flatMap (·.val)).length = 136 * blocks.val.length := by
    have := flatBlocks_length blocks.val blocks.val.length
    unfold flatBlocks at this
    rw [List.take_of_length_le (le_refl _), Nat.min_self] at this
    exact this
  have hf3 : flatBlocks blocks.val 3 = blocks.val.flatMap (·.val) := by
    unfold flatBlocks
    rw [List.take_of_length_le (by rw [show blocks.val.length = blocks.length from rfl]; omega)]
  refine ⟨bv (m ++ blocks.val.flatMap (·.val)), [], by simp, ?_, by simp, by simp [hused], ?_⟩
  · rw [bv_length, List.length_append, hfl, h136]
    omega
  · rw [xorAt_nil, ← hf3]
    exact ha

/-! ## A row's polynomials -/

/-- The SHAKE128 input of row `i`, column `j` of ML-KEM-768's matrix: `ρ ‖ j ‖ i`. -/
abbrev rowMsg (rho : Std.Array U8 32#usize) (i j : ℕ) : List Byte := bv rho.val ++ [(j : Byte), (i : Byte)]

/-- `keygen_inputs` lays out row `row`'s three SHAKE128 inputs. -/
theorem keygen_inputs_spec (rho : Std.Array U8 32#usize) (row : U8) :
    mid.mlkem.sample_ntt.keygen_inputs rho row ⦃ inputs => RowInputs inputs (rowMsg rho row.val) ⦄ := by
  unfold mid.mlkem.sample_ntt.keygen_inputs
  step with shake_input_spec rho false row 0#u8 as ⟨a0, ha0⟩
  step with shake_input_spec rho false row 1#u8 as ⟨a1, ha1⟩
  step with shake_input_spec rho false row 2#u8 as ⟨a2, ha2⟩
  have hr : (bv rho.val).length = 32 := by simp [bv, rho.property]
  intro j hj
  refine ⟨by simp [rowMsg, hr], ?_⟩
  have hrow : row.bv = ((row.val : ℕ) : Byte) := u8_bv row row.val rfl
  interval_cases j
  · show bv a0.val = _
    rw [ha0, hrow, u8_bv 0#u8 0 rfl]
    simp [rowMsg]
  · show bv a1.val = _
    rw [ha1, hrow, u8_bv 1#u8 1 rfl]
    simp [rowMsg]
  · show bv a2.val = _
    rw [ha2, hrow, u8_bv 2#u8 2 rfl]
    simp [rowMsg]

/-- `keygen_unpack` writes each polynomial of a row as SHAKE128's first 256
candidates below `q` on its input, in the NTT domain's order. -/
theorem keygen_unpack_spec (hv : Simd) (h : RunsSha3) (M : ℕ → List Byte) (F : ℕ → Polynomial)
    (hH : ∀ j < 3, Halts (M j))
    (hF : ∀ j < 3, ∀ out : List I16, Sampled (M j) out → Holds 0 3328 256 out (F j))
    (samples : Std.Array (Std.Array U8 504#usize) 3#usize)
    (hsm : ∀ j < 3, bv (samples.val[j]!).val = shake128 (M j) 504)
    (tails : Std.Array (mid.sha3.SqueezingSponge 168#usize) 3#usize)
    (ht : ∀ j < 3, Squeezing (tails.val[j]!) shakePad (M j) 3) (output : Std.Array Poly 3#usize) :
    mid.mlkem.sample_ntt.keygen_unpack samples tails output ⦃ r =>
      ∀ j < 3, NHolds 0 3328 (r.2.val[j]!).val (F j) ⦄ := by
  unfold mid.mlkem.sample_ntt.keygen_unpack mid.mlkem.sample_ntt.keygen_unpack_loop
  apply WP.spec_mono (range_loop' 3 (fun i (s : Std.Array (mid.sha3.SqueezingSponge 168#usize) 3#usize ×
      Std.Array Poly 3#usize) =>
      (∀ j < i, NHolds 0 3328 (s.2.val[j]!).val (F j)) ∧ ∀ j, i ≤ j → j < 3 → Squeezing (s.1.val[j]!) shakePad (M j) 3)
    (fun r => ∀ j < 3, NHolds 0 3328 (r.2.val[j]!).val (F j)) _ ?_ { start := 0#usize, «end» := 3#usize }
    (tails, output) (by simp) (by simp) ⟨fun j hj => absurd hj (by simp), fun j _ hj => ht j hj⟩)
  · intro r hr; exact hr
  · rintro it ⟨tls, outs⟩ he hs ⟨hdone, htls⟩
    simp only at hdone htls ⊢
    unfold mid.mlkem.sample_ntt.keygen_unpack_loop.body
    step as ⟨o, it1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have ht3 : it.start.val < 3 := by omega
      step as ⟨a, ha⟩
      step as ⟨ss, back, hss, hback⟩
      step as ⟨a1, back1, ha1, hback1⟩
      have hsm' : bv a.val = shake128 (M it.start.val) 504 := by
        rw [ha, ← getElem!_pos samples.val it.start.val (by simp; omega)]
        exact hsm _ ht3
      have hss' : Squeezing ss shakePad (M it.start.val) 3 := by
        rw [hss, ← getElem!_pos tls.val it.start.val (by simp; omega)]
        exact htls _ le_rfl ht3
      step with sample_from_spec hv h (M it.start.val) (hH _ ht3) a hsm' ss hss' a1 as ⟨ss1, a2, hv2⟩
      step as ⟨a3, back2, ha3, hback2⟩
      have ha3' : a3 = a2 := by
        rw [ha3, hback1]
        simp only [Std.Array.set_val_eq]
        rw [← getElem!_pos _ it.start.val (by simp; omega), getElem!_set_self _ _ _ (by simp; omega)]
      step with poly_unpack_spec hv a3 0 3328 (F it.start.val) (by rw [ha3']; exact hF _ ht3 _ hv2)
        as ⟨a4, ha4⟩
      refine ⟨by rw [he1]; exact he, hst, ht3, ?_, ?_⟩
      · intro j hj
        rw [hback2, hback1, Std.Array.set_val_eq, Std.Array.set_val_eq, List.set_set]
        by_cases hji : j = it.start.val
        · subst hji
          rw [getElem!_set_self _ _ _ (by simp; omega)]
          exact ha4
        · rw [getElem!_set_ne _ _ _ _ (Ne.symm hji)]
          exact hdone j (by omega)
      · intro j hj hj3
        rw [hback, Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
        exact htls j (by omega) hj3
    · obtain ⟨rfl, hst⟩ := ho
      apply (WP.spec_ok _).2
      have : it.start.val = 3 := by omega
      rw [this] at hdone
      exact hdone

theorem rowMsg_eq (rho : Std.Array U8 32#usize) (ρ : 𝔹 32) (hρ : bv rho.val = ρ.toList) (i j : ℕ) :
    rowMsg rho i j = (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList := by
  rw [vappend_toList, vappend_toList]
  show bv rho.val ++ [(j : Byte), (i : Byte)] = _
  rw [hρ]
  simp

/-- Row `i`, column `j` of ML-KEM-768's matrix, sampled: `SampleNTT(ρ ‖ j ‖ i)`. -/
theorem row_holds (rho : Std.Array U8 32#usize) (ρ : 𝔹 32) (hρ : bv rho.val = ρ.toList) (i : ℕ)
    (hH : ∀ j : ℕ, j < 3 → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) (j : ℕ) (hj : j < 3)
    (out : List I16) (hs : Sampled (rowMsg rho i j) out) :
    Holds 0 3328 256 out (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])) := by
  rw [rowMsg_eq rho ρ hρ] at hs
  exact sampled_holds _ (hH j hj) out hs

/-- `keygen_row_noise` samples row `row` of ML-KEM-768's matrix, and
SHAKE256's first 128 bytes on `σ ‖ 0` and `σ ‖ 1`. -/
theorem keygen_row_noise_spec (hv : Simd) (h : RunsSha3) (rho : Std.Array U8 32#usize) (ρ : 𝔹 32)
    (hρ : bv rho.val = ρ.toList) (row : U8) (i : ℕ) (hi : row.val = i)
    (hH : ∀ j : ℕ, j < 3 → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList)
    (seed : Std.Array U8 32#usize) (noise : Std.Array (Std.Array U8 128#usize) 2#usize)
    (output : Std.Array Poly 3#usize) :
    mid.mlkem.sample_ntt.keygen_row_noise rho row seed noise output ⦃ r =>
      (∀ n < 2, bv (r.1.val[n]!).val = shake256 (prfInput seed n) 128) ∧
        ∀ j : ℕ, j < 3 → NHolds 0 3328 (r.2.val[j]!).val (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])) ⦄ := by
  subst hi
  unfold mid.mlkem.sample_ntt.keygen_row_noise
  step with keygen_inputs_spec rho row as ⟨inputs, hin⟩
  step with shake128_keygen_row_noise_spec h _ inputs hin seed noise _ as ⟨t, n1, smp, ht, hn, hsm⟩
  step with keygen_unpack_spec hv h (rowMsg rho row.val)
    (fun j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[((row.val : ℕ) : Byte)]))
    (fun j hj => by rw [rowMsg_eq rho ρ hρ]; exact hH j hj) (row_holds rho ρ hρ row.val hH) smp hsm t ht output
    as ⟨t2, out, hout⟩
  exact ⟨hn, hout⟩

/-- `keygen_row_hash` samples row `row` of ML-KEM-768's matrix, and its
context, which had hashed `m`, a whole number of blocks, has then hashed
`blocks` too. -/
theorem keygen_row_hash_spec (hv : Simd) (h : RunsSha3) (rho : Std.Array U8 32#usize) (ρ : 𝔹 32)
    (hρ : bv rho.val = ρ.toList) (row : U8) (i : ℕ) (hi : row.val = i)
    (hH : ∀ j : ℕ, j < 3 → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList)
    (hash : mid.sha3.Sha3Context 136#usize 32#usize) (m : List U8) (hc : Sha3Hashed hash m)
    (hm : m.length % 136 = 0) (blocks : Slice (Std.Array U8 136#usize)) (hbl : blocks.length ≤ 3)
    (output : Std.Array Poly 3#usize) :
    mid.mlkem.sample_ntt.keygen_row_hash rho row hash blocks output ⦃ r =>
      Sha3Hashed r.1 (m ++ blocks.val.flatMap (·.val)) ∧
        ∀ j : ℕ, j < 3 → NHolds 0 3328 (r.2.val[j]!).val (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])) ⦄ := by
  subst hi
  unfold mid.mlkem.sample_ntt.keygen_row_hash
  step with keygen_inputs_spec rho row as ⟨inputs, hin⟩
  step with shake128_keygen_row_hash_spec h _ inputs hin hash m hc hm blocks hbl _ as ⟨t, hash1, smp, ht, hh, hsm⟩
  step with keygen_unpack_spec hv h (rowMsg rho row.val)
    (fun j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[((row.val : ℕ) : Byte)]))
    (fun j hj => by rw [rowMsg_eq rho ρ hρ]; exact hH j hj) (row_holds rho ρ hρ row.val hH) smp hsm t ht output
    as ⟨t2, out, hout⟩
  exact ⟨hh, hout⟩

/-- `keygen_unpack` without a termination hypothesis: it never fails, and if it
returns, `SampleNTT` finishes on all three inputs and the row holds their
unpacked polynomials. -/
theorem keygen_unpack_dspec (hv : Simd) (h : RunsSha3) (M : ℕ → List Byte) (F : ℕ → Polynomial)
    (hF : ∀ j < 3, Halts (M j) → ∀ out : List I16, Sampled (M j) out → Holds 0 3328 256 out (F j))
    (samples : Std.Array (Std.Array U8 504#usize) 3#usize)
    (hsm : ∀ j < 3, bv (samples.val[j]!).val = shake128 (M j) 504)
    (tails : Std.Array (mid.sha3.SqueezingSponge 168#usize) 3#usize)
    (ht : ∀ j < 3, Squeezing (tails.val[j]!) shakePad (M j) 3) (output : Std.Array Poly 3#usize) :
    mid.mlkem.sample_ntt.keygen_unpack samples tails output ⦃ r =>
      (∀ j < 3, Halts (M j)) ∧ ∀ j < 3, NHolds 0 3328 (r.2.val[j]!).val (F j) ⦄div := by
  unfold mid.mlkem.sample_ntt.keygen_unpack mid.mlkem.sample_ntt.keygen_unpack_loop
  refine range_loop_dspec 3 (fun i (s : Std.Array (mid.sha3.SqueezingSponge 168#usize) 3#usize ×
      Std.Array Poly 3#usize) =>
      (∀ j < i, Halts (M j)) ∧ (∀ j < i, NHolds 0 3328 (s.2.val[j]!).val (F j)) ∧
      ∀ j, i ≤ j → j < 3 → Squeezing (s.1.val[j]!) shakePad (M j) 3)
    (fun (r : Std.Array (mid.sha3.SqueezingSponge 168#usize) 3#usize × Std.Array Poly 3#usize) =>
      (∀ j < 3, Halts (M j)) ∧ ∀ j < 3, NHolds 0 3328 (r.2.val[j]!).val (F j)) _ ?_
    { start := 0#usize, «end» := 3#usize } (tails, output) (by simp) (by simp)
    ⟨fun j hj => absurd hj (by simp), fun j hj => absurd hj (by simp), fun j _ hj => ht j hj⟩
  rintro it ⟨tls, outs⟩ he hs ⟨hHdone, hdone, htls⟩
  simp only at hHdone hdone htls ⊢
  unfold mid.mlkem.sample_ntt.keygen_unpack_loop.body
  step as ⟨o, it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    simp only
    have ht3 : it.start.val < 3 := by omega
    step as ⟨a, ha⟩
    step as ⟨ss, back, hss, hback⟩
    step as ⟨a1, back1, _, hback1⟩
    have hsm' : bv a.val = shake128 (M it.start.val) 504 := by
      rw [ha, ← getElem!_pos samples.val it.start.val (by simp; omega)]
      exact hsm _ ht3
    have hss' : Squeezing ss shakePad (M it.start.val) 3 := by
      rw [hss, ← getElem!_pos tls.val it.start.val (by simp; omega)]
      exact htls _ le_rfl ht3
    step with dspec_of_spec_and_halts
      (fun hH => sample_from_spec hv h (M it.start.val) hH a hsm' ss hss' a1)
      (sample_from_dspec hv h (M it.start.val) a hsm' ss hss' a1) as ⟨ss1, a2, hHj, hv2⟩
    step as ⟨a3, back2, ha3, hback2⟩
    have ha3' : a3 = a2 := by
      rw [ha3, hback1]
      simp only [Std.Array.set_val_eq]
      rw [← getElem!_pos _ it.start.val (by simp; omega), getElem!_set_self _ _ _ (by simp; omega)]
    step with poly_unpack_spec hv a3 0 3328 (F it.start.val) (by rw [ha3']; exact hF _ ht3 hHj _ hv2) as ⟨a4, ha4⟩
    apply (WP.dspec_ok _).2; dsimp only
    refine ⟨by rw [he1]; exact he, hst, ht3, fun j hj => ?_, fun j hj => ?_, fun j hj hj3 => ?_⟩
    · by_cases hji : j = it.start.val
      · subst hji; exact hHj
      · exact hHdone j (by omega)
    · rw [hback2, hback1, Std.Array.set_val_eq, Std.Array.set_val_eq, List.set_set]
      by_cases hji : j = it.start.val
      · subst hji
        rw [getElem!_set_self _ _ _ (by simp; omega)]
        exact ha4
      · rw [getElem!_set_ne _ _ _ _ (Ne.symm hji)]
        exact hdone j (by omega)
    · rw [hback, Std.Array.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
      exact htls j (by omega) hj3
  · obtain ⟨rfl, _⟩ := ho
    apply (WP.dspec_ok _).2
    have : it.start.val = 3 := by omega
    rw [this] at hHdone hdone
    exact ⟨hHdone, hdone⟩

/-- `keygen_row_noise` without a termination hypothesis. -/
theorem keygen_row_noise_dspec (hv : Simd) (h : RunsSha3) (rho : Std.Array U8 32#usize) (ρ : 𝔹 32)
    (hρ : bv rho.val = ρ.toList) (row : U8) (i : ℕ) (hi : row.val = i)
    (seed : Std.Array U8 32#usize) (noise : Std.Array (Std.Array U8 128#usize) 2#usize)
    (output : Std.Array Poly 3#usize) :
    mid.mlkem.sample_ntt.keygen_row_noise rho row seed noise output ⦃ r =>
      (∀ j : ℕ, j < 3 → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) ∧
        (∀ n < 2, bv (r.1.val[n]!).val = shake256 (prfInput seed n) 128) ∧
        ∀ j : ℕ, j < 3 → NHolds 0 3328 (r.2.val[j]!).val (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])) ⦄div := by
  subst hi
  unfold mid.mlkem.sample_ntt.keygen_row_noise
  step with keygen_inputs_spec rho row as ⟨inputs, hin⟩
  step with shake128_keygen_row_noise_spec h _ inputs hin seed noise _ as ⟨t, n1, smp, ht, hn, hsm⟩
  step with keygen_unpack_dspec hv h (rowMsg rho row.val)
    (fun j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[((row.val : ℕ) : Byte)]))
    (fun j hj hHj out hs => by
      rw [rowMsg_eq rho ρ hρ] at hHj hs
      exact sampled_holds _ hHj out hs) smp hsm t ht output as ⟨t2, out, hH, hout⟩
  apply (WP.dspec_ok _).2
  refine ⟨fun j hj => ?_, hn, hout⟩
  have := hH j hj
  rwa [rowMsg_eq rho ρ hρ] at this

/-- `keygen_row_hash` without a termination hypothesis. -/
theorem keygen_row_hash_dspec (hv : Simd) (h : RunsSha3) (rho : Std.Array U8 32#usize) (ρ : 𝔹 32)
    (hρ : bv rho.val = ρ.toList) (row : U8) (i : ℕ) (hi : row.val = i)
    (hash : mid.sha3.Sha3Context 136#usize 32#usize) (m : List U8) (hc : Sha3Hashed hash m)
    (hm : m.length % 136 = 0) (blocks : Slice (Std.Array U8 136#usize)) (hbl : blocks.length ≤ 3)
    (output : Std.Array Poly 3#usize) :
    mid.mlkem.sample_ntt.keygen_row_hash rho row hash blocks output ⦃ r =>
      (∀ j : ℕ, j < 3 → Halts (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)]).toList) ∧
        Sha3Hashed r.1 (m ++ blocks.val.flatMap (·.val)) ∧
        ∀ j : ℕ, j < 3 → NHolds 0 3328 (r.2.val[j]!).val (SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[(i : Byte)])) ⦄div := by
  subst hi
  unfold mid.mlkem.sample_ntt.keygen_row_hash
  step with keygen_inputs_spec rho row as ⟨inputs, hin⟩
  step with shake128_keygen_row_hash_spec h _ inputs hin hash m hc hm blocks hbl _ as ⟨t, hash1, smp, ht, hh, hsm⟩
  step with keygen_unpack_dspec hv h (rowMsg rho row.val)
    (fun j => SampleNTT (ρ ‖ #v[(j : Byte)] ‖ #v[((row.val : ℕ) : Byte)]))
    (fun j hj hHj out hs => by
      rw [rowMsg_eq rho ρ hρ] at hHj hs
      exact sampled_holds _ hHj out hs) smp hsm t ht output as ⟨t2, out, hH, hout⟩
  apply (WP.dspec_ok _).2
  refine ⟨fun j hj => ?_, hh, hout⟩
  have := hH j hj
  rwa [rowMsg_eq rho ρ hρ] at this

/-! ## Lists the interleaved key generation assembles -/

/-- Chunks of `N` that tile a list flatten back to it. -/
theorem chunks_flat {N : Usize} (c : List (Std.Array U8 N)) (s : List U8) (k : ℕ) (hc : c.length = k)
    (hs : s.length = k * N.val) (h : ∀ i < k, (c[i]!).val = (s.drop (i * N.val)).take N.val) :
    c.flatMap (·.val) = s := by
  induction c generalizing s k with
  | nil =>
    simp only [List.length_nil] at hc
    subst hc
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hs
    simp [hs]
  | cons a t ih =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hc; omega⟩
    have h0 := h 0 (by omega)
    simp only [List.getElem!_cons_zero, Nat.zero_mul, List.drop_zero] at h0
    rw [List.flatMap_cons, h0, ih (s.drop N.val) k' (by simp at hc; omega)
      (by rw [List.length_drop, hs, Nat.succ_mul]; omega) (fun i hi => by
        have := h (i + 1) (by omega)
        rw [List.getElem!_cons_succ] at this
        rw [this, List.drop_drop]
        congr 2
        ring)]
    exact List.take_append_drop _ _

/-- Writing `S` at the end of `X` in `X ++ R`. -/
theorem setSlice!_app {α : Type} (X S R : List α) (h : S.length ≤ R.length) :
    (X ++ R).setSlice! X.length S = X ++ S ++ R.drop S.length := by
  simp only [List.setSlice!, List.drop_append]
  simp [Nat.min_eq_left h]

theorem setSlice!_app' {α : Type} (X S R : List α) (i : ℕ) (hi : X.length = i) (h : S.length ≤ R.length) :
    (X ++ R).setSlice! i S = X ++ S ++ R.drop S.length := by
  subst hi
  exact setSlice!_app X S R h

/-- A list of three. -/
theorem list3 {α : Type} (l : List α) (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, rfl⟩

/-- The encapsulation key's encoded rows, written in turn over its 1152 bytes. -/
theorem setSlice!_rows {α : Type} (E A B C : List α) (hE : E.length = 1152) (hA : A.length = 384)
    (hB : B.length = 384) (hC : C.length = 384) :
    E.setSlice! 0 A = A ++ E.drop 384 ∧
      (E.setSlice! 0 A).setSlice! 384 B = A ++ B ++ (E.drop 384).drop 384 ∧
      ((E.setSlice! 0 A).setSlice! 384 B).setSlice! 768 C = A ++ B ++ C := by
  have h0 : E.setSlice! 0 A = A ++ E.drop 384 := by
    have := setSlice!_app' [] A E 0 rfl (by omega)
    simpa [hA] using this
  have h1 : (E.setSlice! 0 A).setSlice! 384 B = A ++ B ++ (E.drop 384).drop 384 := by
    rw [h0, setSlice!_app' A B _ 384 hA (by simp [hB, hE]), hB]
  refine ⟨h0, h1, ?_⟩
  rw [h1, setSlice!_app' (A ++ B) C _ 768 (by simp [hA, hB]) (by simp [hE, hC]), hC]
  simp [hE]

/-- The bytes `H(ek)` absorbs: 272 of the first row's encoding, then 408
across it and the second's, then the rest of the key. -/
theorem hash_msg {α : Type} (A B C X1 X2 R : List α) (hA : A.length = 384) (hB : B.length = 384) :
    (A ++ X1).slice 0 272 ++ (A ++ B ++ X2).slice 272 680 ++ (A ++ B ++ C ++ R).drop 680 =
      A ++ B ++ C ++ R := by
  obtain ⟨A1, A2, rfl, hA1, hA2⟩ : ∃ A1 A2, A = A1 ++ A2 ∧ A1.length = 272 ∧ A2.length = 112 :=
    ⟨A.take 272, A.drop 272, (List.take_append_drop _ _).symm, by simp [hA], by simp [hA]⟩
  obtain ⟨B1, B2, rfl, hB1, hB2⟩ : ∃ B1 B2, B = B1 ++ B2 ∧ B1.length = 296 ∧ B2.length = 88 :=
    ⟨B.take 296, B.drop 296, (List.take_append_drop _ _).symm, by simp [hB], by simp [hB]⟩
  have h1 : (A1 ++ A2 ++ X1).slice 0 272 = A1 := by
    simp only [List.slice, List.drop_zero, Nat.sub_zero, List.append_assoc]
    exact List.take_left' hA1
  have h2 : (A1 ++ A2 ++ (B1 ++ B2) ++ X2).slice 272 680 = A2 ++ B1 := by
    simp only [List.slice]
    rw [show A1 ++ A2 ++ (B1 ++ B2) ++ X2 = A1 ++ ((A2 ++ B1) ++ (B2 ++ X2)) by simp only [List.append_assoc],
      List.drop_left' hA1]
    exact List.take_left' (by simp [hA2, hB1])
  have h3 : (A1 ++ A2 ++ (B1 ++ B2) ++ C ++ R).drop 680 = B2 ++ C ++ R := by
    rw [show A1 ++ A2 ++ (B1 ++ B2) ++ C ++ R = (A1 ++ A2 ++ B1) ++ (B2 ++ C ++ R) by
      simp only [List.append_assoc]]
    exact List.drop_left' (by simp [hA1, hA2, hB1])
  rw [h1, h2, h3]
  simp only [List.append_assoc]

end MlKemKeygenRow

end rind.x86_64
