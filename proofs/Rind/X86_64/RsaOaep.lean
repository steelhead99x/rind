module
public import Rind.X86_64.RsaPadding
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# RSA-OAEP's encoding and decoding on x86_64

`encode_oaep` is RFC 8017's EME-OAEP encoding and `decode_oaep` its
decoding, as `Rind.Rsa` transliterates them, over any hash meeting
`HashSpec` whose zeroed output is as long as its digests. `encode_oaep`
refuses a message too long for the modulus, and otherwise writes the
encoding for the seed returned by the length-preserving draw, or fails
as the draw does. `decode_oaep`, which folds each check into a mask and
finds the `0x01` by a scan of every octet, returns RFC 8017's message for
every `EM` RFC 8017 decodes, and `DecryptFailed` for every other.
-/

namespace rind.x86_64

open rind.x86_64.rsa

/-- The system source on a fresh seed region, including its failure case. -/
theorem oaep_seed_draw {L : Usize} (hf : getrandom.Returns L) (src : Slice U8)
    (hz : src.val = List.replicate L.val 0#u8) :
    ∃ r rng' seed, mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill () src = ok (r, rng', seed) ∧
      seed.length = L.val ∧ ∀ e, r = .Err e → e = .RngFailed := by
  have heq : src = (Array.repeat L 0#u8).to_slice := by
    apply Slice.ext
    rw [hz, Array.val_to_slice, Array.repeat_val]
  subst src
  obtain ⟨r, seed, hr⟩ := getrandom.fill_returns hf
  have hl : seed.length = L.val := by
    rw [getrandom.fill_length hr, Slice.length, Array.val_to_slice, Array.repeat_val, List.length_replicate]
  rcases r with _ | e
  · exact ⟨.Ok (), (), seed, by simp [mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill, hr,
      core.result.Result.map_err], hl, by simp⟩
  · exact ⟨.Err .RngFailed, (), seed, by simp [mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill,
      hr, core.result.Result.map_err,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once],
      hl, by simp⟩

/-! ## Slices -/

private theorem get_to_spec (s : Slice U8) (n : Usize) (hn : n.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice U8) s ⟨n⟩
      ⦃ r => ∃ p, r = some p ∧ p.length = n.val ∧ p.val = s.val.take n.val ⦄ := by
  unfold core.slice.Slice.get
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.get, hn, ite_true, WP.spec_ok]
  refine ⟨_, rfl, ?_, by simp [List.slice]⟩
  simp [Slice.length, List.slice, Nat.min_eq_left hn]

private theorem get_from_spec (s : Slice U8) (n : Usize) (hn : n.val ≤ s.length) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice U8) s ⟨n⟩
      ⦃ r => ∃ p, r = some p ∧ p.length = s.length - n.val ∧ p.val = s.val.drop n.val ⦄ := by
  unfold core.slice.Slice.get
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.get, hn, ite_true, WP.spec_ok]
  refine ⟨_, rfl, ?_, by simp⟩
  simp [Slice.length]

/-- Two lists of one length that agree at each index are equal. -/
theorem list_ext_getElem! {α : Type} [Inhabited α] (a b : List α) (hl : a.length = b.length)
    (h : ∀ p < a.length, a[p]! = b[p]!) : a = b := by
  apply List.ext_getElem hl
  intro p h1 h2
  rw [← getElem!_pos a p h1, ← getElem!_pos b p h2, h p h1]

theorem getElem!_set' {α : Type} [Inhabited α] (l : List α) (i j : Nat) (v : α) :
    (l.set i v)[j]! = if i = j ∧ j < l.length then v else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

/-- The data block `encode_oaep` lays out after `Y` and the seed, `lHash || PS
|| 0x01 || M`, by its four writes into a buffer of `1 + L + L + p + 1 + n`
bytes. -/
theorem oaep_layout (E lh M : List U8) (L p : Nat) (hE : E.length = 1 + L + L + p + 1 + M.length)
    (hlh : lh.length = L) :
    (((E.setSlice! (1 + L) lh).setSlice! (1 + 2 * L) (List.replicate p 0#u8)).set (1 + 2 * L + p) 1#u8).setSlice!
        (E.length - M.length) M =
      E.take (1 + L) ++ (lh ++ List.replicate p 0#u8 ++ [1#u8] ++ M) := by
  apply list_ext_getElem!
  · simp; omega
  · intro q hq
    simp only [List.length_setSlice!, List.length_set] at hq
    rw [getElem!_append', getElem!_append', getElem!_append', getElem!_append']
    simp only [List.length_take, List.length_append, List.length_replicate, List.length_singleton, hlh,
      Nat.min_eq_left (show 1 + L ≤ E.length by omega)]
    by_cases h4 : E.length - M.length ≤ q
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨h4, by omega, by simp; omega⟩]
      simp (disch := omega) only [ite_eq_left, ite_eq_right]
      congr 1; omega
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega), getElem!_set']
      by_cases h3 : q = 1 + 2 * L + p
      · rw [ite_eq_left ⟨h3.symm, by simp; omega⟩]
        simp (disch := omega) only [ite_eq_left, ite_eq_right]
        rw [show q - (1 + L) - (L + p) = 0 by omega]
        rfl
      · rw [ite_eq_right (by omega)]
        by_cases h2 : 1 + 2 * L ≤ q
        · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨h2, by simp; omega, by simp; omega⟩]
          simp (disch := omega) only [ite_eq_left, ite_eq_right]
          rw [getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simp; omega)]
          simp
        · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
          by_cases h1 : 1 + L ≤ q
          · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨h1, by omega, by omega⟩]
            simp (disch := omega) only [ite_eq_left, ite_eq_right]
          · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
            simp (disch := omega) only [ite_eq_left]
            rw [List.getElem!_take_of_lt _ _ _ (by omega)]

/-- `encode_oaep`'s seed write, over the bytes after it, leaves those as they
were. -/
theorem drop_setSlice!_after {α : Type} (E S : List α) (i j : Nat) (h : i + S.length ≤ j) :
    (E.setSlice! i S).drop j = E.drop j := by
  simp only [List.setSlice!]
  by_cases hi : i ≤ E.length
  · rw [List.append_assoc, List.drop_append, List.length_take, Nat.min_eq_left hi, List.drop_append]
    simp only [List.length_take]
    rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
      List.nil_append, List.drop_drop]
    congr 1
    have : min S.length (E.length - i) = S.length ∨ min S.length (E.length - i) = E.length - i := by omega
    rcases this with h' | h' <;> rw [h'] <;> omega
  · rw [List.take_of_length_le (by omega)]
    simp only [show E.length - i = 0 by omega, Nat.min_zero, List.take_zero, List.append_nil]
    rw [List.drop_eq_nil_of_le (show E.length ≤ i + 0 by omega), List.append_nil]

/-! ## Masks -/

/-- A mask byte: all ones for `true`, zero for `false`. -/
def m8 (b : Bool) : U8 := if b then 255#u8 else 0#u8

theorem m8_and (a b : Bool) : m8 a &&& m8 b = m8 (a && b) := by cases a <;> cases b <;> rfl
theorem m8_or (a b : Bool) : m8 a ||| m8 b = m8 (a || b) := by cases a <;> cases b <;> rfl
theorem m8_not (a : Bool) : ~~~ m8 a = m8 (!a) := by cases a <;> rfl
theorem m8_ne_zero (a : Bool) : (m8 a != 0#u8) = a := by cases a <;> rfl

/-- `ct_is_zero` is all ones exactly when its byte is zero. -/
theorem ct_is_zero_spec (b : U8) : high.pkcs1.ct_is_zero b ⦃ r => r = m8 (b == 0#u8) ⦄ := by
  unfold high.pkcs1.ct_is_zero
  simp only [low.ct.opaque, U8.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32,
    lift, bind_ok]
  step*
  have hb := b.hBounds
  rw [UScalar.eq_equiv]
  simp only [UScalar.cast_val_eq, UScalarTy.numBits, i3_post]
  simp only [core.num.U32.wrapping_sub_val_eq, core.convert.num.FromU32U8.from_val_eq, UScalar.cast_val_eq,
    UScalarTy.numBits, Nat.shiftRight_eq_div_pow]
  by_cases h : b = 0#u8
  · subst h; simp [m8, U32.size, U32.numBits]
  · have h0 : b.val ≠ 0 := fun e => h (by scalar_tac)
    have : (b == 0#u8) = false := by simpa using h
    rw [this]
    simp only [m8, Bool.false_eq_true, ite_false, UScalar.size, UScalarTy.numBits] at hb ⊢
    have : b.val % 2 ^ 32 % 2 ^ 8 = b.val := by omega
    rw [this]
    simp only [show (1#u32).val = 1 from rfl, show (0#u8).val = 0 from rfl]
    omega

/-- `ct_mask` is all ones for 1 and zero for 0. -/
theorem ct_mask_spec (b : U64) (hb : b.val = 0 ∨ b.val = 1) :
    high.pkcs1.ct_mask b ⦃ r => r = m8 (b.val == 1) ⦄ := by
  unfold high.pkcs1.ct_mask core.num.U64.wrapping_neg
  simp only [low.ct.opaque, U8.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32,
    lift, bind_ok, WP.spec_ok]
  rcases hb with hb | hb
  · obtain rfl : b = 0#u64 := by scalar_tac
    rfl
  · obtain rfl : b = 1#u64 := by scalar_tac
    rfl

theorem xor_one_eq_zero (b : U8) : (b ^^^ 1#u8 == 0#u8) = (b == 1#u8) := by
  have h : (b ^^^ 1#u8 = 0#u8) ↔ b = 1#u8 := by
    rw [UScalar.eq_equiv, UScalar.eq_equiv, UScalar.val_xor]
    constructor
    · intro e
      have : b.val = (b.val ^^^ (1#u8).val) ^^^ (1#u8).val := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [this, e]; rfl
    · intro e; rw [e, Nat.xor_self]; rfl
  by_cases hb : b = 1#u8
  · subst hb; rfl
  · have : ¬ (b ^^^ 1#u8 = 0#u8) := fun e => hb (h.mp e)
    simp [hb, this]

/-- `one_index ^ ((one_index ^ i) & found)` is `i` for an all-ones `found`,
and `one_index` for zero. -/
theorem select_usize (x i : Usize) (a : Bool) (f : Usize)
    (hf : f.val = if a then 2 ^ System.Platform.numBits - 1 else 0) :
    x ^^^ ((x ^^^ i) &&& f) = if a then i else x := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  have hfb : f.bv = if a then BitVec.allOnes _ else 0 := by
    apply BitVec.eq_of_toNat_eq
    cases a <;> simp_all [UScalar.bv_toNat, BitVec.toNat_allOnes]
  simp only [UScalar.bv_xor, UScalar.bv_and, hfb]
  cases a
  · simp
  · simp [← BitVec.xor_assoc]

/-- The scan's `found`: all ones when it meets the first `0x01`. -/
theorem found_spec (a : Bool) :
    low.ct.opaque Usize.Insts.RindLowCtOpaque
      (core.num.Usize.wrapping_sub 0#usize (core.convert.num.FromUsizeU8.from (m8 a &&& 1#u8)))
      ⦃ f => f.val = if a then 2 ^ System.Platform.numBits - 1 else 0 ⦄ := by
  unfold low.ct.opaque Usize.Insts.RindLowCtOpaque Usize.Insts.RindLowCtOpaque.opaque low.ct.opaque_u64
  simp only [lift, bind_ok, WP.spec_ok, UScalar.cast_val_eq, core.num.Usize.wrapping_sub_val_eq,
    core.convert.num.FromUsizeU8.from_val_eq]
  have h64 := System.Platform.numBits_eq
  cases a <;> rcases h64 with h | h <;> simp [m8, h, UScalarTy.numBits, Usize.size, Usize.numBits]

/-! ## The scan for `0x01` -/

/-- What `decode_oaep`'s scan keeps after the bytes of `R` below `i`:
`looking` until it meets a `0x01`, then the first one's index, and `bad`
once it meets, before any `0x01`, a byte that is not zero, or if `bad0`. -/
def ScanInv (R : List U8) (bad0 : Bool) (i : Nat) (bad looking : U8) (one_index : Usize) : Prop :=
  ((looking = m8 true ∧ ∀ j < i, R[j]! ≠ 1#u8) ∨
    (looking = m8 false ∧ one_index.val < i ∧ R[one_index.val]! = 1#u8 ∧ ∀ j < one_index.val, R[j]! ≠ 1#u8)) ∧
  ∃ b, bad = m8 b ∧ (b = false ↔ (bad0 = false ∧ ∀ j < i, (∀ j' ≤ j, R[j']! ≠ 1#u8) → R[j]! = 0#u8))

theorem decode_oaep_loop_spec (R : Slice U8) (bad0 : Bool) (iter : core.ops.range.Range Usize)
    (hend : iter.end.val = R.length) (hstart : iter.start.val ≤ iter.end.val)
    (bad looking : U8) (one_index : Usize) (hinv : ScanInv R.val bad0 iter.start.val bad looking one_index) :
    high.pkcs1.decode_oaep_loop iter R bad looking one_index ⦃ r =>
      ScanInv R.val bad0 R.length r.1 r.2.1 r.2.2 ⦄ := by
  unfold high.pkcs1.decode_oaep_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x : core.ops.range.Range Usize × U8 × U8 × Usize => x.1.end = iter.end ∧ x.1.start.val ≤ x.1.end.val ∧
      ScanInv R.val bad0 x.1.start.val x.2.1 x.2.2.1 x.2.2.2)
  · rintro ⟨it, bd, lk, oi⟩ ⟨he, hs, hx⟩
    simp only at he hs hx
    have h2 : it.end.val = iter.end.val := by rw [he]
    unfold high.pkcs1.decode_oaep_loop.body
    step as ⟨op, iter1, hop, hend1⟩
    cases op with
    | none =>
      have : it.start.val = iter.end.val := by
        split at hop
        · simp at hop
        · omega
      simp only [WP.spec_ok]
      rw [this, hend] at hx
      exact hx
    | some i =>
      have hlt : it.start.val < it.end.val := by
        by_contra hc; simp [hc] at hop
      simp only [hlt, ↓reduceIte, Option.some.injEq] at hop
      obtain ⟨rfl, hst⟩ := hop
      have h3 : iter1.end.val = it.end.val := by rw [hend1]
      have hRL : R.length = R.val.length := rfl
      step as ⟨byte, hbyte⟩
      have hbyte' : byte = R.val[it.start.val]! := by rw [hbyte, getElem!_pos]
      simp only [lift, bind_ok]
      step with ct_is_zero_spec as ⟨is_one, h_is_one⟩
      rw [xor_one_eq_zero] at h_is_one
      subst h_is_one
      obtain ⟨hl, b, rfl, hbiff⟩ := hx
      obtain ⟨a, rfl, ha⟩ : ∃ a, lk = m8 a ∧ ((a = true ∧ ∀ j < it.start.val, R.val[j]! ≠ 1#u8) ∨
          (a = false ∧ oi.val < it.start.val ∧ R.val[oi.val]! = 1#u8 ∧ ∀ j < oi.val, R.val[j]! ≠ 1#u8)) := by
        rcases hl with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact ⟨true, rfl, Or.inl ⟨rfl, h⟩⟩
        · exact ⟨false, rfl, Or.inr ⟨rfl, h⟩⟩
      rw [m8_and]
      step with found_spec (a && (byte == 1#u8)) as ⟨found, hfound⟩
      step with ct_is_zero_spec as ⟨z, hz⟩
      subst hz
      simp only [m8_not, m8_and, m8_or, select_usize oi it.start _ found hfound]
      refine ⟨by rw [hend1, he], by omega, ?_, by omega⟩
      rw [hst]
      have hR1 : (byte == 1#u8) = true ↔ R.val[it.start.val]! = 1#u8 := by rw [hbyte']; simp
      have hR0 : (byte == 0#u8) = true ↔ R.val[it.start.val]! = 0#u8 := by rw [hbyte']; simp
      rcases ha with ⟨rfl, ha⟩ | ⟨rfl, hoi, hR, hbefore⟩
      · by_cases hc : R.val[it.start.val]! = 1#u8
        · have hc' : (byte == 1#u8) = true := hR1.mpr hc
          simp only [hc', Bool.true_and, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, ite_true]
          refine ⟨Or.inr ⟨rfl, by omega, hc, ha⟩, b, rfl, ?_⟩
          rw [hbiff]
          refine and_congr_right fun _ => ⟨fun h j hj hne => ?_, fun h j hj hne => h j (by omega) hne⟩
          by_cases hji : j < it.start.val
          · exact h j hji hne
          · exact absurd hc (hne it.start.val (by omega))
        · have hc' : (byte == 1#u8) = false := Bool.eq_false_iff.mpr fun h => hc (hR1.mp h)
          simp only [hc', Bool.true_and, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false]
          refine ⟨Or.inl ⟨rfl, fun j hj => ?_⟩, _, rfl, ?_⟩
          · by_cases hji : j < it.start.val
            · exact ha j hji
            · rwa [show j = it.start.val by omega]
          · rw [Bool.or_eq_false_iff, hbiff, Bool.not_eq_false', hR0]
            constructor
            · rintro ⟨⟨h0, h⟩, hz⟩
              refine ⟨h0, fun j hj hne => ?_⟩
              by_cases hji : j < it.start.val
              · exact h j hji hne
              · rwa [show j = it.start.val by omega]
            · rintro ⟨h0, h⟩
              refine ⟨⟨h0, fun j hj hne => h j (by omega) hne⟩, h it.start.val (by omega) fun j' hj' => ?_⟩
              by_cases hji : j' < it.start.val
              · exact ha j' hji
              · rwa [show j' = it.start.val by omega]
      · simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false]
        refine ⟨Or.inr ⟨rfl, by omega, hR, hbefore⟩, b, rfl, ?_⟩
        rw [hbiff]
        refine and_congr_right fun _ => ⟨fun h j hj hne => ?_, fun h j hj hne => h j (by omega) hne⟩
        by_cases hji : j < it.start.val
        · exact h j hji hne
        · exact absurd hR (hne oi.val (by omega))
  · exact ⟨rfl, hstart, hinv⟩

theorem bv_eq_zero (b : U8) : (b.bv == (0x00 : Byte)) = (b == 0#u8) := by
  have := UScalar.eq_equiv_bv_eq b 0#u8
  by_cases h : b = 0#u8
  · subst h; rfl
  · have h' : b.bv ≠ (0x00 : Byte) := fun e => h (this.mpr e)
    simpa [h] using h'

theorem dropWhile_bv (R : List U8) :
    (bv R).dropWhile (· == 0x00) = bv (R.dropWhile (· == 0#u8)) := by
  induction R with
  | nil => rfl
  | cons b R ih =>
    simp only [bv, List.map_cons, List.dropWhile_cons, bv_eq_zero]
    split <;> simp_all [bv]

theorem dropWhile_of_first (R : List U8) (j : Nat) (hj : j < R.length) (hz : ∀ i < j, R[i]! = 0#u8)
    (hnz : R[j]! ≠ 0#u8) : R.dropWhile (· == 0#u8) = R[j]! :: R.drop (j + 1) := by
  induction R generalizing j with
  | nil => simp at hj
  | cons b R ih =>
    cases j with
    | zero =>
      have : (b == 0#u8) = false := by simpa using hnz
      simp [this]
    | succ j =>
      have hb : b = 0#u8 := by simpa using hz 0 (by omega)
      have : (b == 0#u8) = true := by simp [hb]
      simp only [List.dropWhile_cons, this, ite_true]
      simp only [List.length_cons] at hj
      have := ih j (by omega) (fun i hi => by simpa using hz (i + 1) (by omega)) (by simpa using hnz)
      simpa using this

theorem first_of_dropWhile (R : List U8) (b : U8) (M : List U8) (h : R.dropWhile (· == 0#u8) = b :: M) :
    ∃ j < R.length, (∀ i < j, R[i]! = 0#u8) ∧ R[j]! = b ∧ M = R.drop (j + 1) := by
  induction R with
  | nil => simp at h
  | cons c R ih =>
    rw [List.dropWhile_cons] at h
    split at h
    · rename_i hc
      obtain ⟨j, hj, hz, hb, hM⟩ := ih h
      refine ⟨j + 1, by simp; omega, fun i hi => ?_, by simpa using hb, by simpa using hM⟩
      cases i with
      | zero => simpa using hc
      | succ i => simpa using hz i (by omega)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨0, by simp, fun i hi => by omega, by simp, by simp⟩

/-- The scan's verdict, `bad | looking`: zero exactly when `R` is zeros, then
a `0x01` at `one_index`, and `bad0` is clear. -/
theorem scan_final (R : List U8) (bad0 : Bool) (bad looking : U8) (oi : Usize)
    (h : ScanInv R bad0 R.length bad looking oi) :
    ∃ x, bad ||| looking = m8 x ∧
      (x = false → bad0 = false ∧ oi.val < R.length ∧ R.dropWhile (· == 0#u8) = 1#u8 :: R.drop (oi.val + 1)) ∧
      (x = true → ∀ M, bad0 = false → R.dropWhile (· == 0#u8) ≠ 1#u8 :: M) := by
  obtain ⟨hl, b, rfl, hbiff⟩ := h
  rcases hl with ⟨rfl, hno⟩ | ⟨rfl, hoi, hR, hbefore⟩
  · refine ⟨b || true, by rw [m8_or], by simp, fun _ M _ hM => ?_⟩
    obtain ⟨j, hj, -, hb, -⟩ := first_of_dropWhile R _ M hM
    exact hno j hj hb
  · refine ⟨b || false, by rw [m8_or], fun hx => ?_, fun hx M h0 hM => ?_⟩
    · simp only [Bool.or_false] at hx
      obtain ⟨h0, hz⟩ := hbiff.mp hx
      refine ⟨h0, hoi, ?_⟩
      rw [dropWhile_of_first R oi.val hoi (fun i hi => hz i (by omega) fun j' hj' => hbefore j' (by omega)) (by
        rw [hR]; decide), hR]
    · simp only [Bool.or_false] at hx
      subst hx
      obtain ⟨j1, hj1, hz, h1, -⟩ := first_of_dropWhile R _ M hM
      have := hbiff.mpr ⟨h0, fun j hj hne => ?_⟩
      · cases this
      · by_cases hjj : j < j1
        · exact hz j hjj
        · exact absurd h1 (hne j1 (by omega))

/-! ## The specs' views of the buffers -/

section
variable {Self C S : Type} {inst : high.hash.Hash Self C S} {H : List Byte → List Byte}
  {B L max : Nat} {Abs : List U8 → S → Prop} {CAbs : List U8 → C → Prop}

set_option maxHeartbeats 4000000 in
/-- EME-OAEP encoding: `encode_oaep` refuses a message too long for `out`,
and otherwise writes RFC 8017's encoding of `message` with `label`, for the
seed returned by the draw, or fails as the draw does. Only the draw on
the original seed region of `out` needs to return and preserve length. -/
theorem encode_oaep_spec (hs : HashSpec inst H B L max Abs CAbs) (hnew : inst.new ⦃ c => CAbs [] c ⦄)
    (hz : inst.zeroed_output ⦃ d => outLen d.id = L ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) {T : Type} (rinst : mid.rng.RandomSource T) (rng : T)
    (out : Slice U8) (hout : out.length ≤ 1024) (message label : Slice U8) (hlabel : label.length ≤ max)
    (hd : ∀ src : Slice U8, src.val = out.val.slice 1 (1 + L) → src.length = L →
      ∃ r rng' seed, rinst.fill rng src = ok (r, rng', seed) ∧ seed.length = L ∧
        ∀ e, r = .Err e → e = .RngFailed) :
    high.pkcs1.encode_oaep inst rinst out rng message label ⦃ r =>
      if out.length < 2 * L + 2 ∨ out.length - 2 * L - 2 < message.length then
        r.1 = .Err .WrongLength ∧ r.2.2 = rng
      else
        ∃ src seed : Slice U8, src.val = out.val.slice 1 (1 + L) ∧
          rinst.fill rng src = ok (r.1, r.2.2, seed) ∧ seed.length = L ∧
          match r.1 with
          | .Ok () => emeOaepEncode H L (bv label.val) (bv message.val) (bv seed.val) out.length =
              some (bv r.2.1.val)
          | .Err e => e = .RngFailed ⦄ := by
  have hHL := hs.out.2.2.2.2
  have hL64 := hs.out.2.1
  have hoL : out.length = out.val.length := rfl
  have hk : (Slice.len out).val = out.length := Slice.len_val out
  have hn : (Slice.len message).val = message.length := Slice.len_val message
  have hmL : message.length = message.val.length := rfl
  unfold high.pkcs1.encode_oaep
  step with hz as ⟨d, hd'⟩
  step with digest_as_ref_spec d as ⟨s, hsl, _⟩
  rw [hd'] at hsl
  have hhl : (Slice.len s).val = L := by rw [Slice.len_val, hsl]
  step as ⟨i, hi⟩
  step as ⟨min_k, hmin⟩
  split
  · rename_i hlt
    have h : out.length < 2 * L + 2 := by scalar_tac
    simp only [WP.spec_ok, h, true_or, ↓reduceIte, and_self]
  · rename_i hge
    have hkL : 2 * L + 2 ≤ out.length := by scalar_tac
    step as ⟨max_len, hmaxl⟩
    split
    · rename_i hgt
      have h : out.length - 2 * L - 2 < message.length := by scalar_tac
      simp only [WP.spec_ok, h, or_true, ↓reduceIte, and_self]
    · rename_i hle
      have hnk : message.length ≤ out.length - 2 * L - 2 := by scalar_tac
      simp only [Nat.not_lt.mpr hkL, Nat.not_lt.mpr hnk, or_self, ↓reduceIte]
      step with hs.hash_spec label hlabel as ⟨lh, hlhl, hlhv⟩
      step as ⟨db_start, hdbs⟩
      step as ⟨ps_start, hpss⟩
      step as ⟨m_start, hms⟩
      have hdbs' : db_start.val = 1 + L := by scalar_tac
      have hpss' : ps_start.val = 1 + 2 * L := by scalar_tac
      have hms' : m_start.val = out.length - message.length := by scalar_tac
      have hcut := Usize.checked_sub_bv_spec m_start 1#usize
      simp only [lift, bind_ok]
      split
      · rename_i hnone
        rw [hnone] at hcut
        exfalso
        scalar_tac
      · rename_i one_offset hsome
        rw [hsome] at hcut
        obtain ⟨-, hoo, -⟩ := hcut
        have hoo' : one_offset.val = out.length - message.length - 1 := by scalar_tac
        set p := out.length - message.length - 2 * L - 2 with hp
        step with get_mut_range_spec out db_start ps_start (by omega) (by omega) as
          ⟨o1, back, lho, ho1, hlhol, _, hback⟩
        subst ho1
        simp only
        step with digest_as_ref_spec lh as ⟨s1, hs1l, hs1v⟩
        rw [hlhl] at hs1l
        step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 lho s1 (by omega) as ⟨c1, hc1⟩
        subst c1
        have hout1 := hback s1
        rw [ite_eq_left (by omega)] at hout1
        have hout1L : (back (some s1)).length = out.length := by
          show (back (some s1)).val.length = out.val.length
          rw [hout1, List.length_setSlice!]
        step with get_mut_range_spec (back (some s1)) ps_start one_offset (by omega) (by omega) as
          ⟨o2, back1, ps, ho2, hpsl, _, hback1⟩
        subst ho2
        simp only
        step with core.slice.Slice.fill.spec core.clone.CloneU8 ps 0#u8 (by simp [WP.spec_ok]) as
          ⟨ps1, hps1l, hps1v⟩
        have hout2 := hback1 ps1
        rw [ite_eq_left (by omega)] at hout2
        have hout2L : (back1 (some ps1)).length = out.length := by
          show (back1 (some ps1)).val.length = out.val.length
          rw [hout2, List.length_setSlice!]; exact hout1L
        step with get_mut_byte_spec (back1 (some ps1)) one_offset (by omega) as ⟨o3, back2, ho3, hback2⟩
        subst ho3
        simp only
        have hout3L : (back2 (some 1#u8)).length = out.length := by
          show (back2 (some 1#u8)).val.length = out.val.length
          rw [hback2, List.length_set]; exact hout2L
        step with get_mut_range_spec (back2 (some 1#u8)) m_start (Slice.len out) (by omega) (by omega) as
          ⟨o4, back3, mo, ho4, hmol, _, hback3⟩
        subst ho4
        simp only
        step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 mo message (by omega) as
          ⟨c4, hc4⟩
        subst c4
        have hout4 := hback3 message
        rw [ite_eq_left (by omega)] at hout4
        set out4 := back3 (some message) with hout4def
        -- What the four writes leave: `Y` and the seed as they were, then `DB`.
        have hDB : out4.val = out.val.take (1 + L) ++ (s1.val ++ List.replicate p 0#u8 ++ [1#u8] ++ message.val) := by
          rw [hout4, hback2, hout2, hout1, hps1v, hpsl, hdbs', hpss', hoo', hms']
          rw [show out.length - message.length - 1 - (1 + 2 * L) = p by omega]
          have := oaep_layout out.val s1.val message.val L p (by rw [← hoL, ← hmL]; omega) (by rw [← hs1l])
          rw [← hoL, ← hmL] at this
          rw [show out.length - message.length - 1 = 1 + 2 * L + p by omega]
          exact this
        have hout4L : out4.length = out.length := by
          show out4.val.length = out.val.length
          rw [hout4, List.length_setSlice!]; exact hout3L
        step with get_mut_range_spec out4 1#usize db_start (by scalar_tac) (by omega) as
          ⟨o5, back4, seed, ho5, hseedl, hseedv, hback4⟩
        subst ho5
        simp only
        have hsrc : seed.val = out.val.slice 1 (1 + L) := by
          rw [hseedv, hdbs', hDB]
          simp only [List.slice, ← List.drop_take]
          rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]
        obtain ⟨r, rng1, seed1, hfill, hlen, hr⟩ := hd seed hsrc (by scalar_tac)
        simp only [hfill, bind_ok, uncurry_apply_pair]
        rcases r with ⟨⟩ | e
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, low.ct.secret_slice]
          set out5 := back4 (some seed1) with hout5def
          have h5 := hback4 seed1
          rw [ite_eq_left (by scalar_tac)] at h5
          have hlen' : seed1.val.length = L := hlen
          have hout5 : out5.val.drop (1 + L) = s1.val ++ List.replicate p 0#u8 ++ [1#u8] ++ message.val ∧
              out5.length = out.length := by
            show out5.val.drop (1 + L) = _ ∧ out5.val.length = out.val.length
            rw [h5, List.length_setSlice!, drop_setSlice!_after _ _ _ _ (by scalar_tac)]
            refine ⟨?_, hout4L⟩
            rw [hDB, List.drop_left' (by simp; omega)]
          step with core.slice.Slice.split_at_mut.spec out5 db_start (by omega) as
            ⟨y_seed, db, sback, hysl, hdbl, hysv, hdbv, hsback⟩
          step with get_mut_range_spec y_seed 1#usize db_start (by show 1 ≤ db_start.val; omega) (by omega) as
            ⟨o6, back5, seed3, ho6, hs3l, hs3v, hback5⟩
          subst ho6
          simp only
          have hs3L : seed3.length = L := by rw [hs3l]; omega
          have hdbL : db.length = out.length - (1 + L) := by rw [hdbl, hout5.2, hdbs']
          step with mgf1_xor_spec hs hnew hL seed3 (by omega) (Slice.len s) hhl db (by omega) as ⟨db1, hd1l, hd1v⟩
          step with mgf1_xor_spec hs hnew hL db1 (by omega) (Slice.len s) hhl seed3 (by omega) as ⟨seed4, hs4l, hs4v⟩
          have hy1 := hback5 seed4
          rw [ite_eq_left (by omega)] at hy1
          step with get_mut_byte_spec (back5 (some seed4)) 0#usize (by
            show 0 < (back5 (some seed4)).val.length
            rw [hy1, List.length_setSlice!]; change 0 < y_seed.length; omega) as ⟨o7, back6, ho7, hback6⟩
          subst ho7
          simp only [WP.spec_ok]
          refine ⟨seed, seed1, hsrc, hfill, hlen, ?_⟩
          have hdrawn : seed3.val = seed1.val := by
            rw [hs3v, hysv, hdbs', h5]
            have ht := take_setSlice! out4.val seed1.val 1 (by change 1 + seed1.val.length ≤ out4.length; omega)
            rw [hlen'] at ht
            rw [ht]
            have h1 : (out4.val.take 1).length = 1 := by
              rw [List.length_take]; change min 1 out4.length = 1; omega
            simp [List.slice, List.drop_left' h1, ← hlen']
          rw [← hdrawn]
          have hfinal := (hsback (back6 (some 0#u8)) db1 (by
            show (back6 (some 0#u8)).val.length = _
            rw [hback6, List.length_set, hy1, List.length_setSlice!]; exact hysl) (by rw [hd1l, hdbl])).1
          rw [hfinal, hback6, hy1]
          -- `Y || seed` comes back as `0 || maskedSeed`.
          have hys : (y_seed.val.setSlice! 1 seed4.val).set 0 0#u8 = 0#u8 :: seed4.val := by
            obtain ⟨y0, rest, hyr⟩ : ∃ y0 rest, y_seed.val = y0 :: rest := by
              cases hy : y_seed.val with
              | nil =>
                exfalso
                have h1 : y_seed.val.length = y_seed.length := rfl
                rw [hy, hysl, hdbs'] at h1
                simp at h1
              | cons y0 rest => exact ⟨y0, rest, rfl⟩
            have hrl : rest.length = seed4.val.length := by
              have h1 : y_seed.val.length = y_seed.length := rfl
              have h2 : seed4.val.length = seed4.length := rfl
              rw [hyr, List.length_cons, hysl, hdbs'] at h1
              rw [h2]
              omega
            rw [hyr]
            simp only [List.setSlice!, List.take_one, List.head?_cons, Option.toList_some, List.length_cons]
            simp [hrl]
          rw [hys]
          have hDBb : bv db.val = H (bv label.val) ++ List.replicate p (0x00 : Byte) ++ [0x01] ++ bv message.val := by
            rw [hdbv, hdbs', hout5.1, ← hlhv, ← hs1v]
            simp [bv, List.map_replicate]
          unfold emeOaepEncode
          rw [ite_eq_right (by rw [bv_length, ← hmL]; omega)]
          simp only [bv_length, ← hmL]
          rw [show out.length - message.length - 2 * L - 2 = p from rfl, ← hDBb, show out.length - L - 1 = db.length by omega,
            ← hd1v, show L = seed3.val.length by rw [← hs3L], ← bv_length seed3.val]
          rw [show (bv seed3.val).length = seed3.length by rw [bv_length], hs3L]
          rw [hs3L] at hs4v
          rw [← hs4v]
          simp [bv]
        · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
          exact ⟨seed, seed1, hsrc, hfill, hlen, hr e rfl⟩

set_option maxHeartbeats 4000000 in
/-- EME-OAEP decoding: `decode_oaep` writes RFC 8017's message to the front of
`out` for every `em` RFC 8017 decodes, and refuses every other with
`DecryptFailed`. -/
theorem decode_oaep_spec (hs : HashSpec inst H B L max Abs CAbs) (hnew : inst.new ⦃ c => CAbs [] c ⦄)
    (hz : inst.zeroed_output ⦃ d => outLen d.id = L ⦄)
    (hL : 0 < L) (hmax : 2048 ≤ max) (hheld : low.entry.Entry.assert_held = ok ())
    (em label out : Slice U8) (hem : em.length ≤ 1024) (hlabel : label.length ≤ max)
    (hout : em.length - 2 * L - 2 ≤ out.length) :
    high.pkcs1.decode_oaep inst em label out ⦃ r =>
      match r.1 with
      | .Ok m => emeOaepDecode H L (bv label.val) (bv em.val) = some (bv m.val) ∧
          r.2.1.length = out.length ∧ r.2.1.val.take m.length = m.val
      | .Err e => e = .DecryptFailed ∧ emeOaepDecode H L (bv label.val) (bv em.val) = none ⦄ := by
  have hHL := hs.out.2.2.2.2
  have hL64 := hs.out.2.1
  have hemL : em.length = em.val.length := rfl
  unfold high.pkcs1.decode_oaep
  step with hz as ⟨d, hd⟩
  step with digest_as_ref_spec d as ⟨s, hsl, _⟩
  rw [hd] at hsl
  have hhl : (Slice.len s).val = L := by rw [Slice.len_val, hsl]
  step as ⟨i, hi⟩
  step as ⟨min_k, hmin⟩
  step as ⟨db_start, hdbs⟩
  split
  · rename_i hlt
    simp only [WP.spec_ok]
    refine ⟨trivial, ?_⟩
    unfold emeOaepDecode
    rw [bv_length, ite_eq_left_iff]
    intro hn; exfalso; apply hn
    have : (Slice.len em).val = em.length := Slice.len_val em
    scalar_tac
  · rename_i hge
    have hk : 2 * L + 2 ≤ em.length := by have := Slice.len_val em; scalar_tac
    step with hs.hash_spec label hlabel as ⟨lh, hlhl, hlhv⟩
    step with core.slice.Slice.split_at_mut.spec em db_start (by scalar_tac) as
      ⟨y_seed, db, sback, hysl, hdbl, hysv, hdbv, hsback⟩
    have hdbs' : db_start.val = 1 + L := by scalar_tac
    step with get_mut_range_spec y_seed 1#usize db_start (by scalar_tac) (by omega) as
      ⟨o, gback, seed, ho, hseedl, hseedv, hgback⟩
    subst ho
    simp only
    have hseedL : seed.length = L := by simp [hseedl, hdbs']
    have hdbL : db.length = em.length - (1 + L) := by rw [hdbl, hdbs']
    step with mgf1_xor_spec hs hnew hL db (by omega) (Slice.len s) hhl seed (by omega) as ⟨seed1, hs1l, hs1v⟩
    step with mgf1_xor_spec hs hnew hL seed1 (by omega) (Slice.len s) hhl db (by omega) as ⟨db1, hd1l, hd1v⟩
    have hgb := hgback seed1
    rw [ite_eq_left (by rw [hs1l, hseedl])] at hgb
    simp only [core.slice.Slice.first, bind_ok]
    have hpos : 0 < em.val.length := by rw [← hemL]; omega
    have hy : (gback (some seed1)).val.head? = some em.val[0]! := by
      rw [hgb, hysv]
      cases hE : em.val with
      | nil => simp [hE] at hpos
      | cons e0 E' =>
        cases hn : db_start.val with
        | zero => omega
        | succ n => simp [List.setSlice!]
    rw [hy]
    simp only
    have hd1L : db1.length = em.length - (1 + L) := by rw [hd1l, hdbL]
    step with get_to_spec db1 (Slice.len s) (by rw [hhl]; omega) as ⟨o2, lhp, ho2, hlhpl, hlhpv⟩
    subst ho2
    simp only
    step with get_from_spec db1 (Slice.len s) (by rw [hhl]; omega) as ⟨o3, R, ho3, hRl, hRv⟩
    subst ho3
    simp only
    step with digest_as_ref_spec lh as ⟨s1, hs1l', hs1v'⟩
    step with ct_equal_word_spec hheld lhp s1 as ⟨w, hw⟩
    step with ct_mask_spec w (by rw [hw]; split <;> simp) as ⟨w8, hw8⟩
    simp only [lift, bind_ok]
    step with ct_is_zero_spec em.val[0]! as ⟨y8, hy8⟩
    subst hw8 hy8
    simp only [m8_not, m8_or]
    set bad0 := (!(w.val == 1)) || !(em.val[0]! == 0#u8) with hbad0
    step with decode_oaep_loop_spec R bad0 { start := 0#usize, «end» := Slice.len R } (by simp)
      (by simp) _ core.num.U8.MAX 0#usize
      ⟨Or.inl ⟨rfl, fun j hj => by simp at hj⟩, bad0, rfl, by simp⟩ as ⟨bad1, looking, oi, hscan⟩
    obtain ⟨x, hx, hx0, hx1⟩ := scan_final R.val bad0 bad1 looking oi hscan
    simp only [hx, low.ct.into_public, bind_ok, m8_ne_zero]
    -- The spec's view of the buffers.
    have hL1 : 1 + L = L + 1 := by omega
    have hY : (bv em.val).headD 0 = (em.val[0]!).bv := by
      cases hE : em.val with
      | nil => simp [hE] at hpos
      | cons e0 E' => simp [bv]
    have hMS : ((bv em.val).drop 1).take L = bv seed.val := by
      rw [hseedv, hysv, hdbs']
      simp [bv, List.slice, List.drop_take, List.take_take, List.map_take]
    have hMD : (bv em.val).drop (L + 1) = bv db.val := by rw [hdbv, hdbs', hL1]; simp [bv, List.map_drop]
    have hSeed : List.zipWith (· ^^^ ·) (bv seed.val) (mgf1 H L (bv db.val) L) = bv seed1.val := by
      rw [hs1v, hseedL]
    have hDB : List.zipWith (· ^^^ ·) (bv db.val) (mgf1 H L (bv seed1.val) (em.length - L - 1)) = bv db1.val := by
      rw [hd1v, hdbL]; congr 2; omega
    have hlh : H (bv label.val) = bv s1.val := by rw [hs1v', hlhv]
    have hspec : emeOaepDecode H L (bv label.val) (bv em.val) =
        match R.val.dropWhile (· == 0#u8) with
        | b :: M => if b = 1#u8 ∧ lhp.val = s1.val ∧ em.val[0]! = 0#u8 then some (bv M) else none
        | [] => none := by
      unfold emeOaepDecode
      simp only [bv_length, ← hemL, hY, hMS, hMD, show ¬ em.length < 2 * L + 2 from by omega, ↓reduceIte]
      rw [hSeed, hDB, hlh]
      have hlhp : List.take L (bv db1.val) = bv lhp.val := by rw [hlhpv, hhl]; simp [bv, List.map_take]
      have hR : List.drop L (bv db1.val) = bv R.val := by rw [hRv, hhl]; simp [bv, List.map_drop]
      rw [hlhp, hR, dropWhile_bv]
      cases R.val.dropWhile (· == 0#u8) with
      | nil => rfl
      | cons b M =>
        simp only [bv, List.map_cons]
        congr 1
        apply propext
        refine and_congr ?_ (and_congr ?_ ?_)
        · exact ⟨fun h => (UScalar.eq_equiv_bv_eq b 1#u8).mpr h, fun h => by rw [h]; rfl⟩
        · exact ⟨fun h => List.map_injective_iff.mpr (fun a b h => (UScalar.eq_equiv_bv_eq a b).mpr h) h,
            fun h => by rw [h]⟩
        · exact ⟨fun h => (UScalar.eq_equiv_bv_eq _ 0#u8).mpr h, fun h => by rw [h]; rfl⟩
    rw [hspec]
    have hbad0f : bad0 = false ↔ lhp.val = s1.val ∧ em.val[0]! = 0#u8 := by
      rw [hbad0, hw]
      by_cases h1 : lhp.val = s1.val <;> simp [h1]
    cases x with
    | true =>
      simp only [ite_true, WP.spec_ok, true_and]
      cases hdw : R.val.dropWhile (· == 0#u8) with
      | nil => rfl
      | cons b M =>
        simp only
        rw [ite_eq_right_iff]
        rintro ⟨hb, hl, h0⟩
        subst hb
        exact (hx1 rfl M (hbad0f.mpr ⟨hl, h0⟩) hdw).elim
    | false =>
      obtain ⟨hb0, hoi, hdw⟩ := hx0 rfl
      obtain ⟨hl, h0⟩ := hbad0f.mp hb0
      simp only [Bool.false_eq_true, ite_false]
      have hca := Usize.checked_add_bv_spec oi 1#usize
      split
      · rename_i hnone
        rw [hnone] at hca
        exfalso
        have : R.length ≤ 1024 := by rw [hRl, hd1L]; omega
        scalar_tac
      · rename_i m_start hsome
        rw [hsome] at hca
        obtain ⟨-, hmst, -⟩ := hca
        have hRlen : R.length = em.length - 1 - 2 * L := by rw [hRl, hd1L, hhl]; omega
        step with get_from_spec R m_start (by scalar_tac) as ⟨o5, m, ho5, hml, hmv⟩
        subst ho5
        simp only
        have hmlen : (Slice.len m).val ≤ out.length := by rw [Slice.len_val, hml]; scalar_tac
        step with get_mut_prefix_spec out (Slice.len m) hmlen as ⟨o6, gb1, out1, ho6, ho1l, _, hwrite⟩
        subst ho6
        simp only
        step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 out1 m
          (by rw [ho1l, Slice.len_val]) as ⟨c, hc⟩
        subst c
        have hprefix := hwrite m (Slice.len_val m).symm
        rw [hdw]
        simp only [hl, h0, and_self, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · rw [hmv]
          congr 3
          scalar_tac
        · simp only [Slice.length, hprefix, List.length_setSlice!]
        · rw [hprefix]
          simpa [Slice.length] using take_setSlice! out.val m.val 0 (by
            rw [Nat.zero_add]; exact hmlen)

end

end rind.x86_64
