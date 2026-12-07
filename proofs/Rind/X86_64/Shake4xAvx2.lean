module
public import Rind.X86_64.Keccak4xAvx2
public import Rind.X86_64.Sha3
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.spec rind.vale

/-!
# SLH-DSA's four-way AVX2 SHAKE256, proven to FIPS 202

`low::x86_64::sha3_keccak4x_avx2::shake256` hashes four inputs of under a
rate each, every input given as `P` parts, to 32 bytes each. This file proves
each digest is `rind.spec.shake256` of its input's parts concatenated, given
the round constants: `absorb` and `part` write each input's words into lane
`i` of the rate's vectors, the padding follows them, the rounds are
`Rind.X86_64.Keccak4xAvx2`'s, and the transposes and stores give each lane's
first four words as bytes.
-/

namespace rind.x86_64.keccak4x

local notation "Q" => ofLanes64x4

/-! ## Words of a message -/

/-- Word `k` of `M`: bytes `8k` to `8k + 7`, little-endian, zero past its end. -/
def wordAt (M : List Byte) (k : Nat) : BitVec 64 :=
  (BitVec.fromLEBytes ((M.drop (8 * k)).take 8)).setWidth 64

theorem getElem_wordAt (M : List Byte) (k p : Nat) (hp : p < 64) :
    (wordAt M k)[p]! = M[8 * k + p / 8]!.testBit (p % 8) := by
  rw [wordAt, BitVec.getElem!_setWidth _ _ _ hp, BitVec.fromLEBytes_getElem!,
    List.getElem!_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
    ← List.getElem!_eq_getElem?_getD]

theorem wordAt_congr (M N : List Byte) (k j : Nat) (h : ∀ t < 8, M[8 * k + t]! = N[8 * j + t]!) :
    wordAt M k = wordAt N j := by
  rw [BitVec.eq_iff]; intro p hp
  rw [getElem_wordAt _ _ _ hp, getElem_wordAt _ _ _ hp, h (p / 8) (by omega)]

theorem getElem!_beyond (M : List Byte) (j : Nat) (h : M.length ≤ j) : M[j]! = 0 := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem wordAt_beyond (M : List Byte) (k : Nat) (h : M.length ≤ 8 * k) : wordAt M k = 0 := by
  rw [BitVec.eq_iff]; intro p hp
  rw [getElem_wordAt _ _ _ hp, getElem!_beyond _ _ (by omega)]
  simp [Byte.testBit]

theorem wordAt_append_left (A C : List Byte) (k : Nat) (h : 8 * k + 8 ≤ A.length) :
    wordAt (A ++ C) k = wordAt A k :=
  wordAt_congr _ _ _ _ fun t ht => by rw [getElem!_append_if, ite_eq_left (by omega)]

theorem wordAt_append_right (A C : List Byte) (w k : Nat) (h : A.length = 8 * w) :
    wordAt (A ++ C) (w + k) = wordAt C k :=
  wordAt_congr _ _ _ _ fun t ht => by
    rw [getElem!_append_if, ite_eq_right (by omega), show 8 * (w + k) + t - A.length = 8 * k + t by omega]

/-- `i64::from_le_bytes` reads a word. -/
theorem from_le_bytes_bv (c : Std.Array U8 8#usize) :
    (core.num.I64.from_le_bytes c).bv = wordAt (bv c.val) 0 := by
  rw [BitVec.eq_iff]; intro p hp
  rw [getElem_wordAt _ _ _ hp]
  have hf := core.num.I64.from_le_bytes.step_spec c
  simp only [lift, WP.spec_ok] at hf
  rw [hf, BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!, Nat.mul_zero, Nat.zero_add]
  rfl

/-- Chunk `k` of a slice of `U8`, read as a word, is the slice's word `k`. -/
theorem from_le_bytes_chunk (c : Std.Array U8 8#usize) (s : List U8) (k : Nat)
    (hc : c.val = (s.drop (k * 8)).take 8) :
    (core.num.I64.from_le_bytes c).bv = wordAt (bv s) k := by
  rw [from_le_bytes_bv]
  apply wordAt_congr
  intro t ht
  rw [getElem!_bv, getElem!_bv, hc, List.getElem!_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left (by omega), List.getElem?_drop, ← List.getElem!_eq_getElem?_getD,
    show k * 8 + (8 * 0 + t) = 8 * k + t by omega]

/-! ## `part` -/

/-- Item `i` of four. -/
def pick {α : Type} (a0 a1 a2 a3 : α) : Nat → α
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | _ => a3

/-- Word `k` of the four lanes' words. -/
def wd (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize)) (k : Nat) : BitVec 256 :=
  Q fun i => (core.num.I64.from_le_bytes ((pick l0 l1 l2 l3 i).val[k]!)).bv

/-- `b` holds `f`'s words from `w` up to `w + k`, and `b0`'s elsewhere. -/
def Filled (b0 b : Std.Array core.core_arch.x86.__m256i 17#usize) (f : Nat → BitVec 256)
    (w k : Nat) : Prop :=
  ∀ m < 17, b.val[m]! = if w ≤ m ∧ m < w + k then f (m - w) else b0.val[m]!

theorem filled_zero (b : Std.Array core.core_arch.x86.__m256i 17#usize) (f : Nat → BitVec 256) (w : Nat) :
    Filled b b f w 0 := by
  intro m _; rw [ite_eq_right (by omega)]

theorem filled_set (b0 b : Std.Array core.core_arch.x86.__m256i 17#usize) (f : Nat → BitVec 256)
    (w k : Nat) (i : Usize) (hi : i.val = w + k) (hlt : w + k < 17) (h : Filled b0 b f w k) :
    Filled b0 (b.set i (f k)) f w (k + 1) := by
  intro m hm
  rw [array_set_getElem! _ _ _ _ (by simp; omega)]
  by_cases hmk : m = w + k
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show m - w = k by omega]
  · rw [ite_eq_right (by omega), h m hm]
    by_cases hr : w ≤ m ∧ m < w + k
    · rw [ite_eq_left hr, ite_eq_left (by omega)]
    · rw [ite_eq_right hr, ite_eq_right (by omega)]

theorem row_spec (l : Slice (Std.Array U8 8#usize)) (k : Usize) (h : k.val + 4 ≤ l.length) :
    low.x86_64.sha3_keccak4x_avx2.row l k ⦃ v =>
      v = Q fun j => (core.num.I64.from_le_bytes l.val[k.val + j]!).bv ⦄ := by
  simp [low.x86_64.sha3_keccak4x_avx2.row, h]

theorem transpose_make (f0 f1 f2 f3 : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.transpose (Array.make 4#usize [Q f0, Q f1, Q f2, Q f3]) =
      ok (mat fun j i => (pick f0 f1 f2 f3 i) j) :=
  transpose_eq (pick f0 f1 f2 f3)

theorem mat_val (m : Nat → Nat → BitVec 64) (j : Nat) (hj : j < 4) :
    (mat m).val[j]! = Q (m j) := by
  simp only [mat, Array.make_val]
  interval_cases j <;> rfl

/-- The transposed loop: words `k` up from four at a time. -/
theorem part_loop1_spec (b0 : Std.Array core.core_arch.x86.__m256i 17#usize) (w n : Usize)
    (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize))
    (hl : n.val ≤ l0.length ∧ n.val ≤ l1.length ∧ n.val ≤ l2.length ∧ n.val ≤ l3.length)
    (hw : w.val + n.val ≤ 17)
    (b : Std.Array core.core_arch.x86.__m256i 17#usize) (k : Usize) (hk : k.val ≤ n.val)
    (hb : Filled b0 b (wd l0 l1 l2 l3) w.val k.val) :
    low.x86_64.sha3_keccak4x_avx2.part_loop1 b w n l0 l1 l2 l3 k ⦃ b' k' =>
      k'.val ≤ n.val ∧ Filled b0 b' (wd l0 l1 l2 l3) w.val k'.val ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop1
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ Filled b0 x.1 (wd l0 l1 l2 l3) w.val x.2.val)
  · rintro ⟨b, k⟩ ⟨hk, hb⟩
    simp only at hk hb ⊢
    unfold low.x86_64.sha3_keccak4x_avx2.part_loop1.body
    step as ⟨i, hi⟩
    split
    · rename_i hin
      have hin' : i.val ≤ n.val := hin
      step with row_spec l0 k (by omega) as ⟨r0, hr0⟩
      step with row_spec l1 k (by omega) as ⟨r1, hr1⟩
      step with row_spec l2 k (by omega) as ⟨r2, hr2⟩
      step with row_spec l3 k (by omega) as ⟨r3, hr3⟩
      subst hr0 hr1 hr2 hr3
      rw [transpose_make, bind_ok]
      step as ⟨x0, hx0⟩
      step as ⟨i1, hi1⟩
      step as ⟨b1, hb1⟩
      step as ⟨x1, hx1⟩
      step as ⟨i2, hi2⟩
      step as ⟨b2, hb2⟩
      step as ⟨x2, hx2⟩
      step as ⟨i3, hi3⟩
      step as ⟨b3, hb3⟩
      step as ⟨x3, hx3⟩
      step as ⟨i4, hi4⟩
      step as ⟨b4, hb4⟩
      have hq : ∀ j < 4, ∀ x : core.core_arch.x86.__m256i,
          x = (mat fun j i => (pick (fun j => (core.num.I64.from_le_bytes l0.val[k.val + j]!).bv)
            (fun j => (core.num.I64.from_le_bytes l1.val[k.val + j]!).bv)
            (fun j => (core.num.I64.from_le_bytes l2.val[k.val + j]!).bv)
            (fun j => (core.num.I64.from_le_bytes l3.val[k.val + j]!).bv) i) j).val[j]! →
          x = wd l0 l1 l2 l3 (k.val + j) := by
        intro j hj x hx
        rw [hx, mat_val _ _ hj, wd]
        apply Q_congr; intro i hi
        interval_cases i <;> rfl
      have e0 := hq 0 (by omega) x0 (by rw [hx0, getElem!_pos _ 0 (by simp)])
      have e1 := hq 1 (by omega) x1 (by rw [hx1, getElem!_pos _ 1 (by simp)])
      have e2 := hq 2 (by omega) x2 (by rw [hx2, getElem!_pos _ 2 (by simp)])
      have e3 := hq 3 (by omega) x3 (by rw [hx3, getElem!_pos _ 3 (by simp)])
      refine ⟨by omega, ?_, by omega⟩
      rw [hb4, hb3, hb2, hb1, e0, e1, e2, e3]
      have f1 := filled_set b0 b _ w.val k.val i1 (by omega) (by omega) hb
      have f2 := filled_set b0 _ _ w.val (k.val + 1) i2 (by omega) (by omega) f1
      have f3 := filled_set b0 _ _ w.val (k.val + 1 + 1) i3 (by omega) (by omega) f2
      have f4 := filled_set b0 _ _ w.val (k.val + 1 + 1 + 1) i4 (by omega) (by omega) f3
      simp only [Nat.add_assoc, Nat.reduceAdd] at f4
      rw [hi]; exact f4
    · simp only [WP.spec_ok]
      exact ⟨hk, hb⟩
  · exact ⟨hk, hb⟩

/-- The broadcast loop, where the four lanes' words are one slice. -/
theorem part_loop0_spec (b0 : Std.Array core.core_arch.x86.__m256i 17#usize) (w n : Usize)
    (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize)) (hs : l1 = l0 ∧ l2 = l0 ∧ l3 = l0)
    (hl : n.val ≤ l0.length) (hw : w.val + n.val ≤ 17)
    (b : Std.Array core.core_arch.x86.__m256i 17#usize) (k : Usize) (hk : k.val ≤ n.val)
    (hb : Filled b0 b (wd l0 l1 l2 l3) w.val k.val) :
    low.x86_64.sha3_keccak4x_avx2.part_loop0 b w n l0 k ⦃ b' k' =>
      k'.val = n.val ∧ Filled b0 b' (wd l0 l1 l2 l3) w.val k'.val ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop0
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ Filled b0 x.1 (wd l0 l1 l2 l3) w.val x.2.val)
  · rintro ⟨b, k⟩ ⟨hk, hb⟩
    simp only at hk hb ⊢
    unfold low.x86_64.sha3_keccak4x_avx2.part_loop0.body
    split
    · rename_i hlt
      have hlt' : k.val < n.val := hlt
      step as ⟨a, ha⟩
      simp only [lift, bind_ok, set1_Q]
      step as ⟨i1, hi1⟩
      step as ⟨b1, hb1⟩
      step as ⟨k1, hk1⟩
      have e : (Q fun _ => (core.num.I64.from_le_bytes a).bv) = wd l0 l1 l2 l3 k.val := by
        obtain ⟨h1, h2, h3⟩ := hs
        subst h1 h2 h3
        rw [wd, ha, ← getElem!_pos]
        apply Q_congr; intro i hi
        interval_cases i <;> rfl
      refine ⟨by omega, ?_, by omega⟩
      rw [hb1, e, hk1]
      exact filled_set b0 b _ w.val k.val i1 (by omega) (by omega) hb
    · rename_i hlt
      have hlt' : ¬k.val < n.val := hlt
      simp only [WP.spec_ok]
      exact ⟨by omega, hb⟩
  · exact ⟨hk, hb⟩

/-- The scalar loop: the words after the last four, one at a time. -/
theorem part_loop2_spec (b0 : Std.Array core.core_arch.x86.__m256i 17#usize) (w n : Usize)
    (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize))
    (hl : n.val ≤ l0.length ∧ n.val ≤ l1.length ∧ n.val ≤ l2.length ∧ n.val ≤ l3.length)
    (hw : w.val + n.val ≤ 17)
    (b : Std.Array core.core_arch.x86.__m256i 17#usize) (k : Usize) (hk : k.val ≤ n.val)
    (hb : Filled b0 b (wd l0 l1 l2 l3) w.val k.val) :
    low.x86_64.sha3_keccak4x_avx2.part_loop2 b w n l0 l1 l2 l3 k ⦃ b' =>
      Filled b0 b' (wd l0 l1 l2 l3) w.val n.val ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop2
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ Filled b0 x.1 (wd l0 l1 l2 l3) w.val x.2.val)
  · rintro ⟨b, k⟩ ⟨hk, hb⟩
    simp only at hk hb ⊢
    unfold low.x86_64.sha3_keccak4x_avx2.part_loop2.body
    split
    · rename_i hlt
      have hlt' : k.val < n.val := hlt
      simp only [lift, bind_ok]
      step as ⟨a3, ha3⟩
      step as ⟨a2, ha2⟩
      step as ⟨a1, ha1⟩
      step as ⟨a0, ha0⟩
      simp only [set_Q, bind_ok]
      step as ⟨i1, hi1⟩
      step as ⟨b1, hb1⟩
      step as ⟨k1, hk1⟩
      have e : (Q fun i => [(core.num.I64.from_le_bytes a0).bv, (core.num.I64.from_le_bytes a1).bv,
          (core.num.I64.from_le_bytes a2).bv, (core.num.I64.from_le_bytes a3).bv][i]!) =
          wd l0 l1 l2 l3 k.val := by
        rw [wd, ha0, ha1, ha2, ha3, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos]
        apply Q_congr; intro i hi
        interval_cases i <;> rfl
      refine ⟨by omega, ?_, by omega⟩
      rw [hb1, e, hk1]
      exact filled_set b0 b _ w.val k.val i1 (by omega) (by omega) hb
    · rename_i hlt
      have hlt' : ¬k.val < n.val := hlt
      simp only [WP.spec_ok]
      rw [show n.val = k.val by omega]; exact hb
  · exact ⟨hk, hb⟩

theorem part_loop3_eq : @low.x86_64.sha3_keccak4x_avx2.part_loop3 =
    @low.x86_64.sha3_keccak4x_avx2.part_loop1 := by
  funext b w n l0 l1 l2 l3 k
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop3 low.x86_64.sha3_keccak4x_avx2.part_loop1
  rfl

theorem part_loop4_eq : @low.x86_64.sha3_keccak4x_avx2.part_loop4 =
    @low.x86_64.sha3_keccak4x_avx2.part_loop2 := by
  funext b w n l0 l1 l2 l3 k
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop4 low.x86_64.sha3_keccak4x_avx2.part_loop2
  rfl

theorem shared_eq (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize))
    (h : low.x86_64.sha3_keccak4x_avx2.shared l0 l1 l2 l3 = ok true) : l1 = l0 ∧ l2 = l0 ∧ l3 = l0 := by
  simp only [low.x86_64.sha3_keccak4x_avx2.shared, ok.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.2.1, h.2.1⟩

/-- A chunk slice's word `k`, for `part`'s lanes. -/
theorem chunk_word (p : Slice U8) (n : Nat) (hn : n ≤ p.length / 8)
    (c : Slice (Std.Array U8 8#usize))
    (hc : ∀ i, i < c.val.length → (c.val[i]!).val = (p.val.drop (i * 8)).take 8)
    (hcl : c.val.length = p.length / 8)
    (l : Slice (Std.Array U8 8#usize)) (hl : l.val = c.val.slice 0 n) (k : Nat) (hk : k < n) :
    (core.num.I64.from_le_bytes (l.val[k]!)).bv = wordAt (bv p.val) k := by
  apply from_le_bytes_chunk
  have : l.val[k]! = c.val[k]! := by
    rw [hl, List.slice, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    simp [hk]
  rw [this, hc k (by omega)]

/-- `part` writes word `k` of each of the four parts to lane `i` of `b[w + k]`. -/
theorem part_spec (b : Std.Array core.core_arch.x86.__m256i 17#usize) (w : Usize)
    (p0 p1 p2 p3 : Slice U8)
    (hl : p1.length = p0.length ∧ p2.length = p0.length ∧ p3.length = p0.length)
    (hw : w.val + p0.length / 8 ≤ 17) :
    low.x86_64.sha3_keccak4x_avx2.part b w p0 p1 p2 p3 ⦃ w' b' =>
      w'.val = w.val + p0.length / 8 ∧
      Filled b b' (fun k => Q fun i => wordAt (bv (pick p0 p1 p2 p3 i).val) k) w.val (p0.length / 8) ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.part
  step as ⟨n, hn⟩
  step with as_chunks_spec 8#usize p0 (by decide) as ⟨s0, r0, hs0l, hs0, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s0
    (by simp [Slice.length, hs0l, hn]) as ⟨l0, hl0, _⟩
  step with as_chunks_spec 8#usize p1 (by decide) as ⟨s1, r1, hs1l, hs1, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s1
    (by simp [Slice.length, hs1l, hn, hl.1]) as ⟨l1, hl1, _⟩
  step with as_chunks_spec 8#usize p2 (by decide) as ⟨s2, r2, hs2l, hs2, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s2
    (by simp [Slice.length, hs2l, hn, hl.2.1]) as ⟨l2, hl2, _⟩
  step with as_chunks_spec 8#usize p3 (by decide) as ⟨s3, r3, hs3l, hs3, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s3
    (by simp [Slice.length, hs3l, hn, hl.2.2]) as ⟨l3, hl3, _⟩
  have hlen : ∀ (s : Slice (Std.Array U8 8#usize)) (c : List (Std.Array U8 8#usize)),
      s.val = c.slice 0 n.val → n.val ≤ c.length → n.val ≤ s.length := by
    intro s c hs hc
    simp [Slice.length, hs, List.slice, hc]
  have hn' : n.val = p0.length / 8 := by simp [hn]
  have hwn : w.val + n.val ≤ 17 := by omega
  have hL : n.val ≤ l0.length ∧ n.val ≤ l1.length ∧ n.val ≤ l2.length ∧ n.val ≤ l3.length :=
    ⟨hlen l0 s0.val hl0 (by rw [hs0l]; omega),
     hlen l1 s1.val hl1 (by rw [hs1l, hl.1]; omega),
     hlen l2 s2.val hl2 (by rw [hs2l, hl.2.1]; omega),
     hlen l3 s3.val hl3 (by rw [hs3l, hl.2.2]; omega)⟩
  have hwd : ∀ k < n.val, wd l0 l1 l2 l3 k = Q fun i => wordAt (bv (pick p0 p1 p2 p3 i).val) k := by
    intro k hk
    apply Q_congr; intro i hi
    interval_cases i
    · exact chunk_word p0 n.val (by omega) s0 hs0 hs0l l0 hl0 k hk
    · exact chunk_word p1 n.val (by rw [hl.1]; omega) s1 hs1 hs1l l1 hl1 k hk
    · exact chunk_word p2 n.val (by rw [hl.2.1]; omega) s2 hs2 hs2l l2 hl2 k hk
    · exact chunk_word p3 n.val (by rw [hl.2.2]; omega) s3 hs3 hs3l l3 hl3 k hk
  have hfill : ∀ b', Filled b b' (wd l0 l1 l2 l3) w.val n.val →
      Filled b b' (fun k => Q fun i => wordAt (bv (pick p0 p1 p2 p3 i).val) k) w.val (p0.length / 8) := by
    intro b' h m hm
    rw [h m hm, hn']
    by_cases hr : w.val ≤ m ∧ m < w.val + p0.length / 8
    · rw [ite_eq_left hr, ite_eq_left hr, hwd _ (by omega)]
    · rw [ite_eq_right hr, ite_eq_right hr]
  cases hsh : decide (l1 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l1 l0 &&
      (decide (l2 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l2 l0) &&
      (decide (l3 = l0) && low.x86_64.sha3_keccak4x_avx2.sameAddress l3 l0)
  · simp only [low.x86_64.sha3_keccak4x_avx2.shared, hsh, bind_ok, Bool.false_eq_true, ite_false]
    rw [part_loop3_eq, part_loop4_eq]
    step with part_loop1_spec b w n l0 l1 l2 l3 hL (by omega) b 0#usize (by simp)
      (filled_zero b _ _) as ⟨b2, k, hk, hb2⟩
    step with part_loop2_spec b w n l0 l1 l2 l3 hL (by omega) b2 k hk hb2 as ⟨b3, hb3⟩
    step as ⟨i1, hi1⟩
    all_goals first | exact ⟨by omega, hfill b3 hb3⟩ | scalar_tac
  · have hs := shared_eq l0 l1 l2 l3 (by simp only [low.x86_64.sha3_keccak4x_avx2.shared, hsh])
    simp only [low.x86_64.sha3_keccak4x_avx2.shared, hsh, bind_ok, ite_true]
    step with part_loop0_spec b w n l0 l1 l2 l3 hs hL.1 (by omega) b 0#usize (by simp)
      (filled_zero b _ _) as ⟨b2, k, hk, hb2⟩
    step with part_loop1_spec b w n l0 l1 l2 l3 hL (by omega) b2 k (by omega) hb2 as ⟨b3, k1, hk1, hb3⟩
    step with part_loop2_spec b w n l0 l1 l2 l3 hL (by omega) b3 k1 hk1 hb3 as ⟨b4, hb4⟩
    step as ⟨i1, hi1⟩
    exact ⟨by omega, hfill b4 hb4⟩

/-! ## `absorb` -/

instance instInhabitedSlice {α : Type} : Inhabited (Slice α) := ⟨Slice.new α⟩

/-- Lane `i`'s first `p` parts, concatenated. -/
def msg {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N) (i p : Nat) : List Byte :=
  (((inputs.val[i]!).val.take p).map fun s => bv s.val).flatten

/-- The inputs' parts `q` agree in length, a whole number of words. -/
def Parts {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N) : Prop :=
  ∀ q < P.val, ∀ i < N.val, ((inputs.val[i]!).val[q]!).length = ((inputs.val[0]!).val[q]!).length ∧
    ((inputs.val[0]!).val[q]!).length % 8 = 0

theorem msg_zero {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N) (i : Nat) :
    msg inputs i 0 = [] := by
  simp [msg]

theorem msg_succ {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N) (i q : Nat)
    (hq : q < P.val) :
    msg inputs i (q + 1) = msg inputs i q ++ bv ((inputs.val[i]!).val[q]!).val := by
  have hq' : q < (inputs.val[i]!).val.length := by simp; omega
  simp only [msg]
  rw [List.take_add_one, List.getElem?_eq_getElem hq', Option.toList_some, List.map_append,
    List.flatten_append, getElem!_pos _ q hq']
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem length_msg {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N)
    (hP : Parts inputs) (i : Nat) (hi : i < N.val) (q : Nat) (hq : q ≤ P.val) :
    (msg inputs i q).length = (msg inputs 0 q).length ∧ (msg inputs 0 q).length % 8 = 0 := by
  induction q with
  | zero => simp [msg_zero]
  | succ q ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := hP q (by omega) i hi
    rw [msg_succ _ _ _ (by omega), msg_succ _ _ _ (by omega), List.length_append, List.length_append]
    simp only [bv, List.length_map]
    have h3' : ((inputs.val[i]!).val[q]!).val.length = ((inputs.val[0]!).val[q]!).val.length := h3
    have h4' : ((inputs.val[0]!).val[q]!).val.length % 8 = 0 := h4
    omega

theorem length_msg_mono {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N) (i q : Nat)
    (k : Nat) (hk : q + k ≤ P.val) : (msg inputs i q).length ≤ (msg inputs i (q + k)).length := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, msg_succ _ _ _ (by omega), List.length_append]
    have := ih (by omega)
    omega

/-- `absorb` writes word `m` of each input's parts `p` onward to lane `i` of `b[m]`. -/
theorem absorb_spec {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (hP : Parts inputs) (hlen : (msg inputs 0 P.val).length < 136) (d : Nat) :
    ∀ (p : Usize) (b : Std.Array core.core_arch.x86.__m256i 17#usize) (w : Usize),
    P.val - p.val = d → p.val ≤ P.val →
    8 * w.val = (msg inputs 0 p.val).length →
    (∀ m < 17, b.val[m]! = Q fun i => wordAt (msg inputs i p.val) m) →
    low.x86_64.sha3_keccak4x_avx2.absorb inputs p b w ⦃ w' b' =>
      8 * w'.val = (msg inputs 0 P.val).length ∧
      ∀ m < 17, b'.val[m]! = Q fun i => wordAt (msg inputs i P.val) m ⦄ := by
  induction d with
  | zero =>
    intro p b w hd hp hw hb
    have hpP : p.val = P.val := by omega
    unfold low.x86_64.sha3_keccak4x_avx2.absorb
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [hpP] at hw hb
    exact ⟨hw, hb⟩
  | succ d ih =>
    intro p b w hd hp hw hb
    have hlt : p.val < P.val := by omega
    unfold low.x86_64.sha3_keccak4x_avx2.absorb
    rw [ite_eq_left (by scalar_tac)]
    step as ⟨a0, ha0⟩
    step as ⟨s0, hs0⟩
    step as ⟨_, _⟩
    step as ⟨a1, ha1⟩
    step as ⟨s1, hs1⟩
    step as ⟨_, _⟩
    step as ⟨a2, ha2⟩
    step as ⟨s2, hs2⟩
    step as ⟨_, _⟩
    step as ⟨a3, ha3⟩
    step as ⟨s3, hs3⟩
    step as ⟨_, _⟩
    have hpick : ∀ i < 4, pick s0 s1 s2 s3 i = (inputs.val[i]!).val[p.val]! := by
      intro i hi
      interval_cases i
      · rw [hs0, ha0, getElem!_pos _ 0 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs1, ha1, getElem!_pos _ 1 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs2, ha2, getElem!_pos _ 2 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs3, ha3, getElem!_pos _ 3 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
    have e0 : s0 = (inputs.val[0]!).val[p.val]! := hpick 0 (by omega)
    have hsl : ∀ i < 4, (pick s0 s1 s2 s3 i).length = s0.length := by
      intro i hi
      rw [hpick i hi, e0]
      exact (hP p.val hlt i hi).1
    have h8 : s0.length % 8 = 0 := by
      rw [e0]; exact (hP p.val hlt 0 (by simp)).2
    have hm1 : (msg inputs 0 (p.val + 1)).length = 8 * w.val + s0.length := by
      rw [msg_succ _ _ _ hlt, List.length_append, ← hw, ← e0]
      simp [bv]
    have hmono := length_msg_mono inputs 0 (p.val + 1) (P.val - (p.val + 1)) (by omega)
    rw [show p.val + 1 + (P.val - (p.val + 1)) = P.val by omega] at hmono
    step with part_spec b w s0 s1 s2 s3 ⟨hsl 1 (by omega), hsl 2 (by omega), hsl 3 (by omega)⟩
      (by omega) as ⟨w1, b1, hw1, hb1⟩
    step as ⟨p1, hp1⟩
    apply ih p1 b1 w1 (by omega) (by omega) (by rw [hp1, hm1, hw1]; omega)
    intro m hm
    rw [hb1 m hm]
    have lane : ∀ i < 4, (msg inputs i p.val).length = 8 * w.val ∧
        (bv ((inputs.val[i]!).val[p.val]!).val).length = 8 * (s0.length / 8) := by
      intro i hi
      obtain ⟨hl1, hl2⟩ := length_msg inputs hP i hi p.val (by omega)
      refine ⟨by omega, ?_⟩
      have := hsl i hi
      rw [hpick i hi] at this
      simp only [bv, List.length_map]
      have : ((inputs.val[i]!).val[p.val]!).val.length = s0.length := this
      omega
    rw [hp1]
    by_cases hr : w.val ≤ m ∧ m < w.val + s0.length / 8
    · rw [ite_eq_left hr]
      apply Q_congr; intro i hi
      rw [msg_succ _ _ _ hlt, hpick i hi, show m = w.val + (m - w.val) by omega,
        wordAt_append_right _ _ _ _ (lane i hi).1, show w.val + (m - w.val) - w.val = m - w.val by omega]
    · rw [ite_eq_right hr, hb m hm]
      apply Q_congr; intro i hi
      rw [msg_succ _ _ _ hlt]
      by_cases hmw : m < w.val
      · rw [wordAt_append_left _ _ _ (by rw [(lane i hi).1]; omega)]
      · have := lane i hi
        rw [wordAt_beyond _ _ (by omega), wordAt_beyond _ _ (by simp only [List.length_append]; omega)]

/-! ## Padding -/

/-- The state SHAKE256 permutes first for a message `M` of whole words under a
rate: `M`'s words, SHAKE's domain bits and first padding bit after them, and
the rate's last bit. -/
def padLanes (M : List Byte) : List (BitVec 64) :=
  (List.range 25).map fun m => wordAt M m ^^^ (if m = M.length / 8 then 0x1F else 0) ^^^
    (if m = 16 then 0x8000000000000000 else 0)

theorem getElem!_padLanes (M : List Byte) (m : Nat) (hm : m < 25) :
    (padLanes M)[m]! = wordAt M m ^^^ (if m = M.length / 8 then 0x1F else 0) ^^^
      (if m = 16 then 0x8000000000000000 else 0) := by
  rw [padLanes, getElem!_pos _ m (by simp; omega), List.getElem_map, List.getElem_range]

/-- The bytes of a message under a rate, padded, XORed into the zero state. -/
theorem pad_byte (M : List Byte) (hl : M.length < 136) (j : Nat) (hj : j < 200) :
    (xorAt (xorAt (xorAt zeros 0 M) M.length [shakePad]) 135 [0x80])[j]! =
      M[j]! ^^^ (if j = M.length then shakePad else 0) ^^^ (if j = 135 then 0x80 else 0) := by
  rw [getElem!_xorAt _ _ _ _ (by simp; omega), getElem!_xorAt _ _ _ _ (by simp; omega),
    getElem!_xorAt _ _ _ _ (by simp; omega), getElem!_replicate_zero]
  have e1 : (M.length ≤ j ∧ j < M.length + [shakePad].length) ↔ j = M.length := by simp; omega
  have e2 : (135 ≤ j ∧ j < 135 + [(0x80 : Byte)].length) ↔ j = 135 := by simp; omega
  have e0 : (0 ≤ j ∧ j < 0 + M.length) ↔ j < M.length := by omega
  simp only [e0, e1, e2, Nat.sub_zero]
  by_cases h1 : j < M.length
  · simp [h1, show j ≠ M.length by omega, show j ≠ 135 by omega]
  · rw [getElem!_beyond M j (by omega)]
    by_cases h2 : j = M.length
    · subst h2
      by_cases h3 : M.length = 135
      · simp [h3]
      · simp [h3]
    · have h4 : M.length ≠ j := fun h => h2 h.symm
      by_cases h3 : j = 135
      · subst h3; simp [h4]
      · simp [h2, h3]

theorem testBit_ite {n : Nat} (c : Prop) [Decidable c] (x : BitVec n) (t : Nat) :
    (if c then x else 0).toNat.testBit t = (decide c && x.toNat.testBit t) := by
  split <;> simp_all

theorem testBit_1F (p : Nat) (hp : p < 64) :
    (0x1F : BitVec 64).toNat.testBit p = (decide (p < 8) && shakePad.toNat.testBit (p % 8)) := by
  interval_cases p <;> rfl

theorem testBit_top (p : Nat) (hp : p < 64) :
    (0x8000000000000000 : BitVec 64).toNat.testBit p =
      (decide (p / 8 = 7) && (0x80 : Byte).toNat.testBit (p % 8)) := by
  interval_cases p <;> rfl

theorem wordAt_pad (M : List Byte) (hM : M.length % 8 = 0) (hl : M.length < 136) (m : Nat)
    (hm : m < 25) :
    wordAt (xorAt (xorAt (xorAt zeros 0 M) M.length [shakePad]) 135 [0x80]) m = (padLanes M)[m]! := by
  rw [getElem!_padLanes _ _ hm, BitVec.eq_iff]; intro p hp
  rw [getElem_wordAt _ _ _ hp, pad_byte _ hl _ (by omega), BitVec.getElem!_eq_testBit_toNat,
    BitVec.toNat_xor, Nat.testBit_xor, BitVec.toNat_xor, Nat.testBit_xor,
    ← BitVec.getElem!_eq_testBit_toNat (wordAt M m), getElem_wordAt _ _ _ hp]
  simp only [Byte.testBit, BitVec.toNat_xor, Nat.testBit_xor, testBit_ite, testBit_1F p hp,
    testBit_top p hp]
  have e1 : (8 * m + p / 8 = M.length) ↔ (m = M.length / 8 ∧ p < 8) := by omega
  have e2 : (8 * m + p / 8 = 135) ↔ (m = 16 ∧ p / 8 = 7) := by omega
  simp only [e1, e2, Bool.decide_and, Bool.and_assoc]

theorem length_keccak24 (L : List (BitVec 64)) : (keccak 24 L).length = 25 := by
  show (keccakRound _ (keccak 23 L)).length = 25
  simp only [keccakRound, List.length_cons, List.length_nil]

set_option maxRecDepth 100000 in
/-- SHAKE256's 32 bytes of a message of whole words under a rate are the first
four lanes of the Keccak-f of its padded lanes. -/
theorem shake256_padLanes (M : List Byte) (hM : M.length % 8 = 0) (hl : M.length < 136) :
    rind.spec.shake256 M 32 = (stateBytes (keccak 24 (padLanes M))).take 32 := by
  have hA := absorb_keccakPad 136 ⟨by omega, by omega⟩ shakePad [] M rfl hl
  have h0 : absorb 136 zeros [] = zeros := by rw [absorb, blocks_nil, List.foldl_nil]
  rw [List.nil_append, h0] at hA
  unfold rind.spec.shake256 sponge
  rw [squeeze_block 136 32 _ (by omega)
    (by rw [length_absorb _ _ _ (by simp)]; omega)]
  change List.take 32 (absorb 136 zeros (keccakPad 136 shakePad M)) = _
  have hS : stateLanes (xorAt (xorAt (xorAt zeros 0 M) M.length [shakePad]) 135 [0x80]) =
      padLanes M := by
    apply List.ext_getElem (by simp [stateLanes, padLanes])
    intro m h1 h2
    simp only [stateLanes, List.length_map, List.length_range] at h1
    simp only [stateLanes, List.getElem_map]
    rw [List.getElem_range, ← getElem!_pos (padLanes M) m h2]
    exact wordAt_pad M hM hl m h1
  rw [show (136 : Nat) - 1 = 135 from rfl] at hA
  rw [hA, keccakF, hS]

/-! ## The hash -/

theorem usize_val_0 : (0#usize : Usize).val = 0 := rfl
theorem usize_val_1 : (1#usize : Usize).val = 1 := rfl
theorem usize_val_2 : (2#usize : Usize).val = 2 := rfl
theorem usize_val_3 : (3#usize : Usize).val = 3 := rfl
theorem usize_val_4 : (4#usize : Usize).val = 4 := rfl
theorem usize_val_5 : (5#usize : Usize).val = 5 := rfl
theorem usize_val_6 : (6#usize : Usize).val = 6 := rfl
theorem usize_val_7 : (7#usize : Usize).val = 7 := rfl
theorem usize_val_8 : (8#usize : Usize).val = 8 := rfl
theorem usize_val_9 : (9#usize : Usize).val = 9 := rfl
theorem usize_val_10 : (10#usize : Usize).val = 10 := rfl
theorem usize_val_11 : (11#usize : Usize).val = 11 := rfl
theorem usize_val_12 : (12#usize : Usize).val = 12 := rfl
theorem usize_val_13 : (13#usize : Usize).val = 13 := rfl
theorem usize_val_14 : (14#usize : Usize).val = 14 := rfl
theorem usize_val_15 : (15#usize : Usize).val = 15 := rfl
theorem usize_val_16 : (16#usize : Usize).val = 16 := rfl
theorem usize_val_17 : (17#usize : Usize).val = 17 := rfl
theorem usize_val_18 : (18#usize : Usize).val = 18 := rfl
theorem usize_val_19 : (19#usize : Usize).val = 19 := rfl
theorem usize_val_20 : (20#usize : Usize).val = 20 := rfl
theorem usize_val_21 : (21#usize : Usize).val = 21 := rfl
theorem usize_val_22 : (22#usize : Usize).val = 22 := rfl
theorem usize_val_23 : (23#usize : Usize).val = 23 := rfl
theorem usize_val_24 : (24#usize : Usize).val = 24 := rfl

/-- Seventeen vectors of four states' lanes. -/
def vecs17 (S : Nat → List (BitVec 64)) : Std.Array core.core_arch.x86.__m256i 17#usize :=
  Array.make 17#usize ((List.range 17).map fun k => Q fun i => (S i)[k]!) (by simp)

theorem vecs17_val (S : Nat → List (BitVec 64)) (k : Nat) (hk : k < 17) :
    (vecs17 S).val[k]! = Q fun i => (S i)[k]! := by
  rw [vecs17, Array.make_val, getElem!_pos _ k (by simp; omega), List.getElem_map, List.getElem_range]

theorem vecs_val (S : Nat → List (BitVec 64)) (k : Nat) (hk : k < 25) :
    (vecs S).val[k]! = Q fun i => (S i)[k]! := by
  rw [vecs, Array.make_val, getElem!_pos _ k (by simp; omega), List.getElem_map, List.getElem_range]

theorem index_vecs17 (S : Nat → List (BitVec 64)) (k : Usize) (hk : k.val < 17) :
    Array.index_usize (vecs17 S) k = ok (Q fun i => (S i)[k.val]!) := by
  rw [← vecs17_val S k.val hk]
  simp only [Array.index_usize, Array.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem (by simp [vecs17]; omega), getElem!_pos]

theorem index_usize_eq {α : Type} [Inhabited α] {n : Usize} (v : Std.Array α n) (k : Usize)
    (hk : k.val < n.val) : Array.index_usize v k = ok (v.val[k.val]!) := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem (by simp; omega), getElem!_pos]

theorem make25 (S : Nat → List (BitVec 64)) (hz : ∀ i < 4, ∀ k, 17 ≤ k → k < 25 → (S i)[k]! = 0) :
    Array.make 25#usize [Q fun i => (S i)[0]!, Q fun i => (S i)[1]!, Q fun i => (S i)[2]!, Q fun i => (S i)[3]!, Q fun i => (S i)[4]!, Q fun i => (S i)[5]!, Q fun i => (S i)[6]!, Q fun i => (S i)[7]!, Q fun i => (S i)[8]!, Q fun i => (S i)[9]!, Q fun i => (S i)[10]!, Q fun i => (S i)[11]!, Q fun i => (S i)[12]!, Q fun i => (S i)[13]!, Q fun i => (S i)[14]!, Q fun i => (S i)[15]!, Q fun i => (S i)[16]!, Q fun _ => 0, Q fun _ => 0, Q fun _ => 0, Q fun _ => 0, Q fun _ => 0, Q fun _ => 0, Q fun _ => 0, Q fun _ => 0] = vecs S := by
  rw [vecs_eq]
  apply Aeneas.Std.Array.ext
  simp only [Array.make_val, List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply Q_congr; intro i hi; rw [hz i hi _ (by omega) (by omega)]

theorem x5_Q (f0 f1 f2 f3 f4 : Nat → BitVec 64) :
    low.x86_64.sha3_keccak4x_avx2.x5 (Q f0) (Q f1) (Q f2) (Q f3) (Q f4) =
      ok (Q fun i => f0 i ^^^ f1 i ^^^ (f2 i ^^^ f3 i) ^^^ f4 i) := by
  unfold low.x86_64.sha3_keccak4x_avx2.x5
  simp only [xor256_Q, bind_ok]

theorem pars_eq (S : Nat → List (BitVec 64)) : pars S = Array.make 5#usize [
    Q fun i => (S i)[0]! ^^^ (S i)[5]! ^^^ ((S i)[10]! ^^^ (S i)[15]!) ^^^ (S i)[20]!,
    Q fun i => (S i)[1]! ^^^ (S i)[6]! ^^^ ((S i)[11]! ^^^ (S i)[16]!) ^^^ (S i)[21]!,
    Q fun i => (S i)[2]! ^^^ (S i)[7]! ^^^ ((S i)[12]! ^^^ (S i)[17]!) ^^^ (S i)[22]!,
    Q fun i => (S i)[3]! ^^^ (S i)[8]! ^^^ ((S i)[13]! ^^^ (S i)[18]!) ^^^ (S i)[23]!,
    Q fun i => (S i)[4]! ^^^ (S i)[9]! ^^^ ((S i)[14]! ^^^ (S i)[19]!) ^^^ (S i)[24]!] := rfl

theorem repeat25 : Std.Array.repeat 25#usize (Q fun _ => 0) = vecs fun _ => [] := by
  apply Aeneas.Std.Array.ext
  simp only [Array.repeat_val, vecs, Array.make_val]
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
  apply Q_congr; intro i _
  rfl

theorem keccak24_eq (L : List (BitVec 64)) : keccak 24 L =
    keccakRound keccakRoundConstants[23]! (keccakRound keccakRoundConstants[22]!
    (keccakRound keccakRoundConstants[21]! (keccakRound keccakRoundConstants[20]!
    (keccakRound keccakRoundConstants[19]! (keccakRound keccakRoundConstants[18]!
    (keccakRound keccakRoundConstants[17]! (keccakRound keccakRoundConstants[16]!
    (keccakRound keccakRoundConstants[15]! (keccakRound keccakRoundConstants[14]!
    (keccakRound keccakRoundConstants[13]! (keccakRound keccakRoundConstants[12]!
    (keccakRound keccakRoundConstants[11]! (keccakRound keccakRoundConstants[10]!
    (keccakRound keccakRoundConstants[9]! (keccakRound keccakRoundConstants[8]!
    (keccakRound keccakRoundConstants[7]! (keccakRound keccakRoundConstants[6]!
    (keccakRound keccakRoundConstants[5]! (keccakRound keccakRoundConstants[4]!
    (keccakRound keccakRoundConstants[3]! (keccakRound keccakRoundConstants[2]!
    (keccakRound keccakRoundConstants[1]! (keccakRound keccakRoundConstants[0]! L))))))))))))))))))))))) :=
  rfl

/-- A vector's 32 bytes stored are the bytes of four lanes. -/
theorem bv_store (f : Nat → BitVec 64) (L : List (BitVec 64)) (hL : 4 ≤ L.length)
    (hf : ∀ i < 4, f i = L[i]!) :
    bv (Array.make 32#usize ((List.range 32).map fun k => (⟨(Q f).extractLsb' (8 * k) 8⟩ : U8))
      (by simp)).val = (stateBytes L).take 32 := by
  apply ext_getElem! (by simp [bv, length_stateBytes]; omega)
  intro k hk
  simp only [bv, Array.make_val, List.length_map, List.length_range] at hk
  rw [getElem!_bv]
  simp only [Array.make_val]
  rw [getElem!_pos _ k (by simp; omega),
    List.getElem_map, List.getElem_range, List.getElem!_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left (by omega), ← List.getElem!_eq_getElem?_getD]
  apply Spec.Byte.ext_testBit
  intro t ht
  rw [stateBytes, testBit_flatMap_toLEBytes _ _ _ ht, ← hf (k / 8) (by omega),
    BitVec.getElem!_eq_testBit_toNat, BitVec.testBit_toNat, BitVec.testBit_toNat]
  change (BitVec.extractLsb' (8 * k) 8 (Q f)).getLsbD t = _
  rw [BitVec.getLsbD_extractLsb', getLsbD_Q]
  simp only [ht, decide_true, Bool.true_and, show 8 * k + t < 256 by omega,
    show (8 * k + t) / 64 = k / 8 by omega, show (8 * k + t) % 64 = 8 * (k % 8) + t by omega]
theorem usize_val_25 : (25#usize : Usize).val = 25 := rfl
theorem usize_val_26 : (26#usize : Usize).val = 26 := rfl
theorem usize_val_27 : (27#usize : Usize).val = 27 := rfl
theorem usize_val_28 : (28#usize : Usize).val = 28 := rfl
theorem usize_val_29 : (29#usize : Usize).val = 29 := rfl
theorem usize_val_30 : (30#usize : Usize).val = 30 := rfl
theorem usize_val_31 : (31#usize : Usize).val = 31 := rfl
theorem usize_val_32 : (32#usize : Usize).val = 32 := rfl

theorem idx17_0 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 0#usize = ok (Q fun i => (S i)[0]!) := index_vecs17 S _ (by decide)
theorem idx17_1 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 1#usize = ok (Q fun i => (S i)[1]!) := index_vecs17 S _ (by decide)
theorem idx17_2 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 2#usize = ok (Q fun i => (S i)[2]!) := index_vecs17 S _ (by decide)
theorem idx17_3 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 3#usize = ok (Q fun i => (S i)[3]!) := index_vecs17 S _ (by decide)
theorem idx17_4 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 4#usize = ok (Q fun i => (S i)[4]!) := index_vecs17 S _ (by decide)
theorem idx17_5 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 5#usize = ok (Q fun i => (S i)[5]!) := index_vecs17 S _ (by decide)
theorem idx17_6 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 6#usize = ok (Q fun i => (S i)[6]!) := index_vecs17 S _ (by decide)
theorem idx17_7 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 7#usize = ok (Q fun i => (S i)[7]!) := index_vecs17 S _ (by decide)
theorem idx17_8 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 8#usize = ok (Q fun i => (S i)[8]!) := index_vecs17 S _ (by decide)
theorem idx17_9 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 9#usize = ok (Q fun i => (S i)[9]!) := index_vecs17 S _ (by decide)
theorem idx17_10 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 10#usize = ok (Q fun i => (S i)[10]!) := index_vecs17 S _ (by decide)
theorem idx17_11 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 11#usize = ok (Q fun i => (S i)[11]!) := index_vecs17 S _ (by decide)
theorem idx17_12 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 12#usize = ok (Q fun i => (S i)[12]!) := index_vecs17 S _ (by decide)
theorem idx17_13 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 13#usize = ok (Q fun i => (S i)[13]!) := index_vecs17 S _ (by decide)
theorem idx17_14 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 14#usize = ok (Q fun i => (S i)[14]!) := index_vecs17 S _ (by decide)
theorem idx17_15 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 15#usize = ok (Q fun i => (S i)[15]!) := index_vecs17 S _ (by decide)
theorem idx17_16 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs17 S) 16#usize = ok (Q fun i => (S i)[16]!) := index_vecs17 S _ (by decide)
theorem idx25_0 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 0#usize = ok (Q fun i => (S i)[0]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 0 (by decide))
theorem idx25_1 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 1#usize = ok (Q fun i => (S i)[1]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 1 (by decide))
theorem idx25_2 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 2#usize = ok (Q fun i => (S i)[2]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 2 (by decide))
theorem idx25_3 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 3#usize = ok (Q fun i => (S i)[3]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 3 (by decide))
theorem idx25_4 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 4#usize = ok (Q fun i => (S i)[4]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 4 (by decide))
theorem idx25_5 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 5#usize = ok (Q fun i => (S i)[5]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 5 (by decide))
theorem idx25_6 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 6#usize = ok (Q fun i => (S i)[6]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 6 (by decide))
theorem idx25_7 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 7#usize = ok (Q fun i => (S i)[7]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 7 (by decide))
theorem idx25_8 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 8#usize = ok (Q fun i => (S i)[8]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 8 (by decide))
theorem idx25_9 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 9#usize = ok (Q fun i => (S i)[9]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 9 (by decide))
theorem idx25_10 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 10#usize = ok (Q fun i => (S i)[10]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 10 (by decide))
theorem idx25_11 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 11#usize = ok (Q fun i => (S i)[11]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 11 (by decide))
theorem idx25_12 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 12#usize = ok (Q fun i => (S i)[12]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 12 (by decide))
theorem idx25_13 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 13#usize = ok (Q fun i => (S i)[13]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 13 (by decide))
theorem idx25_14 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 14#usize = ok (Q fun i => (S i)[14]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 14 (by decide))
theorem idx25_15 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 15#usize = ok (Q fun i => (S i)[15]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 15 (by decide))
theorem idx25_16 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 16#usize = ok (Q fun i => (S i)[16]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 16 (by decide))
theorem idx25_17 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 17#usize = ok (Q fun i => (S i)[17]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 17 (by decide))
theorem idx25_18 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 18#usize = ok (Q fun i => (S i)[18]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 18 (by decide))
theorem idx25_19 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 19#usize = ok (Q fun i => (S i)[19]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 19 (by decide))
theorem idx25_20 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 20#usize = ok (Q fun i => (S i)[20]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 20 (by decide))
theorem idx25_21 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 21#usize = ok (Q fun i => (S i)[21]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 21 (by decide))
theorem idx25_22 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 22#usize = ok (Q fun i => (S i)[22]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 22 (by decide))
theorem idx25_23 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 23#usize = ok (Q fun i => (S i)[23]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 23 (by decide))
theorem idx25_24 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 24#usize = ok (Q fun i => (S i)[24]!) := by rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 24 (by decide))
theorem idxrc_0 (rc : Std.Array U64 24#usize) : Array.index_usize rc 0#usize = ok (rc.val[0]!) := index_usize_eq _ _ (by decide)
theorem idxrc_1 (rc : Std.Array U64 24#usize) : Array.index_usize rc 1#usize = ok (rc.val[1]!) := index_usize_eq _ _ (by decide)
theorem idxrc_2 (rc : Std.Array U64 24#usize) : Array.index_usize rc 2#usize = ok (rc.val[2]!) := index_usize_eq _ _ (by decide)
theorem idxrc_3 (rc : Std.Array U64 24#usize) : Array.index_usize rc 3#usize = ok (rc.val[3]!) := index_usize_eq _ _ (by decide)
theorem idxrc_4 (rc : Std.Array U64 24#usize) : Array.index_usize rc 4#usize = ok (rc.val[4]!) := index_usize_eq _ _ (by decide)
theorem idxrc_5 (rc : Std.Array U64 24#usize) : Array.index_usize rc 5#usize = ok (rc.val[5]!) := index_usize_eq _ _ (by decide)
theorem idxrc_6 (rc : Std.Array U64 24#usize) : Array.index_usize rc 6#usize = ok (rc.val[6]!) := index_usize_eq _ _ (by decide)
theorem idxrc_7 (rc : Std.Array U64 24#usize) : Array.index_usize rc 7#usize = ok (rc.val[7]!) := index_usize_eq _ _ (by decide)
theorem idxrc_8 (rc : Std.Array U64 24#usize) : Array.index_usize rc 8#usize = ok (rc.val[8]!) := index_usize_eq _ _ (by decide)
theorem idxrc_9 (rc : Std.Array U64 24#usize) : Array.index_usize rc 9#usize = ok (rc.val[9]!) := index_usize_eq _ _ (by decide)
theorem idxrc_10 (rc : Std.Array U64 24#usize) : Array.index_usize rc 10#usize = ok (rc.val[10]!) := index_usize_eq _ _ (by decide)
theorem idxrc_11 (rc : Std.Array U64 24#usize) : Array.index_usize rc 11#usize = ok (rc.val[11]!) := index_usize_eq _ _ (by decide)
theorem idxrc_12 (rc : Std.Array U64 24#usize) : Array.index_usize rc 12#usize = ok (rc.val[12]!) := index_usize_eq _ _ (by decide)
theorem idxrc_13 (rc : Std.Array U64 24#usize) : Array.index_usize rc 13#usize = ok (rc.val[13]!) := index_usize_eq _ _ (by decide)
theorem idxrc_14 (rc : Std.Array U64 24#usize) : Array.index_usize rc 14#usize = ok (rc.val[14]!) := index_usize_eq _ _ (by decide)
theorem idxrc_15 (rc : Std.Array U64 24#usize) : Array.index_usize rc 15#usize = ok (rc.val[15]!) := index_usize_eq _ _ (by decide)
theorem idxrc_16 (rc : Std.Array U64 24#usize) : Array.index_usize rc 16#usize = ok (rc.val[16]!) := index_usize_eq _ _ (by decide)
theorem idxrc_17 (rc : Std.Array U64 24#usize) : Array.index_usize rc 17#usize = ok (rc.val[17]!) := index_usize_eq _ _ (by decide)
theorem idxrc_18 (rc : Std.Array U64 24#usize) : Array.index_usize rc 18#usize = ok (rc.val[18]!) := index_usize_eq _ _ (by decide)
theorem idxrc_19 (rc : Std.Array U64 24#usize) : Array.index_usize rc 19#usize = ok (rc.val[19]!) := index_usize_eq _ _ (by decide)
theorem idxrc_20 (rc : Std.Array U64 24#usize) : Array.index_usize rc 20#usize = ok (rc.val[20]!) := index_usize_eq _ _ (by decide)
theorem idxrc_21 (rc : Std.Array U64 24#usize) : Array.index_usize rc 21#usize = ok (rc.val[21]!) := index_usize_eq _ _ (by decide)
theorem idxrc_22 (rc : Std.Array U64 24#usize) : Array.index_usize rc 22#usize = ok (rc.val[22]!) := index_usize_eq _ _ (by decide)
theorem idxrc_23 (rc : Std.Array U64 24#usize) : Array.index_usize rc 23#usize = ok (rc.val[23]!) := index_usize_eq _ _ (by decide)
theorem idx4_0 {α : Type} [Inhabited α] (v : Std.Array α 4#usize) : Array.index_usize v 0#usize = ok (v.val[0]!) := index_usize_eq _ _ (by decide)
theorem matval_0 (m : Nat → Nat → BitVec 64) : (mat m).val[0]! = Q (m 0) := mat_val m 0 (by decide)
theorem idx4_1 {α : Type} [Inhabited α] (v : Std.Array α 4#usize) : Array.index_usize v 1#usize = ok (v.val[1]!) := index_usize_eq _ _ (by decide)
theorem matval_1 (m : Nat → Nat → BitVec 64) : (mat m).val[1]! = Q (m 1) := mat_val m 1 (by decide)
theorem idx4_2 {α : Type} [Inhabited α] (v : Std.Array α 4#usize) : Array.index_usize v 2#usize = ok (v.val[2]!) := index_usize_eq _ _ (by decide)
theorem matval_2 (m : Nat → Nat → BitVec 64) : (mat m).val[2]! = Q (m 2) := mat_val m 2 (by decide)
theorem idx4_3 {α : Type} [Inhabited α] (v : Std.Array α 4#usize) : Array.index_usize v 3#usize = ok (v.val[3]!) := index_usize_eq _ _ (by decide)
theorem matval_3 (m : Nat → Nat → BitVec 64) : (mat m).val[3]! = Q (m 3) := mat_val m 3 (by decide)

theorem i64_31_bv : (31#i64 : Std.I64).bv = 0x1F := rfl

theorem i64_min_bv : core.num.I64.MIN.bv = 0x8000000000000000 := by decide

theorem rate_words : low.x86_64.sha3_keccak4x_avx2.RATE_WORDS = 17#usize := by
  unfold low.x86_64.sha3_keccak4x_avx2.RATE_WORDS; rfl

theorem store_spec (out : Std.Array U8 32#usize) (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.store out v ⦃ r => r = Array.make 32#usize
      ((List.range 32).map fun i => (⟨v.extractLsb' (8 * i) 8⟩ : U8)) (by simp) ⦄ := by
  simp [low.x86_64.sha3_keccak4x_avx2.store]

theorem round_spec (S T : Nat → List (BitVec 64)) (rc : U64) :
    low.x86_64.sha3_keccak4x_avx2.round (vecs S) (vecs T) (pars S) rc ⦃ e c =>
      e = (vecs fun i => keccakRound rc.bv (S i)) ∧ c = pars fun i => keccakRound rc.bv (S i) ⦄ := by
  rw [round_eq, WP.spec_ok]
  exact ⟨rfl, rfl⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `shake256` hashes each input's parts to `rind.spec.shake256`'s 32 bytes,
given parts that agree in length across the inputs, whole words, under a rate
in all, and the round constants. -/
theorem shake256_spec {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (hP : Parts inputs) (hlen : (msg inputs 0 P.val).length < 136)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants)
    (out : Std.Array (Std.Array U8 32#usize) 4#usize) :
    low.x86_64.sha3_keccak4x_avx2.shake256 inputs rc out ⦃ r =>
      ∀ i < 4, bv (r.val[i]!).val = rind.spec.shake256 (msg inputs i P.val) 32 ⦄ := by
  have hrck : ∀ k < 24, (rc.val[k]!).bv = keccakRoundConstants[k]! := by
    intro k hk
    rw [← hrc, getElem!_pos _ k (by simp; omega), getElem!_pos _ k (by simp; omega), List.getElem_map]
  obtain ⟨S0, hS0⟩ : ∃ S0 : Nat → List (BitVec 64), S0 = fun i => padLanes (msg inputs i P.val) :=
    ⟨_, rfl⟩
  unfold low.x86_64.sha3_keccak4x_avx2.shake256
  simp only [setzero_Q, bind_ok]
  have hb0 : ∀ m < 17, (Std.Array.repeat 17#usize (Q fun _ => 0)).val[m]! =
      Q fun i => wordAt (msg inputs i (0#usize).val) m := by
    intro m hm
    rw [Array.repeat_val, getElem!_pos _ m (by simp; omega), List.getElem_replicate]
    apply Q_congr; intro i _
    rw [usize_val_0, msg_zero, wordAt_beyond _ _ (by simp)]
  step with absorb_spec inputs hP hlen P.val 0#usize _ 0#usize (by simp) (by simp)
    (by simp [msg_zero]) hb0 as ⟨w, b1, hw, hb1⟩
  have hw17 : w.val < 17 := by omega
  have hlane : ∀ i < 4, (msg inputs i P.val).length = 8 * w.val := by
    intro i hi
    have := length_msg inputs hP i hi P.val (Nat.le_refl _)
    omega
  simp only [set1_Q, bind_ok, rate_words]
  step as ⟨b2, hb2⟩
  step as ⟨i16, hi16⟩
  step as ⟨x16, hx16⟩
  simp only [core.core_arch.x86.avx2._mm256_xor_si256, bind_ok]
  step as ⟨b3, hb3⟩
  have hkey : ∀ m < 17, b2.val[m]! =
      Q fun i => wordAt (msg inputs i P.val) m ^^^ (if m = w.val then 0x1F else 0) := by
    intro m hm
    rw [hb2, array_set_getElem! _ _ _ _ (by simp; omega)]
    by_cases hmw : m = w.val
    · rw [ite_eq_left hmw]
      apply Q_congr; intro i hi
      rw [ite_eq_left hmw, wordAt_beyond _ _ (by rw [hlane i hi]; omega)]
      rfl
    · rw [ite_eq_right hmw, hb1 m hm]
      apply Q_congr; intro i hi
      rw [ite_eq_right hmw]
      exact BitVec.xor_zero.symm
  have hv : b3 = vecs17 S0 := by
    apply Aeneas.Std.Array.ext
    apply ext_getElem! (by simp [vecs17])
    intro m hm
    have hm' : m < 17 := by simpa using hm
    rw [vecs17_val _ _ hm', hb3, array_set_getElem! _ _ _ _ (by simp; omega), hx16,
      ← getElem!_pos, hi16]
    rw [show (17 : Nat) - 1 = 16 from rfl]
    by_cases hm16 : m = 16
    · rw [ite_eq_left hm16, hkey 16 (by omega), xor_Q, hm16]
      apply Q_congr; intro i hi
      rw [hS0, getElem!_padLanes _ _ (by omega), hlane i hi, i64_min_bv,
        show 8 * w.val / 8 = w.val by omega]
      by_cases h : 16 = w.val
      · rw [ite_eq_left h, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_left rfl]
    · rw [ite_eq_right hm16, hkey m hm']
      apply Q_congr; intro i hi
      rw [hS0, getElem!_padLanes _ _ (by omega), hlane i hi, show 8 * w.val / 8 = w.val by omega,
        ite_eq_right hm16]
      exact BitVec.xor_zero.symm
  have hz : ∀ i < 4, ∀ k, 17 ≤ k → k < 25 → (S0 i)[k]! = 0 := by
    intro i hi k hk1 hk2
    rw [hS0, getElem!_padLanes _ _ hk2, hlane i hi, show 8 * w.val / 8 = w.val by omega,
      wordAt_beyond _ _ (by rw [hlane i hi]; omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  rw [hv]
  simp only [idx17_0, idx17_1, idx17_2, idx17_3, idx17_4, idx17_5, idx17_6, idx17_7, idx17_8, idx17_9, idx17_10, idx17_11, idx17_12, idx17_13, idx17_14, idx17_15, idx17_16, bind_ok]
  simp only [make25 S0 hz]
  simp only [idx25_0, idx25_1, idx25_2, idx25_3, idx25_4, idx25_5, idx25_6, idx25_7, idx25_8, idx25_9, idx25_10, idx25_11, idx25_12, idx25_13, idx25_14, idx25_15, idx25_16, idx25_17, idx25_18, idx25_19, idx25_20, idx25_21, idx25_22, idx25_23, idx25_24, x5_Q, ← pars_eq S0, repeat25, bind_ok]
  simp only [idxrc_0, idxrc_1, idxrc_2, idxrc_3, idxrc_4, idxrc_5, idxrc_6, idxrc_7, idxrc_8, idxrc_9, idxrc_10, idxrc_11, idxrc_12, idxrc_13, idxrc_14, idxrc_15, idxrc_16, idxrc_17, idxrc_18, idxrc_19, idxrc_20, idxrc_21, idxrc_22, idxrc_23]
  iterate 24
    step with round_spec as ⟨e, c, he, hc⟩
    subst he hc
  simp only [hrck _ (by decide : 0 < 24), hrck _ (by decide : 1 < 24), hrck _ (by decide : 2 < 24),
    hrck _ (by decide : 3 < 24), hrck _ (by decide : 4 < 24), hrck _ (by decide : 5 < 24),
    hrck _ (by decide : 6 < 24), hrck _ (by decide : 7 < 24), hrck _ (by decide : 8 < 24),
    hrck _ (by decide : 9 < 24), hrck _ (by decide : 10 < 24), hrck _ (by decide : 11 < 24),
    hrck _ (by decide : 12 < 24), hrck _ (by decide : 13 < 24), hrck _ (by decide : 14 < 24),
    hrck _ (by decide : 15 < 24), hrck _ (by decide : 16 < 24), hrck _ (by decide : 17 < 24),
    hrck _ (by decide : 18 < 24), hrck _ (by decide : 19 < 24), hrck _ (by decide : 20 < 24),
    hrck _ (by decide : 21 < 24), hrck _ (by decide : 22 < 24), hrck _ (by decide : 23 < 24),
    ← keccak24_eq]
  simp only [idx25_0, idx25_1, idx25_2, idx25_3, transpose_make, bind_ok]
  step as ⟨o0, back0, ho0, hback0⟩
  step as ⟨x0, hx0⟩
  step with store_spec as ⟨y0, hy0⟩
  step as ⟨o1, back1, ho1, hback1⟩
  step as ⟨x1, hx1⟩
  step with store_spec as ⟨y1, hy1⟩
  step as ⟨o2, back2, ho2, hback2⟩
  step as ⟨x2, hx2⟩
  step with store_spec as ⟨y2, hy2⟩
  step as ⟨o3, back3, ho3, hback3⟩
  step as ⟨x3, hx3⟩
  step with store_spec as ⟨y3, hy3⟩
  have hy : ∀ (j : Nat) (x : BitVec 256) (y : Std.Array U8 32#usize), j < 4 →
      x = Q (fun r => pick (fun i => (keccak 24 (S0 i))[0]!) (fun i => (keccak 24 (S0 i))[1]!)
            (fun i => (keccak 24 (S0 i))[2]!) (fun i => (keccak 24 (S0 i))[3]!) r j) →
      y = Array.make 32#usize ((List.range 32).map fun i => (⟨x.extractLsb' (8 * i) 8⟩ : U8))
        (by simp) →
      bv y.val = rind.spec.shake256 (msg inputs j P.val) 32 := by
    intro j x y hj hx hy
    subst hx hy hS0
    have hM := length_msg inputs hP j hj P.val (Nat.le_refl _)
    rw [shake256_padLanes _ (by omega) (by omega)]
    apply bv_store _ _ (by rw [length_keccak24]; omega)
    intro r hr
    interval_cases r <;> rfl
  intro i hi
  rw [hback3, hback2, hback1, hback0]
  interval_cases i
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp),
      array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [usize_val_0, usize_val_1, usize_val_2, usize_val_3, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 0 x0 y0 (by omega) (by rw [hx0, ← getElem!_pos, matval_0]) hy0
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp),
      array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [usize_val_0, usize_val_1, usize_val_2, usize_val_3, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 1 x1 y1 (by omega) (by rw [hx1, ← getElem!_pos, matval_1]) hy1
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp),
      array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [usize_val_0, usize_val_1, usize_val_2, usize_val_3, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 2 x2 y2 (by omega) (by rw [hx2, ← getElem!_pos, matval_2]) hy2
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp),
      array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [usize_val_0, usize_val_1, usize_val_2, usize_val_3, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 3 x3 y3 (by omega) (by rw [hx3, ← getElem!_pos, matval_3]) hy3

/-! ## The AVX-512 VL copy -/

theorem rol_vl_eq_1 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 1#i32 63#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 1#i32 63#i32 v := by
  rw [← Q_lane v, rol_vl1_Q, rol1_Q]
theorem rol_vl_eq_44 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 44#i32 20#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 44#i32 20#i32 v := by
  rw [← Q_lane v, rol_vl44_Q, rol44_Q]
theorem rol_vl_eq_43 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 43#i32 21#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 43#i32 21#i32 v := by
  rw [← Q_lane v, rol_vl43_Q, rol43_Q]
theorem rol_vl_eq_21 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 21#i32 43#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 21#i32 43#i32 v := by
  rw [← Q_lane v, rol_vl21_Q, rol21_Q]
theorem rol_vl_eq_14 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 14#i32 50#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 14#i32 50#i32 v := by
  rw [← Q_lane v, rol_vl14_Q, rol14_Q]
theorem rol_vl_eq_28 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 28#i32 36#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 28#i32 36#i32 v := by
  rw [← Q_lane v, rol_vl28_Q, rol28_Q]
theorem rol_vl_eq_20 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 20#i32 44#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 20#i32 44#i32 v := by
  rw [← Q_lane v, rol_vl20_Q, rol20_Q]
theorem rol_vl_eq_3 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 3#i32 61#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 3#i32 61#i32 v := by
  rw [← Q_lane v, rol_vl3_Q, rol3_Q]
theorem rol_vl_eq_45 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 45#i32 19#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 45#i32 19#i32 v := by
  rw [← Q_lane v, rol_vl45_Q, rol45_Q]
theorem rol_vl_eq_61 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 61#i32 3#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 61#i32 3#i32 v := by
  rw [← Q_lane v, rol_vl61_Q, rol61_Q]
theorem rol_vl_eq_6 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 6#i32 58#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 6#i32 58#i32 v := by
  rw [← Q_lane v, rol_vl6_Q, rol6_Q]
theorem rol_vl_eq_25 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 25#i32 39#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 25#i32 39#i32 v := by
  rw [← Q_lane v, rol_vl25_Q, rol25_Q]
theorem rol_vl_eq_18 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 18#i32 46#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 18#i32 46#i32 v := by
  rw [← Q_lane v, rol_vl18_Q, rol18_Q]
theorem rol_vl_eq_27 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 27#i32 37#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 27#i32 37#i32 v := by
  rw [← Q_lane v, rol_vl27_Q, rol27_Q]
theorem rol_vl_eq_36 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 36#i32 28#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 36#i32 28#i32 v := by
  rw [← Q_lane v, rol_vl36_Q, rol36_Q]
theorem rol_vl_eq_10 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 10#i32 54#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 10#i32 54#i32 v := by
  rw [← Q_lane v, rol_vl10_Q, rol10_Q]
theorem rol_vl_eq_15 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 15#i32 49#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 15#i32 49#i32 v := by
  rw [← Q_lane v, rol_vl15_Q, rol15_Q]
theorem rol_vl_eq_62 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 62#i32 2#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 62#i32 2#i32 v := by
  rw [← Q_lane v, rol_vl62_Q, rol62_Q]
theorem rol_vl_eq_55 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 55#i32 9#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 55#i32 9#i32 v := by
  rw [← Q_lane v, rol_vl55_Q, rol55_Q]
theorem rol_vl_eq_39 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 39#i32 25#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 39#i32 25#i32 v := by
  rw [← Q_lane v, rol_vl39_Q, rol39_Q]
theorem rol_vl_eq_41 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 41#i32 23#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 41#i32 23#i32 v := by
  rw [← Q_lane v, rol_vl41_Q, rol41_Q]
theorem rol_vl_eq_2 (v : BitVec 256) :
    low.x86_64.sha3_keccak4x_avx2.rol_vl 2#i32 62#i32 v = low.x86_64.sha3_keccak4x_avx2.rol 2#i32 62#i32 v := by
  rw [← Q_lane v, rol_vl2_Q, rol2_Q]

set_option maxRecDepth 100000 in
/-- The AVX-512 VL round is the AVX2 one: their rotations agree. -/
theorem round_vl_eq_round :
    low.x86_64.sha3_keccak4x_avx2.round_vl = low.x86_64.sha3_keccak4x_avx2.round := by
  funext a e c rc
  unfold low.x86_64.sha3_keccak4x_avx2.round_vl low.x86_64.sha3_keccak4x_avx2.round
  simp only [rol_vl_eq_1, rol_vl_eq_44, rol_vl_eq_43, rol_vl_eq_21, rol_vl_eq_14, rol_vl_eq_28, rol_vl_eq_20, rol_vl_eq_3, rol_vl_eq_45, rol_vl_eq_61, rol_vl_eq_6, rol_vl_eq_25, rol_vl_eq_18, rol_vl_eq_27, rol_vl_eq_36, rol_vl_eq_10, rol_vl_eq_15, rol_vl_eq_62, rol_vl_eq_55, rol_vl_eq_39, rol_vl_eq_41, rol_vl_eq_2]

set_option maxRecDepth 100000 in
theorem shake256_vl_eq {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (rc : Std.Array U64 24#usize) (out : Std.Array (Std.Array U8 32#usize) 4#usize) :
    low.x86_64.sha3_keccak4x_avx2.shake256_vl inputs rc out =
      low.x86_64.sha3_keccak4x_avx2.shake256 inputs rc out := by
  unfold low.x86_64.sha3_keccak4x_avx2.shake256_vl low.x86_64.sha3_keccak4x_avx2.shake256
  rw [round_vl_eq_round]

/-- `shake256_vl` hashes as `shake256` does. -/
theorem shake256_vl_spec {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (hP : Parts inputs) (hlen : (msg inputs 0 P.val).length < 136)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants)
    (out : Std.Array (Std.Array U8 32#usize) 4#usize) :
    low.x86_64.sha3_keccak4x_avx2.shake256_vl inputs rc out ⦃ r =>
      ∀ i < 4, bv (r.val[i]!).val = rind.spec.shake256 (msg inputs i P.val) 32 ⦄ := by
  rw [shake256_vl_eq]
  exact shake256_spec inputs hP hlen rc hrc out

end rind.x86_64.keccak4x
