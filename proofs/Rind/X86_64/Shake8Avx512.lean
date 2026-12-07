module
public import Rind.X86_64.Shake4xAvx2
public import Rind.X86_64.Keccak8Avx512
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.spec rind.vale

/-!
# SLH-DSA's eight-way AVX-512 SHAKE256, proven to FIPS 202

`low::x86_64::sha3_keccak8_f1600::shake256` hashes eight inputs of under a
rate each, every input given as `P` parts, to 32 bytes each, around
`Rind.X86_64.Keccak8Avx512`'s permutation. This file proves each digest is
`rind.spec.shake256` of its input's parts concatenated, given the round
constants, as `Rind.X86_64.Shake4xAvx2` does for the four-way hash, whose
words, messages, padding, and stores it reuses.
-/

namespace rind.x86_64.keccak8

open rind.x86_64.keccak4x (wordAt msg Parts padLanes msg_zero msg_succ length_msg
  length_msg_mono wordAt_append_left wordAt_append_right wordAt_beyond getElem!_padLanes
  shake256_padLanes index_usize_eq)

local notation "Q" => ofLanes64x8

/-! ## `part` -/

/-- Item `i` of eight. -/
def pick8 {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 : α) : Nat → α
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | 4 => a4
  | 5 => a5
  | 6 => a6
  | _ => a7

/-- Word `k` of the eight lanes' words. -/
def wd (l0 l1 l2 l3 l4 l5 l6 l7 : Slice (Std.Array U8 8#usize)) (k : Nat) : BitVec 512 :=
  Q fun i => (core.num.I64.from_le_bytes ((pick8 l0 l1 l2 l3 l4 l5 l6 l7 i).val[k]!)).bv

/-- `b` holds `f`'s words from `w` up to `w + k`, and `b0`'s elsewhere. -/
def Filled (b0 b : Std.Array core.core_arch.x86.__m512i 25#usize) (f : Nat → BitVec 512)
    (w k : Nat) : Prop :=
  ∀ m < 25, b.val[m]! = if w ≤ m ∧ m < w + k then f (m - w) else b0.val[m]!

theorem filled_zero (b : Std.Array core.core_arch.x86.__m512i 25#usize) (f : Nat → BitVec 512) (w : Nat) :
    Filled b b f w 0 := by
  intro m _; rw [ite_eq_right (by omega)]

theorem filled_set (b0 b : Std.Array core.core_arch.x86.__m512i 25#usize) (f : Nat → BitVec 512)
    (w k : Nat) (i : Usize) (hi : i.val = w + k) (hlt : w + k < 25) (h : Filled b0 b f w k) :
    Filled b0 (b.set i (f k)) f w (k + 1) := by
  intro m hm
  rw [array_set_getElem! _ _ _ _ (by simp; omega)]
  by_cases hmk : m = w + k
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show m - w = k by omega]
  · rw [ite_eq_right (by omega), h m hm]
    by_cases hr : w ≤ m ∧ m < w + k
    · rw [ite_eq_left hr, ite_eq_left (by omega)]
    · rw [ite_eq_right hr, ite_eq_right (by omega)]

/-- `part`'s loop: word `k` of each lane at a time. -/
theorem part_loop_spec (b0 : Std.Array core.core_arch.x86.__m512i 25#usize) (w n : Usize)
    (l0 l1 l2 l3 l4 l5 l6 l7 : Slice (Std.Array U8 8#usize))
    (hl : ∀ i < 8, n.val ≤ (pick8 l0 l1 l2 l3 l4 l5 l6 l7 i).length) (hw : w.val + n.val ≤ 25)
    (iter : core.ops.range.Range Usize) (b : Std.Array core.core_arch.x86.__m512i 25#usize)
    (hs : iter.start.val ≤ n.val) (he : iter.end.val = n.val)
    (hb : Filled b0 b (wd l0 l1 l2 l3 l4 l5 l6 l7) w.val iter.start.val) :
    low.x86_64.sha3_keccak8_f1600.part_loop iter b w l0 l1 l2 l3 l4 l5 l6 l7 ⦃ b' =>
      Filled b0 b' (wd l0 l1 l2 l3 l4 l5 l6 l7) w.val n.val ⦄ := by
  unfold low.x86_64.sha3_keccak8_f1600.part_loop
  apply loop.spec_decr_nat (fun x => n.val - x.1.start.val)
    (fun x => x.1.start.val ≤ n.val ∧ x.1.end.val = n.val ∧ Filled b0 x.2 (wd l0 l1 l2 l3 l4 l5 l6 l7) w.val x.1.start.val)
  · rintro ⟨it, b⟩ ⟨hs, he, hb⟩
    simp only at hs he hb ⊢
    unfold low.x86_64.sha3_keccak8_f1600.part_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      simp only [lift, bind_ok]
      have hl' := hl
      have h0 := hl 0 (by omega); have h1 := hl 1 (by omega); have h2 := hl 2 (by omega)
      have h3 := hl 3 (by omega); have h4 := hl 4 (by omega); have h5 := hl 5 (by omega)
      have h6 := hl 6 (by omega); have h7 := hl 7 (by omega)
      simp only [pick8] at h0 h1 h2 h3 h4 h5 h6 h7
      step as ⟨a0, ha0⟩
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      step as ⟨a4, ha4⟩
      step as ⟨a5, ha5⟩
      step as ⟨a6, ha6⟩
      step as ⟨a7, ha7⟩
      simp only [setr_Q, bind_ok]
      step as ⟨i8, hi8⟩
      step as ⟨b1, hb1⟩
      have e : (Q fun i => [(core.num.I64.from_le_bytes a0).bv, (core.num.I64.from_le_bytes a1).bv, (core.num.I64.from_le_bytes a2).bv, (core.num.I64.from_le_bytes a3).bv, (core.num.I64.from_le_bytes a4).bv, (core.num.I64.from_le_bytes a5).bv, (core.num.I64.from_le_bytes a6).bv, (core.num.I64.from_le_bytes a7).bv][i]!) =
          wd l0 l1 l2 l3 l4 l5 l6 l7 it.start.val := by
        rw [wd, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos]
        apply Q_congr; intro i hi
        interval_cases i <;> rfl
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hb1, e, hst']
      exact filled_set b0 b _ w.val it.start.val i8 (by omega) (by omega) hb
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have hn : it.start.val = n.val := by omega
      simpa [← hn] using hb
  · exact ⟨hs, he, hb⟩

/-- `part` writes word `k` of each of the eight parts to lane `i` of `b[w + k]`. -/
theorem part_spec (b : Std.Array core.core_arch.x86.__m512i 25#usize) (w : Usize)
    (p0 p1 p2 p3 p4 p5 p6 p7 : Slice U8)
    (hl : ∀ i < 8, (pick8 p0 p1 p2 p3 p4 p5 p6 p7 i).length = p0.length)
    (hw : w.val + p0.length / 8 ≤ 25) :
    low.x86_64.sha3_keccak8_f1600.part b w p0 p1 p2 p3 p4 p5 p6 p7 ⦃ w' b' =>
      w'.val = w.val + p0.length / 8 ∧
      Filled b b' (fun k => Q fun i => wordAt (bv (pick8 p0 p1 p2 p3 p4 p5 p6 p7 i).val) k) w.val (p0.length / 8) ⦄ := by
  have q1 : p1.length = p0.length := hl 1 (by omega)
  have q2 : p2.length = p0.length := hl 2 (by omega)
  have q3 : p3.length = p0.length := hl 3 (by omega)
  have q4 : p4.length = p0.length := hl 4 (by omega)
  have q5 : p5.length = p0.length := hl 5 (by omega)
  have q6 : p6.length = p0.length := hl 6 (by omega)
  have q7 : p7.length = p0.length := hl 7 (by omega)
  unfold low.x86_64.sha3_keccak8_f1600.part
  step as ⟨n, hn⟩
  step with as_chunks_spec 8#usize p0 (by decide) as ⟨s0, r0, hs0l, hs0, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s0
    (by simp [Slice.length, hs0l, hn]) as ⟨l0, hl0, _⟩
  step with as_chunks_spec 8#usize p1 (by decide) as ⟨s1, r1, hs1l, hs1, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s1
    (by simp [Slice.length, hs1l, hn, q1]) as ⟨l1, hl1, _⟩
  step with as_chunks_spec 8#usize p2 (by decide) as ⟨s2, r2, hs2l, hs2, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s2
    (by simp [Slice.length, hs2l, hn, q2]) as ⟨l2, hl2, _⟩
  step with as_chunks_spec 8#usize p3 (by decide) as ⟨s3, r3, hs3l, hs3, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s3
    (by simp [Slice.length, hs3l, hn, q3]) as ⟨l3, hl3, _⟩
  step with as_chunks_spec 8#usize p4 (by decide) as ⟨s4, r4, hs4l, hs4, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s4
    (by simp [Slice.length, hs4l, hn, q4]) as ⟨l4, hl4, _⟩
  step with as_chunks_spec 8#usize p5 (by decide) as ⟨s5, r5, hs5l, hs5, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s5
    (by simp [Slice.length, hs5l, hn, q5]) as ⟨l5, hl5, _⟩
  step with as_chunks_spec 8#usize p6 (by decide) as ⟨s6, r6, hs6l, hs6, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s6
    (by simp [Slice.length, hs6l, hn, q6]) as ⟨l6, hl6, _⟩
  step with as_chunks_spec 8#usize p7 (by decide) as ⟨s7, r7, hs7l, hs7, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } s7
    (by simp [Slice.length, hs7l, hn, q7]) as ⟨l7, hl7, _⟩
  have hlen : ∀ (s : Slice (Std.Array U8 8#usize)) (c : List (Std.Array U8 8#usize)),
      s.val = c.slice 0 n.val → n.val ≤ c.length → n.val ≤ s.length := by
    intro s c hs hc
    simp [Slice.length, hs, List.slice, hc]
  have hn' : n.val = p0.length / 8 := by simp [hn]
  have hwn : w.val + n.val ≤ 25 := by omega
  have hL : ∀ i < 8, n.val ≤ (pick8 l0 l1 l2 l3 l4 l5 l6 l7 i).length := by
    intro i hi
    interval_cases i
    · exact hlen l0 s0.val hl0 (by rw [hs0l]; omega)
    · exact hlen l1 s1.val hl1 (by rw [hs1l, q1]; omega)
    · exact hlen l2 s2.val hl2 (by rw [hs2l, q2]; omega)
    · exact hlen l3 s3.val hl3 (by rw [hs3l, q3]; omega)
    · exact hlen l4 s4.val hl4 (by rw [hs4l, q4]; omega)
    · exact hlen l5 s5.val hl5 (by rw [hs5l, q5]; omega)
    · exact hlen l6 s6.val hl6 (by rw [hs6l, q6]; omega)
    · exact hlen l7 s7.val hl7 (by rw [hs7l, q7]; omega)
  have hwd : ∀ k < n.val, wd l0 l1 l2 l3 l4 l5 l6 l7 k = Q fun i => wordAt (bv (pick8 p0 p1 p2 p3 p4 p5 p6 p7 i).val) k := by
    intro k hk
    apply Q_congr; intro i hi
    interval_cases i
    · exact keccak4x.chunk_word p0 n.val (by omega) s0 hs0 hs0l l0 hl0 k hk
    · exact keccak4x.chunk_word p1 n.val (by rw [q1]; omega) s1 hs1 hs1l l1 hl1 k hk
    · exact keccak4x.chunk_word p2 n.val (by rw [q2]; omega) s2 hs2 hs2l l2 hl2 k hk
    · exact keccak4x.chunk_word p3 n.val (by rw [q3]; omega) s3 hs3 hs3l l3 hl3 k hk
    · exact keccak4x.chunk_word p4 n.val (by rw [q4]; omega) s4 hs4 hs4l l4 hl4 k hk
    · exact keccak4x.chunk_word p5 n.val (by rw [q5]; omega) s5 hs5 hs5l l5 hl5 k hk
    · exact keccak4x.chunk_word p6 n.val (by rw [q6]; omega) s6 hs6 hs6l l6 hl6 k hk
    · exact keccak4x.chunk_word p7 n.val (by rw [q7]; omega) s7 hs7 hs7l l7 hl7 k hk
  step with part_loop_spec b w n l0 l1 l2 l3 l4 l5 l6 l7 hL hwn { start := 0#usize, «end» := n } b (by simp) rfl
    (filled_zero b _ _) as ⟨b1, hb1⟩
  step as ⟨i1, hi1⟩
  · scalar_tac
  · refine ⟨by omega, ?_⟩
    intro m hm
    rw [hb1 m hm, hn']
    by_cases hr : w.val ≤ m ∧ m < w.val + p0.length / 8
    · rw [ite_eq_left hr, ite_eq_left hr, hwd _ (by omega)]
    · rw [ite_eq_right hr, ite_eq_right hr]

/-! ## `absorb` -/

/-- `absorb` writes word `m` of each input's parts `p` onward to lane `i` of `b[m]`. -/
theorem absorb_spec {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 8#usize)
    (hP : Parts inputs) (hlen : (msg inputs 0 P.val).length < 136) (d : Nat) :
    ∀ (p : Usize) (b : Std.Array core.core_arch.x86.__m512i 25#usize) (w : Usize),
    P.val - p.val = d → p.val ≤ P.val →
    8 * w.val = (msg inputs 0 p.val).length →
    (∀ m < 25, b.val[m]! = Q fun i => wordAt (msg inputs i p.val) m) →
    low.x86_64.sha3_keccak8_f1600.absorb inputs p b w ⦃ w' b' =>
      8 * w'.val = (msg inputs 0 P.val).length ∧
      ∀ m < 25, b'.val[m]! = Q fun i => wordAt (msg inputs i P.val) m ⦄ := by
  induction d with
  | zero =>
    intro p b w hd hp hw hb
    have hpP : p.val = P.val := by omega
    unfold low.x86_64.sha3_keccak8_f1600.absorb
    rw [ite_eq_right (by scalar_tac), WP.spec_ok]
    rw [hpP] at hw hb
    exact ⟨hw, hb⟩
  | succ d ih =>
    intro p b w hd hp hw hb
    have hlt : p.val < P.val := by omega
    unfold low.x86_64.sha3_keccak8_f1600.absorb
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
    step as ⟨a4, ha4⟩
    step as ⟨s4, hs4⟩
    step as ⟨_, _⟩
    step as ⟨a5, ha5⟩
    step as ⟨s5, hs5⟩
    step as ⟨_, _⟩
    step as ⟨a6, ha6⟩
    step as ⟨s6, hs6⟩
    step as ⟨_, _⟩
    step as ⟨a7, ha7⟩
    step as ⟨s7, hs7⟩
    step as ⟨_, _⟩
    have hpick : ∀ i < 8, pick8 s0 s1 s2 s3 s4 s5 s6 s7 i = (inputs.val[i]!).val[p.val]! := by
      intro i hi
      interval_cases i
      · rw [hs0, ha0, getElem!_pos _ 0 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs1, ha1, getElem!_pos _ 1 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs2, ha2, getElem!_pos _ 2 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs3, ha3, getElem!_pos _ 3 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs4, ha4, getElem!_pos _ 4 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs5, ha5, getElem!_pos _ 5 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs6, ha6, getElem!_pos _ 6 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
      · rw [hs7, ha7, getElem!_pos _ 7 (by simp), getElem!_pos _ p.val (by simp; omega)]; rfl
    have e0 : s0 = (inputs.val[0]!).val[p.val]! := hpick 0 (by omega)
    have hsl : ∀ i < 8, (pick8 s0 s1 s2 s3 s4 s5 s6 s7 i).length = s0.length := by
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
    step with part_spec b w s0 s1 s2 s3 s4 s5 s6 s7 hsl (by omega) as ⟨w1, b1, hw1, hb1⟩
    step as ⟨p1, hp1⟩
    apply ih p1 b1 w1 (by omega) (by omega) (by rw [hp1, hm1, hw1]; omega)
    intro m hm
    rw [hb1 m hm]
    have lane : ∀ i < 8, (msg inputs i p.val).length = 8 * w.val ∧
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

/-! ## The hash -/

theorem zero_Q : (0 : BitVec 512) = Q fun _ => 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_Q]; simp

theorem setzero_Q : core.core_arch.x86.avx512f._mm512_setzero_si512 = ok (Q fun _ => 0) := by
  rw [← zero_Q]; rfl

theorem vecs_val (S : Nat → List (BitVec 64)) (k : Nat) (hk : k < 25) :
    (vecs S).val[k]! = Q fun i => (S i)[k]! := by
  rw [vecs, Array.make_val, getElem!_pos _ k (by simp; omega), List.getElem_map, List.getElem_range]

theorem idxv_0 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 0#usize = ok (Q fun i => (S i)[0]!) := by
  rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 0 (by decide))
theorem idxv_1 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 1#usize = ok (Q fun i => (S i)[1]!) := by
  rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 1 (by decide))
theorem idxv_2 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 2#usize = ok (Q fun i => (S i)[2]!) := by
  rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 2 (by decide))
theorem idxv_3 (S : Nat → List (BitVec 64)) : Array.index_usize (vecs S) 3#usize = ok (Q fun i => (S i)[3]!) := by
  rw [index_usize_eq _ _ (by decide)]; exact congrArg ok (vecs_val S 3 (by decide))

theorem matval8_0 (m : Nat → Nat → BitVec 64) : (mat m).val[0]! = Q (m 0) := rfl
theorem matval8_1 (m : Nat → Nat → BitVec 64) : (mat m).val[1]! = Q (m 1) := rfl
theorem matval8_2 (m : Nat → Nat → BitVec 64) : (mat m).val[2]! = Q (m 2) := rfl
theorem matval8_3 (m : Nat → Nat → BitVec 64) : (mat m).val[3]! = Q (m 3) := rfl
theorem matval8_4 (m : Nat → Nat → BitVec 64) : (mat m).val[4]! = Q (m 4) := rfl
theorem matval8_5 (m : Nat → Nat → BitVec 64) : (mat m).val[5]! = Q (m 5) := rfl
theorem matval8_6 (m : Nat → Nat → BitVec 64) : (mat m).val[6]! = Q (m 6) := rfl
theorem matval8_7 (m : Nat → Nat → BitVec 64) : (mat m).val[7]! = Q (m 7) := rfl

theorem transpose_make (f0 f1 f2 f3 f4 f5 f6 f7 : Nat → BitVec 64) :
    low.x86_64.sha3_keccak8_f1600.transpose
      (Array.make 8#usize [Q f0, Q f1, Q f2, Q f3, Q f4, Q f5, Q f6, Q f7]) =
      ok (mat fun j i => (pick8 f0 f1 f2 f3 f4 f5 f6 f7 i) j) :=
  transpose_eq (pick8 f0 f1 f2 f3 f4 f5 f6 f7)

/-- The low half of an eight-lane vector is its first four lanes. -/
theorem extract_lo_Q (g : Nat → BitVec 64) :
    (Q g).extractLsb' (256 * ((0#i32 : Std.I32).bv.toNat % 2)) 256 = ofLanes64x4 fun n => g n := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', keccak4x.getLsbD_Q, show (0#i32 : Std.I32).bv.toNat % 2 = 0 from rfl,
    getLsbD_Q]
  simp [hk, show k < 512 by omega]

theorem i64_31_bv : (31#i64 : Std.I64).bv = 0x1F := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- `shake256` hashes each input's parts to `rind.spec.shake256`'s 32 bytes,
given parts that agree in length across the inputs, whole words, under a rate
in all, and the round constants. -/
theorem shake256_spec {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 8#usize)
    (hP : Parts inputs) (hlen : (msg inputs 0 P.val).length < 136)
    (rc : Std.Array U64 24#usize) (hrc : rc.val.map (·.bv) = keccakRoundConstants)
    (out : Std.Array (Std.Array U8 32#usize) 8#usize) :
    low.x86_64.sha3_keccak8_f1600.shake256 inputs rc out ⦃ r =>
      ∀ i < 8, bv (r.val[i]!).val = rind.spec.shake256 (msg inputs i P.val) 32 ⦄ := by
  obtain ⟨S0, hS0⟩ : ∃ S0 : Nat → List (BitVec 64), S0 = fun i => padLanes (msg inputs i P.val) :=
    ⟨_, rfl⟩
  unfold low.x86_64.sha3_keccak8_f1600.shake256
  simp only [setzero_Q, bind_ok]
  have hb0 : ∀ m < 25, (Std.Array.repeat 25#usize (Q fun _ => 0)).val[m]! =
      Q fun i => wordAt (msg inputs i (0#usize).val) m := by
    intro m hm
    rw [Array.repeat_val, getElem!_pos _ m (by simp; omega), List.getElem_replicate]
    apply Q_congr; intro i _
    rw [keccak4x.usize_val_0, msg_zero, wordAt_beyond _ _ (by simp)]
  step with absorb_spec inputs hP hlen P.val 0#usize _ 0#usize (by simp) (by simp)
    (by simp [msg_zero]) hb0 as ⟨w, b1, hw, hb1⟩
  have hw17 : w.val < 17 := by omega
  have hlane : ∀ i < 8, (msg inputs i P.val).length = 8 * w.val := by
    intro i hi
    have := length_msg inputs hP i hi P.val (Nat.le_refl _)
    omega
  simp only [set1_Q, bind_ok]
  step as ⟨b2, hb2⟩
  step as ⟨x16, hx16⟩
  simp only [core.core_arch.x86.avx512f._mm512_xor_si512, bind_ok]
  step as ⟨b3, hb3⟩
  have hkey : ∀ m < 25, b2.val[m]! =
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
  have hv : b3 = vecs fun i => keccak 0 (S0 i) := by
    apply Aeneas.Std.Array.ext
    apply ext_getElem! (by simp [vecs])
    intro m hm
    have hm' : m < 25 := by simpa using hm
    rw [vecs_val _ _ hm', hb3, array_set_getElem! _ _ _ _ (by simp), hx16, ← getElem!_pos,
      keccak4x.usize_val_16]
    by_cases hm16 : m = 16
    · rw [ite_eq_left hm16, hkey 16 (by omega), xor_Q, hm16]
      apply Q_congr; intro i hi
      rw [hS0, keccak, getElem!_padLanes _ _ (by omega), hlane i hi, keccak4x.i64_min_bv,
        show 8 * w.val / 8 = w.val by omega]
      by_cases h : 16 = w.val
      · rw [ite_eq_left h, ite_eq_left rfl]
      · rw [ite_eq_right h, ite_eq_left rfl]
    · rw [ite_eq_right hm16, hkey m hm']
      apply Q_congr; intro i hi
      rw [hS0, keccak, getElem!_padLanes _ _ (by omega), hlane i hi,
        show 8 * w.val / 8 = w.val by omega, ite_eq_right hm16]
      exact BitVec.xor_zero.symm
  rw [hv]
  unfold low.x86_64.sha3_keccak8_f1600.keccak8_f1600
  step with rounds_spec S0 rc hrc { start := 0#usize, «end» := 24#usize }
    (vecs fun i => keccak 0 (S0 i)) (by decide) (by decide) rfl as ⟨v4, hv4⟩
  subst hv4
  simp only [idxv_0, idxv_1, idxv_2, idxv_3, transpose_make, bind_ok]
  step as ⟨o0, back0, ho0, hback0⟩
  step as ⟨x0, hx0⟩
  step as ⟨e0, he0⟩
  step with keccak4x.store_spec as ⟨y0, hy0⟩
  step as ⟨o1, back1, ho1, hback1⟩
  step as ⟨x1, hx1⟩
  step as ⟨e1, he1⟩
  step with keccak4x.store_spec as ⟨y1, hy1⟩
  step as ⟨o2, back2, ho2, hback2⟩
  step as ⟨x2, hx2⟩
  step as ⟨e2, he2⟩
  step with keccak4x.store_spec as ⟨y2, hy2⟩
  step as ⟨o3, back3, ho3, hback3⟩
  step as ⟨x3, hx3⟩
  step as ⟨e3, he3⟩
  step with keccak4x.store_spec as ⟨y3, hy3⟩
  step as ⟨o4, back4, ho4, hback4⟩
  step as ⟨x4, hx4⟩
  step as ⟨e4, he4⟩
  step with keccak4x.store_spec as ⟨y4, hy4⟩
  step as ⟨o5, back5, ho5, hback5⟩
  step as ⟨x5, hx5⟩
  step as ⟨e5, he5⟩
  step with keccak4x.store_spec as ⟨y5, hy5⟩
  step as ⟨o6, back6, ho6, hback6⟩
  step as ⟨x6, hx6⟩
  step as ⟨e6, he6⟩
  step with keccak4x.store_spec as ⟨y6, hy6⟩
  step as ⟨o7, back7, ho7, hback7⟩
  step as ⟨x7, hx7⟩
  step as ⟨e7, he7⟩
  step with keccak4x.store_spec as ⟨y7, hy7⟩
  have hy : ∀ (j : Nat) (x : BitVec 512) (e : BitVec 256) (y : Std.Array U8 32#usize), j < 8 →
      x = Q (fun r => pick8 (fun i => (keccak 24 (S0 i))[0]!) (fun i => (keccak 24 (S0 i))[1]!)
            (fun i => (keccak 24 (S0 i))[2]!) (fun i => (keccak 24 (S0 i))[3]!)
            (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) r j) →
      e = x.extractLsb' (256 * ((0#i32 : Std.I32).bv.toNat % 2)) 256 →
      y = Array.make 32#usize ((List.range 32).map fun i => (⟨e.extractLsb' (8 * i) 8⟩ : U8))
        (by simp) →
      bv y.val = rind.spec.shake256 (msg inputs j P.val) 32 := by
    intro j x e y hj hx he hy
    subst hx he hy hS0
    have hM := length_msg inputs hP j hj P.val (Nat.le_refl _)
    rw [shake256_padLanes _ (by omega) (by omega), extract_lo_Q]
    apply keccak4x.bv_store _ _ (by rw [length_keccak24]; omega)
    intro r hr
    interval_cases r <;> rfl
  intro i hi
  rw [hback7, hback6, hback5, hback4, hback3, hback2, hback1, hback0]
  interval_cases i
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [keccak4x.usize_val_0, keccak4x.usize_val_1, keccak4x.usize_val_2, keccak4x.usize_val_3, keccak4x.usize_val_4, keccak4x.usize_val_5, keccak4x.usize_val_6, keccak4x.usize_val_7, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 0 x0 e0 y0 (by omega) (by rw [hx0, ← getElem!_pos, matval8_0]) he0 hy0
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [keccak4x.usize_val_0, keccak4x.usize_val_1, keccak4x.usize_val_2, keccak4x.usize_val_3, keccak4x.usize_val_4, keccak4x.usize_val_5, keccak4x.usize_val_6, keccak4x.usize_val_7, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 1 x1 e1 y1 (by omega) (by rw [hx1, ← getElem!_pos, matval8_1]) he1 hy1
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [keccak4x.usize_val_0, keccak4x.usize_val_1, keccak4x.usize_val_2, keccak4x.usize_val_3, keccak4x.usize_val_4, keccak4x.usize_val_5, keccak4x.usize_val_6, keccak4x.usize_val_7, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 2 x2 e2 y2 (by omega) (by rw [hx2, ← getElem!_pos, matval8_2]) he2 hy2
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [keccak4x.usize_val_0, keccak4x.usize_val_1, keccak4x.usize_val_2, keccak4x.usize_val_3, keccak4x.usize_val_4, keccak4x.usize_val_5, keccak4x.usize_val_6, keccak4x.usize_val_7, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 3 x3 e3 y3 (by omega) (by rw [hx3, ← getElem!_pos, matval8_3]) he3 hy3
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [keccak4x.usize_val_0, keccak4x.usize_val_1, keccak4x.usize_val_2, keccak4x.usize_val_3, keccak4x.usize_val_4, keccak4x.usize_val_5, keccak4x.usize_val_6, keccak4x.usize_val_7, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 4 x4 e4 y4 (by omega) (by rw [hx4, ← getElem!_pos, matval8_4]) he4 hy4
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [keccak4x.usize_val_0, keccak4x.usize_val_1, keccak4x.usize_val_2, keccak4x.usize_val_3, keccak4x.usize_val_4, keccak4x.usize_val_5, keccak4x.usize_val_6, keccak4x.usize_val_7, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 5 x5 e5 y5 (by omega) (by rw [hx5, ← getElem!_pos, matval8_5]) he5 hy5
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [keccak4x.usize_val_0, keccak4x.usize_val_1, keccak4x.usize_val_2, keccak4x.usize_val_3, keccak4x.usize_val_4, keccak4x.usize_val_5, keccak4x.usize_val_6, keccak4x.usize_val_7, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 6 x6 e6 y6 (by omega) (by rw [hx6, ← getElem!_pos, matval8_6]) he6 hy6
  · rw [array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp), array_set_getElem! _ _ _ _ (by simp)]
    simp only [keccak4x.usize_val_0, keccak4x.usize_val_1, keccak4x.usize_val_2, keccak4x.usize_val_3, keccak4x.usize_val_4, keccak4x.usize_val_5, keccak4x.usize_val_6, keccak4x.usize_val_7, Nat.reduceEqDiff, ite_true, ite_false]
    exact hy 7 x7 e7 y7 (by omega) (by rw [hx7, ← getElem!_pos, matval8_7]) he7 hy7

end rind.x86_64.keccak8
