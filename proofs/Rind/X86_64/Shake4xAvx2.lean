module
public import Rind.X86_64.KeccakRows
public import Rind.X86_64.SlhDsa.Kernels
public import Rind.X86_64.Sha3
public import Rind.SliceInhabited
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.vale rind.x86_64.slhdsa rind.x86_64.keccakLanes

/-!
# SLH-DSA's four-way SHAKE256, proven to FIPS 202

`low::x86_64::sha3_keccak4x_avx2::shake256` hashes four inputs of under a
rate each, every input given as `P` parts, to 32 bytes each. This file proves
each digest is `rind.spec.shake256` of its input's parts concatenated:
`absorb` and `part` write each input's words into column `i` of the rows and
the padding follows them (`load_spec`), and the rounds and the digests are
the assembly that `Rind.X86_64.KeccakRows` states.
-/

namespace rind.x86_64.keccak4x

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

/-- `u64::from_le_bytes` reads a word. -/
theorem from_le_bytes_bv (c : Std.Array U8 8#usize) :
    (core.num.U64.from_le_bytes c).bv = wordAt (bv c.val) 0 := by
  rw [BitVec.eq_iff]; intro p hp
  rw [getElem_wordAt _ _ _ hp]
  have hf := core.num.U64.from_le_bytes.step_spec c
  simp only [lift, WP.spec_ok] at hf
  rw [hf, BitVec.getElem!_cast, BitVec.fromLEBytes_getElem!, Nat.mul_zero, Nat.zero_add]
  rfl

/-- Chunk `k` of a slice of `U8`, read as a word, is the slice's word `k`. -/
theorem from_le_bytes_chunk (c : Std.Array U8 8#usize) (s : List U8) (k : Nat)
    (hc : c.val = (s.drop (k * 8)).take 8) :
    (core.num.U64.from_le_bytes c).bv = wordAt (bv s) k := by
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
def wd (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize)) (k : Nat) : Std.Array U64 4#usize :=
  row 4#usize fun i => (core.num.U64.from_le_bytes ((pick l0 l1 l2 l3 i).val[k]!)).bv

/-- `b` holds `f`'s rows from `w` up to `w + k`, and `b0`'s elsewhere. -/
def Filled {α : Type} [Inhabited α] {N : Usize} (b0 b : Std.Array α N) (f : Nat → α) (w k : Nat) : Prop :=
  ∀ m < N.val, b.val[m]! = if w ≤ m ∧ m < w + k then f (m - w) else b0.val[m]!

theorem filled_zero {α : Type} [Inhabited α] {N : Usize} (b : Std.Array α N) (f : Nat → α) (w : Nat) :
    Filled b b f w 0 := by
  intro m _; rw [ite_eq_right (by omega)]

theorem filled_set {α : Type} [Inhabited α] {N : Usize} (b0 b : Std.Array α N) (f : Nat → α)
    (w k : Nat) (i : Usize) (hi : i.val = w + k) (hlt : w + k < N.val) (h : Filled b0 b f w k) :
    Filled b0 (b.set i (f k)) f w (k + 1) := by
  intro m hm
  rw [array_set_getElem! _ _ _ _ (by simp; omega)]
  by_cases hmk : m = w + k
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show m - w = k by omega]
  · rw [ite_eq_right (by omega), h m hm]
    by_cases hr : w ≤ m ∧ m < w + k
    · rw [ite_eq_left hr, ite_eq_left (by omega)]
    · rw [ite_eq_right hr, ite_eq_right (by omega)]

/-- Each iteration writes one word of each input to a row. -/
theorem part_loop_spec (b0 : Std.Array (Std.Array U64 4#usize) 25#usize) (w n : Usize)
    (l0 l1 l2 l3 : Slice (Std.Array U8 8#usize))
    (hl : n.val ≤ l0.length ∧ n.val ≤ l1.length ∧ n.val ≤ l2.length ∧ n.val ≤ l3.length)
    (hw : w.val + n.val ≤ 25)
    (b : Std.Array (Std.Array U64 4#usize) 25#usize) (k : Usize) (hk : k.val ≤ n.val)
    (hb : Filled b0 b (wd l0 l1 l2 l3) w.val k.val) :
    low.x86_64.sha3_keccak4x_avx2.part_loop b w n l0 l1 l2 l3 k ⦃ b' =>
      Filled b0 b' (wd l0 l1 l2 l3) w.val n.val ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.part_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ Filled b0 x.1 (wd l0 l1 l2 l3) w.val x.2.val)
  · rintro ⟨b, k⟩ ⟨hk, hb⟩
    simp only at hk hb ⊢
    unfold low.x86_64.sha3_keccak4x_avx2.part_loop.body
    split
    · rename_i hlt
      have hlt' : k.val < n.val := hlt
      simp only [lift, bind_ok]
      step as ⟨a0, ha0⟩
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      step as ⟨i1, hi1⟩
      step as ⟨b1, hb1⟩
      step as ⟨k1, hk1⟩
      have e : Array.make 4#usize [core.num.U64.from_le_bytes a0, core.num.U64.from_le_bytes a1,
          core.num.U64.from_le_bytes a2, core.num.U64.from_le_bytes a3] = wd l0 l1 l2 l3 k.val := by
        rw [ha0, ha1, ha2, ha3, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos]
        refine eq_row fun i hi => ?_
        change i < 4 at hi
        interval_cases i <;> rfl
      refine ⟨by omega, ?_, by omega⟩
      rw [hb1, e, hk1]
      exact filled_set b0 b _ w.val k.val i1 (by omega) (by simp; omega) hb
    · rename_i hlt
      have hlt' : ¬k.val < n.val := hlt
      simp only [WP.spec_ok]
      rw [show n.val = k.val by omega]; exact hb
  · exact ⟨hk, hb⟩

/-- A chunk slice's word `k`, for `part`'s lanes. -/
theorem chunk_word (p : Slice U8) (n : Nat) (hn : n ≤ p.length / 8)
    (c : Slice (Std.Array U8 8#usize))
    (hc : ∀ i, i < c.val.length → (c.val[i]!).val = (p.val.drop (i * 8)).take 8)
    (hcl : c.val.length = p.length / 8)
    (l : Slice (Std.Array U8 8#usize)) (hl : l.val = c.val.slice 0 n) (k : Nat) (hk : k < n) :
    (core.num.U64.from_le_bytes (l.val[k]!)).bv = wordAt (bv p.val) k := by
  apply from_le_bytes_chunk
  have : l.val[k]! = c.val[k]! := by
    rw [hl, List.slice, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    simp [hk]
  rw [this, hc k (by omega)]

/-- `part` writes word `k` of each of the four parts to lane `i` of `b[w + k]`. -/
theorem part_spec (b : Std.Array (Std.Array U64 4#usize) 25#usize) (w : Usize)
    (p0 p1 p2 p3 : Slice U8)
    (hl : p1.length = p0.length ∧ p2.length = p0.length ∧ p3.length = p0.length)
    (hw : w.val + p0.length / 8 ≤ 25) :
    low.x86_64.sha3_keccak4x_avx2.part b w p0 p1 p2 p3 ⦃ w' b' =>
      w'.val = w.val + p0.length / 8 ∧
      Filled b b' (fun k => row 4#usize fun i => wordAt (bv (pick p0 p1 p2 p3 i).val) k) w.val (p0.length / 8) ⦄ := by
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
  have hwn : w.val + n.val ≤ 25 := by omega
  have hL : n.val ≤ l0.length ∧ n.val ≤ l1.length ∧ n.val ≤ l2.length ∧ n.val ≤ l3.length :=
    ⟨hlen l0 s0.val hl0 (by rw [hs0l]; omega),
     hlen l1 s1.val hl1 (by rw [hs1l, hl.1]; omega),
     hlen l2 s2.val hl2 (by rw [hs2l, hl.2.1]; omega),
     hlen l3 s3.val hl3 (by rw [hs3l, hl.2.2]; omega)⟩
  have hwd : ∀ k < n.val, wd l0 l1 l2 l3 k = row 4#usize fun i => wordAt (bv (pick p0 p1 p2 p3 i).val) k := by
    intro k hk
    apply row_congr; intro i hi
    change i < 4 at hi
    interval_cases i
    · exact chunk_word p0 n.val (by omega) s0 hs0 hs0l l0 hl0 k hk
    · exact chunk_word p1 n.val (by rw [hl.1]; omega) s1 hs1 hs1l l1 hl1 k hk
    · exact chunk_word p2 n.val (by rw [hl.2.1]; omega) s2 hs2 hs2l l2 hl2 k hk
    · exact chunk_word p3 n.val (by rw [hl.2.2]; omega) s3 hs3 hs3l l3 hl3 k hk
  step with part_loop_spec b w n l0 l1 l2 l3 hL hwn b 0#usize (by simp)
    (filled_zero b _ _) as ⟨b1, hb1⟩
  step with Usize.add_spec (x := w) (y := n) (hwn.trans (by scalar_tac)) as ⟨i1, hi1⟩
  refine ⟨by omega, ?_⟩
  intro m hm
  rw [hb1 m hm, hn']
  by_cases hr : w.val ≤ m ∧ m < w.val + p0.length / 8
  · rw [ite_eq_left hr, ite_eq_left hr, hwd _ (by omega)]
  · rw [ite_eq_right hr, ite_eq_right hr]

/-! ## `absorb` -/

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
    ∀ (p : Usize) (b : Std.Array (Std.Array U64 4#usize) 25#usize) (w : Usize),
    P.val - p.val = d → p.val ≤ P.val →
    8 * w.val = (msg inputs 0 p.val).length →
    (∀ m < 25, b.val[m]! = row 4#usize fun i => wordAt (msg inputs i p.val) m) →
    low.x86_64.sha3_keccak4x_avx2.absorb inputs p b w ⦃ w' b' =>
      8 * w'.val = (msg inputs 0 P.val).length ∧
      ∀ m < 25, b'.val[m]! = row 4#usize fun i => wordAt (msg inputs i P.val) m ⦄ := by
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
      apply row_congr; intro i hi
      rw [msg_succ _ _ _ hlt, hpick i hi, show m = w.val + (m - w.val) by omega,
        wordAt_append_right _ _ _ _ (lane i hi).1, show w.val + (m - w.val) - w.val = m - w.val by omega]
    · rw [ite_eq_right hr, hb m hm]
      apply row_congr; intro i hi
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
    simp only [stateLanes, rind.exec.packLE_eq, List.getElem_map]
    rw [List.getElem_range, ← getElem!_pos (padLanes M) m h2]
    exact wordAt_pad M hM hl m h1
  rw [show (136 : Nat) - 1 = 135 from rfl] at hA
  rw [hA, keccakF, hS]

/-- The state once the inputs' words are followed by SHAKE's padding: its domain bits and first 1 in
row `w`, and the last bit of the rate in row 16. -/
theorem padded {P c n : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) c) (hP : Parts inputs)
    (hlen : (msg inputs 0 P.val).length < 136) (hn : 17 ≤ n.val) (w i16 : Usize)
    (hw : 8 * w.val = (msg inputs 0 P.val).length) (h16 : i16.val = 16) (b : Std.Array (Std.Array U64 c) n)
    (hb : ∀ m < n.val, b.val[m]! = row c fun i => wordAt (msg inputs i P.val) m)
    (x f : Std.Array U64 c) (hf : f = row c fun _ => 0x1F)
    (hx : ∀ i < c.val, (x.val[i]!).bv = (((b.set w f).val[16]!).val[i]!).bv ^^^ 0x8000000000000000) :
    (b.set w f).set i16 x = grid c n fun i => padLanes (msg inputs i P.val) := by
  have hlane : ∀ i < c.val, (msg inputs i P.val).length = 8 * w.val := by
    intro i hi
    have := length_msg inputs hP i hi P.val (Nat.le_refl _)
    omega
  have hkey : ∀ m < n.val, (b.set w f).val[m]! =
      row c fun i => wordAt (msg inputs i P.val) m ^^^ (if m = w.val then 0x1F else 0) := by
    intro m hm
    rw [array_set_getElem! _ _ _ _ (by simp; omega)]
    by_cases hmw : m = w.val
    · rw [ite_eq_left hmw, hf]
      apply row_congr; intro i hi
      rw [ite_eq_left hmw, wordAt_beyond _ _ (by rw [hlane i hi]; omega)]
      exact BitVec.zero_xor.symm
    · rw [ite_eq_right hmw, hb m hm]
      apply row_congr; intro i hi
      rw [ite_eq_right hmw]
      exact BitVec.xor_zero.symm
  refine eq_grid fun m hm => ?_
  rw [array_set_getElem! _ _ _ _ (by simp; omega), h16]
  by_cases hm16 : m = 16
  · subst hm16
    rw [ite_eq_left rfl]
    refine eq_row fun i hi => ?_
    rw [hx i hi, hkey 16 hm, row_get _ hi, getElem!_padLanes _ _ (by omega), hlane i hi,
      show 8 * w.val / 8 = w.val by omega, ite_eq_left (rfl : (16 : Nat) = 16)]
  · rw [ite_eq_right hm16, hkey m hm]
    apply row_congr; intro i hi
    by_cases h25 : m < 25
    · rw [getElem!_padLanes _ _ h25, hlane i hi, show 8 * w.val / 8 = w.val by omega, ite_eq_right hm16]
      exact BitVec.xor_zero.symm
    · rw [wordAt_beyond _ _ (by rw [hlane i hi]; omega), ite_eq_right (by omega),
        getElem!_neg (padLanes _) m (by simp [padLanes]; omega)]
      rfl

/-- A padded message under a rate leaves the lanes past the rate zero. -/
theorem padLanes_zero (M : List Byte) (hl : M.length < 136) (k : Nat) (h1 : 17 ≤ k) (h2 : k < 25) :
    (padLanes M)[k]! = 0 := by
  rw [getElem!_padLanes _ _ h2, wordAt_beyond _ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

theorem zero_rows {P c n : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) c) :
    ∀ m < n.val, (Std.Array.repeat n (Std.Array.repeat c 0#u64)).val[m]! =
      row c fun i => wordAt (msg inputs i (0#usize : Usize).val) m := by
  intro m hm
  rw [Array.repeat_val, List.getElem!_replicate _ hm]
  refine eq_row fun i hi => ?_
  rw [Array.repeat_val, List.getElem!_replicate _ hi, show (0#usize : Usize).val = 0 from rfl, msg_zero,
    wordAt_beyond _ _ (by simp)]
  rfl

/-! ## The hash -/

/-- Four lanes' bytes. -/
theorem bv_digest (L : List (BitVec 64)) (hL : 4 ≤ L.length) :
    bv (digest fun k => L[k]!).val = (stateBytes L).take 32 := by
  apply ext_getElem! (by simp [digest, bv, length_stateBytes]; omega)
  intro k hk
  simp only [digest, bv, Array.make_val, List.length_map, List.length_range] at hk
  rw [getElem!_bv]
  simp only [digest, Array.make_val]
  rw [getElem!_pos _ k (by simp; omega),
    List.getElem_map, List.getElem_range, List.getElem!_eq_getElem?_getD (l := (stateBytes L).take 32),
    List.getElem?_take, ite_eq_left (by omega), ← List.getElem!_eq_getElem?_getD]
  apply Spec.Byte.ext_testBit
  intro t ht
  rw [stateBytes, rind.exec.bytesLE_eq, testBit_flatMap_toLEBytes _ _ _ ht,
    BitVec.getElem!_eq_testBit_toNat, BitVec.testBit_toNat, BitVec.testBit_toNat]
  change (BitVec.extractLsb' (8 * (k % 8)) 8 (L[k / 8]!)).getLsbD t = _
  rw [BitVec.getLsbD_extractLsb']
  simp only [ht, decide_true, Bool.true_and]

/-- State `j`'s permuted first four lanes are its input's 32-byte digest. -/
theorem digest_eq {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N)
    (hP : Parts inputs) (hlen : (msg inputs 0 P.val).length < 136) (j : Nat) (hj : j < N.val) :
    bv (digest fun t => (keccak 24 (padLanes (msg inputs j P.val)))[t]!).val =
      rind.spec.shake256 (msg inputs j P.val) 32 := by
  have hM := length_msg inputs hP j hj P.val (Nat.le_refl _)
  rw [shake256_padLanes _ (by omega) (by omega)]
  exact bv_digest _ (by rw [length_keccak24]; omega)

theorem rate_words : low.x86_64.sha3_keccak4x_avx2.RATE_WORDS = 17#usize := by
  unfold low.x86_64.sha3_keccak4x_avx2.RATE_WORDS; rfl

theorem last_eq : low.x86_64.sha3_keccak4x_avx2.LAST = ok 0x8000000000000000#u64 := by
  unfold low.x86_64.sha3_keccak4x_avx2.LAST; rfl

/-- `load` interleaves the four inputs' padded blocks, given parts that agree
in length across the inputs, whole words, under a rate in all. -/
theorem load_spec {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (hP : Parts inputs) (hlen : (msg inputs 0 P.val).length < 136) :
    low.x86_64.sha3_keccak4x_avx2.load inputs
      ⦃ a => a = grid 4#usize 25#usize fun i => padLanes (msg inputs i P.val) ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.load
  step with absorb_spec inputs hP hlen P.val 0#usize _ 0#usize (by simp) (by simp)
    (by simp [msg_zero]) (zero_rows (n := 25#usize) inputs) as ⟨w, b1, hw, hb1⟩
  have hw17 : w.val < 17 := by omega
  simp only [rate_words, last_eq, lift, bind_ok]
  step as ⟨b2, hb2⟩
  step as ⟨i16, hi16⟩
  step as ⟨x, hx⟩
  step as ⟨l0, h0⟩
  step as ⟨l1, h1⟩
  step as ⟨l2, h2⟩
  step as ⟨l3, h3⟩
  step as ⟨b3, hb3⟩
  rw [hb3, hb2]
  refine padded inputs hP hlen (by decide) w i16 hw hi16 b1 hb1 _ _ (eq_row fun i hi => ?_) fun i hi => ?_
  · rw [Array.repeat_val, List.getElem!_replicate _ hi]; rfl
  · have hx' : x = (b1.set w (Array.repeat 4#usize 31#u64)).val[16]! := by
      rw [hx, hb2, ← getElem!_pos, hi16]
    rw [← hx']
    change i < 4 at hi
    interval_cases i
    · rw [getElem!_pos x.val 0 (by simp), h0]; rfl
    · rw [getElem!_pos x.val 1 (by simp), h1]; rfl
    · rw [getElem!_pos x.val 2 (by simp), h2]; rfl
    · rw [getElem!_pos x.val 3 (by simp), h3]; rfl

/-- `shake256` hashes each input's parts to `rind.spec.shake256`'s 32 bytes,
given parts that agree in length across the inputs, whole words, under a rate
in all. -/
theorem shake256_spec {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (hP : Parts inputs) (hlen : (msg inputs 0 P.val).length < 136)
    (out : Std.Array (Std.Array U8 32#usize) 4#usize) :
    low.x86_64.sha3_keccak4x_avx2.shake256 inputs out ⦃ r =>
      ∀ i < 4, bv (r.val[i]!).val = rind.spec.shake256 (msg inputs i P.val) 32 ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.shake256
  step with load_spec inputs hP hlen as ⟨a, ha⟩
  subst ha
  step with permute_spec (fun i => padLanes (msg inputs i P.val)) (fun j _ => by simp [padLanes]) as ⟨a1, h1⟩
  refine WP.spec_mono (digests4_spec out a1 _ h1) ?_
  intro r hr i hi
  rw [hr i hi]
  exact digest_eq inputs hP hlen i hi

/-- `shake256_vl` hashes as `shake256` does. -/
theorem shake256_vl_spec {P : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) 4#usize)
    (hP : Parts inputs) (hlen : (msg inputs 0 P.val).length < 136)
    (out : Std.Array (Std.Array U8 32#usize) 4#usize) :
    low.x86_64.sha3_keccak4x_avx2.shake256_vl inputs out ⦃ r =>
      ∀ i < 4, bv (r.val[i]!).val = rind.spec.shake256 (msg inputs i P.val) 32 ⦄ := by
  unfold low.x86_64.sha3_keccak4x_avx2.shake256_vl
  step with load_spec inputs hP hlen as ⟨a, ha⟩
  subst ha
  step with permute4_spec (fun i => padLanes (msg inputs i P.val)) (fun j _ => by simp [padLanes]) as ⟨a1, h1⟩
  refine WP.spec_mono (digests4_spec out a1 (fun j => keccak 24 (padLanes (msg inputs j P.val))) fun k hk => ?_) ?_
  · rw [h1]; exact grid_get _ (by change k < 25; omega)
  intro r hr i hi
  rw [hr i hi]
  exact digest_eq inputs hP hlen i hi

end rind.x86_64.keccak4x
