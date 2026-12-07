module
public import Rind.Aarch64.VgChaCha20
public import Rind.GcmSpec
public import Rind.ValeBytes
public import Rind.AesModesBytes
import all Aeneas.Std.Core.Fmt -- Unfold Result.unwrap.mut on .Ok in unwrap_mut_spec.
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.simd rind.vale

/-!
# rind's NEON ChaCha20, proven to RFC 8439

`low::aarch64::chacha20::cipher_neon` XORs ChaCha20's keystream into a
buffer 256 bytes at a time with `core_x4`, which holds four consecutive
blocks' states in sixteen 128-bit vectors, one word of the state each, block
`i`'s in lane `i`, then what is left one block at a time with cifra's `core`,
which runs the rounds on sixteen words in general-purpose registers.
`contract` proves `Rind.Aarch64.VgChaCha20`'s `Neon`, the NEON code's
contract, over `Rind.Aarch64.Neon`'s models of the intrinsics, which
`admin/neon-vectors.rs` tests on an aarch64 CPU, and
`Rind.Aarch64.ChaCha20NeonModel`'s of the transmutes, so
`chacha20_apply_keystream` proves `cipher::ChaCha20` at every length on every
aarch64 CPU.
-/

namespace rind.aarch64.neon

open core.core_arch.arm_shared.neon.generated core.core_arch.aarch64.neon.generated
open vg (chunk_step encrypt_one)

/-! ## Vectors as four 32-bit lanes -/

local notation "V" => ofLanes32

theorem lane_V (f : Nat → BitVec 32) (i : Nat) (h : i < 4) : lane32 (V f) i = f i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_lane32, getLsbD_ofLanes32]
  simp [hk, show 32 * i + k < 128 by omega, show (32 * i + k) / 32 = i by omega,
    show (32 * i + k) % 32 = k by omega]

theorem getElem_V (f : Nat → BitVec 32) (k : Nat) (hk : k < 128) :
    (V f)[k] = (f (k / 32))[k % 32]'(Nat.mod_lt _ (by omega)) := by
  have := getLsbD_ofLanes32 f k
  simp only [hk, decide_true, Bool.true_and] at this
  simpa [BitVec.getLsbD_eq_getElem hk, BitVec.getLsbD_eq_getElem (Nat.mod_lt k (by omega : 32 > 0))] using this

theorem V_lane (x : BitVec 128) : V (lane32 x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofLanes32, getLsbD_lane32]
  simp [hk, show k % 32 < 32 by omega, show 32 * (k / 32) + k % 32 = k by omega]

theorem V_congr {f g : Nat → BitVec 32} (h : ∀ i < 4, f i = g i) : V f = V g := by
  simp only [ofLanes32, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem add_V (f g : Nat → BitVec 32) : vaddq_u32 (V f) (V g) = ok (V fun i => f i + g i) := by
  simp only [vaddq_u32, ok.injEq]
  exact V_congr fun i hi => by rw [lane_V _ _ hi, lane_V _ _ hi]

theorem eor_V (f g : Nat → BitVec 32) : veorq_u32 (V f) (V g) = ok (V fun i => f i ^^^ g i) := by
  simp only [veorq_u32, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_xor, getLsbD_ofLanes32, hk, decide_true, Bool.true_and]

theorem or_V (f g : Nat → BitVec 32) : vorrq_u32 (V f) (V g) = ok (V fun i => f i ||| g i) := by
  simp only [vorrq_u32, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_or, getLsbD_ofLanes32, hk, decide_true, Bool.true_and]

theorem shl_V (n : Std.I32) (f : Nat → BitVec 32) :
    vshlq_n_u32 n (V f) = ok (V fun i => f i <<< (n.bv.toNat % 32)) := by
  simp only [vshlq_n_u32, ok.injEq]
  exact V_congr fun i hi => by rw [lane_V _ _ hi]

theorem shr_V (n : Std.I32) (f : Nat → BitVec 32) :
    vshrq_n_u32 n (V f) = ok (V fun i => f i >>> n.bv.toNat) := by
  simp only [vshrq_n_u32, ok.injEq]
  exact V_congr fun i hi => by rw [lane_V _ _ hi]

theorem rotl12 (x : BitVec 32) : x <<< 12 ||| x >>> 20 = x.rotateLeft 12 := rotl x 12 (by decide)
theorem rotl7 (x : BitVec 32) : x <<< 7 ||| x >>> 25 = x.rotateLeft 7 := rotl x 7 (by decide)

/-- `REV32` of halfwords rotates each word by 16. -/
theorem rev16_V (f : Nat → BitVec 32) : vrev32q_u16 (V f) = ok (V fun i => (f i).rotateLeft 16) := by
  simp only [vrev32q_u16, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofLanes32]
  simp only [hk, decide_true, Bool.true_and, BitVec.getLsbD_rotateLeft]
  simp only [ofLanes16, lane16, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', getLsbD_ofLanes32]
  interval_cases k <;> simp

/-- `TBL` by `ROTATE_LEFT_8` rotates each word by 8. -/
theorem rot8_V (f : Nat → BitVec 32) :
    vqtbl1q_u8 (V f) 0x0e0d0c0f_0a09080b_06050407_02010003#128 = ok (V fun i => (f i).rotateLeft 8) := by
  simp only [vqtbl1q_u8, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofBytes _ hk, getLsbD_ofLanes32]
  simp only [hk, decide_true, Bool.true_and, BitVec.getLsbD_rotateLeft]
  interval_cases k <;> simp +decide [byte, getElem_V]

/-! ## The double round -/

/-- Block `i`'s state: lane `i` of each of the sixteen vectors. -/
def blk (v : List (BitVec 128)) (i : Nat) : List (BitVec 32) := v.map (lane32 · i)

abbrev Cols := BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 ×
  BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 ×
  BitVec 128 × BitVec 128 × BitVec 128

/-- The sixteen vectors, `a0` first. -/
def Cols.list : Cols → List (BitVec 128)
  | (a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3) =>
    [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, d0, d1, d2, d3]

theorem body_V (it : core.ops.range.Range Usize) (hlt : it.start.val < it.end.val)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : Nat → BitVec 32) :
    low.aarch64.chacha20.core_x4_loop.body it (V f0) (V f1) (V f2) (V f3) (V f4) (V f5) (V f6) (V f7)
      (V f8) (V f9) (V f10) (V f11) (V f12) (V f13) (V f14) (V f15) ⦃ r =>
      ∃ (it' : core.ops.range.Range Usize) (c : Cols), r = .cont (it', c) ∧ it'.start.val = it.start.val + 1 ∧ it'.end = it.end ∧
        ∀ i < 4, blk c.list i = chacha20.innerBlock (blk [V f0, V f1, V f2, V f3, V f4, V f5, V f6, V f7,
          V f8, V f9, V f10, V f11, V f12, V f13, V f14, V f15] i) ⦄ := by
  unfold low.aarch64.chacha20.core_x4_loop.body
  step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
  subst ho
  simp only [add_V, eor_V, vreinterpretq_u16_u32, vreinterpretq_u32_u16, rev16_V, shl_V, shr_V, or_V,
    vreinterpretq_u8_u32, vreinterpretq_u32_u8, low.aarch64.chacha20.ROTATE_LEFT_8, rot8_V, bind_ok,
    WP.spec_ok, show (12#i32).bv.toNat = 12 from rfl, show (20#i32).bv.toNat = 20 from rfl,
    show (7#i32).bv.toNat = 7 from rfl, show (25#i32).bv.toNat = 25 from rfl, Nat.reduceMod]
  refine ⟨_, _, rfl, hst, hen, ?_⟩
  intro i hi
  simp only [blk, Cols.list, List.map_cons, List.map_nil]
  simp (disch := omega) only [lane_V]
  simp [chacha20.innerBlock, chacha20.quarterRound, chacha20.qr, rotl12, rotl7]

/-- Ten double rounds, on all four blocks' states at once. -/
theorem loop_spec (it : core.ops.range.Range Usize) (hle : it.start.val ≤ it.end.val)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 128) :
    low.aarch64.chacha20.core_x4_loop it x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 ⦃ r =>
      ∀ i < 4, blk (Cols.list r) i = chacha20.innerBlock^[it.end.val - it.start.val]
        (blk [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] i) ⦄ := by
  unfold low.aarch64.chacha20.core_x4_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧ x.1.end = it.end ∧
      ∀ i < 4, blk (Cols.list x.2) i = chacha20.innerBlock^[x.1.start.val - it.start.val]
        (blk [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] i))
  · rintro ⟨it1, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩ ⟨h0, h1, h2, h3⟩
    simp only [Cols.list] at h0 h1 h2 h3 ⊢
    by_cases hlt : it1.start.val < it1.end.val
    · have hb := body_V it1 hlt (lane32 y0) (lane32 y1) (lane32 y2) (lane32 y3) (lane32 y4) (lane32 y5)
        (lane32 y6) (lane32 y7) (lane32 y8) (lane32 y9) (lane32 y10) (lane32 y11) (lane32 y12)
        (lane32 y13) (lane32 y14) (lane32 y15)
      simp only [V_lane] at hb
      apply WP.spec_mono hb
      rintro r ⟨it', ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15⟩, rfl, hs, he, hr⟩
      simp only [Cols.list] at hr ⊢
      have he' : it'.end.val = it1.end.val := by rw [he]
      refine ⟨⟨by omega, by omega, by rw [he, h2], fun i hi => ?_⟩, by omega⟩
      rw [hr i hi, h3 i hi, show it'.start.val - it.start.val = (it1.start.val - it.start.val) + 1 by omega,
        Function.iterate_succ_apply']
    · unfold low.aarch64.chacha20.core_x4_loop.body
      step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      have : it1.start.val = it.end.val := by rw [← h2]; omega
      simp only [WP.spec_ok]
      intro i hi
      rw [h3 i hi, this]
  · exact ⟨le_refl _, hle, rfl, fun i _ => by simp [Cols.list]⟩

/-! ## The transpose -/

theorem zip1_V (f g : Nat → BitVec 32) :
    vzip1q_u32 (V f) (V g) = ok (V fun i => if i % 2 = 0 then f (i / 2) else g (i / 2)) := by
  simp only [vzip1q_u32, ok.injEq]
  exact V_congr fun i hi => by interval_cases i <;> simp [lane_V]

theorem zip2_V (f g : Nat → BitVec 32) :
    vzip2q_u32 (V f) (V g) = ok (V fun i => if i % 2 = 0 then f (2 + i / 2) else g (2 + i / 2)) := by
  simp only [vzip2q_u32, ok.injEq]
  exact V_congr fun i hi => by interval_cases i <;> simp [lane_V]

theorem zip1d_V (f g : Nat → BitVec 32) :
    vzip1q_u64 (V f) (V g) = ok (V fun i => if i < 2 then f i else g (i - 2)) := by
  simp only [vzip1q_u64, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofLanes32]
  simp only [lane64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', getLsbD_ofLanes32]
  interval_cases k <;> simp

theorem zip2d_V (f g : Nat → BitVec 32) :
    vzip2q_u64 (V f) (V g) = ok (V fun i => if i < 2 then f (i + 2) else g i) := by
  simp only [vzip2q_u64, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_ofLanes32]
  simp only [lane64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', getLsbD_ofLanes32]
  interval_cases k <;> simp

/-- Word `j` of row `k`: lane `k` of column vector `j`. -/
def row (f0 f1 f2 f3 : Nat → BitVec 32) (k : Nat) : Nat → BitVec 32
  | 0 => f0 k
  | 1 => f1 k
  | 2 => f2 k
  | _ => f3 k

/-- `cols_to_rows` transposes four column vectors into four rows. -/
theorem cols_to_rows_V (f0 f1 f2 f3 : Nat → BitVec 32) :
    low.aarch64.chacha20.core_x4.cols_to_rows (V f0) (V f1) (V f2) (V f3) =
      ok (V (row f0 f1 f2 f3 0), V (row f0 f1 f2 f3 1), V (row f0 f1 f2 f3 2), V (row f0 f1 f2 f3 3)) := by
  unfold low.aarch64.chacha20.core_x4.cols_to_rows
  simp only [zip1_V, zip2_V, vreinterpretq_u64_u32, vreinterpretq_u32_u64, zip1d_V, zip2d_V, bind_ok,
    ok.injEq, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact V_congr fun i hi => by interval_cases i <;> simp [row]

/-! ## Storing the keystream -/

/-- A vector's bytes, lane 0's four first. -/
theorem leQuad32ToBytes_V (g : Nat → BitVec 32) :
    leQuad32ToBytes (V g) = [g 0, g 1, g 2, g 3].flatMap BitVec.toLEBytes := by
  simp only [List.flatMap_cons, List.flatMap_nil, vg.toLEBytes_eq, List.cons_append, List.nil_append,
    List.append_nil]
  apply List.ext_getElem (by simp [leQuad32ToBytes])
  intro i h1 h2
  have hi : i < 16 := by simpa [leQuad32ToBytes] using h1
  simp only [leQuad32ToBytes, List.getElem_map, List.getElem_range]
  interval_cases i <;>
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', getLsbD_ofLanes32]
    interval_cases k <;> simp

/-- `xor`'s bytes: the 16 bytes XORed with the vector's. -/
theorem xor_V (g : Nat → BitVec 32) (c : Slice U8) (hc : c.length = 16) :
    low.aarch64.chacha20.core_x4.xor (V g) c ⦃ r => r.length = 16 ∧
      bvs r.val = List.zipWith (· ^^^ ·) (bvs c.val) ([g 0, g 1, g 2, g 3].flatMap BitVec.toLEBytes) ⦄ := by
  simp only [low.aarch64.chacha20.core_x4.xor, hc, ite_true, WP.spec_ok, loadBytes]
  have hc' : (c.val.map (·.bv)).length = 16 := by simpa using hc
  have hs : ∀ v : BitVec 128, bvs (storeBytes v).val = leQuad32ToBytes v := fun v => by
    simp only [bvs, storeBytes, Std.Array.from_val, List.map_map]; exact List.map_id _
  refine ⟨by simp, ?_⟩
  rw [Slice.from_val, hs, rind.modes.leQuad32ToBytes_xor, leQuad32ToBytes_V, rind.modes.leQuad32ToBytes_leBytesToQuad32 _ hc',
    List.zipWith_comm]
  simp [bvs, BitVec.xor_comm]

/-! ## The buffer as sixteen 16-byte chunks -/

/-- Bytes `16 j` to `16 j + 16`: the `j`th of a 256-byte buffer's sixteen
chunks, each one row of one block's state. -/
def chunk {α : Type} (l : List α) (j : Nat) : List α := (l.drop (16 * j)).take 16

theorem eq_of_chunk {α : Type} (l1 l2 : List α) (h1 : l1.length = 256) (h2 : l2.length = 256)
    (h : ∀ j < 16, chunk l1 j = chunk l2 j) : l1 = l2 := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 256
  · have hc := congrArg (·[i % 16]?) (h (i / 16) (by omega))
    have hm : i % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [chunk, List.getElem?_take, List.getElem?_drop, hm, ite_true, Nat.div_add_mod] at hc
    exact hc
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem chunk_setSlice {α : Type} (l s : List α) (m j : Nat) (hl : l.length = 256) (hm : m < 16) (hj : j < 16)
    (hs : s.length = 16) : chunk (l.setSlice! (16 * m) s) j = if j = m then s else chunk l j := by
  rw [vg.setSlice!_split _ _ _ (by omega), hs]
  have hA : (l.take (16 * m)).length = 16 * m := by simp; omega
  split
  · subst_vars
    rw [chunk, List.append_assoc, List.drop_left' hA, List.take_left' hs]
  · by_cases hlt : j < m
    · rw [chunk, chunk, List.append_assoc, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp; omega), List.drop_take, List.take_take]
      congr 1; omega
    · rw [chunk, chunk, show 16 * j = (l.take (16 * m) ++ s).length + (16 * j - 16 * m - 16) by
          simp [hs]; omega, List.drop_append, List.drop_drop]
      congr 2; simp [hs]; omega

theorem chunk_zipWith {α β γ : Type} (f : α → β → γ) (a : List α) (b : List β) (j : Nat) :
    chunk (List.zipWith f a b) j = List.zipWith f (chunk a j) (chunk b j) := by
  simp only [chunk, List.drop_zipWith, List.take_zipWith]

theorem chunk_flatMap (ws : List (BitVec 32)) (j : Nat) (h : 4 * j + 4 ≤ ws.length) :
    chunk (ws.flatMap BitVec.toLEBytes) j = ((ws.drop (4 * j)).take 4).flatMap BitVec.toLEBytes := by
  conv_lhs => rw [← List.take_append_drop (4 * j) ws, ← List.take_append_drop 4 (ws.drop (4 * j))]
  rw [List.flatMap_append, List.flatMap_append, chunk,
    List.drop_left' (by rw [vg.length_flatMap_toLEBytes]; simp; omega),
    List.take_left' (by rw [vg.length_flatMap_toLEBytes]; simp; omega)]

/-- Chunk `j` of four blocks' bytes: row `j % 4` of block `j / 4`. -/
theorem chunk_blocks (f : Nat → List (BitVec 32)) (hf : ∀ k, (f k).length = 16) (j : Nat) (hj : j < 16) :
    chunk ((List.range 4).flatMap fun k => (f k).flatMap BitVec.toLEBytes) j =
      (((f (j / 4)).drop (4 * (j % 4))).take 4).flatMap BitVec.toLEBytes := by
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [← List.flatMap_assoc, chunk_flatMap _ _ (by simp [hr, hf]; omega)]
  congr 1
  simp only [hr, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  interval_cases j <;> simp [List.drop_append, List.take_append, h0, h1, h2, h3, List.take_of_length_le]

/-- A store: `index_mut` borrows bytes `off` to `off + 16`, which `xor`
replaces, so chunk `off / 16` takes the XOR and the rest stay. -/
theorem chunk_store (a : Std.Array U8 256#usize) (back : Slice U8 → Std.Array U8 256#usize) (s s1 : Slice U8)
    (off e m : Nat) (hm : m < 16) (hoff : off = 16 * m) (he : e = off + 16)
    (hs : s.val = List.slice off e a.val) (hback : ∀ s' : Slice U8, (back s').val = a.val.setSlice! off s'.val)
    (bytes : List (BitVec 8)) (hlen : s1.length = 16)
    (hx : bvs s1.val = List.zipWith (· ^^^ ·) (bvs s.val) bytes) (j : Nat) (hj : j < 16) :
    chunk (bvs (back s1).val) j =
      if j = m then List.zipWith (· ^^^ ·) (chunk (bvs a.val) j) bytes else chunk (bvs a.val) j := by
  subst hoff he
  rw [hback, bvs, List.map_setSlice!, ← bvs, ← bvs, chunk_setSlice _ _ m j (by simp [bvs]) hm hj (by simp [bvs, hlen])]
  split
  · subst_vars
    rw [hx, hs]
    simp [bvs, chunk, List.slice, List.map_take, List.map_drop]
  · rfl

/-! ## `core_x4` -/

@[local step]
theorem add_spec (x y : BitVec 128) : vaddq_u32 x y ⦃ r => r = V fun i => lane32 x i + lane32 y i ⦄ := by
  simp [vaddq_u32]

@[local step]
theorem cols_to_rows_spec (c0 c1 c2 c3 : BitVec 128) :
    low.aarch64.chacha20.core_x4.cols_to_rows c0 c1 c2 c3 ⦃ r =>
      r = (V (row (lane32 c0) (lane32 c1) (lane32 c2) (lane32 c3) 0),
        V (row (lane32 c0) (lane32 c1) (lane32 c2) (lane32 c3) 1),
        V (row (lane32 c0) (lane32 c1) (lane32 c2) (lane32 c3) 2),
        V (row (lane32 c0) (lane32 c1) (lane32 c2) (lane32 c3) 3)) ⦄ := by
  have := cols_to_rows_V (lane32 c0) (lane32 c1) (lane32 c2) (lane32 c3)
  simp only [V_lane] at this
  rw [this]; simp

@[local step]
theorem xor_spec (x : BitVec 128) (c : Slice U8) (hc : c.length = 16) :
    low.aarch64.chacha20.core_x4.xor x c ⦃ r => r.length = 16 ∧
      bvs r.val = List.zipWith (· ^^^ ·) (bvs c.val)
        ([lane32 x 0, lane32 x 1, lane32 x 2, lane32 x 3].flatMap BitVec.toLEBytes) ⦄ := by
  have := xor_V (lane32 x) c hc
  simp only [V_lane] at this
  exact this

attribute [local step] loop_spec

theorem sigma0 : U32.bv 1634760805#u32 = (0x61707865 : BitVec 32) := rfl
theorem sigma1 : U32.bv 857760878#u32 = (0x3320646e : BitVec 32) := rfl
theorem sigma2 : U32.bv 2036477234#u32 = (0x79622d32 : BitVec 32) := rfl
theorem sigma3 : U32.bv 1797285236#u32 = (0x6b206574 : BitVec 32) := rfl
theorem one_bv : U32.bv 1#u32 = (1 : BitVec 32) := rfl
theorem two_bv : U32.bv 2#u32 = (2 : BitVec 32) := rfl
theorem three_bv : U32.bv 3#u32 = (3 : BitVec 32) := rfl

theorem ofNat0 : BitVec.ofNat 32 0 = 0 := rfl
theorem ofNat1 : BitVec.ofNat 32 1 = 1 := rfl
theorem ofNat2 : BitVec.ofNat 32 2 = 2 := rfl
theorem ofNat3 : BitVec.ofNat 32 3 = 3 := rfl
theorem add0 (x : BitVec 32) : x + 0 = x := by simp

theorem length_iterate_innerBlock (n : Nat) (st : List (BitVec 32)) :
    (chacha20.innerBlock^[n] st).length = st.length := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', s2n.length_innerBlock, ih]

set_option maxHeartbeats 2000000 in
theorem core_x4_spec (key0 key1 nonce : Std.Array U32 4#usize) (out : Std.Array U8 256#usize) :
    low.aarch64.chacha20.core_x4 key0 key1 nonce out ⦃ r =>
      bvs r.val = List.zipWith (· ^^^ ·) (bvs out.val)
        ((List.range 4).flatMap fun j => chacha20.block (wordBytes (key0.val ++ key1.val))
          (nonce.val[0]!.bv + BitVec.ofNat 32 j) (wordBytes (nonce.val.drop 1))) ⦄ := by
  unfold low.aarch64.chacha20.core_x4
  simp only [vdupq_n_u32, low.aarch64.chacha20.u32_slice_to_uint32x4_t]
  step*
  subst_vars
  obtain ⟨k0, k1, k2, k3, hk0⟩ := vg.list4 key0.val (by simp)
  obtain ⟨k4, k5, k6, k7, hk1⟩ := vg.list4 key1.val (by simp)
  obtain ⟨n0, n1, n2, n3, hn⟩ := vg.list4 nonce.val (by simp)
  have hσ : low.aarch64.chacha20.SIGMA.val = [1634760805#u32, 857760878#u32, 2036477234#u32, 1797285236#u32] := by
    simp [low.aarch64.chacha20.SIGMA]
  have c0 := chunk_store _ _ _ _ 0 16 0 (by decide) rfl rfl s_post s_post2 _ s1_post s1_post1
  have c1 := chunk_store _ _ _ _ 64 80 4 (by decide) rfl rfl s2_post s2_post2 _ s3_post s3_post1
  have c2 := chunk_store _ _ _ _ 128 144 8 (by decide) rfl rfl s4_post s4_post2 _ s5_post s5_post1
  have c3 := chunk_store _ _ _ _ 192 208 12 (by decide) rfl rfl s6_post s6_post2 _ s7_post s7_post1
  have c4 := chunk_store _ _ _ _ 16 32 1 (by decide) rfl rfl s8_post s8_post2 _ s9_post s9_post1
  have c5 := chunk_store _ _ _ _ 80 96 5 (by decide) rfl rfl s10_post s10_post2 _ s11_post s11_post1
  have c6 := chunk_store _ _ _ _ 144 160 9 (by decide) rfl rfl s12_post s12_post2 _ s13_post s13_post1
  have c7 := chunk_store _ _ _ _ 208 224 13 (by decide) rfl rfl s14_post s14_post2 _ s15_post s15_post1
  have c8 := chunk_store _ _ _ _ 32 48 2 (by decide) rfl rfl s16_post s16_post2 _ s17_post s17_post1
  have c9 := chunk_store _ _ _ _ 96 112 6 (by decide) rfl rfl s18_post s18_post2 _ s19_post s19_post1
  have c10 := chunk_store _ _ _ _ 160 176 10 (by decide) rfl rfl s20_post s20_post2 _ s21_post s21_post1
  have c11 := chunk_store _ _ _ _ 224 240 14 (by decide) rfl rfl s22_post s22_post2 _ s23_post s23_post1
  have c12 := chunk_store _ _ _ _ 48 64 3 (by decide) rfl rfl s24_post s24_post2 _ s25_post s25_post1
  have c13 := chunk_store _ _ _ _ 112 128 7 (by decide) rfl rfl s26_post s26_post2 _ s27_post s27_post1
  have c14 := chunk_store _ _ _ _ 176 192 11 (by decide) rfl rfl s28_post s28_post2 _ s29_post s29_post1
  have c15 := chunk_store _ _ _ _ 240 256 15 (by decide) rfl rfl s30_post s30_post2 _ s31_post s31_post1
  have h0 := col_a_01_post 0 (by decide)
  have h1 := col_a_01_post 1 (by decide)
  have h2 := col_a_01_post 2 (by decide)
  have h3 := col_a_01_post 3 (by decide)
  simp (disch := omega) only [blk, Cols.list, List.map_cons, List.map_nil, lane_V, Nat.sub_zero, hσ, hk0,
    hk1, hn, List.getElem_cons_zero, List.getElem_cons_succ, List.getElem!_cons_zero,
    List.getElem!_cons_succ, Std.Array.make, Std.Array.from_val, core.num.U32.wrapping_add_bv_eq,
    sigma0, sigma1, sigma2, sigma3, one_bv, two_bv, three_bv] at h0 h1 h2 h3
  have hkw : chacha20.words (wordBytes (key0.val ++ key1.val)) = [k0.bv, k1.bv, k2.bv, k3.bv, k4.bv, k5.bv, k6.bv, k7.bv] := by
    rw [wordBytes, vg.words_flatMap, hk0, hk1]; rfl
  have hnw : chacha20.words (wordBytes (nonce.val.drop 1)) = [n1.bv, n2.bv, n3.bv] := by
    rw [wordBytes, vg.words_flatMap, hn]; rfl
  have hn0 : nonce.val[0]! = n0 := by simp [hn]
  have hb : ∀ c, (chacha20.block (wordBytes (key0.val ++ key1.val)) c (wordBytes (nonce.val.drop 1))).length = 64 :=
    fun c => s2n.length_block _ _ _ (by simp [length_wordBytes]) (by simp [length_wordBytes])
  have hl : ((List.range 4).flatMap fun j => chacha20.block (wordBytes (key0.val ++ key1.val))
      (nonce.val[0]!.bv + BitVec.ofNat 32 j) (wordBytes (nonce.val.drop 1))).length = 256 := by
    simp only [List.length_flatMap, hb]; rfl
  apply eq_of_chunk _ _ (by simp [bvs]) (by rw [List.length_zipWith, hl]; simp [bvs])
  simp (disch := omega) only [lane_V, row, hσ, hk0, hk1, hn, List.getElem_cons_zero, List.getElem_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ, Std.Array.make, Std.Array.from_val,
    core.num.U32.wrapping_add_bv_eq, sigma0, sigma1, sigma2, sigma3, one_bv, two_bv, three_bv]
    at c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
  intro j hj
  rw [chunk_zipWith, hn0]
  simp only [chacha20.block, hkw, hnw]
  rw [chunk_blocks _ (fun k => by
    simp only [List.length_zipWith, length_iterate_innerBlock, min_self]; simp) j hj]
  interval_cases j
  all_goals
    simp (disch := decide) only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
      ↓reduceIte, Nat.reduceEqDiff, Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, List.cons_append,
      List.nil_append, ofNat0, ofNat1, ofNat2, ofNat3, add0, ← h0, ← h1, ← h2, ← h3]
  all_goals simp only [List.zipWith_cons_cons, List.zipWith_nil_left, List.drop_zero, List.drop_succ_cons,
    List.take_succ_cons, List.take_zero]

/-! ## cifra's one block, `core` -/

theorem bv_rotate_left (x k : U32) : (core.num.U32.rotate_left x k).bv = x.bv.rotateLeft k.val := rfl

/-- Sixteen words, as `core`'s loop carries them. -/
abbrev Words := U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 ×
  U32 × U32

/-- The sixteen words' bits, `z0` first. -/
def Words.list : Words → List (BitVec 32)
  | (z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf) =>
    [z0.bv, z1.bv, z2.bv, z3.bv, z4.bv, z5.bv, z6.bv, z7.bv, z8.bv, z9.bv, za.bv, zb.bv, zc.bv, zd.bv,
      ze.bv, zf.bv]

/-- A pass of `core`'s loop is RFC 8439's double round. -/
theorem core_body (it : core.ops.range.Range Usize) (hlt : it.start.val < it.end.val)
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf : U32) :
    low.aarch64.chacha20.core_loop.body it z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf ⦃ r =>
      ∃ (it' : core.ops.range.Range Usize) (w : Words), r = .cont (it', w) ∧
        it'.start.val = it.start.val + 1 ∧ it'.end = it.end ∧
        w.list = chacha20.innerBlock
          (Words.list (z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf)) ⦄ := by
  unfold low.aarch64.chacha20.core_loop.body
  step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
  subst ho
  simp only [lift, bind_ok, WP.spec_ok]
  refine ⟨_, _, rfl, hst, hen, ?_⟩
  simp only [Words.list, UScalar.bv_xor, core.num.U32.wrapping_add_bv_eq, bv_rotate_left]
  simp [chacha20.innerBlock, chacha20.quarterRound, chacha20.qr]

/-- `core`'s loop: as many double rounds as it runs passes. -/
theorem core_loop_spec (it : core.ops.range.Range Usize) (hle : it.start.val ≤ it.end.val)
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf : U32) :
    low.aarch64.chacha20.core_loop it z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf ⦃ r =>
      Words.list r = chacha20.innerBlock^[it.end.val - it.start.val]
        (Words.list (z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf)) ⦄ := by
  unfold low.aarch64.chacha20.core_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧ x.1.end = it.end ∧
      Words.list x.2 = chacha20.innerBlock^[x.1.start.val - it.start.val]
        (Words.list (z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf)))
  · rintro ⟨it1, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩ ⟨h0, h1, h2, h3⟩
    simp only at h0 h1 h2 h3 ⊢
    by_cases hlt : it1.start.val < it1.end.val
    · apply WP.spec_mono (core_body it1 hlt y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15)
      rintro r ⟨it', w, rfl, hs, he, hr⟩
      simp only
      have he' : it'.end.val = it1.end.val := by rw [he]
      refine ⟨⟨by omega, by omega, by rw [he, h2], ?_⟩, by omega⟩
      rw [hr, h3, show it'.start.val - it.start.val = (it1.start.val - it.start.val) + 1 by omega,
        Function.iterate_succ_apply']
    · unfold low.aarch64.chacha20.core_loop.body
      step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      have : it1.start.val = it.end.val := by rw [← h2]; omega
      simp only [WP.spec_ok]
      rw [h3, this]
  · exact ⟨le_refl _, hle, rfl, by simp⟩

@[local step]
theorem core_loop_ten (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf : U32) :
    low.aarch64.chacha20.core_loop { start := 0#usize, «end» := 10#usize }
      z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf ⦃ r =>
      Words.list r = chacha20.innerBlock^[10]
        (Words.list (z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf)) ⦄ :=
  core_loop_spec _ (by simp) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 1000000 in
/-- cifra's `core` writes ChaCha20's keystream block for the key and the
counter and nonce into `out`. -/
@[local step]
theorem core_spec (key0 key1 nonce : Std.Array U32 4#usize) (out : Std.Array U8 64#usize) :
    low.aarch64.chacha20.core key0 key1 nonce out ⦃ r =>
      bvs r.val = chacha20.block (wordBytes (key0.val ++ key1.val)) nonce.val[0]!.bv
        (wordBytes (nonce.val.drop 1)) ⦄ := by
  unfold low.aarch64.chacha20.core
  step*
  all_goals try scalar_tac
  have hL : bvs (index_mut_back15 s47).val = [x0.bv, x1.bv, x2.bv, x3.bv, x4.bv, x5.bv, x6.bv, x7.bv, x8.bv, x9.bv, xa.bv, xb.bv, xc.bv, xd.bv, xe.bv, xf.bv].flatMap BitVec.toLEBytes := by
    simp only [bvs, s_post2, s3_post2, s6_post2, s9_post2, s12_post2, s15_post2, s18_post2, s21_post2, s24_post2, s27_post2, s30_post2, s33_post2, s36_post2, s39_post2, s42_post2, s45_post2, s2_post, s5_post, s8_post, s11_post, s14_post, s17_post, s20_post, s23_post, s26_post, s29_post, s32_post, s35_post, s38_post, s41_post, s44_post, s47_post, s1_post, s4_post, s7_post, s10_post, s13_post, s16_post, s19_post, s22_post, s25_post, s28_post, s31_post, s34_post, s37_post, s40_post, s43_post, s46_post, Array.val_to_slice, a_post, a1_post, a2_post, a3_post, a4_post, a5_post, a6_post, a7_post, a8_post, a9_post, a10_post, a11_post, a12_post, a13_post, a14_post, a15_post]
    have hl : out.val.length = 64 := by simp
    simp [List.setSlice!, vg.toLEBytes_eq, hl]
  obtain ⟨k0, k1, k2, k3, hk0⟩ := vg.list4 key0.val (by simp)
  obtain ⟨k4, k5, k6, k7, hk1⟩ := vg.list4 key1.val (by simp)
  obtain ⟨n0, n1, n2, n3, hn⟩ := vg.list4 nonce.val (by simp)
  have hσ : low.aarch64.chacha20.SIGMA.val =
      [1634760805#u32, 857760878#u32, 2036477234#u32, 1797285236#u32] := by
    simp [low.aarch64.chacha20.SIGMA]
  simp only [hσ, hk0, hk1, hn, List.getElem_cons_zero, List.getElem_cons_succ] at z0_post z1_post z2_post z3_post z4_post z5_post z6_post z7_post z8_post z9_post za_post zb_post zc_post zd_post ze_post zf_post
  subst z0_post z1_post z2_post z3_post z4_post z5_post z6_post z7_post z8_post z9_post za_post zb_post zc_post zd_post ze_post zf_post
  have hkw : chacha20.words (wordBytes (key0.val ++ key1.val)) =
      [z4.bv, z5.bv, z6.bv, z7.bv, z8.bv, z9.bv, za.bv, zb.bv] := by
    rw [wordBytes, vg.words_flatMap, hk0, hk1]; rfl
  have hnw : chacha20.words (wordBytes (nonce.val.drop 1)) = [zd.bv, ze.bv, zf.bv] := by
    rw [wordBytes, vg.words_flatMap, hn]; rfl
  have hn0 : nonce.val[0]! = zc := by simp [hn]
  have hW : ([0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ [z4.bv, z5.bv, z6.bv, z7.bv, z8.bv, z9.bv,
      za.bv, zb.bv] ++ [zc.bv] ++ [zd.bv, ze.bv, zf.bv] : List (BitVec 32)) =
      Words.list (1634760805#u32, 857760878#u32, 2036477234#u32, 1797285236#u32, z4, z5, z6, z7, z8, z9, za, zb,
        zc, zd, ze, zf) := rfl
  rw [hL, chacha20.block, hkw, hnw, hn0]
  rw [hW, ← z01_post]
  simp only [Words.list, x0_post, x1_post, x2_post, x3_post, x4_post, x5_post, x6_post, x7_post, x8_post, x9_post, xa_post, xb_post, xc_post, xd_post, xe_post, xf_post, core.num.U32.wrapping_add_bv_eq, List.zipWith_cons_cons,
    List.zipWith_nil_left, BitVec.add_comm]

/-! ## `cipher_neon` -/

/-- `try_from` of a mutable slice as long as the array, as
`Rind.Aarch64.MlKemCbd` proves it. -/
theorem try_from_mut_spec {T : Type} (N : Usize) (s : Slice T) (h : s.length = N.val) :
    core.array.TryFromMutArraySlice.try_from N s ⦃
      (r : core.result.Result (Std.Array T N) core.array.TryFromSliceError)
      (back : core.result.Result (Std.Array T N) core.array.TryFromSliceError → Slice T) =>
      r = .Ok (Std.Array.from s.val h) ∧ ∀ a : Std.Array T N, (back (.Ok a)).val = a.val ⦄ := by
  have hc : s.len = N := by scalar_tac
  unfold core.array.TryFromMutArraySlice.try_from
  rw [dite_eq_left hc]
  simp only [WP.spec_ok, WP.uncurry'_pair]
  refine ⟨trivial, fun a => ?_⟩
  rw [ite_eq_left (by have := a.property; simp only [Std.Array.length, Slice.length] at *; omega)]
  exact Slice.from_val _ _

theorem unwrap_mut_spec {T E : Type} (d : core.fmt.Debug E) (x : T) :
    core.result.Result.unwrap.mut d (.Ok x : core.result.Result T E) ⦃ (y : T)
      (back : T → core.result.Result T E) => y = x ∧ ∀ z, back z = .Ok z ⦄ := by
  simp [core.result.Result.unwrap.mut, WP.spec_ok]

/-- RFC 8439's encryption of four blocks: the message XOR their keystream. -/
theorem encrypt_four (key nonce msg : List (BitVec 8)) (c : BitVec 32) (hk : key.length = 32)
    (hn : nonce.length = 12) (hm : msg.length = 256) :
    chacha20.encrypt key c nonce msg = List.zipWith (· ^^^ ·) msg
      ((List.range 4).flatMap fun j => chacha20.block key (c + BitVec.ofNat 32 j) nonce) := by
  rw [s2n.zipWith_flatMap _ _ (fun j => s2n.length_block _ _ _ hk hn), chacha20.encrypt, hm]

/-- `cipher_neon`'s four-block loop: if the bytes before `done` are encrypted and the
rest are the message's, it stops with fewer than 256 bytes left, the bytes
before where it stops encrypted and the rest the message's. -/
theorem cipher_neon_loop_spec (key0 key1 cn0 : Std.Array U32 4#usize) (msg : List (BitVec 8))
    (buffer : Slice U8) (cn : Std.Array U32 4#usize) (done : Usize)
    (hm : msg.length = buffer.length) (hd : done.val ≤ buffer.length) (h64 : done.val % 64 = 0)
    (hc0 : cn.val[0]!.bv = cn0.val[0]!.bv + BitVec.ofNat 32 (done.val / 64)) (hc1 : cn.val.drop 1 = cn0.val.drop 1)
    (hpre : (bvs buffer.val).take done.val = chacha20.encrypt (wordBytes (key0.val ++ key1.val))
      cn0.val[0]!.bv (wordBytes (cn0.val.drop 1)) (msg.take done.val))
    (hpost : (bvs buffer.val).drop done.val = msg.drop done.val) :
    low.aarch64.chacha20.cipher_neon_loop0 buffer key0 key1 cn done ⦃ r =>
      r.1.length = buffer.length ∧ r.2.2.val ≤ buffer.length ∧ buffer.length < r.2.2.val + 256 ∧
      r.2.2.val % 64 = 0 ∧ r.2.1.val[0]!.bv = cn0.val[0]!.bv + BitVec.ofNat 32 (r.2.2.val / 64) ∧
      r.2.1.val.drop 1 = cn0.val.drop 1 ∧
      (bvs r.1.val).take r.2.2.val = chacha20.encrypt (wordBytes (key0.val ++ key1.val))
        cn0.val[0]!.bv (wordBytes (cn0.val.drop 1)) (msg.take r.2.2.val) ∧
      (bvs r.1.val).drop r.2.2.val = msg.drop r.2.2.val ⦄ := by
  unfold low.aarch64.chacha20.cipher_neon_loop0
  apply loop.spec_decr_nat (fun x => buffer.length - x.2.2.val)
    (fun x => x.1.length = buffer.length ∧ x.2.2.val ≤ buffer.length ∧ x.2.2.val % 64 = 0 ∧
      x.2.1.val[0]!.bv = cn0.val[0]!.bv + BitVec.ofNat 32 (x.2.2.val / 64) ∧
      x.2.1.val.drop 1 = cn0.val.drop 1 ∧
      (bvs x.1.val).take x.2.2.val = chacha20.encrypt (wordBytes (key0.val ++ key1.val))
        cn0.val[0]!.bv (wordBytes (cn0.val.drop 1)) (msg.take x.2.2.val) ∧
      (bvs x.1.val).drop x.2.2.val = msg.drop x.2.2.val)
  · rintro ⟨buf, c, dn⟩ ⟨h0, h1, h2, h3, h4, h5, h6⟩
    simp only at h0 h1 h2 h3 h4 h5 h6 ⊢
    unfold low.aarch64.chacha20.cipher_neon_loop0.body
    step*
    step with try_from_mut_spec 256#usize s (by scalar_tac) as ⟨r, tback, hr, htback⟩
    subst hr
    step with unwrap_mut_spec core.fmt.DebugTryFromSliceError _ as ⟨a, uback, ha, huback⟩
    subst ha
    step with core_x4_spec as ⟨a1, ha1⟩
    step*
    have hge : dn.val + 256 ≤ buf.length := by scalar_tac
    have hbl : buf.val.length = buf.length := rfl
    have hsl : bvs s.val = (msg.drop dn.val).take 256 := by
      rw [s_post, i2_post]
      simpa only [bvs, List.slice, Nat.add_sub_cancel_left, List.map_take, List.map_drop] using
        congrArg (List.take 256) h6
    have hS1 : bvs a1.val = chacha20.encrypt (wordBytes (key0.val ++ key1.val))
        (cn0.val[0]!.bv + BitVec.ofNat 32 (dn.val / 64)) (wordBytes (cn0.val.drop 1))
        ((msg.drop dn.val).take (i2.val - dn.val)) := by
      rw [ha1, Std.Array.from_val, hsl, h3, h4, i2_post, Nat.add_sub_cancel_left,
        encrypt_four _ _ _ _ (by simp [length_wordBytes]) (by simp [length_wordBytes]) (by simp; omega)]
    have hb := vg.chunk_step (wordBytes (key0.val ++ key1.val)) (wordBytes (cn0.val.drop 1)) (bvs buf.val)
      msg (bvs a1.val) cn0.val[0]!.bv dn.val i2.val (by simp [bvs]; omega) (by omega) (by simp [bvs]; omega)
      (by simp [bvs]; omega) h2 h5 h6 hS1
    obtain ⟨c0, c1, c2, c3, hc⟩ := vg.list4 c.val (by simp)
    rw [huback, s_post2, htback]
    simp only [Slice.setSlice!_val, bvs, List.map_setSlice!] at hb ⊢
    refine ⟨by simp [h0], by omega, by omega, ?_, ?_, hb.1, hb.2, by omega⟩
    · have ha2 : a2.val[0]! = core.num.U32.wrapping_add c0 4#u32 := by
        rw [a2_post, i4_post, i3_post]; simp [hc]
      simp only [hc, List.getElem!_cons_zero] at h3
      rw [ha2, core.num.U32.wrapping_add_bv_eq, h3, i2_post,
        show (dn.val + 256) / 64 = dn.val / 64 + 4 by omega, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · rw [a2_post, ← h4]
      simp [Std.Array.set_val_eq, hc]
  · exact ⟨rfl, hd, h64, hc0, hc1, hpre, hpost⟩

theorem try_from_eq {T : Type} (N : Usize) (s : Slice T) (h : s.length = N.val) :
    core.array.TryFromSharedArraySlice.try_from N s = ok (.Ok (Std.Array.from s.val h)) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dite_eq_left (by scalar_tac)]

/-- The tail's XOR loop, from `it.start` on. -/
theorem tail_xor_from_spec (it : core.ops.range.Range Usize) (xs ks : Slice U8) (hlen : ks.length = xs.length)
    (he : it.end.val = ks.length) (hs : it.start.val ≤ it.end.val) :
    low.aarch64.chacha20.cipher_neon_loop1_loop0 it xs ks ⦃ r => r.length = xs.length ∧
      ∀ j < xs.length, r.val[j]!.bv =
        if it.start.val ≤ j then xs.val[j]!.bv ^^^ ks.val[j]!.bv else xs.val[j]!.bv ⦄ := by
  unfold low.aarch64.chacha20.cipher_neon_loop1_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.2.length = xs.length ∧ it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧
      x.1.end = it.end ∧ ∀ j < xs.length, x.2.val[j]!.bv =
        if it.start.val ≤ j ∧ j < x.1.start.val then xs.val[j]!.bv ^^^ ks.val[j]!.bv else xs.val[j]!.bv)
  · rintro ⟨it1, x⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    unfold low.aarch64.chacha20.cipher_neon_loop1_loop0.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      have hi : it1.start.val < xs.length := by rw [h3] at hlt; omega
      step*
      have he' : it'.end.val = it1.end.val := by rw [hen]
      refine ⟨?_, by omega, by omega, by rw [hen, h3], fun j hj => ?_, by omega⟩
      · simp [s_post, h0]
      · have hx := h4 it1.start.val hi
        simp only [s_post, Slice.set_val_eq]
        by_cases hj' : j = it1.start.val
        · subst hj'
          have hxl : it1.start.val < x.val.length := by simp [h0, hi]
          have e1 : i1.bv = ks.val[it1.start.val]!.bv := by
            rw [i1_post, getElem!_pos ks.val it1.start.val (by rw [← Slice.length, hlen]; exact hi)]
          have e2 : i2.bv = xs.val[it1.start.val]!.bv := by
            rw [i2_post, ← getElem!_pos x.val it1.start.val hxl, hx]; simp
          simp [getElem!_def, List.getElem?_set_self hxl, i3_post1, e1, e2, hst, h1]
        · have hne : x.val[j]! = (x.val.set it1.start.val i3)[j]! := by
            simp [getElem!_def, List.getElem?_set_ne (Ne.symm hj')]
          rw [← hne, h4 j hj]
          simp only [hst]
          split_ifs <;> first | rfl | (exfalso; omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      have : it1.start.val = it.end.val := by rw [← h3]; omega
      simp only [WP.spec_ok]
      refine ⟨h0, fun j hj => ?_⟩
      rw [h4 j hj]
      have : j < it1.start.val := by omega
      simp [this]
  · exact ⟨rfl, le_refl _, hs, rfl, fun j _ => by simp⟩

/-- The tail's XOR loop, from the start: the bytes XORed with the keystream's. -/
@[local step]
theorem tail_xor_spec (it : core.ops.range.Range Usize) (xs ks : Slice U8) (hlen : ks.length = xs.length)
    (hs : it.start.val = 0) (he : it.end.val = ks.length) :
    low.aarch64.chacha20.cipher_neon_loop1_loop0 it xs ks ⦃ r => r.length = xs.length ∧
      bvs r.val = List.zipWith (· ^^^ ·) (bvs xs.val) (bvs ks.val) ⦄ := by
  apply WP.spec_mono (tail_xor_from_spec it xs ks hlen he (by omega))
  rintro r ⟨hr, h⟩
  refine ⟨hr, List.ext_getElem (by simp [bvs, hr, hlen]) fun j hj1 hj2 => ?_⟩
  have hrl : r.val.length = xs.length := hr
  have hxl : xs.val.length = xs.length := rfl
  have hkl : ks.val.length = xs.length := hlen
  have hjr : j < r.val.length := by simpa [bvs] using hj1
  have hj : j < xs.length := by omega
  have hjk : j < ks.val.length := by omega
  simp only [bvs, List.getElem_map, List.getElem_zipWith]
  rw [← getElem!_pos r.val j hjr, ← getElem!_pos xs.val j (by omega),
    ← getElem!_pos ks.val j hjk, h j hj, hs]
  simp


/-- `cipher_neon`'s tail, one block at a time with `core`: if the bytes
before `done` are encrypted, the rest are the message's, and the block
counter is `done`'s, the whole buffer ends encrypted. -/
theorem tail_spec (key0 key1 cn0 : Std.Array U32 4#usize) (msg : List (BitVec 8))
    (buffer : Slice U8) (cn : Std.Array U32 4#usize) (done : Usize)
    (hm : msg.length = buffer.length) (hd : done.val ≤ buffer.length)
    (hc : (done.val % 64 = 0 ∧ cn.val[0]!.bv = cn0.val[0]!.bv + BitVec.ofNat 32 (done.val / 64) ∧
        cn.val.drop 1 = cn0.val.drop 1) ∨ done.val = buffer.length)
    (hpre : (bvs buffer.val).take done.val = chacha20.encrypt (wordBytes (key0.val ++ key1.val))
      cn0.val[0]!.bv (wordBytes (cn0.val.drop 1)) (msg.take done.val))
    (hpost : (bvs buffer.val).drop done.val = msg.drop done.val) :
    low.aarch64.chacha20.cipher_neon_loop1 buffer key0 key1 cn done ⦃ r =>
      bvs r.val = chacha20.encrypt (wordBytes (key0.val ++ key1.val)) cn0.val[0]!.bv
        (wordBytes (cn0.val.drop 1)) msg ⦄ := by
  unfold low.aarch64.chacha20.cipher_neon_loop1
  apply loop.spec_decr_nat (fun x => buffer.length - x.2.2.val)
    (fun x => x.1.length = buffer.length ∧ x.2.2.val ≤ buffer.length ∧
      ((x.2.2.val % 64 = 0 ∧ x.2.1.val[0]!.bv = cn0.val[0]!.bv + BitVec.ofNat 32 (x.2.2.val / 64) ∧
          x.2.1.val.drop 1 = cn0.val.drop 1) ∨ x.2.2.val = buffer.length) ∧
      (bvs x.1.val).take x.2.2.val = chacha20.encrypt (wordBytes (key0.val ++ key1.val))
        cn0.val[0]!.bv (wordBytes (cn0.val.drop 1)) (msg.take x.2.2.val) ∧
      (bvs x.1.val).drop x.2.2.val = msg.drop x.2.2.val)
  · rintro ⟨buf, c, dn⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    have hbl : buf.val.length = buf.length := rfl
    unfold low.aarch64.chacha20.cipher_neon_loop1.body
    by_cases hlt : dn.val < buf.length
    · obtain ⟨h64, hc0, hc1⟩ : dn.val % 64 = 0 ∧
          c.val[0]!.bv = cn0.val[0]!.bv + BitVec.ofNat 32 (dn.val / 64) ∧ c.val.drop 1 = cn0.val.drop 1 := by
        rcases h2 with h2 | h2
        · exact h2
        · omega
      step*
      split <;> step*
      all_goals try scalar_tac
      all_goals
        have hi3 : i3.val ≤ buf.length := by scalar_tac
        have hn64 : i3.val - dn.val ≤ 64 := by scalar_tac
        have hbm : (bvs buf.val).length = msg.length := by rw [bvs, List.length_map]; omega
        have hlen : buf.len.val = buf.length := by simp
        have hk32 : (wordBytes (key0.val ++ key1.val)).length = 32 := by simp [length_wordBytes]
        have hn12 : (wordBytes (cn0.val.drop 1)).length = 12 := by simp [length_wordBytes]
        have hks : bvs stream1.val = chacha20.block (wordBytes (key0.val ++ key1.val)) c.val[0]!.bv
            (wordBytes (cn0.val.drop 1)) := by
          rw [← hc1]; exact stream1_post
        have hblk : bvs block.val = (msg.drop dn.val).take (i3.val - dn.val) := by
          rw [block_post]; simp [bvs, List.slice, ← h4, List.map_take, List.map_drop]
        have hk1 : bvs stream2.val = (bvs stream1.val).take stream2.length := by
          rw [stream2_post1, stream2_post]; simp [bvs, List.slice, List.map_take]
        have hkb : stream2.val.length = block.val.length := by scalar_tac
        have hb := chunk_step (wordBytes (key0.val ++ key1.val)) (wordBytes (cn0.val.drop 1)) (bvs buf.val) msg
          (bvs block1.val) cn0.val[0]!.bv dn.val i3.val hbm (by omega)
          (by omega) (by simp [bvs, block1_post, block_post1]) (by omega) h3 h4 (by
            rw [block1_post1, hk1, show stream2.length = (bvs block.val).length by simp [bvs, hkb],
              vg.zipWith_take_length, hks, hc0, hblk,
              encrypt_one _ _ _ _ hk32 hn12 (by simp only [List.length_take, List.length_drop]; omega)])
        simp only [block_post2, Slice.setSlice!_val, bvs, List.map_setSlice!] at hb ⊢
        have hd2 : done2.val = i3.val := by omega
        refine ⟨by simp [h0], by omega, ?_, by rw [hd2]; exact hb.1, by rw [hd2]; exact hb.2, by omega⟩
        by_cases hfull : done2.val = buffer.length
        · exact Or.inr hfull
        · have h64' : done2.val = dn.val + 64 := by omega
          obtain ⟨c0, c1, c2, c3, hc⟩ := vg.list4 c.val (by simp)
          simp only [hc, List.getElem!_cons_zero] at hc0 hc1
          refine Or.inl ⟨by omega, ?_, ?_⟩
          · have ha : a.val[0]! = core.num.U32.wrapping_add c0 1#u32 := by
              rw [a_post, i6_post, i5_post]; simp [hc]
            rw [ha, core.num.U32.wrapping_add_bv_eq, hc0, h64',
              show (dn.val + 64) / 64 = dn.val / 64 + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc]
            rfl
          · rw [a_post, ← hc1]
            simp [Std.Array.set_val_eq, hc]
    · simp only [Slice.len, show ¬ dn < buf.len from by scalar_tac, ite_false, WP.spec_ok]
      have hdn : dn.val = buffer.length := by omega
      have hl : (bvs buf.val).length = dn.val := by simp [bvs]; omega
      have hml : msg.length ≤ dn.val := by omega
      rw [← hl, List.take_length, hl, List.take_of_length_le hml] at h3
      exact h3
  · exact ⟨rfl, hd, hc, hpre, hpost⟩

/-- rind's NEON code meets its contract, which `Rind.Aarch64.VgChaCha20` takes
as the hypothesis `Neon`. -/
theorem contract : Neon := by
  intro key cn buffer _
  unfold low.aarch64.chacha20.cipher_neon
  step*
  rw [try_from_eq 4#usize s s_post1]
  simp only [core.result.Result.unwrap, bind_ok]
  step as ⟨s1, hs1v, hs1l'⟩
  have hs1l : s1.length = (4#usize).val := by simp [hs1l']
  rw [try_from_eq 4#usize s1 hs1l]
  simp only [bind_ok]
  have hk : s.val ++ s1.val = key.val := by
    simp only [s_post, hs1v, Std.Array.val_to_slice, List.slice]
    simp
  refine WP.spec_bind (cipher_neon_loop_spec _ _ cn (bvs buffer.val) buffer cn 0#usize (by simp [bvs]) (by simp)
    (by simp) (by simp) rfl (by simp [vg.encrypt_nil]) (by simp)) ?_
  rintro ⟨buffer1, cn1, done1⟩ ⟨hlen, hle, hlt, h64, hc0, hc1, htake, hdrop⟩
  simp only [Std.Array.from_val, hk] at htake hdrop hc0 hc1 hle hlt h64 hlen ⊢
  apply WP.spec_mono (tail_spec _ _ cn (bvs buffer.val) buffer1 cn1 done1
    (by simp only [bvs, List.length_map]; exact hlen.symm) (by omega)
    (Or.inl ⟨h64, hc0, hc1⟩) (by simpa [Std.Array.from_val, hk] using htake) hdrop)
  intro r hr
  simpa [Std.Array.from_val, hk] using hr

end rind.aarch64.neon

namespace rind.aarch64

/-- ChaCha20 on any aarch64 CPU, at every length: RFC 8439's encryption of
the buffer under the key, the block counter, and the nonce, if the counter
covers it before it wraps; otherwise `WrongLength`, with the buffer
unchanged. -/
theorem chacha20_apply_keystream (h : RunsCipher) (k : mid.chacha20.ChaCha20)
    (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    k.apply_keystream nonce counter inout ⦃ r inout' =>
      if counter.val + (inout.length + 63) / 64 ≤ 2 ^ 32 then
        r = .Ok () ∧
          bvs inout'.val = chacha20.encrypt (bvs k.key.val) counter.bv (bvs nonce.val) (bvs inout.val)
      else r = .Err .WrongLength ∧ inout' = inout ⦄ :=
  let ⟨he, hu, s, hs⟩ := h
  apply_keystream_spec he hu s hs k neon.contract nonce counter inout

end rind.aarch64
