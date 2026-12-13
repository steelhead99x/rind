module
public import Rind.X86_64.Sha
public import Rind.X86_64.DigestDispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# MD5, from the digest API to RFC 1321

Every target runs the portable Rust, `low::generic::md5` under `mid::md5`, so
the translation reaches all of MD5 and this file proves it against RFC 1321,
`rind.spec.md5.hash`: the block function computes RFC 1321's compression of
each whole block, `md5_compress_blocks_spec`, the context pads and encodes as RFC
1321 does, and the digest API returns that hash, `md5_digest_api_spec` and
`md5_context_spec`, for a message of any length: RFC 1321 keeps the length's
low 64 bits, as rind's wrapping count does. `admin/prove` writes each other
target's proof from this file by renaming the target.
-/

namespace rind.x86_64.md5_blocks

/-! ## One block -/

theorem rotl_bv (x s : U32) : (core.num.U32.rotate_left x s).bv = x.bv.rotateLeft s.val := rfl

/-- RFC 1321's `F`, as `f` computes it in three operations. -/
theorem F_eq (b c d : BitVec 32) : d ^^^ (b &&& (c ^^^ d)) = md5.F b c d := by
  unfold md5.F; ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases b[i] <;> cases c[i] <;> cases d[i] <;> rfl

/-- RFC 1321's `G`, as `g` adds its two halves, which share no bit. -/
theorem G_eq (y b c d : BitVec 32) : y + (c &&& ~~~d) + (b &&& d) = y + md5.G b c d := by
  have h0 : (c &&& ~~~d) &&& (b &&& d) = 0#32 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
    cases b[i] <;> cases c[i] <;> cases d[i] <;> rfl
  rw [BitVec.add_assoc, BitVec.add_eq_or_of_and_eq_zero _ _ h0]
  congr 1; unfold md5.G; ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases b[i] <;> cases c[i] <;> cases d[i] <;> rfl

theorem H_eq (b c d : BitVec 32) : b ^^^ (c ^^^ d) = md5.H b c d := by
  unfold md5.H; rw [BitVec.xor_assoc]

/-- Operation `t`, given the buffer after operations `0` to `t - 1`, as `abcd`,
in the order the Rust adds. -/
theorem op_spec (X H : List (BitVec 32)) (t j : Nat) (a b c d x k r : BitVec 32) (s : Nat)
    (hs : [a, b, c, d] = (List.range t).foldl (md5.op X) H)
    (hj : (md5.ops[t]!).1 = j) (hx : x = X[j]!) (hk : k = md5.T[t]!) (hsh : s = (md5.ops[t]!).2)
    (hr : r = (a + x + k + md5.fn t b c d).rotateLeft s + b) :
    [d, r, b, c] = (List.range (t + 1)).foldl (md5.op X) H := by
  rw [List.range_succ, List.foldl_append, ← hs, hr, hx, hk, hsh, ← hj]
  simp only [List.foldl_cons, List.foldl_nil, md5.op, List.getElem!_cons_succ,
    List.getElem!_cons_zero, List.cons.injEq, and_true, true_and]
  ac_rfl

theorem f_spec (X H : List (BitVec 32)) (t j : Nat) (hfn : md5.fn t = md5.F) (a b c d x k s : U32)
    (hs : [a.bv, b.bv, c.bv, d.bv] = (List.range t).foldl (md5.op X) H)
    (hj : (md5.ops[t]!).1 = j) (hx : x.bv = X[j]!) (hk : k.bv = md5.T[t]!)
    (hsh : s.val = (md5.ops[t]!).2) :
    low.generic.md5.f a b c d x k s ⦃ r =>
      [d.bv, r.bv, b.bv, c.bv] = (List.range (t + 1)).foldl (md5.op X) H ⦄ := by
  unfold low.generic.md5.f
  simp only [lift, bind_ok, low.generic.hide.hide, rind.hide, WP.spec_ok]
  refine op_spec X H t j a.bv b.bv c.bv d.bv x.bv k.bv _ s.val hs hj hx hk hsh ?_
  rw [hfn, ← F_eq]
  rfl

theorem g_spec (X H : List (BitVec 32)) (t j : Nat) (hfn : md5.fn t = md5.G) (a b c d x k s : U32)
    (hs : [a.bv, b.bv, c.bv, d.bv] = (List.range t).foldl (md5.op X) H)
    (hj : (md5.ops[t]!).1 = j) (hx : x.bv = X[j]!) (hk : k.bv = md5.T[t]!)
    (hsh : s.val = (md5.ops[t]!).2) :
    low.generic.md5.g a b c d x k s ⦃ r =>
      [d.bv, r.bv, b.bv, c.bv] = (List.range (t + 1)).foldl (md5.op X) H ⦄ := by
  unfold low.generic.md5.g
  simp only [lift, bind_ok, low.generic.hide.hide, rind.hide, WP.spec_ok]
  refine op_spec X H t j a.bv b.bv c.bv d.bv x.bv k.bv _ s.val hs hj hx hk hsh ?_
  rw [hfn, ← G_eq]
  rfl

theorem h_spec (X H : List (BitVec 32)) (t j : Nat) (hfn : md5.fn t = md5.H) (a b c d x k s : U32)
    (hs : [a.bv, b.bv, c.bv, d.bv] = (List.range t).foldl (md5.op X) H)
    (hj : (md5.ops[t]!).1 = j) (hx : x.bv = X[j]!) (hk : k.bv = md5.T[t]!)
    (hsh : s.val = (md5.ops[t]!).2) :
    low.generic.md5.h a b c d x k s ⦃ r =>
      [d.bv, r.bv, b.bv, c.bv] = (List.range (t + 1)).foldl (md5.op X) H ⦄ := by
  unfold low.generic.md5.h
  simp only [lift, bind_ok, low.generic.hide.hide, rind.hide, WP.spec_ok]
  refine op_spec X H t j a.bv b.bv c.bv d.bv x.bv k.bv _ s.val hs hj hx hk hsh ?_
  rw [hfn, ← H_eq]
  rfl

theorem i_spec (X H : List (BitVec 32)) (t j : Nat) (hfn : md5.fn t = md5.I) (a b c d x k s : U32)
    (hs : [a.bv, b.bv, c.bv, d.bv] = (List.range t).foldl (md5.op X) H)
    (hj : (md5.ops[t]!).1 = j) (hx : x.bv = X[j]!) (hk : k.bv = md5.T[t]!)
    (hsh : s.val = (md5.ops[t]!).2) :
    low.generic.md5.i a b c d x k s ⦃ r =>
      [d.bv, r.bv, b.bv, c.bv] = (List.range (t + 1)).foldl (md5.op X) H ⦄ := by
  unfold low.generic.md5.i
  simp only [lift, bind_ok, low.generic.hide.hide, rind.hide, WP.spec_ok]
  refine op_spec X H t j a.bv b.bv c.bv d.bv x.bv k.bv _ s.val hs hj hx hk hsh ?_
  rw [hfn, md5.I]
  rfl

/-- The block's word `m`, RFC 1321 section 2: its bytes, low-order first. -/
theorem words_get (b : List U8) (hb : b.length = 64) (m : Nat) (hm : m < 16) :
    (md5.words (bv b))[m]! =
      BitVec.fromLEBytes [b[4 * m]!.bv, b[4 * m + 1]!.bv, b[4 * m + 2]!.bv, b[4 * m + 3]!.bv] := by
  have hg : ∀ n < 64, (bv b)[n]! = b[n]!.bv := fun n hn => by
    rw [getElem!_pos _ n (by simp [bv_length]; omega), getElem!_pos _ n (by omega)]
    simp [bv]
  rw [md5.words, getElem!_pos _ m (by simp [bv_length, hb]; omega), List.getElem_map,
    List.getElem_range, hg _ (by omega), hg _ (by omega), hg _ (by omega), hg _ (by omega)]

/-- Loads the block's words `iter.start` to 15 into `x`, which holds the earlier ones. -/
theorem load_spec (block : Std.Array U8 64#usize) (iter : core.ops.range.Range Usize)
    (x : Std.Array U32 16#usize) (hs : iter.start.val ≤ 16) (he : iter.end.val = 16)
    (hx : ∀ m < iter.start.val, x.val[m]!.bv = (md5.words (bv block.val))[m]!) :
    low.generic.md5.md5_compress_block_loop iter block x ⦃ r =>
      ∀ m < 16, r.val[m]!.bv = (md5.words (bv block.val))[m]! ⦄ := by
  unfold low.generic.md5.md5_compress_block_loop
  apply loop.spec_decr_nat (fun p => 16 - p.1.start.val)
    (fun p => p.1.start.val ≤ 16 ∧ p.1.end.val = 16 ∧
      ∀ m < p.1.start.val, p.2.val[m]!.bv = (md5.words (bv block.val))[m]!)
  · rintro ⟨it, y⟩ ⟨hs, he, hy⟩
    simp only at hs he hy ⊢
    unfold low.generic.md5.md5_compress_block_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step*
      refine ⟨by omega, by rw [hen]; exact he, ?_, by omega⟩
      intro m hm
      rw [a_post, Array.set_val_eq]
      by_cases h : m = it.start.val
      · subst h
        have hbl : block.val.length = 64 := by simp
        have g : ∀ (n : Nat) (u : U8) (k : Usize) (hk : k.val < block.val.length)
            (hu : u = block.val[k.val]) (hn : k.val = n), block.val[n]! = u := by
          intro n u k hk hu hn; subst hn; rw [hu, getElem!_pos]
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, i8_post,
          words_get _ hbl _ (by omega),
          g _ i1 i (by omega) i1_post (by omega), g _ i3 i2 (by omega) i3_post (by omega),
          g _ i5 i4 (by omega) i5_post (by omega), g _ i7 i6 (by omega) i7_post (by omega)]
        rfl
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by omega),
          ← getElem!_pos _ _ (by simp; omega)]
        exact hy m (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      intro m hm; exact hy m (by omega)
  · exact ⟨hs, he, hx⟩

theorem word (X : List (BitVec 32)) (x : Std.Array U32 16#usize)
    (hx : ∀ m < 16, x.val[m]!.bv = X[m]!) (j : Nat) (hj : j < 16) (w : U32) {h}
    (hw : w = x.val[j]'h) : w.bv = X[j]! := by
  rw [← hx j hj, hw, getElem!_pos]

theorem arr4 (st : Std.Array U32 4#usize) : ∃ s0 s1 s2 s3, st.val = [s0, s1, s2, s3] := by
  have h4 : st.val.length = 4 := by simp
  generalize st.val = l at h4 ⊢
  rcases l with _|⟨s0,_|⟨s1,_|⟨s2,_|⟨s3,_|⟨s4,l⟩⟩⟩⟩⟩ <;>
    first | exact ⟨_, _, _, _, rfl⟩ | simp at h4

set_option maxHeartbeats 1000000 in
/-- `md5_compress_block` computes RFC 1321's compression of the block. -/
theorem block_spec (state : Std.Array U32 4#usize) (block : Std.Array U8 64#usize) :
    low.generic.md5.md5_compress_block state block ⦃ r =>
      words r.val = md5.compress (words state.val) (bv block.val) ⦄ := by
  unfold low.generic.md5.md5_compress_block
  step with load_spec block { start := 0#usize, «end» := 16#usize } (Std.Array.repeat 16#usize 0#u32)
    (by simp) (by simp) (by simp) as ⟨x1, hx1⟩
  obtain ⟨s0, s1, s2, s3, hst⟩ := arr4 state
  set X := md5.words (bv block.val) with hX
  set H : List (BitVec 32) := [s0.bv, s1.bv, s2.bv, s3.bv]
  step as ⟨a, ra⟩
  step as ⟨b, rb⟩
  step as ⟨c, rc⟩
  step as ⟨d, rd⟩
  simp only [hst, List.getElem_cons_zero, List.getElem_cons_succ] at ra rb rc rd
  subst ra rb rc rd
  have hs0 : [a.bv, b.bv, c.bv, d.bv] = (List.range 0).foldl (md5.op X) H := rfl
  step as ⟨i, hi⟩
  have ei := word X x1 hx1 0 (by omega) i hi
  step with f_spec X H 0 0 rfl a b c d i 3614090360#u32 7#u32 hs0 rfl ei (by rfl) (by rfl) as ⟨a1, hs1⟩
  step as ⟨i1, hi1⟩
  have ei1 := word X x1 hx1 1 (by omega) i1 hi1
  step with f_spec X H 1 1 rfl d a1 b c i1 3905402710#u32 12#u32 hs1 rfl ei1 (by rfl) (by rfl) as ⟨d1, hs2⟩
  step as ⟨i2, hi2⟩
  have ei2 := word X x1 hx1 2 (by omega) i2 hi2
  step with f_spec X H 2 2 rfl c d1 a1 b i2 606105819#u32 17#u32 hs2 rfl ei2 (by rfl) (by rfl) as ⟨c1, hs3⟩
  step as ⟨i3, hi3⟩
  have ei3 := word X x1 hx1 3 (by omega) i3 hi3
  step with f_spec X H 3 3 rfl b c1 d1 a1 i3 3250441966#u32 22#u32 hs3 rfl ei3 (by rfl) (by rfl) as ⟨b1, hs4⟩
  step as ⟨i4, hi4⟩
  have ei4 := word X x1 hx1 4 (by omega) i4 hi4
  step with f_spec X H 4 4 rfl a1 b1 c1 d1 i4 4118548399#u32 7#u32 hs4 rfl ei4 (by rfl) (by rfl) as ⟨a2, hs5⟩
  step as ⟨i5, hi5⟩
  have ei5 := word X x1 hx1 5 (by omega) i5 hi5
  step with f_spec X H 5 5 rfl d1 a2 b1 c1 i5 1200080426#u32 12#u32 hs5 rfl ei5 (by rfl) (by rfl) as ⟨d2, hs6⟩
  step as ⟨i6, hi6⟩
  have ei6 := word X x1 hx1 6 (by omega) i6 hi6
  step with f_spec X H 6 6 rfl c1 d2 a2 b1 i6 2821735955#u32 17#u32 hs6 rfl ei6 (by rfl) (by rfl) as ⟨c2, hs7⟩
  step as ⟨i7, hi7⟩
  have ei7 := word X x1 hx1 7 (by omega) i7 hi7
  step with f_spec X H 7 7 rfl b1 c2 d2 a2 i7 4249261313#u32 22#u32 hs7 rfl ei7 (by rfl) (by rfl) as ⟨b2, hs8⟩
  step as ⟨i8, hi8⟩
  have ei8 := word X x1 hx1 8 (by omega) i8 hi8
  step with f_spec X H 8 8 rfl a2 b2 c2 d2 i8 1770035416#u32 7#u32 hs8 rfl ei8 (by rfl) (by rfl) as ⟨a3, hs9⟩
  step as ⟨i9, hi9⟩
  have ei9 := word X x1 hx1 9 (by omega) i9 hi9
  step with f_spec X H 9 9 rfl d2 a3 b2 c2 i9 2336552879#u32 12#u32 hs9 rfl ei9 (by rfl) (by rfl) as ⟨d3, hs10⟩
  step as ⟨i10, hi10⟩
  have ei10 := word X x1 hx1 10 (by omega) i10 hi10
  step with f_spec X H 10 10 rfl c2 d3 a3 b2 i10 4294925233#u32 17#u32 hs10 rfl ei10 (by rfl) (by rfl) as ⟨c3, hs11⟩
  step as ⟨i11, hi11⟩
  have ei11 := word X x1 hx1 11 (by omega) i11 hi11
  step with f_spec X H 11 11 rfl b2 c3 d3 a3 i11 2304563134#u32 22#u32 hs11 rfl ei11 (by rfl) (by rfl) as ⟨b3, hs12⟩
  step as ⟨i12, hi12⟩
  have ei12 := word X x1 hx1 12 (by omega) i12 hi12
  step with f_spec X H 12 12 rfl a3 b3 c3 d3 i12 1804603682#u32 7#u32 hs12 rfl ei12 (by rfl) (by rfl) as ⟨a4, hs13⟩
  step as ⟨i13, hi13⟩
  have ei13 := word X x1 hx1 13 (by omega) i13 hi13
  step with f_spec X H 13 13 rfl d3 a4 b3 c3 i13 4254626195#u32 12#u32 hs13 rfl ei13 (by rfl) (by rfl) as ⟨d4, hs14⟩
  step as ⟨i14, hi14⟩
  have ei14 := word X x1 hx1 14 (by omega) i14 hi14
  step with f_spec X H 14 14 rfl c3 d4 a4 b3 i14 2792965006#u32 17#u32 hs14 rfl ei14 (by rfl) (by rfl) as ⟨c4, hs15⟩
  step as ⟨i15, hi15⟩
  have ei15 := word X x1 hx1 15 (by omega) i15 hi15
  step with f_spec X H 15 15 rfl b3 c4 d4 a4 i15 1236535329#u32 22#u32 hs15 rfl ei15 (by rfl) (by rfl) as ⟨b4, hs16⟩
  step with g_spec X H 16 1 rfl a4 b4 c4 d4 i1 4129170786#u32 5#u32 hs16 rfl ei1 (by rfl) (by rfl) as ⟨a5, hs17⟩
  step with g_spec X H 17 6 rfl d4 a5 b4 c4 i6 3225465664#u32 9#u32 hs17 rfl ei6 (by rfl) (by rfl) as ⟨d5, hs18⟩
  step with g_spec X H 18 11 rfl c4 d5 a5 b4 i11 643717713#u32 14#u32 hs18 rfl ei11 (by rfl) (by rfl) as ⟨c5, hs19⟩
  step with g_spec X H 19 0 rfl b4 c5 d5 a5 i 3921069994#u32 20#u32 hs19 rfl ei (by rfl) (by rfl) as ⟨b5, hs20⟩
  step with g_spec X H 20 5 rfl a5 b5 c5 d5 i5 3593408605#u32 5#u32 hs20 rfl ei5 (by rfl) (by rfl) as ⟨a6, hs21⟩
  step with g_spec X H 21 10 rfl d5 a6 b5 c5 i10 38016083#u32 9#u32 hs21 rfl ei10 (by rfl) (by rfl) as ⟨d6, hs22⟩
  step with g_spec X H 22 15 rfl c5 d6 a6 b5 i15 3634488961#u32 14#u32 hs22 rfl ei15 (by rfl) (by rfl) as ⟨c6, hs23⟩
  step with g_spec X H 23 4 rfl b5 c6 d6 a6 i4 3889429448#u32 20#u32 hs23 rfl ei4 (by rfl) (by rfl) as ⟨b6, hs24⟩
  step with g_spec X H 24 9 rfl a6 b6 c6 d6 i9 568446438#u32 5#u32 hs24 rfl ei9 (by rfl) (by rfl) as ⟨a7, hs25⟩
  step with g_spec X H 25 14 rfl d6 a7 b6 c6 i14 3275163606#u32 9#u32 hs25 rfl ei14 (by rfl) (by rfl) as ⟨d7, hs26⟩
  step with g_spec X H 26 3 rfl c6 d7 a7 b6 i3 4107603335#u32 14#u32 hs26 rfl ei3 (by rfl) (by rfl) as ⟨c7, hs27⟩
  step with g_spec X H 27 8 rfl b6 c7 d7 a7 i8 1163531501#u32 20#u32 hs27 rfl ei8 (by rfl) (by rfl) as ⟨b7, hs28⟩
  step with g_spec X H 28 13 rfl a7 b7 c7 d7 i13 2850285829#u32 5#u32 hs28 rfl ei13 (by rfl) (by rfl) as ⟨a8, hs29⟩
  step with g_spec X H 29 2 rfl d7 a8 b7 c7 i2 4243563512#u32 9#u32 hs29 rfl ei2 (by rfl) (by rfl) as ⟨d8, hs30⟩
  step with g_spec X H 30 7 rfl c7 d8 a8 b7 i7 1735328473#u32 14#u32 hs30 rfl ei7 (by rfl) (by rfl) as ⟨c8, hs31⟩
  step with g_spec X H 31 12 rfl b7 c8 d8 a8 i12 2368359562#u32 20#u32 hs31 rfl ei12 (by rfl) (by rfl) as ⟨b8, hs32⟩
  step with h_spec X H 32 5 rfl a8 b8 c8 d8 i5 4294588738#u32 4#u32 hs32 rfl ei5 (by rfl) (by rfl) as ⟨a9, hs33⟩
  step with h_spec X H 33 8 rfl d8 a9 b8 c8 i8 2272392833#u32 11#u32 hs33 rfl ei8 (by rfl) (by rfl) as ⟨d9, hs34⟩
  step with h_spec X H 34 11 rfl c8 d9 a9 b8 i11 1839030562#u32 16#u32 hs34 rfl ei11 (by rfl) (by rfl) as ⟨c9, hs35⟩
  step with h_spec X H 35 14 rfl b8 c9 d9 a9 i14 4259657740#u32 23#u32 hs35 rfl ei14 (by rfl) (by rfl) as ⟨b9, hs36⟩
  step with h_spec X H 36 1 rfl a9 b9 c9 d9 i1 2763975236#u32 4#u32 hs36 rfl ei1 (by rfl) (by rfl) as ⟨a10, hs37⟩
  step with h_spec X H 37 4 rfl d9 a10 b9 c9 i4 1272893353#u32 11#u32 hs37 rfl ei4 (by rfl) (by rfl) as ⟨d10, hs38⟩
  step with h_spec X H 38 7 rfl c9 d10 a10 b9 i7 4139469664#u32 16#u32 hs38 rfl ei7 (by rfl) (by rfl) as ⟨c10, hs39⟩
  step with h_spec X H 39 10 rfl b9 c10 d10 a10 i10 3200236656#u32 23#u32 hs39 rfl ei10 (by rfl) (by rfl) as ⟨b10, hs40⟩
  step with h_spec X H 40 13 rfl a10 b10 c10 d10 i13 681279174#u32 4#u32 hs40 rfl ei13 (by rfl) (by rfl) as ⟨a11, hs41⟩
  step with h_spec X H 41 0 rfl d10 a11 b10 c10 i 3936430074#u32 11#u32 hs41 rfl ei (by rfl) (by rfl) as ⟨d11, hs42⟩
  step with h_spec X H 42 3 rfl c10 d11 a11 b10 i3 3572445317#u32 16#u32 hs42 rfl ei3 (by rfl) (by rfl) as ⟨c11, hs43⟩
  step with h_spec X H 43 6 rfl b10 c11 d11 a11 i6 76029189#u32 23#u32 hs43 rfl ei6 (by rfl) (by rfl) as ⟨b11, hs44⟩
  step with h_spec X H 44 9 rfl a11 b11 c11 d11 i9 3654602809#u32 4#u32 hs44 rfl ei9 (by rfl) (by rfl) as ⟨a12, hs45⟩
  step with h_spec X H 45 12 rfl d11 a12 b11 c11 i12 3873151461#u32 11#u32 hs45 rfl ei12 (by rfl) (by rfl) as ⟨d12, hs46⟩
  step with h_spec X H 46 15 rfl c11 d12 a12 b11 i15 530742520#u32 16#u32 hs46 rfl ei15 (by rfl) (by rfl) as ⟨c12, hs47⟩
  step with h_spec X H 47 2 rfl b11 c12 d12 a12 i2 3299628645#u32 23#u32 hs47 rfl ei2 (by rfl) (by rfl) as ⟨b12, hs48⟩
  step with i_spec X H 48 0 rfl a12 b12 c12 d12 i 4096336452#u32 6#u32 hs48 rfl ei (by rfl) (by rfl) as ⟨a13, hs49⟩
  step with i_spec X H 49 7 rfl d12 a13 b12 c12 i7 1126891415#u32 10#u32 hs49 rfl ei7 (by rfl) (by rfl) as ⟨d13, hs50⟩
  step with i_spec X H 50 14 rfl c12 d13 a13 b12 i14 2878612391#u32 15#u32 hs50 rfl ei14 (by rfl) (by rfl) as ⟨c13, hs51⟩
  step with i_spec X H 51 5 rfl b12 c13 d13 a13 i5 4237533241#u32 21#u32 hs51 rfl ei5 (by rfl) (by rfl) as ⟨b13, hs52⟩
  step with i_spec X H 52 12 rfl a13 b13 c13 d13 i12 1700485571#u32 6#u32 hs52 rfl ei12 (by rfl) (by rfl) as ⟨a14, hs53⟩
  step with i_spec X H 53 3 rfl d13 a14 b13 c13 i3 2399980690#u32 10#u32 hs53 rfl ei3 (by rfl) (by rfl) as ⟨d14, hs54⟩
  step with i_spec X H 54 10 rfl c13 d14 a14 b13 i10 4293915773#u32 15#u32 hs54 rfl ei10 (by rfl) (by rfl) as ⟨c14, hs55⟩
  step with i_spec X H 55 1 rfl b13 c14 d14 a14 i1 2240044497#u32 21#u32 hs55 rfl ei1 (by rfl) (by rfl) as ⟨b14, hs56⟩
  step with i_spec X H 56 8 rfl a14 b14 c14 d14 i8 1873313359#u32 6#u32 hs56 rfl ei8 (by rfl) (by rfl) as ⟨a15, hs57⟩
  step with i_spec X H 57 15 rfl d14 a15 b14 c14 i15 4264355552#u32 10#u32 hs57 rfl ei15 (by rfl) (by rfl) as ⟨d15, hs58⟩
  step with i_spec X H 58 6 rfl c14 d15 a15 b14 i6 2734768916#u32 15#u32 hs58 rfl ei6 (by rfl) (by rfl) as ⟨c15, hs59⟩
  step with i_spec X H 59 13 rfl b14 c15 d15 a15 i13 1309151649#u32 21#u32 hs59 rfl ei13 (by rfl) (by rfl) as ⟨b15, hs60⟩
  step with i_spec X H 60 4 rfl a15 b15 c15 d15 i4 4149444226#u32 6#u32 hs60 rfl ei4 (by rfl) (by rfl) as ⟨a16, hs61⟩
  step with i_spec X H 61 11 rfl d15 a16 b15 c15 i11 3174756917#u32 10#u32 hs61 rfl ei11 (by rfl) (by rfl) as ⟨d16, hs62⟩
  step with i_spec X H 62 2 rfl c15 d16 a16 b15 i2 718787259#u32 15#u32 hs62 rfl ei2 (by rfl) (by rfl) as ⟨c16, hs63⟩
  step with i_spec X H 63 9 rfl b15 c16 d16 a16 i9 3951481745#u32 21#u32 hs63 rfl ei9 (by rfl) (by rfl) as ⟨b16, hs64⟩
  step*
  have hw : words state.val = H := by simp [words, hst, H]
  rw [hw, md5.compress, ← hX, ← hs64]
  simp [r_post, state3_post, state2_post, state1_post, i22_post, i21_post, i20_post, i19_post,
    i18_post, i17_post, i16_post, Array.set_val_eq, hst, words, H, BitVec.add_comm]

/-! ## Whole blocks -/

theorem blocks_single (b : List Byte) (hb : b.length = 64) : rind.spec.blocks 64 b = [b] := by
  rw [rind.spec.blocks, ite_eq_left ⟨by omega, by omega⟩, List.take_of_length_le (by omega),
    List.drop_of_length_le (by omega)]
  unfold rind.spec.blocks; simp

theorem bv_append (x y : List U8) : bv (x ++ y) = bv x ++ bv y := List.map_append

theorem slice_next_lt {T : Type} (s : Slice T) (i : Nat) (h : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some s.val[i], ⟨s, i + 1⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_left (by simpa [Slice.len, Slice.length] using h)]
  rfl

theorem slice_next_ge {T : Type} (s : Slice T) (i : Nat) (h : ¬ i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_right (by simpa [Slice.len, Slice.length] using h)]

/-- The loop over `as_chunks`'s blocks `cs` of `bs`, from block `it.i`. -/
theorem chunks_loop_spec (bs : Slice U8) (cs : Slice (Std.Array U8 64#usize))
    (hcl : cs.val.length = bs.length / 64)
    (hc : ∀ i (h : i < cs.val.length), (cs.val[i]).val = (bs.val.drop (i * 64)).take 64)
    (H0 : List (BitVec 32)) (it : core.slice.iter.Iter (Std.Array U8 64#usize))
    (st : Std.Array U32 4#usize) (hit : it.slice = cs) (hi : it.i ≤ cs.val.length)
    (hs : words st.val = (rind.spec.blocks 64 (bv (bs.val.take (it.i * 64)))).foldl md5.compress H0) :
    low.generic.md5.md5_compress_chunks_loop it st ⦃ r =>
      words r.val =
        (rind.spec.blocks 64 (bv (bs.val.take (cs.val.length * 64)))).foldl md5.compress H0 ⦄ := by
  unfold low.generic.md5.md5_compress_chunks_loop
  apply loop.spec_decr_nat (fun p => cs.val.length - p.1.i)
    (fun p => p.1.slice = cs ∧ p.1.i ≤ cs.val.length ∧
      words p.2.val = (rind.spec.blocks 64 (bv (bs.val.take (p.1.i * 64)))).foldl md5.compress H0)
  · rintro ⟨⟨sl, i⟩, st⟩ ⟨hsl, hi, hs⟩
    simp only at hsl hi hs ⊢
    subst hsl
    unfold low.generic.md5.md5_compress_chunks_loop.body
    by_cases hlt : i < sl.val.length
    · rw [slice_next_lt sl i hlt]
      simp only [bind_ok]
      step with block_spec st sl.val[i] as ⟨st', hst'⟩
      have hlen : i * 64 + 64 ≤ bs.length := by
        have := Nat.div_mul_le_self bs.length 64
        have : (i + 1) * 64 ≤ bs.length / 64 * 64 := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at this; omega
      refine ⟨by omega, ?_, by omega⟩
      have htake : (bv (bs.val.take (i * 64))).length % 64 = 0 := by
        rw [bv_length, List.length_take]
        simp only [Slice.length] at hlen
        rw [Nat.min_eq_left (by omega)]; simp
      have hblk : (bv ((bs.val.drop (i * 64)).take 64)).length = 64 := by
        rw [bv_length, List.length_take, List.length_drop]
        simp only [Slice.length] at hlen
        omega
      rw [hst', hs, hc i hlt, Nat.add_mul, Nat.one_mul, List.take_add, bv_append,
        blocks_append (by omega) _ _ htake, blocks_single _ hblk, List.foldl_append]
      rfl
    · rw [slice_next_ge sl i hlt]
      step*
  · exact ⟨hit, hi, hs⟩

end rind.x86_64.md5_blocks

namespace rind.x86_64
open md5_blocks

/-- `low::generic::md5`'s block function computes RFC 1321's compression of
each whole block in turn. -/
theorem md5_compress_blocks_spec :
    Compresses md5.compress low.generic.md5.md5_compress_blocks := by
  intro h0 bs hl
  have hlen : bs.len.val = bs.length := by simp [Slice.len, Slice.length]
  simp only [Slice.length] at hl hlen
  unfold low.generic.md5.md5_compress_blocks low.generic.md5.md5_compress_chunks
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, hlen, massert,
    core.slice.Slice.as_chunks, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  simp [hl]
  apply WP.spec_mono (chunks_loop_spec bs _ ?_ ?_ (words h0.val) _ h0 rfl (by simp) ?_)
  · intro r hr
    rw [hr, List.take_of_length_le (by simp; omega)]
  · simp [Slice.length]
  · intro i hi
    simp
  · simp [bv, blocks_nil]

/-! ## The digest's encoding -/

/-- The bytes `u32::to_le_bytes` writes. -/
def leBytes32 (w : U32) : List U8 := w.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)

theorem md5_digest_loop_spec
    (it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.U32))
    (r : Std.Array U8 16#usize) (V : List U32) (hVl : V.length = 4)
    (hV : it.iter.slice.val = V) (hi : it.iter.i = it.count.val) (hk : it.count.val ≤ 4)
    (hr : r.val.take (4 * it.count.val) = (V.take it.count.val).flatMap leBytes32) :
    mid.md5.digest_loop it r ⦃ r' => r'.val = V.flatMap leBytes32 ⦄ := by
  unfold mid.md5.digest_loop
  apply loop.spec_decr_nat (fun x => 4 - x.1.count.val)
    (fun x => x.1.iter.slice.val = V ∧ x.1.iter.i = x.1.count.val ∧ x.1.count.val ≤ 4 ∧
      x.2.val.take (4 * x.1.count.val) = (V.take x.1.count.val).flatMap leBytes32)
  · rintro ⟨it, r⟩ ⟨hV, hi, hk, hr⟩
    simp only at hV hi hk hr ⊢
    unfold mid.md5.digest_loop.body
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,
      core.slice.iter.IteratorSliceIter.next]
    have hsl : it.iter.slice.len.val = 4 := by simp [Slice.len, hV, hVl]
    split
    · rename_i hlt
      have hk4 : it.count.val < 4 := by omega
      step*
      · rw [s_post1, s1_post]
        simp [i3_post, i2_post, i1_post, Slice.length]
        omega
      · have ha8 : (a.val).length = 4 := a.property
        have hw : it.iter.slice[it.iter.i] = V[it.count.val] := by
          subst hV
          show it.iter.slice.val[it.iter.i]'(by simp [Slice.len] at hlt; omega) = _
          simp only [hi]
        refine ⟨hV, by omega, by omega, ?_, by omega⟩
        rw [s_post2, s2_post, s1_post]
        have hr16 : (r.val).length = 16 := r.property
        have := take_setSlice! r.val a.val (i1.val) (by rw [ha8, i1_post]; omega)
        simp only [Array.val_to_slice, ha8] at this ⊢
        rw [show 4 * x.val = i1.val + 4 by rw [x_post, i1_post]; ring, this, i1_post,
          show it.count.val * 4 = 4 * it.count.val by ring, hr, x_post, List.take_add_one,
          List.flatMap_append, List.getElem?_eq_getElem (by omega)]
        simp [a_post, hw, leBytes32]
    · rename_i hlt
      have hk4 : it.count.val = 4 := by omega
      have hr16 : (r.val).length = 16 := r.property
      rw [hk4, List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hr
      simpa [WP.spec_ok] using hr
  · exact ⟨hV, hi, hk, hr⟩

theorem bv_flatMap_leBytes (V : List U32) :
    bv (V.flatMap leBytes32) = (words V).flatMap BitVec.toLEBytes := by
  induction V with
  | nil => rfl
  | cons w V ih =>
    simp only [List.flatMap_cons, bv, List.map_append, words, List.map_cons] at ih ⊢
    rw [ih]
    simp [leBytes32, List.map_map, Function.comp_def]

/-- The digest is the buffer's words, low-order byte first, RFC 1321 section 3.5. -/
theorem md5_encode_spec (h : Std.Array U32 4#usize) :
    mid.md5.digest h ⦃ r => bv r.val = (words h.val).flatMap BitVec.toLEBytes ⦄ := by
  unfold mid.md5.digest
  simp only [core.slice.Slice.iter]
  step*
  have hv : (h.val).length = 4 := h.property
  apply WP.spec_mono (md5_digest_loop_spec iter _ h.val hv ?_ ?_ ?_ ?_)
  · intro r hr
    rw [hr, bv_flatMap_leBytes]
  all_goals simp [iter_post, iter_post1, s_post, Array.val_to_slice]

/-! ## `mid::md5::Md5State` -/

/-- What MD5's proofs assume of the code they cannot see: the entry checks
pass. Neither reads an input. -/
def RunsMd5 : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok ()

/-- An MD5 state that has absorbed `P`, a whole number of blocks, counting
them modulo 2^64. -/
def Md5Absorbed (P : List U8) (s : mid.md5.Md5State) : Prop :=
  Absorbed md5.compress md5.H0 P s.h ∧ s.nblocks.val = P.length / 64 % 2 ^ 64

/-- Rust's padding of `m` after the whole blocks `P`, closed by `bits` as
`u64::to_le_bytes` writes it, is RFC 1321's of `P ++ m`. -/
theorem md5_pad_bv (P m : List U8) (bits : U64) (hP : P.length % 64 = 0)
    (hb : bits.val = 8 * (P.length + m.length) % 2 ^ 64) :
    bv (P ++ m ++ [128#u8] ++ List.replicate (padZeros 64 8 m.length) 0#u8 ++
      bits.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) = md5.pad (bv (P ++ m)) := by
  have hz : padZeros 64 8 m.length = (64 - ((bv (P ++ m)).length + 9) % 64) % 64 := by
    have := padZeros_sub (N := 64) (L := 8) (n := P.length + m.length) (start := P.length) hP
      (by omega)
    rw [show P.length + m.length - P.length = m.length by omega] at this
    rw [this]
    simp [padZeros, bv]
  have hbits : bits.bv = BitVec.ofNat 64 (8 * (bv (P ++ m)).length) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, bv, List.length_map, List.length_append]
    rw [← hb]
    rfl
  rw [md5.pad, hz, hbits]
  simp [bv, List.map_map, Function.comp_def]

theorem md5_finish_with_spec (hr : RunsMd5) (P : List U8) (s : mid.md5.Md5State)
    (message : Slice U8) (hs : Md5Absorbed P s) :
    mid.md5.Md5State.finish_with s message ⦃ r =>
      bv r.val = md5.hash (bv (P ++ message.val)) ⦄ := by
  obtain ⟨⟨hh, hP⟩, hn⟩ := hs
  have hml : message.len.val = message.length := by simp [Slice.len, Slice.length]
  unfold mid.md5.Md5State.finish_with
  step*
  have hbits : bits.val = 8 * (P.length + message.length) % 2 ^ 64 := by
    simp only [bits_post, i_post, i3_post, i2_post, core.num.U64.wrapping_add_val_eq,
      core.num.U64.wrapping_mul_val_eq, UScalar.cast_val_eq, hn, hml, UScalar.size,
      UScalarTy.U64_numBits_eq]
    simp only [Slice.length] at hP ⊢
    simp
    omega
  rw [hr.2, bind_ok]
  step with split_tail_spec (N := 64#usize) (L := 8#usize) message (by simp) (by scalar_tac) (by simp) as
    ⟨blks, rest, hb1, hb2, hb3, hb4⟩
  step with md5_compress_blocks_spec s.h blks hb1 as ⟨h, hh1⟩
  step as ⟨a1, ha1⟩
  step with pad_spec (N := 64#usize) rest a1 (by simp) (by scalar_tac) (by simp) hb3 as ⟨sp, _, hsp⟩
  have hspl : sp.length % 64 = 0 := by
    have := pad_mod (N := 64) (L := 8) rest.length (by decide)
    simp only [Slice.length] at this hsp ⊢
    rw [hsp]
    simp
    omega
  step with md5_compress_blocks_spec h sp hspl as ⟨h1, hh2⟩
  step with md5_encode_spec h1 as ⟨r, hrr⟩
  have hPl : (bv P).length % 64 = 0 := by rw [bv_length]; exact hP
  have hPbl : (bv P ++ bv blks.val).length % 64 = 0 := by
    simp only [Slice.length] at hb1
    rw [List.length_append, bv_length, bv_length]; omega
  have hfold : words h1.val =
      (blocks 64 (bv P ++ bv blks.val ++ bv sp.val)).foldl md5.compress md5.H0 := by
    rw [hh2, hh1, hh, blocks_append (by decide) _ _ hPbl, blocks_append (by decide) _ _ hPl,
      List.foldl_append, List.foldl_append]
  have hcat : bv P ++ bv blks.val ++ bv sp.val =
      bv (P ++ message.val ++ [128#u8] ++ List.replicate (padZeros 64 8 message.length) 0#u8 ++
        bits.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8)) := by
    rw [hsp, ha1, ← hb2]
    simp only [Slice.length] at hb4 ⊢
    rw [hb4]
    simp [bv, List.append_assoc]
  rw [hrr, md5.hash, ← md5_pad_bv P message.val bits hP hbits, ← hcat, hfold]

theorem md5_update_blocks_spec (hr : RunsMd5) (P : List U8) (s : mid.md5.Md5State)
    (blk : Slice U8) (hs : Md5Absorbed P s) (hl : blk.length % 64 = 0) :
    mid.md5.Md5State.Insts.RindLowGenericBlockwiseUpdateBlocks.update_blocks s blk ⦃ s' =>
      Md5Absorbed (P ++ blk.val) s' ⦄ := by
  obtain ⟨hh, hn⟩ := hs
  have hbl : blk.len.val = blk.length := by simp [Slice.len, Slice.length]
  have h64 : mid.md5.Md5Context.BLOCK_SZ.val = 64 := by simp [mid.md5.Md5Context.BLOCK_SZ]
  obtain ⟨e, he⟩ := hr.1
  unfold mid.md5.Md5State.Insts.RindLowGenericBlockwiseUpdateBlocks.update_blocks
  step*
  · rename_i h0
    rw [b1_post] at h0
    have : blk.val = [] := List.eq_nil_of_length_eq_zero (by simpa [Slice.length] using h0)
    simp only [this, List.append_nil]
    exact ⟨hh, hn⟩
  · rw [he, bind_ok]
    step with md5_compress_blocks_spec s.h blk hl as ⟨a, ha⟩
    step*
    refine ⟨absorbed_append hh hl ha, ?_⟩
    have := hh.2
    simp only [i4_post, i3_post, i2_post, core.num.U64.wrapping_add_val_eq, UScalar.cast_val_eq,
      hn, hbl, h64, UScalar.size, UScalarTy.U64_numBits_eq, List.length_append, Nat.reducePow]
    simp only [Slice.length] at hl ⊢
    omega

theorem md5_new_spec : mid.md5.Md5State.new ⦃ s => Md5Absorbed [] s ⦄ := by
  unfold mid.md5.Md5State.new
  simp only [WP.spec_ok]
  refine ⟨⟨?_, by simp⟩, by simp⟩
  rw [bv, List.map_nil, blocks_nil, List.foldl_nil]
  simp [words, Std.Array.make, md5.H0]

/-! ## `mid::md5::Md5Context` -/

/-- An MD5 context that has been given `p`. -/
def Md5Ctx (p : List U8) (c : mid.md5.Md5Context) : Prop :=
  Buffered Md5Absorbed p c.blockwise c.state

theorem md5_ctx_new_spec : mid.md5.Md5Context.new ⦃ c => Md5Ctx [] c ⦄ := by
  unfold mid.md5.Md5Context.new
  step with md5_new_spec as ⟨s, hs⟩
  step with blockwise_new_spec as ⟨bw, hbw⟩
  exact ⟨by simp [hbw], [], hs, by simp [hbw]⟩

theorem md5_ctx_update_spec (hr : RunsMd5) (p : List U8) (c : mid.md5.Md5Context)
    (bytes : Slice U8) (hc : Md5Ctx p c) :
    mid.md5.Md5Context.update c bytes ⦃ c' => Md5Ctx (p ++ bytes.val) c' ⦄ := by
  unfold mid.md5.Md5Context.update
  step with update_spec (N := 64#usize)
    mid.md5.Md5State.Insts.RindLowGenericBlockwiseUpdateBlocks Md5Absorbed (p.length + bytes.length)
    (fun p s b hs hl _ => md5_update_blocks_spec hr p s b hs hl)
    p c.blockwise bytes c.state hc (by decide) le_rfl as ⟨bw, s', h⟩
  exact h

theorem md5_ctx_finish_spec (hr : RunsMd5) (p : List U8) (c : mid.md5.Md5Context)
    (hc : Md5Ctx p c) :
    mid.md5.Md5Context.finish c ⦃ r => bv r.val = md5.hash (bv p) ⦄ := by
  obtain ⟨hu, q, hq, hqp⟩ := hc
  unfold mid.md5.Md5Context.finish
  step with buffered_spec c.blockwise hu as ⟨m, hm⟩
  have := md5_finish_with_spec hr q c.state m hq
  rw [hm, hqp] at this
  exact this

/-! ## The digest API, `high::digest`, through the modelled dispatch -/

theorem md5_variant_new_spec :
    high.digest.Md5Context.Insts.RindHighDigestVariant.NEW ⦃ c => Md5Ctx [] c ⦄ := by
  unfold high.digest.Md5Context.Insts.RindHighDigestVariant.NEW
  step with md5_ctx_new_spec as ⟨c, hc⟩
  exact hc

/-- A digest of `b`, MD5's 16 bytes. -/
theorem md5_digest_new_spec (output : Std.Array U8 16#usize) :
    (do
      let algorithm ← high.digest.MD5
      high.digest.Digest.new algorithm (Array.to_slice output)) ⦃ d =>
      outLen d.algorithm = 16 ∧ digestBytes d = bv output.val ⦄ := by
  simp only [high.digest.MD5, bind_ok]
  apply WP.spec_mono (digest_new_spec _ (Array.to_slice output) (by simp [outLen, Slice.length]))
  rintro d ⟨hd1, hd2⟩
  exact ⟨by rw [hd1]; rfl, by rw [hd2, Array.val_to_slice]⟩

/-- MD5 in one call: `digest`'s bytes are RFC 1321's MD5 of `data`, for data
of any length. -/
theorem md5_digest_api_spec (hr : RunsMd5) (data : Slice U8) :
    high.digest.digest .MD5 data ⦃ d =>
      outLen d.algorithm = 16 ∧ digestBytes d = md5.hash (bv data.val) ⦄ := by
  have ⟨⟨e, he⟩, _⟩ := hr
  unfold high.digest.digest high.digest.Algorithm.hash
  rw [he, bind_ok]
  step with md5_new_spec as ⟨s, hs⟩
  step with md5_finish_with_spec hr [] s data hs as ⟨out, hout⟩
  apply WP.spec_mono (md5_digest_new_spec out)
  rintro d ⟨hd1, hd2⟩
  exact ⟨hd1, by rw [hd2, hout, List.nil_append]⟩

/-- A digest context's state, of MD5, that has been given `p`. -/
def Md5StateOf (p : List U8) : high.digest.State → Prop
  | .Fresh => p = []
  | .Md5 h => Md5Ctx p h.context
  | _ => False

/-- A digest context of MD5 that has been given `p`. -/
def Md5CtxOf (p : List U8) (c : high.digest.Context) : Prop :=
  c.algorithm = .MD5 ∧ Md5StateOf p c.state

/-- `Context::new`. -/
theorem md5_context_new_spec : high.digest.Context.new .MD5 ⦃ c => Md5CtxOf [] c ⦄ := by
  simp [high.digest.Context.new, Md5CtxOf, Md5StateOf, WP.spec_ok]

/-- `Context::update` adds `data` to what the context has been given, starting
the hash on the first. -/
theorem md5_context_update_spec (hr : RunsMd5) (p : List U8) (c : high.digest.Context)
    (hc : Md5CtxOf p c) (data : Slice U8) :
    high.digest.Context.update c data ⦃ c' => Md5CtxOf (p ++ data.val) c' ⦄ := by
  obtain ⟨a, s⟩ := c
  obtain ⟨rfl, hc⟩ := hc
  unfold high.digest.Context.update high.digest.State.update high.digest.Hashing.update
  rcases s with _ | h | h | h | h | h | h | h | h | h <;> simp only [Md5StateOf] at hc
  · subst hc
    simp only [high.digest.Algorithm.start, high.digest.Hashing.start]
    step with md5_variant_new_spec as ⟨c0, hc0⟩
    simp only [high.digest.Md5Context.Insts.RindHighDigestVariant.state,
      high.digest.Md5Context.Insts.RindHighDigestVariant.hashing,
      high.digest.Md5Context.Insts.RindHighHashHashContext.update, bind_ok]
    step with md5_ctx_update_spec hr [] c0 data hc0 as ⟨c', hc'⟩
    simpa [Md5CtxOf, Md5StateOf] using hc'
  · simp only [high.digest.Md5Context.Insts.RindHighHashHashContext.update]
    step with md5_ctx_update_spec hr p _ data hc as ⟨c', hc'⟩
    simpa [Md5CtxOf, Md5StateOf] using hc'

/-- `Context::finish` returns the digest of what the context has been given,
and leaves the context as `Context::new` makes it. -/
theorem md5_context_finish_spec (hr : RunsMd5) (p : List U8) (c : high.digest.Context)
    (hc : Md5CtxOf p c) :
    high.digest.Context.finish c ⦃ r =>
      outLen r.1.algorithm = 16 ∧ digestBytes r.1 = md5.hash (bv p) ∧ Md5CtxOf [] r.2 ⦄ := by
  obtain ⟨a, s⟩ := c
  obtain ⟨rfl, hc⟩ := hc
  rcases s with _ | h | h | h | h | h | h | h | h | h <;> simp only [Md5StateOf] at hc
  · subst hc
    apply high.digest.Context.finish_fresh
    apply WP.spec_mono (md5_digest_api_spec hr _)
    rintro d ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2, rfl, rfl⟩
  · have ⟨⟨e, he⟩, _⟩ := hr
    unfold high.digest.Context.finish high.digest.State.finish high.digest.Hashing.finish
    rw [he, bind_ok]
    simp only [high.digest.Md5Context.Insts.RindHighHashHashContext.finish, high.digest.MD5,
      bind_ok, lift]
    step with md5_ctx_finish_spec hr p _ hc as ⟨out, hout⟩
    step with digest_new_spec .MD5 (Array.to_slice out) (by simp [outLen, Slice.length]) as
      ⟨d, hd1, hd2⟩
    exact ⟨by rw [hd1]; rfl, by rw [hd2, Array.val_to_slice, hout], rfl, rfl⟩

/-- Updating a context with each chunk in turn gives it their concatenation. -/
theorem md5_context_updates_spec (hr : RunsMd5) (chunks : List (Slice U8))
    (c : high.digest.Context) (p : List U8) (hc : Md5CtxOf p c) :
    chunks.foldlM high.digest.Context.update c ⦃ c' =>
      Md5CtxOf (p ++ chunks.flatMap (·.val)) c' ⦄ := by
  induction chunks generalizing c p with
  | nil =>
    show (ok c : Result _) ⦃ c' => Md5CtxOf (p ++ []) c' ⦄
    simpa [WP.spec_ok] using hc
  | cons x xs ih =>
    simp only [List.foldlM_cons, List.flatMap_cons]
    step with md5_context_update_spec hr p c hc x as ⟨c', hc'⟩
    apply WP.spec_mono (ih c' _ hc')
    intro r hr
    simpa [List.append_assoc] using hr

/-- MD5 through a context: `Context::new`, an `update` with each of `chunks`
in turn, and `finish` return RFC 1321's MD5 of their concatenation, for a
message of any length, and leave the context fresh. -/
theorem md5_context_spec (hr : RunsMd5) (chunks : List (Slice U8)) :
    (do
      let c ← high.digest.Context.new .MD5
      let c ← chunks.foldlM high.digest.Context.update c
      high.digest.Context.finish c) ⦃ r =>
      outLen r.1.algorithm = 16 ∧ digestBytes r.1 = md5.hash (bv (chunks.flatMap (·.val))) ∧
        Md5CtxOf [] r.2 ⦄ := by
  step with md5_context_new_spec as ⟨c, hc⟩
  step with md5_context_updates_spec hr chunks c [] hc as ⟨c', hc'⟩
  simpa using md5_context_finish_spec hr _ c' hc'

end rind.x86_64
