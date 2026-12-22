module
public import Rind.Armv7.ChaCha20Cipher
public import Rind.Armv7.ChaCha20
public import Rind.Armv7.CtEqual
public import Rind.Armv7.HaclPoly1305
public import Rind.Armv7.Poly1305Mac
public import Rind.Armv7.ChaCha20Poly1305Api
public import Rind.Slice
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ChaCha20-Poly1305 on armv7, from the separate-pass glue to the AEAD API

`low::generic::chacha20poly1305` runs ChaCha20 through `low::arm::chacha20`,
whose state setup is HACL*'s `chacha20_init` and whose keystream is the
assembly `Rind.Armv7.ChaCha20Cipher` covers, and Poly1305 through
`low::arm::poly1305`, which picks the NEON code `Rind.Armv7.Poly1305Mac`
proves or, without NEON, HACL*'s streaming code `Rind.Armv7.HaclPoly1305`
proves. The theorems here compose them into RFC 8439's AEAD as `Rind.Spec`
transliterates it, then into the public `aead::Key` API for inputs that
`Rind.Armv7.ChaCha20Poly1305Api`'s `JointInputs` places in one 32-bit address
space. Beyond the entry guard and NEON detection returning, they rest on the
HOL Light theorems about both ChaCha20 routines and the NEON Poly1305 routines
that `Rind/Armv7/Axioms.lean` lists.
-/

namespace rind.armv7.chacha

/-! ## HACL*'s state setup, `low::arm::chacha20` -/

/-- Four bytes, as a list equal to them, read as a little-endian word. -/
theorem le32_cast (l : List U8) (x0 x1 x2 x3 : U8) (hl : l = [x0, x1, x2, x3]) {h} :
    (BitVec.fromLEBytes (l.map U8.bv)).cast h = chacha20.le32 x0.bv x1.bv x2.bv x3.bv := by
  subst hl; rfl

/-- `load32_le` reads the slice's first four bytes as a little-endian word. -/
theorem load32_le_spec (s : Slice U8) (h : 4 ≤ s.length) :
    libcrux_hacl_rs.lowstar.endianness.load32_le s ⦃ x =>
      x.bv = chacha20.le32 s.val[0]!.bv s.val[1]!.bv s.val[2]!.bv s.val[3]!.bv ⦄ := by
  unfold libcrux_hacl_rs.lowstar.endianness.load32_le
  step as ⟨t, ht, hl⟩
  step as ⟨r, hr⟩
  cases r with
  | Err e => simp only [Slice.length] at hr hl; simp at hr; omega
  | Ok a =>
    obtain ⟨ha, -⟩ := hr
    simp only [core.result.Result.unwrap, bind_ok, WP.spec_ok]
    have hs : 4 ≤ s.val.length := h
    obtain ⟨x0, x1, x2, x3, rest, hx⟩ : ∃ x0 x1 x2 x3 rest, s.val = x0 :: x1 :: x2 :: x3 :: rest := by
      match s.val, hs with
      | x0 :: x1 :: x2 :: x3 :: rest, _ => exact ⟨x0, x1, x2, x3, rest, rfl⟩
    have hav : a.val = [x0, x1, x2, x3] := by rw [ha, ht, hx]; rfl
    rw [hx]
    exact le32_cast a.val x0 x1 x2 x3 hav (h := by simp)

attribute [local step] load32_le_spec

/-- `split_at_mut`, renamed so that `step` uses `sam_spec` for it. -/
def sam {T : Type} (s : Slice T) (n : Usize) := core.slice.Slice.split_at_mut s n

/-- `split_at_mut` with its write-back's length and value stated without
preconditions, so `simp` can chase them through a chain of write-backs. -/
theorem sam_spec {T : Type} (s : Slice T) (n : Usize) (h : n ≤ s.length) :
    sam s n ⦃ (res : Slice T × Slice T) (back : (Slice T × Slice T) → Slice T) =>
      res.1.length = n.val ∧ res.2.length = s.length - n.val ∧
      res.1.val = s.val.take n.val ∧ res.2.val = s.val.drop n.val ∧
      (∀ p, (back p).length = s.length) ∧
      (∀ p, (back p).val = if p.1.length = n.val ∧ p.2.length = s.length - n.val
        then p.1.val ++ p.2.val else s.val) ⦄ := by
  unfold sam core.slice.Slice.split_at_mut
  simp only [h, ↓reduceDIte, WP.spec_ok]
  refine ⟨?_, ?_, ?_, ?_, fun p => ?_, fun p => ?_⟩
  · simp [Slice.length, List.splitAt_eq]; scalar_tac
  · simp [Slice.length, List.splitAt_eq]
  · simp [List.splitAt_eq]
  · simp [List.splitAt_eq]
  · dsimp only
    split
    · rename_i hc
      simp only [Slice.length, List.splitAt_eq] at hc ⊢
      simp [List.length_append]; scalar_tac
    · rfl
  · dsimp only
    split
    · rename_i hc
      simp only [Slice.length, List.splitAt_eq] at hc ⊢
      simp_all [List.length_take, List.length_drop]
    · rename_i hc
      simp only [Slice.length, List.splitAt_eq] at hc ⊢
      simp_all [List.length_take, List.length_drop]

attribute [local step] sam_spec

/-- `index_mut` from an index, renamed so that `step` uses `ism_spec` for it. -/
def ism {T : Type} (r : core.ops.range.RangeFrom Usize) (s : Slice T) :=
  core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut r s

/-- `index_mut` from an index, with its write-back's length. -/
theorem ism_spec {T : Type} (r : core.ops.range.RangeFrom Usize) (s : Slice T) (h : r.start ≤ s.length) :
    ism r s ⦃ (s1 : Slice T) (back : Slice T → Slice T) =>
      s1.val = s.val.drop r.start ∧ s1.length = s.length - r.start.val ∧
      (∀ s', (back s').length = s.length) ∧
      ∀ s', (back s').val = s.val.setSlice! r.start.val s'.val ⦄ := by
  unfold ism core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
  simp only [Slice.drop]
  split
  · simp [WP.spec_ok, Std.WP.uncurry', Slice.length, List.length_setSlice!]
  · scalar_tac

attribute [local step] ism_spec

/-- Writing a whole list over another of its length from index 0. -/
theorem setSlice0_eq {α : Type} (s s' : List α) (h : s'.length = s.length) : s.setSlice! 0 s' = s' := by
  rw [rind.spec.setSlice!_zero _ _ h.le, h, List.drop_length, List.append_nil]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- HACL*'s unrolled `chacha20_init` writes RFC 8439's constants, the key's
words, the counter, and the nonce's words. -/
theorem chacha20_init_spec (ctx : Slice U32) (k n : Slice U8) (ctr : U32)
    (hctx : ctx.length = 16) (hk : k.length = 32) (hn : n.length = 12) :
    low.arm.chacha20.chacha20_init ctx k n ctr ⦃ r => r.length = 16 ∧
      r.val.map (·.bv) = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++
        chacha20.words (k.val.map (·.bv)) ++ [ctr.bv] ++ chacha20.words (n.val.map (·.bv)) ⦄ := by
  unfold low.arm.chacha20.chacha20_init
  simp only [low.arm.chacha20.chacha20_init.i, low.arm.chacha20.chacha20_init.i_1,
    low.arm.chacha20.chacha20_init.i_2, low.arm.chacha20.chacha20_init.i_3,
    low.arm.chacha20.chacha20_init.i_4, low.arm.chacha20.chacha20_init.i_5,
    low.arm.chacha20.chacha20_init.i_6, low.arm.chacha20.chacha20_init.i_7,
    low.arm.chacha20.chacha20_init.i_8, low.arm.chacha20.chacha20_init.i_9,
    low.arm.chacha20.chacha20_init.i_10, low.arm.chacha20.chacha20_init.i_11,
    low.arm.chacha20.chacha20_init.i_12, low.arm.chacha20.chacha20_init.i_13,
    low.arm.chacha20.chacha20_init.i_14, lift, bind_ok]
  simp only [show ∀ (s : Slice U32) n, core.slice.Slice.split_at_mut s n = sam s n from fun _ _ => rfl,
    Slice.index_mut_SliceIndexRangeFromUsizeSliceInst,
    show ∀ r (s : Slice U32), core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut r s = ism r s
      from fun _ _ => rfl]
  step*
  all_goals try (simp only [Slice.set_length, hacl.cast_usize, core.num.U32.wrapping_mul_val_eq,
    UScalar.size, UScalarTy.numBits, Nat.sub_zero, UScalar.ofNatCore_val_eq, *]; scalar_tac)
  refine ⟨by simp only [Slice.set_length, hacl.cast_usize, *], ?_⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hcv⟩ :
      ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15,
        ctx.val = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] := by
    have hl : ctx.val.length = 16 := hctx
    match ctx.val, hl with
    | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15], _ =>
      exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20,
      k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, hkv⟩ :
      ∃ k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k20 k21 k22 k23 k24 k25 k26
        k27 k28 k29 k30 k31, k.val = [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15,
          k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31] := by
    have hl : k.val.length = 32 := hk
    match k.val, hl with
    | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21,
        k22, k23, k24, k25, k26, k27, k28, k29, k30, k31], _ =>
      exact ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20,
        k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, rfl⟩
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, hnv⟩ :
      ∃ m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11, n.val = [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11] := by
    have hl : n.val.length = 12 := hn
    match n.val, hl with
    | [m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11], _ =>
      exact ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, rfl⟩
  simp only [Slice.set_val_eq, hacl.cast_usize, Nat.sub_zero, UScalar.ofNatCore_val_eq, List.take_zero, List.drop_zero,
    List.nil_append, Slice.set_length, ↓reduceIte, and_self, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    setSlice0_eq, List.length_cons, List.length_nil, List.set_cons_zero, List.set_cons_succ, List.take_succ_cons,
    List.drop_succ_cons, *]
  simp [low.arm.chacha20.chacha20_constants, Std.Array.make, chacha20.words, List.range_succ]
  simp only [*, hacl.cast_usize, core.num.U32.wrapping_mul_val_eq, UScalar.size, UScalarTy.numBits,
    show (4#u32 : U32).val = 4 from rfl, Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod, Nat.reducePow,
    List.drop_zero, List.drop_succ_cons]
  simp

attribute [local step] chacha20_init_spec

/-- `u32::from_le_bytes` of four bytes is their little-endian word. -/
theorem from_le_bytes_le32 (a b c d : U8) {hl} :
    (core.num.U32.from_le_bytes (Std.Array.make 4#usize [a, b, c, d] hl)).bv =
      chacha20.le32 a.bv b.bv c.bv d.bv :=
  rfl

/-- `ChaCha20::new` lays out RFC 8439's state for the key and the 16-byte
counter and nonce, and records the NEON check's result. -/
theorem new_spec (key : Std.Array U8 32#usize) (cn : Std.Array U8 16#usize)
    {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o) :
    low.arm.chacha20.ChaCha20.new key cn ⦃ st => st.neon = o ∧
      st.ctx.val.map (·.bv) = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++
        chacha20.words (key.val.map (·.bv)) ++ chacha20.words (cn.val.map (·.bv)) ⦄ := by
  unfold low.arm.chacha20.ChaCha20.new
  simp only [lift, bind_ok, Array.to_slice_mut, ho]
  step*
  rw [Array.from_slice_val _ _ s3_post, s3_post1, Array.val_to_slice, s2_post, Array.val_to_slice,
    words_counter_nonce (cn.val.map (·.bv)) (by simp), ← List.map_drop]
  have e : ∀ i (h : i < cn.val.length), (cn.val.map (·.bv))[i]! = (cn.val[i]).bv := fun i h => by
    simp [List.getElem?_eq_getElem h]
  rw [from_le_bytes_le32, c0_post, c1_post, c2_post, c3_post, e 0 (by simp), e 1 (by simp), e 2 (by simp),
    e 3 (by simp)]
  simp only [List.append_assoc, List.singleton_append]

end rind.armv7.chacha

namespace rind.armv7.chacha20poly1305

/-! ## Poly1305 on either backend, `low::arm::poly1305` -/

/-- A Poly1305 handle that has absorbed `msg` under `key`, on either backend. -/
def PolyFor (key msg : List U8) : low.arm.poly1305.Poly1305 → Prop
  | .Neon s => poly1305.StateFor key msg s
  | .Portable h => hacl.HaclFor key msg h

/-- `Poly1305::new` starts an empty stream on the backend the NEON check picks. -/
theorem poly_new_spec (key : Std.Array U8 32#usize) {o : Option low.arm.cpu.HaveNeon}
    (ho : low.arm.cpu.HaveNeon.check = ok o) :
    low.arm.poly1305.Poly1305.new key ⦃ p => PolyFor key.val [] p ⦄ := by
  unfold low.arm.poly1305.Poly1305.new
  rw [ho, bind_ok]
  cases o with
  | none =>
    simp only
    step with hacl.new_spec key as ⟨h, hh⟩
    exact hh
  | some t =>
    simp only
    step with poly1305.new_state key t as ⟨s, hs⟩
    exact hs

/-- `Poly1305::add_bytes` absorbs a chunk while the stream stays within the
portable backend's 32-bit length limit. -/
theorem poly_add_bytes_spec (p : low.arm.poly1305.Poly1305) (bytes : Slice U8) (key msg : List U8)
    (hp : PolyFor key msg p) (hfit : msg.length + bytes.length ≤ U32.max) :
    p.add_bytes bytes ⦃ p' => PolyFor key (msg ++ bytes.val) p' ⦄ := by
  unfold low.arm.poly1305.Poly1305.add_bytes
  cases p with
  | Neon s =>
    simp only
    step with poly1305.update_spec key msg s bytes hp as ⟨s', hs'⟩
    exact hs'
  | Portable h =>
    simp only
    step with hacl.add_bytes_spec h bytes key msg hp hfit as ⟨h', hh'⟩
    exact hh'

/-- `Poly1305::finish` returns RFC 8439's tag over everything absorbed. -/
theorem poly_finish_spec (p : low.arm.poly1305.Poly1305) (key msg : List U8) (hp : PolyFor key msg p) :
    p.finish ⦃ tag => tag.val.map U8.bv = rind.spec.poly1305.mac (key.map U8.bv) (msg.map U8.bv) ⦄ := by
  unfold low.arm.poly1305.Poly1305.finish
  cases p with
  | Neon s => exact poly1305.finish_spec key msg s hp
  | Portable h => exact hacl.finish_spec h key msg hp

/-- The AEAD's padding call absorbs the zeros that fill `len` bytes to a
multiple of 16. -/
theorem pad_spec (p : low.arm.poly1305.Poly1305) (len : Usize) (key msg : List U8) (hp : PolyFor key msg p)
    (hfit : msg.length + (16 - len.val % 16) % 16 ≤ U32.max) :
    low.generic.chacha20poly1305.cipher.closure.Insts.CoreOpsFunctionFnPairMut4Poly1305UsizeTuple.call () (p, len)
      ⦃ p' => PolyFor key (msg ++ List.replicate ((16 - len.val % 16) % 16) 0#u8) p' ⦄ := by
  unfold low.generic.chacha20poly1305.cipher.closure.Insts.CoreOpsFunctionFnPairMut4Poly1305UsizeTuple.call
  step*
  have hl : s.length = (16 - len.val % 16) % 16 := by rw [s_post1, i2_post, i1_post, i_post]
  have hs : s.val = List.replicate ((16 - len.val % 16) % 16) 0#u8 := by
    rw [s_post, i2_post, i1_post, i_post, Array.val_to_slice, Std.Array.repeat_val, List.slice, List.drop_zero,
      Nat.sub_zero, List.take_replicate]
    congr 1
    simp only [show (16#usize : Usize).val = 16 from rfl]
    omega
  apply WP.spec_mono (poly_add_bytes_spec p s key msg hp (by rw [hl]; exact hfit))
  intro p' hp'
  rw [hs] at hp'
  exact hp'

/-- The state layout that `ChaCha20::new` writes determines the key, nonce,
and counter that `chacha.encrypt` reads. -/
theorem layout (st : Std.Array U32 16#usize) (K N : List (BitVec 8)) (c : BitVec 32) (hK : K.length = 32)
    (hN : N.length = 12)
    (h : st.val.map (·.bv) = [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ chacha20.words K ++ [c] ++
      chacha20.words N) :
    chacha.key st = K ∧ chacha.nonce st = N ∧ st.val[12]!.bv = c := by
  have hwK : (chacha20.words K).length = 8 := by simp [chacha20.words, hK]
  have hwN : (chacha20.words N).length = 3 := by simp [chacha20.words, hN]
  refine ⟨?_, ?_, ?_⟩
  · apply vg.wordBytes_of_words _ K 8 hK
    rw [List.map_take, List.map_drop, h]
    simp [List.drop_append, hwK]
  · apply vg.wordBytes_of_words _ N 3 hN
    rw [List.map_drop, h]
    simp [List.drop_append, hwK]
  · have hl : st.val.length = 16 := st.property
    have e : st.val[12]!.bv = (st.val.map (·.bv))[12]! := by
      simp
    rw [e, h]
    simp [hwK]

/-- Setting the counter word of that layout. -/
theorem layout_set (K N : List (BitVec 8)) (c x : BitVec 32) (hK : K.length = 32) :
    ([0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ chacha20.words K ++ [c] ++ chacha20.words N).set 12 x =
      [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ chacha20.words K ++ [x] ++ chacha20.words N := by
  have hwK : (chacha20.words K).length = 8 := by simp [chacha20.words, hK]
  simp [hwK]

/-- A `usize` length widened to `u64`, as the AEAD encodes it. -/
theorem cast_u64_bv (x : Usize) : (UScalar.cast .U64 x).bv = BitVec.ofNat 64 x.val := by
  apply BitVec.eq_of_toNat_eq
  rw [UScalar.bv_toNat, UScalar.cast_val_eq]
  simp [UScalarTy.numBits]

/-- `u64::to_le_bytes` of a widened length is its 64-bit little-endian encoding. -/
theorem le_bytes_len (x : Usize) :
    (core.num.U64.to_le_bytes (UScalar.cast .U64 x)).to_slice.val.map (·.bv) =
      (BitVec.ofNat 64 x.val).toLEBytes := by
  rw [Array.val_to_slice]
  simp [core.num.U64.to_le_bytes, List.map_map, Function.comp_def]

/-- The end of the AEAD: the ciphertext's padding, both lengths, and the tag. -/
theorem tail_spec (pk : List U8) (aad ct : Slice U8) (X : List U8) (p : low.arm.poly1305.Poly1305)
    (hp : PolyFor pk (aad.val ++ List.replicate ((16 - aad.length % 16) % 16) 0#u8 ++ X) p)
    (hX : X.length = ct.length)
    (hfit : (chacha20poly1305.macData (aad.val.map (·.bv)) (X.map (·.bv))).length ≤ U32.max) :
    (do
      let poly4 ←
        low.generic.chacha20poly1305.cipher.closure.Insts.CoreOpsFunctionFnPairMut4Poly1305UsizeTuple.call ()
          (p, ct.len)
      let poly5 ← poly4.add_bytes (core.num.U64.to_le_bytes (UScalar.cast UScalarTy.U64 aad.len)).to_slice
      let poly6 ← poly5.add_bytes (core.num.U64.to_le_bytes (UScalar.cast UScalarTy.U64 ct.len)).to_slice
      let a2 ← poly6.finish
      ok (a2, ct)) ⦃ r => r.2 = ct ∧
        r.1.val.map (·.bv) = poly1305.mac (pk.map (·.bv))
          (chacha20poly1305.macData (aad.val.map (·.bv)) (X.map (·.bv))) ⦄ := by
  have hl := hfit
  simp only [chacha20poly1305.macData, chacha20poly1305.pad16, List.length_append, List.length_replicate,
    BitVec.toLEBytes_length, List.length_map] at hl
  have hal : aad.len.val = aad.val.length := Slice.len_val aad
  have hcl : ct.len.val = ct.val.length := Slice.len_val ct
  have hX' : X.length = ct.val.length := hX
  have h8 : ∀ x : Usize, (core.num.U64.to_le_bytes (UScalar.cast .U64 x)).to_slice.val.length = 8 := by
    intro x; simp
  step with pad_spec p ct.len pk _ hp
    (by simp only [List.length_append, List.length_replicate, hcl, Slice.length, ← hX']; omega) as ⟨p4, hp4⟩
  step with poly_add_bytes_spec p4 (core.num.U64.to_le_bytes (UScalar.cast .U64 aad.len)).to_slice pk _ hp4
    (by simp only [List.length_append, List.length_replicate, hcl, Slice.length, h8, ← hX']; omega) as ⟨p5, hp5⟩
  step with poly_add_bytes_spec p5 (core.num.U64.to_le_bytes (UScalar.cast .U64 ct.len)).to_slice pk _ hp5
    (by simp only [List.length_append, List.length_replicate, hcl, Slice.length, h8, ← hX']; omega) as ⟨p6, hp6⟩
  step with poly_finish_spec p6 pk _ hp6
  rw [show (fun x : U8 => x.bv) = U8.bv from rfl, a2_post]
  congr 1
  simp only [List.map_append, List.map_replicate, chacha20poly1305.macData, chacha20poly1305.pad16,
    List.length_map, List.append_assoc]
  rw [show U8.bv = (fun x : U8 => x.bv) from rfl, le_bytes_len, le_bytes_len, hal, hcl, ← hX']
  simp [Slice.length]

/-- The RFC 8439 MAC input's length, from its two parts' lengths. -/
theorem macData_length (a c : List (BitVec 8)) :
    (chacha20poly1305.macData a c).length =
      a.length + (16 - a.length % 16) % 16 + c.length + (16 - c.length % 16) % 16 + 16 := by
  simp [chacha20poly1305.macData, chacha20poly1305.pad16]
  omega

set_option maxHeartbeats 1000000 in
theorem cipher_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    (isSeal : Bool) {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (hfit : MacFits aad inout) :
    low.generic.chacha20poly1305.cipher key nonce aad inout isSeal ⦃ r =>
      r.2.length = inout.length ∧
      r.2.val.map (·.bv) = chacha20.encrypt (key.val.map (·.bv)) 1 (nonce.val.map (·.bv))
        (inout.val.map (·.bv)) ∧
      r.1.val.map (·.bv) = poly1305.mac (chacha20poly1305.otk (key.val.map (·.bv)) (nonce.val.map (·.bv)))
        (chacha20poly1305.macData (aad.val.map (·.bv))
          ((if isSeal then r.2.val else inout.val).map (·.bv))) ⦄ := by
  have hfl : (chacha20poly1305.macData (aad.val.map (·.bv)) (inout.val.map (·.bv))).length ≤ U32.max := hfit
  rw [macData_length] at hfl
  simp only [List.length_map, U32.max_eq] at hfl
  have hK : (key.val.map (·.bv)).length = 32 := by simp
  have hN : (nonce.val.map (·.bv)).length = 12 := by simp
  unfold low.generic.chacha20poly1305.cipher
  simp only [lift, bind_ok, Array.to_slice_mut]
  step as ⟨s, back, hs, hsl, hback⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s nonce.to_slice (by rw [hsl]; simp [Slice.length])
    as ⟨s2, hs2⟩
  subst hs2
  have hcn : (back nonce.to_slice).val = [0#u8, 0#u8, 0#u8, 0#u8] ++ nonce.val := by
    rw [hback]
    simp [List.setSlice!, Array.repeat_val]
  have hw : chacha20.words ((back nonce.to_slice).val.map (·.bv)) = [0] ++ chacha20.words (nonce.val.map (·.bv)) := by
    rw [words_counter_nonce _ (by simp [hcn])]
    simp [hcn]
    rfl
  step with chacha.new_spec key (back nonce.to_slice) ho as ⟨ch, hchn, hch⟩
  rw [hw, ← List.append_assoc] at hch
  obtain ⟨hk0, hn0, hc0⟩ := layout ch.ctx _ _ 0 hK hN hch
  step with chacha.cipher_otk_spec ch hc0 as ⟨ch1, s4, hn1, hc1, hotk⟩
  rw [hch, layout_set _ _ _ _ hK] at hc1
  obtain ⟨hk1, hn1', hc1'⟩ := layout ch1.ctx _ _ 1 hK hN hc1
  rw [hk0, hn0] at hotk
  have hs4 : s4.val.length = 32 := by
    have := congrArg List.length hotk
    simpa [bvs, chacha20poly1305.otk, s2n.length_block _ _ _ hK hN] using this
  have hpk : ((Array.repeat 32#usize 0#u8).from_slice s4).val.map (·.bv) =
      chacha20poly1305.otk (key.val.map (·.bv)) (nonce.val.map (·.bv)) := by
    rw [Array.from_slice_val _ _ hs4]; exact hotk
  have hl : inout.length < 2 ^ 32 := by simp only [Slice.length]; omega
  step with poly_new_spec _ ho as ⟨p0, hp0⟩
  step with poly_add_bytes_spec p0 aad _ _ hp0 (by simp only [List.length_nil, Slice.length, U32.max_eq]; omega)
    as ⟨p1, hp1⟩
  rw [List.nil_append] at hp1
  step with pad_spec p1 aad.len _ _ hp1 (by simp only [Slice.len_val, Slice.length, U32.max_eq]; omega) as ⟨p2, hp2⟩
  rw [Slice.len_val] at hp2
  cases isSeal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step with poly_add_bytes_spec p2 inout _ _ hp2
      (by simp only [List.length_append, List.length_replicate, Slice.length, U32.max_eq]; omega) as ⟨p3, hp3⟩
    step with chacha.cipher_spec ch1 inout hl as ⟨r, _, hctl, hct, _⟩
    obtain ⟨_, ct⟩ := r
    refine WP.spec_bind (Pₘ := fun q => q = (ct, p3)) ((WP.spec_ok _).mpr rfl) ?_
    rintro _ rfl
    refine WP.spec_mono (tail_spec _ aad ct inout.val p3 hp3 hctl.symm hfit) ?_
    rintro ⟨tag, out⟩ ⟨hout, htag⟩
    subst hout
    refine ⟨hctl, ?_, ?_⟩
    · rw [show out.val.map (·.bv) = bvs out.val from rfl, hct, chacha.encrypt, hk1, hn1', hc1']; rfl
    · rw [htag, hpk]
  · simp only [↓reduceIte]
    step with chacha.cipher_spec ch1 inout hl as ⟨r, _, hctl, hct, _⟩
    obtain ⟨_, ct⟩ := r
    have hctl' : ct.val.length = inout.val.length := hctl
    step with poly_add_bytes_spec p2 ct _ _ hp2
      (by simp only [List.length_append, List.length_replicate, Slice.length, U32.max_eq]; omega) as ⟨p3, hp3⟩
    apply WP.spec_mono (tail_spec _ aad ct ct.val p3 hp3 rfl (by
      rw [macData_length]; simp only [List.length_map, U32.max_eq]; omega))
    rintro ⟨tag, out⟩ ⟨hout, htag⟩
    subst hout
    refine ⟨hctl, ?_, ?_⟩
    · rw [show out.val.map (·.bv) = bvs out.val from rfl, hct, chacha.encrypt, hk1, hn1', hc1']; rfl
    · rw [htag, hpk]

/-- `low::generic::chacha20poly1305::seal` is RFC 8439's AEAD encryption. -/
theorem seal_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8)
    {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (hfit : MacFits aad inout) :
    low.generic.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.generic.chacha20poly1305.seal
  apply WP.spec_mono (cipher_spec key nonce aad inout true ho hfit)
  rintro ⟨tag, ct⟩ ⟨hl, hct, htag⟩
  refine ⟨hl, ?_⟩
  simp only [↓reduceIte] at htag
  simp only [bvs, chacha20poly1305.seal]
  rw [htag, hct]

/-- `low::generic::chacha20poly1305::open` is RFC 8439's AEAD decryption, with
the tag compared in constant time. -/
theorem open_spec (hheld : low.entry.Entry.assert_held = ok ()) (key : Std.Array U8 32#usize)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (hfit : MacFits aad inout) :
    low.generic.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let out := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.2.length = inout.length ∧ r.1 = out.2 ∧ bvs r.2.val = out.1 ⦄ := by
  unfold low.generic.chacha20poly1305.open
  refine WP.spec_bind (cipher_spec key nonce aad inout false ho hfit) ?_
  rintro ⟨a, pt⟩ ⟨hl, hpt, htag⟩
  refine WP.spec_bind (Pₘ := fun s => s = a.to_slice) ((WP.spec_ok _).mpr rfl) ?_
  rintro _ rfl
  refine WP.spec_bind (Pₘ := fun s => s = tag.to_slice) ((WP.spec_ok _).mpr rfl) ?_
  rintro _ rfl
  refine WP.spec_bind (ct_equal_spec hheld _ _ ?_) ?_
  · simp
  rintro b rfl
  refine (WP.spec_ok _).mpr ⟨hl, ?_, hpt⟩
  rw [ite_eq_right Bool.false_ne_true] at htag
  simp only [chacha20poly1305.open, Array.val_to_slice]
  rw [show bvs key.val = key.val.map (·.bv) from rfl, show bvs nonce.val = nonce.val.map (·.bv) from rfl,
    show bvs aad.val = aad.val.map (·.bv) from rfl, show bvs inout.val = inout.val.map (·.bv) from rfl, ← htag,
    Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  constructor
  · intro h; exact congrArg bvs h
  · exact fun h => List.map_injective_iff.mpr (fun x y hxy => by cases x; cases y; simp_all) h

/-- `ChaCha20Poly1305::encrypt`: the ciphertext in place and the tag are RFC 8439's. -/
theorem encrypt_spec (he : ∃ e, low.entry.Entry.new_secret = ok e) (c : mid.chacha20poly1305.ChaCha20Poly1305)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (hfit : MacFits aad inout) :
    c.encrypt nonce aad inout tag ⦃ r =>
      r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
        (bvs r.2.1.val, bvs r.2.2.val) =
          chacha20poly1305.seal (bvs c.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.chacha20poly1305.ChaCha20Poly1305.encrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_counter_spec aad inout hfit)
  rintro r rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (seal_spec c.key nonce aad inout ho hfit)
  rintro ⟨tag', ct⟩ ⟨hl, hv⟩
  simp only [low.ct.public_slice, Array.to_slice_mut, uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
  exact (WP.spec_ok _).2 ⟨rfl, hl, hv⟩

/-- `ChaCha20Poly1305::decrypt`: the call succeeds exactly when RFC 8439's tag
is `tag`, leaving the plaintext in place, and otherwise fails, leaving zeros. -/
theorem decrypt_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (c : mid.chacha20poly1305.ChaCha20Poly1305)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (hfit : MacFits aad inout) :
    c.decrypt nonce aad inout tag ⦃ r =>
      let out := chacha20poly1305.open (bvs c.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
      else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.chacha20poly1305.ChaCha20Poly1305.decrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_counter_spec aad inout hfit)
  rintro r rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (open_spec hheld c.key nonce aad inout tag ho hfit)
  rintro ⟨valid, pt⟩ ⟨hlen, hv, hpt⟩
  simp only [low.ct.into_public, bind_ok]
  subst hv
  by_cases ht : (chacha20poly1305.open (bvs c.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
      (bvs tag.val)).2 = true
  · simp only [ht, ite_true, low.ct.public_slice, bind_ok]
    exact (WP.spec_ok _).2 ⟨rfl, hpt⟩
  · rw [Bool.not_eq_true] at ht
    simp only [ht, Bool.false_eq_true, ite_false]
    have hc : core.clone.CloneU8.clone 0#u8 ⦃ fun v' => v' = 0#u8 ⦄ := (WP.spec_ok _).2 rfl
    apply WP.spec_bind (core.slice.Slice.fill.spec core.clone.CloneU8 pt 0#u8 hc)
    rintro s ⟨-, hs⟩
    refine (WP.spec_ok _).2 ⟨rfl, ?_⟩
    rw [hs, ← hlen]

/-! ## The AEAD API, through the modelled dispatch -/

/-- An AEAD key holding ChaCha20-Poly1305 for the key bytes `key`. -/
def ChaChaKeyHolds (key : List (BitVec 8)) (k : aead.Key) : Prop :=
  ∃ c : mid.chacha20poly1305.ChaCha20Poly1305, k = .ChaCha20Poly1305 c ∧ bvs c.key.val = key

/-- A ChaCha20-Poly1305 key is refused unless it is 32 bytes, and otherwise
holds them. -/
theorem chacha20_poly1305_new (key : Slice U8) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r =>
      if key.length = 32 then ∃ k, r = .Ok k ∧ ChaChaKeyHolds (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  have hlen : aead.CHACHA20_POLY1305.key_len.val = 32 := rfl
  unfold aead.Key.new
  by_cases hk : key.length = 32
  · have hne : ¬ key.len ≠ aead.CHACHA20_POLY1305.key_len := by
      intro hne; apply hne; scalar_tac
    rw [ite_eq_right hne]
    simp only [aead.CHACHA20_POLY1305, aead.Expanded.expand,
      mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.new,
      mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.inner,
      mid.chacha20poly1305.ChaCha20Poly1305.new, low.ct.secret_slice]
    step as ⟨x, hx⟩
    rcases x with a | e
    · obtain ⟨ha, -⟩ := hx
      simp only [core.result.Result.unwrap, Array.to_slice_mut,
        uncurry_apply_pair, Array.from_slice_self, bind_ok, lift]
      refine (WP.spec_ok _).2 ?_
      rw [ite_eq_left hk]
      exact ⟨_, rfl, _, rfl, by rw [ha]⟩
    · exact absurd hk hx
  · have hne : key.len ≠ aead.CHACHA20_POLY1305.key_len := by
      intro he; apply hk; rw [← hlen, ← he]; simp
    rw [ite_eq_left hne]
    refine (WP.spec_ok _).2 ?_
    rw [ite_eq_right hk]

/-- Sealing: the ciphertext in place and the tag are RFC 8439's. -/
theorem chacha20_poly1305_seal (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad in_out : Slice U8) (live : JointInputs aad in_out) :
    k.seal_in_place_separate_tag nonce aad in_out ⦃ r =>
      ∃ tag, r.1 = .Ok tag ∧ r.2.length = in_out.length ∧
        (bvs r.2.val, bvs tag.bytes.val) =
          chacha20poly1305.seal key (bvs nonce.bytes.val) (bvs aad.val) (bvs in_out.val) ⦄ := by
  obtain ⟨c, rfl, rfl⟩ := hk
  unfold aead.Key.seal_in_place_separate_tag aead.Expanded.seal
  simp only [mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.seal]
  apply WP.spec_bind (encrypt_spec he c nonce.bytes aad in_out _ ho (macData_fits aad in_out live))
  rintro ⟨_, out, tag⟩ ⟨rfl, hlen, hout⟩
  exact (WP.spec_ok _).2 ⟨⟨tag⟩, rfl, hlen, hout⟩

/-- Sealing through any buffer `InOut`: for the view its `as_mut` gives, the
call returns what its `extend` makes of the buffer holding the view's
ciphertext, handed the tag, both RFC 8439's. -/
theorem chacha20_poly1305_seal_append_tag (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {o : Option low.arm.cpu.HaveNeon} (ho : low.arm.cpu.HaveNeon.check = ok o)
    (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8)
    {InOut : Type} (AsMutInst : core.convert.AsMut InOut (Slice U8))
    (ExtendInst : core.iter.traits.collect.Extend InOut U8) (in_out : InOut) (view : Slice U8)
    (back : Slice U8 → InOut) (hview : AsMutInst.as_mut in_out = ok (view, back))
    (live : JointInputs aad view) (Q : (core.result.Result Unit error.Error) × InOut → Prop)
    (hext : ∀ (ct : Slice U8) (tag : Std.Array U8 16#usize), ct.length = view.length →
      (bvs ct.val, bvs tag.val) = chacha20poly1305.seal key (bvs nonce.bytes.val) (bvs aad.val) (bvs view.val) →
      ExtendInst.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) (back ct)
        tag.to_slice ⦃ out => Q (.Ok (), out) ⦄) :
    k.seal_in_place_append_tag AsMutInst ExtendInst nonce aad in_out ⦃ Q ⦄ := by
  unfold aead.Key.seal_in_place_append_tag
  simp only [hview, bind_ok]
  apply WP.spec_bind (chacha20_poly1305_seal he ho key k hk nonce aad view live)
  rintro ⟨r, ct⟩ ⟨tag, rfl, hlen, henc⟩
  exact WP.spec_bind (hext ct tag.bytes hlen henc) fun out h => (WP.spec_ok _).2 h

/-- Opening against a separate tag: the call succeeds exactly when RFC 8439's
tag is `tag`, leaving the plaintext in place, and otherwise fails, leaving
zeros. -/
theorem chacha20_poly1305_open_separate_tag (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) {o : Option low.arm.cpu.HaveNeon}
    (ho : low.arm.cpu.HaveNeon.check = ok o)
    (key : List (BitVec 8)) (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8)
    (tag : aead.Tag) (in_out : Slice U8) (live : JointInputs aad in_out) :
    k.open_in_place_separate_tag nonce aad tag in_out ⦃ r =>
      let out := chacha20poly1305.open key (bvs nonce.bytes.val) (bvs aad.val) (bvs in_out.val)
        (bvs tag.bytes.val)
      if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
      else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate in_out.length 0#u8 ⦄ := by
  obtain ⟨c, rfl, rfl⟩ := hk
  unfold aead.Key.open_in_place_separate_tag aead.Expanded.open
  simp only [mid.chacha20poly1305.ChaCha20Poly1305.Insts.RindAeadCipher.open]
  apply WP.spec_bind (decrypt_spec he hheld c nonce.bytes aad in_out tag.bytes ho
    (macData_fits aad in_out live))
  rintro ⟨r, out⟩ hr
  dsimp only at hr
  split at hr
  · obtain ⟨rfl, hout⟩ := hr
    refine (WP.spec_ok _).2 ?_
    simp_all
  · obtain ⟨rfl, hout⟩ := hr
    refine (WP.spec_ok _).2 ?_
    simp_all

/-- Opening the ciphertext followed by its tag: shorter than a tag is
refused, and otherwise the call opens the bytes before the tag against it, as
`chacha20_poly1305_open_separate_tag` states. -/
theorem chacha20_poly1305_open (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) {o : Option low.arm.cpu.HaveNeon}
    (ho : low.arm.cpu.HaveNeon.check = ok o)
    (key : List (BitVec 8)) (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce)
    (aad in_out : Slice U8) (live : JointInputs aad in_out) :
    k.open_in_place nonce aad in_out ⦃ r =>
      if in_out.length < 16 then r.1 = .Err .DecryptFailed else
        let out := chacha20poly1305.open key (bvs nonce.bytes.val) (bvs aad.val)
          (bvs (in_out.val.take (in_out.length - 16))) (bvs (in_out.val.drop (in_out.length - 16)))
        if out.2 then r.1 = .Ok r.2 ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate (in_out.length - 16) 0#u8 ⦄ := by
  unfold aead.Key.open_in_place
  by_cases hs : in_out.length < 16
  · rw [ite_eq_left hs]
    exact (WP.spec_ok _).2 (by rw [ite_eq_left hs])
  · rw [ite_eq_right hs]
    have hd : (in_out.val.drop (in_out.length - 16)).length = 16 := by simp [Slice.length] at *; omega
    rw [dite_eq_left hd]
    have hl : ∀ h, (Slice.from (List.take (in_out.length - 16) in_out.val) h).length = in_out.length - 16 := by
      intro h; rw [Slice.length, Slice.from_val, List.length_take]; simp only [Slice.length] at *; omega
    apply WP.spec_mono (chacha20_poly1305_open_separate_tag he hheld ho key k hk nonce aad _ _
      (live.prefix _ (by rw [hl]; omega)))
    intro r hr
    rw [ite_eq_right hs]
    simp only [Slice.from_val, Std.Array.from_val] at hr
    rw [hl] at hr
    exact hr

end rind.armv7.chacha20poly1305
