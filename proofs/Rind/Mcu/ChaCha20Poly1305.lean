module
public import Rind.Mcu.ChaCha20Cipher
public import Rind.Mcu.HChaCha20
public import Rind.Mcu.CtEqual
public import Rind.Mcu.Poly1305Stream
public import Rind.Slice
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Portable ChaCha20-Poly1305, RFC 8439 section 2.8

The first call to the cipher supplies the one-time key, the second the
message. Open authenticates the input, seal the output. The streaming proof
covers the actual six updates, including empty slices.
-/

namespace rind.mcu.chacha20poly1305
open rind.spec.vg (wordBytes length_wordBytes wordBytes_drop_one)

theorem zipWith_xor_zero_left (n : Nat) (xs : List (BitVec 8)) :
    List.zipWith (fun a b => a ^^^ b) (List.replicate n (0 : BitVec 8)) xs = xs.take n := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.replicate_succ, List.zipWith, List.take_succ_cons, ih]
      change (0#8 ^^^ x) :: List.take n xs = x :: List.take n xs
      rw [BitVec.zero_xor]

theorem encrypt_zeros_otk (key nonce : List (BitVec 8)) :
    chacha20.encrypt key 0 nonce (List.replicate 32 (0 : BitVec 8)) =
      chacha20poly1305.otk key nonce := by
  rw [chacha20.encrypt, chacha20poly1305.otk]
  simp only [List.length_replicate]
  have hdiv : (32 + 63) / 64 = 1 := by decide
  simp only [hdiv]
  have hr : List.range 1 = [0] := by decide
  simp only [hr, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.mul_zero, List.drop_zero,
    List.take_replicate, show min 64 32 = 32 by decide]
  have hadd : ((0 : BitVec 32) + BitVec.ofNat 32 0) = 0 := by simp
  rw [hadd, zipWith_xor_zero_left]

theorem toLEBytes_replicate_zero (b : BitVec 32)
    (h : b.toLEBytes = List.replicate 4 (0 : BitVec 8)) : b = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := BitVec.toLEBytes_getElem!_testBit b (i / 8) (i % 8) (by omega)
  have hget : b.toLEBytes[i / 8]! = 0 := by
    have hc := congrArg (fun l : List (BitVec 8) => l[i / 8]!) h
    rw [hc]
    have hlt : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    rcases hlt with hlt | hlt | hlt | hlt <;> simp [hlt]
  rw [hget] at hbit
  have hidx : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod _ _
  rw [hidx] at hbit
  rw [BitVec.getLsbD, ← BitVec.getElem!_eq_testBit_toNat, ← hbit]
  simp [Byte.testBit, BitVec.toNat_ofNat, Nat.zero_testBit]

theorem bvs_nonce_at (nonce : List U8) (hn : nonce.length = 12) :
    bvs ((List.replicate 16 (0#u8)).setSlice! 4 nonce) =
      List.replicate 4 (0 : BitVec 8) ++ bvs nonce := by
  simp only [List.setSlice!, bvs, List.map_append, List.map_take, List.map_drop,
    List.length_replicate, hn, List.map_replicate, show (0#u8).bv = 0 from rfl]
  have htake : (nonce.map (·.bv)).take 12 = nonce.map (·.bv) :=
    List.take_of_length_le (by simp [hn])
  simp [htake, List.append_nil]

def lenLeBytes (len : Usize) : Result (Slice U8) := do
  let i ← lift (UScalar.cast .U64 len)
  let a ← lift (core.num.U64.to_le_bytes i)
  lift (Array.to_slice a)

theorem bind_lenLeBytes {α} (p : low.generic.poly1305_32.Poly1305) (len : Usize)
    (k : low.generic.poly1305_32.Poly1305 → Result α) :
    Aeneas.Std.bind (lift (UScalar.cast .U64 len)) (fun i =>
      Aeneas.Std.bind (lift (core.num.U64.to_le_bytes i)) (fun a =>
        Aeneas.Std.bind (lift (Array.to_slice a)) (fun s =>
          Aeneas.Std.bind (p.add_bytes s) (fun p' => k p')))) =
      Aeneas.Std.bind (lenLeBytes len) (fun s =>
        Aeneas.Std.bind (p.add_bytes s) k) := by
  unfold lenLeBytes
  simp only [Aeneas.Std.bind_assoc]

theorem lenLeBytes_spec (len : Usize) :
    lenLeBytes len ⦃ s => bvs s.val = (BitVec.ofNat 64 len.val).toLEBytes ⦄ := by
  unfold lenLeBytes
  step*
  rw [s_post, Array.to_slice, Slice.from_val, a_post, bvs, List.map_map]
  simp only [Function.comp_def, show ∀ x : BitVec 8, (UScalar.mk x : U8).bv = x from fun _ => rfl]
  have hmap : List.map (fun x : BitVec 8 => x) i.bv.toLEBytes = i.bv.toLEBytes := by
    induction i.bv.toLEBytes <;> simp [*]
  refine Eq.trans hmap ?_
  rw [i_post]
  apply congrArg BitVec.toLEBytes
  apply BitVec.eq_of_toNat_eq
  change (UScalar.cast .U64 len).bv.toNat = (BitVec.ofNat 64 len.val).toNat
  rw [UScalar.cast_bv_eq, BitVec.toNat_setWidth, UScalar.bv_toNat, BitVec.toNat_ofNat,
    UScalarTy.U64_numBits_eq]

/-- The right-nested binds the glue leaves are `macRun` with the tag paired
with the ciphertext it returns. -/
theorem macRun_ok (key : Std.Array U8 32#usize) (aad padA data padC lenA lenC out : Slice U8) :
    Aeneas.Std.bind (low.generic.poly1305_32.Poly1305.new key) (fun p =>
      Aeneas.Std.bind (p.add_bytes aad) (fun p =>
        Aeneas.Std.bind (p.add_bytes padA) (fun p =>
          Aeneas.Std.bind (p.add_bytes data) (fun p =>
            Aeneas.Std.bind (p.add_bytes padC) (fun p =>
              Aeneas.Std.bind (p.add_bytes lenA) (fun p =>
                Aeneas.Std.bind (p.add_bytes lenC) (fun p =>
                  Aeneas.Std.bind (p.finish) (fun t => ok (t, out))))))))) =
    (do
      let t ← macRun key aad padA data padC lenA lenC
      ok (t, out)) := by
  unfold macRun
  simp only [Aeneas.Std.bind_assoc]

theorem pad_is_pad16 (s pad : Slice U8)
    (h : bvs pad.val = List.replicate ((16 - s.len.val % 16) % 16) (0 : BitVec 8)) :
    bvs pad.val = chacha20poly1305.pad16 (bvs s.val) := by
  rw [h, chacha20poly1305.pad16, Slice.len_val, length_bvs]

theorem le_is_len (s lenS : Slice U8)
    (h : bvs lenS.val = (BitVec.ofNat 64 s.len.val).toLEBytes) :
    bvs lenS.val = (BitVec.ofNat 64 (bvs s.val).length).toLEBytes := by
  rw [h, Slice.len_val, length_bvs]

def padBytes (len : Usize) : Result (Slice U8) := do
  let a := Array.repeat 16#usize 0#u8
  let i ← len % 16#usize
  let i1 ← 16#usize - i
  let i2 ← i1 % 16#usize
  core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := i2 }

theorem closure_pad (p : low.generic.poly1305_32.Poly1305) (len : Usize) :
    low.generic.chacha20poly1305.cipher.closure.Insts.CoreOpsFunctionFnPairMut4Poly1305UsizeTuple.call
        () (p, len) =
      (do
        let s ← padBytes len
        low.generic.poly1305_32.Poly1305.add_bytes p s) := by
  unfold low.generic.chacha20poly1305.cipher.closure.Insts.CoreOpsFunctionFnPairMut4Poly1305UsizeTuple.call
    padBytes
  change (Aeneas.Std.bind (len % 16#usize) fun i =>
      Aeneas.Std.bind (16#usize - i) fun i1 =>
        Aeneas.Std.bind (i1 % 16#usize) fun i2 =>
          Aeneas.Std.bind (core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice U8))
              (Array.repeat 16#usize 0#u8) { «end» := i2 }) fun s =>
            low.generic.poly1305_32.Poly1305.add_bytes p s) =
    Aeneas.Std.bind (Aeneas.Std.bind (len % 16#usize) fun i =>
      Aeneas.Std.bind (16#usize - i) fun i1 =>
        Aeneas.Std.bind (i1 % 16#usize) fun i2 =>
          core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice U8))
              (Array.repeat 16#usize 0#u8) { «end» := i2 })
      (low.generic.poly1305_32.Poly1305.add_bytes p)
  simp only [Aeneas.Std.bind_assoc]

theorem padBytes_spec (len : Usize) :
    padBytes len ⦃ s =>
      bvs s.val = List.replicate ((16 - len.val % 16) % 16) 0 ∧
      s.length = (16 - len.val % 16) % 16 ⦄ := by
  unfold padBytes
  step*
  have hn : i2.val = (16 - len.val % 16) % 16 := by rw [i2_post, i1_post, i_post]
  refine ⟨?_, s_post1.trans hn⟩
  rw [s_post, Array.to_slice, Slice.from_val, Array.repeat_val, List.slice, List.drop_zero, hn, bvs,
    List.map_take, List.map_replicate]
  have h0 : (0#u8).bv = 0 := rfl
  have h16 : (16#usize).val = 16 := by decide
  simp only [h0, h16, List.take_replicate]
  rw [Nat.sub_zero]
  exact congrArg (fun n => List.replicate n 0) (Nat.min_eq_left (by omega))

set_option maxHeartbeats 2000000 in
theorem cipher_spec
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) («seal» : Bool) :
    low.generic.chacha20poly1305.cipher key nonce aad inout «seal» ⦃ r =>
      bvs r.2.val = chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) ∧
      r.2.length = inout.length ∧
      bvs r.1.val = poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
        (chacha20poly1305.macData (bvs aad.val)
          (if «seal» then bvs r.2.val else bvs inout.val)) ⦄ := by
  unfold low.generic.chacha20poly1305.cipher
  simp only [closure_pad]
  step*
  have hs3len : s3.length = 32 := by
    simp [Slice.length, s3_post, Array.repeat_val]
  apply WP.spec_bind (rind.mcu.chacha.cipher_spec chacha s3)
  rintro ⟨chacha1, s4⟩ ⟨hsize, henc, hkeq, hcn⟩
  have hwb : wordBytes chacha.counter_nonce.val =
      List.replicate 4 (0 : BitVec 8) ++ bvs nonce.val := by
    rw [chacha_post1]
    have hback := s_post2 s2
    rw [hback, s2_post, s1_post, Array.to_slice, Slice.from_val, Array.repeat_val]
    exact bvs_nonce_at _ nonce.property
  have hhead : chacha.counter_nonce.val[0]!.bv = 0 := by
    have hlen4 : chacha.counter_nonce.val.length = 4 := chacha.counter_nonce.property
    match hws : chacha.counter_nonce.val with
    | [] => simp [hws] at hlen4
    | w :: ws =>
      have hwb' := hwb
      simp only [wordBytes, hws, List.map_cons, List.flatMap_cons] at hwb'
      have hlenb : w.bv.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
      have hle : 4 ≤ w.bv.toLEBytes.length := by rw [hlenb]
      have hL := congrArg (List.take 4) hwb'
      rw [List.take_append_of_le_length hle, List.take_of_length_le (by rw [hlenb])] at hL
      rw [List.take_append_of_le_length (by simp : (4 : Nat) ≤ (List.replicate 4 (0 : BitVec 8)).length),
        List.take_replicate] at hL
      simp at hL
      have hw0 : (w :: ws)[0]! = w := by simp
      rw [hw0]
      exact toLEBytes_replicate_zero _ hL
  have hnonceW : wordBytes (chacha.counter_nonce.val.drop 1) = bvs nonce.val := by
    rw [← wordBytes_drop_one, hwb, List.drop_append_of_le_length (by simp)]
    simp
  have hs4len : s4.val.length = 32 := hsize.trans hs3len
  have hpk : bvs (to_slice_mut_back s4).val =
      chacha20poly1305.otk (bvs key.val) (bvs nonce.val) := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ hs4len, henc, chacha_post, hhead, hnonceW]
    have hzeros : bvs s3.val = List.replicate 32 (0 : BitVec 8) := by
      rw [s3_post, Array.repeat_val, bvs, List.map_replicate]; rfl
    rw [hzeros]
    exact encrypt_zeros_otk _ _
  -- `uncurry` of the key-cipher pair, without unfolding `Aeneas.Std.bind`
  -- into `ITree.bind` (`whnf` would, and then `macRun_ok` no longer matches).
  simp only [uncurry_apply_pair]
  have hdiv : (s3.length + 63) / 64 = 1 := by rw [hs3len]
  have hlen4 : chacha.counter_nonce.val.length = 4 := chacha.counter_nonce.property
  have hbv1 : chacha1.counter_nonce.val[0]!.bv = 1 := by
    rw [hcn, Array.set_val_eq, hdiv, hhead]
    match hw : chacha.counter_nonce.val with
    | [] =>
      rw [hw] at hlen4
      cases hlen4
    | w :: ws =>
      have h0 : (0#usize).val = 0 := by rfl
      rw [h0, List.set_cons_zero, List.getElem!_cons_zero]
      change (0#32 + 1#32) = 1
      rw [BitVec.zero_add]
      rfl
  have hdrop : chacha1.counter_nonce.val.drop 1 = chacha.counter_nonce.val.drop 1 := by
    rw [hcn, Array.set_val_eq]
    match hw : chacha.counter_nonce.val with
    | [] =>
      rw [hw] at hlen4
      cases hlen4
    | w :: ws =>
      have h0 : (0#usize).val = 0 := by rfl
      rw [h0, List.set_cons_zero]
      rfl

  have hnonce1 : wordBytes (chacha1.counter_nonce.val.drop 1) = bvs nonce.val := by
    rw [hdrop]; exact hnonceW
  have hkey1 : wordBytes chacha1.key.val = bvs key.val := by
    rw [hkeq]; exact chacha_post
  obtain ⟨⟨_chacha2, ct⟩, hcipher, hctlen, hct, _⟩ := wp_spec_eq_ok _ _ (rind.mcu.chacha.cipher_spec chacha1 inout)
  have hct' : bvs ct.val = chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) := by
    rw [hct, hkey1, hbv1, hnonce1]
  have hlenEq : ct.len = inout.len :=
    UScalar.eq_of_val_eq (by simp [Slice.length, hctlen])
  obtain ⟨padA, hpadA, hpadAp⟩ := wp_spec_eq_ok _ _ (padBytes_spec aad.len)
  rcases hpadAp with ⟨hpadAb, -⟩
  obtain ⟨lenA, hlenA, hlenAb⟩ := wp_spec_eq_ok _ _ (lenLeBytes_spec aad.len)
  obtain ⟨padC, hpadC, hpadCp⟩ := wp_spec_eq_ok _ _ (padBytes_spec ct.len)
  rcases hpadCp with ⟨hpadCb, -⟩
  obtain ⟨lenC, hlenC, hlenCb⟩ := wp_spec_eq_ok _ _ (lenLeBytes_spec ct.len)
  have hA16 := pad_is_pad16 aad padA hpadAb
  have hC16 := pad_is_pad16 ct padC hpadCb
  have hAlen := le_is_len aad lenA hlenAb
  have hClen := le_is_len ct lenC hlenCb
  have hC16i : bvs padC.val = chacha20poly1305.pad16 (bvs inout.val) :=
    pad_is_pad16 inout padC (by rw [hpadCb, hlenEq])
  have hCleni := le_is_len inout lenC (by rw [hlenCb, hlenEq])
  cases «seal» with
  | true =>
    simp only [eq_self, ite_true, hcipher, hpadA, bind_lenLeBytes, hlenA, bind_ok, uncurry_apply_pair,
      Aeneas.Std.bind_assoc, hpadC, hlenC]
    rw [macRun_ok]
    change ((do
      let tag ← macRun (to_slice_mut_back s4) aad padA ct padC lenA lenC
      ok (tag, ct)) ⦃ r =>
      bvs r.2.val = chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) ∧
        r.2.length = inout.length ∧
        bvs r.1.val = poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
          (chacha20poly1305.macData (bvs aad.val) (bvs r.2.val)) ⦄)
    apply WP.spec_bind (rind.mcu.poly.mac_spec (to_slice_mut_back s4) aad padA ct padC lenA lenC hA16 hC16 hAlen hClen)
    intro tag htag
    refine (WP.spec_ok _).2 ⟨hct', hctlen, ?_⟩
    rw [htag, hpk]
  | false =>
    simp only [Bool.false_eq_true, ite_false, hcipher, hpadA, bind_lenLeBytes, hlenA, bind_ok,
      uncurry_apply_pair, Aeneas.Std.bind_assoc, hpadC, hlenC]
    rw [macRun_ok]
    change ((do
      let tag ← macRun (to_slice_mut_back s4) aad padA inout padC lenA lenC
      ok (tag, ct)) ⦃ r =>
      bvs r.2.val = chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) ∧
        r.2.length = inout.length ∧
        bvs r.1.val = poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
          (chacha20poly1305.macData (bvs aad.val) (bvs inout.val)) ⦄)
    apply WP.spec_bind
      (rind.mcu.poly.mac_spec (to_slice_mut_back s4) aad padA inout padC lenA lenC hA16 hC16i hAlen hCleni)
    intro tag htag
    refine (WP.spec_ok _).2 ⟨hct', hctlen, ?_⟩
    rw [htag, hpk]

/-- `low::generic::chacha20poly1305::seal` is RFC 8439's AEAD encryption. -/
theorem seal_spec (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) :
    low.generic.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.generic.chacha20poly1305.seal
  apply WP.spec_mono (cipher_spec key nonce aad inout true)
  rintro ⟨tag, ct⟩ ⟨hct, hl, htag⟩
  refine ⟨hl, ?_⟩
  simp only [↓reduceIte] at htag
  rw [chacha20poly1305.seal, htag, hct]

/-- `low::generic::chacha20poly1305::open` is RFC 8439's AEAD decryption, with
the tag compared in constant time. -/
theorem open_spec (hheld : low.entry.Entry.assert_held = ok ()) (key : Std.Array U8 32#usize)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize) :
    low.generic.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let out := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.2.length = inout.length ∧ r.1 = out.2 ∧ bvs r.2.val = out.1 ⦄ := by
  unfold low.generic.chacha20poly1305.open
  refine WP.spec_bind (cipher_spec key nonce aad inout false) ?_
  rintro ⟨a, pt⟩ ⟨hpt, hl, htag⟩
  refine WP.spec_bind (Pₘ := fun s => s = a.to_slice) ((WP.spec_ok _).mpr rfl) ?_
  rintro _ rfl
  refine WP.spec_bind (Pₘ := fun s => s = tag.to_slice) ((WP.spec_ok _).mpr rfl) ?_
  rintro _ rfl
  refine WP.spec_bind (ct_equal_spec hheld _ _) ?_
  rintro b rfl
  refine (WP.spec_ok _).mpr ⟨hl, ?_, hpt⟩
  rw [ite_eq_right Bool.false_ne_true] at htag
  simp only [chacha20poly1305.open, Array.val_to_slice]
  rw [← htag, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  exact (bvs_inj _ _).symm

/-- Block zero leaves enough room for any 32-bit slice. -/
theorem check_counter_spec (message : Slice U8) (hfit : message.length < 2^32) :
    mid.chacha20.check_counter 1#u32 message.len ⦃ r => r = .Ok () ⦄ := by
  have hl : message.len.val < 2 ^ 32 := by rw [Slice.len_val]; exact hfit
  unfold mid.chacha20.check_counter core.num.Usize.div_ceil
  simp only [lift, bind_ok, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte]
  have h1 : (core.convert.num.FromU64U32.from 1#u32 : U64).val = 1 := rfl
  have hm : (message.len.val + 64 - 1) / 64 % 2 ^ UScalarTy.U64.numBits =
      (message.len.val + 63) / 64 := by
    rw [UScalarTy.U64_numBits_eq]
    apply Nat.mod_eq_of_lt
    omega
  step*

/-- `ChaCha20Poly1305::encrypt`: the ciphertext in place and the tag are RFC 8439's. -/
theorem encrypt_spec (he : ∃ e, low.entry.Entry.new_secret = ok e) (c : mid.chacha20poly1305.ChaCha20Poly1305)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hfit : inout.length < 2^32) :
    c.encrypt nonce aad inout tag ⦃ r =>
      r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
        (bvs r.2.1.val, bvs r.2.2.val) =
          chacha20poly1305.seal (bvs c.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.chacha20poly1305.ChaCha20Poly1305.encrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_counter_spec inout hfit)
  rintro r rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (seal_spec c.key nonce aad inout)
  rintro ⟨tag', ct⟩ ⟨hl, hv⟩
  simp only [low.ct.public_slice, Array.to_slice_mut, uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
  exact (WP.spec_ok _).2 ⟨rfl, hl, hv⟩

/-- `ChaCha20Poly1305::decrypt`: the call succeeds exactly when RFC 8439's tag
is `tag`, leaving the plaintext in place, and otherwise fails, leaving zeros. -/
theorem decrypt_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (c : mid.chacha20poly1305.ChaCha20Poly1305)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hfit : inout.length < 2^32) :
    c.decrypt nonce aad inout tag ⦃ r =>
      let out := chacha20poly1305.open (bvs c.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
      else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.chacha20poly1305.ChaCha20Poly1305.decrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_counter_spec inout hfit)
  rintro r rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (open_spec hheld c.key nonce aad inout tag)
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

/-- `XChaCha20Poly1305::encrypt`: the ciphertext in place and the tag are
draft-irtf-cfrg-xchacha-03's. -/
theorem xencrypt_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (k : mid.xchacha20poly1305.XChaCha20Poly1305) (nonce : Std.Array U8 24#usize) (aad inout : Slice U8)
    (tag : Std.Array U8 16#usize)
    (hfit : inout.length < 2^32) :
    k.encrypt nonce aad inout tag ⦃ r =>
      r.1 = .Ok () ∧ r.2.1.length = inout.length ∧
        (bvs r.2.1.val, bvs r.2.2.val) =
          chacha20poly1305.xseal (bvs k.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.encrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_counter_spec inout hfit)
  rintro r rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (subkey_spec k nonce)
  rintro ⟨sk, sn⟩ hsk
  apply WP.spec_bind (seal_spec sk sn aad inout)
  rintro ⟨tag', ct⟩ ⟨hl, hv⟩
  simp only [low.ct.public_slice, Array.to_slice_mut, uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
  refine (WP.spec_ok _).2 ⟨rfl, hl, ?_⟩
  rw [chacha20poly1305.xseal, ← hsk]
  exact hv

/-- `XChaCha20Poly1305::decrypt`: the call succeeds exactly when
draft-irtf-cfrg-xchacha-03's tag is `tag`, leaving the plaintext in place, and
otherwise fails, leaving zeros. -/
theorem xdecrypt_spec (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (k : mid.xchacha20poly1305.XChaCha20Poly1305)
    (nonce : Std.Array U8 24#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hfit : inout.length < 2^32) :
    k.decrypt nonce aad inout tag ⦃ r =>
      let out := chacha20poly1305.xopen (bvs k.key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
      else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.xchacha20poly1305.XChaCha20Poly1305.decrypt
  rw [he, bind_ok]
  apply WP.spec_bind (check_counter_spec inout hfit)
  rintro r rfl
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  apply WP.spec_bind (subkey_spec k nonce)
  rintro ⟨sk, sn⟩ hsk
  rw [chacha20poly1305.xopen, ← hsk]
  apply WP.spec_bind (open_spec hheld sk sn aad inout tag)
  rintro ⟨valid, pt⟩ ⟨hlen, hv, hpt⟩
  simp only [low.ct.into_public, bind_ok]
  subst hv
  by_cases ht : (chacha20poly1305.open (bvs sk.val) (bvs sn.val) (bvs aad.val) (bvs inout.val)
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

end rind.mcu.chacha20poly1305
