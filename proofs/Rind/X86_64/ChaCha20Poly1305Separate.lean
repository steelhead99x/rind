import Rind.X86_64.ChaCha20Cipher
open Aeneas Aeneas.Std Result rind.spec

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

/-!
# The separate ChaCha20 and Poly1305 passes on x86_64

CPUs with neither `HaveVgChaCha20Poly1305` nor `HaveSse41` run
`low::generic::chacha20poly1305`, which ciphers with `ChaCha20::cipher` and
authenticates with Graviola's scalar Poly1305. `cipher_short_spec` records the
block counter the 32-byte Poly1305 key leaves, and `cipher_all_spec` covers
the message. `Poly1305Mac` is the scalar (and SSE2-lane) Poly1305 calls, which
are not proved, so a theorem that assumes it does not earn a ✓.
`seals_separate` and `opens_separate` are `Seals` and `Opens`, so the AEAD
API, XChaCha included, applies on those CPUs.
-/

namespace rind.x86_64


theorem wp_spec_eq_ok {α} (m : Result α) (p : α → Prop) (h : m ⦃ p ⦄) :
    ∃ a, m = ok a ∧ p a := by
  induction m using Result.cases with
  | ret a =>
    refine ⟨a, rfl, ?_⟩
    exact (WP.spec_ok a).mp h
  | vis i k => exact False.elim ((WP.spec_vis i k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)


theorem length_flatMap_toLEBytes (ws : List (BitVec 32)) :
    (ws.flatMap BitVec.toLEBytes).length = 4 * ws.length := by
  induction ws with
  | nil => simp
  | cons _ ws ih =>
    simp only [List.flatMap_cons, List.length_append, BitVec.toLEBytes_length, List.length_cons, ih]
    omega

theorem length_innerBlock (s : List chacha20.Word) :
    (chacha20.innerBlock s).length = s.length := by
  simp [chacha20.innerBlock, chacha20.quarterRound, List.length_set]

theorem length_inner_iter (n : Nat) (s : List chacha20.Word) :
    (chacha20.innerBlock^[n] s).length = s.length := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', length_innerBlock, ih]

theorem length_block (key nonce : List (BitVec 8)) (c : BitVec 32)
    (hk : key.length = 32) (hn : nonce.length = 12) :
    (chacha20.block key c nonce).length = 64 := by
  have hk' : (chacha20.words key).length = 8 := by simp [chacha20.words, hk]
  have hn' : (chacha20.words nonce).length = 3 := by simp [chacha20.words, hn]
  unfold chacha20.block
  generalize hstate : [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ chacha20.words key ++ [c] ++
      chacha20.words nonce = state
  rw [length_flatMap_toLEBytes, List.length_zipWith, length_inner_iter]
  have hs : state.length = 16 := by rw [← hstate]; simp [hk', hn']
  simp [hs]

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

theorem encrypt_zeros_otk (key nonce : List (BitVec 8))
    (hk : key.length = 32) (hn : nonce.length = 12) :
    chacha20.encrypt key 0 nonce (List.replicate 32 (0 : BitVec 8)) =
      chacha20poly1305.otk key nonce := by
  rw [chacha20.encrypt, chacha20poly1305.otk]
  have _ := length_block key nonce 0 hk hn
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

theorem one_block_covers (len : Nat) (h : len ≤ 2 ^ 38 - 64) :
    1 + (len + 63) / 64 ≤ 2 ^ 32 := by omega

theorem bvs_nonce_at (nonce : List U8) (hn : nonce.length = 12) :
    bvs ((List.replicate 16 (0#u8)).setSlice! 4 nonce) =
      List.replicate 4 (0 : BitVec 8) ++ bvs nonce := by
  simp only [List.setSlice!, bvs, List.map_append, List.map_take, List.map_drop,
    List.length_replicate, hn, List.map_replicate, show (0#u8).bv = 0 from rfl]
  have htake : (nonce.map (·.bv)).take 12 = nonce.map (·.bv) :=
    List.take_of_length_le (by simp [hn])
  simp [htake, List.append_nil]

def leBytes (len : Usize) : Result (Slice U8) := do
  let i ← lift (UScalar.cast .U64 len)
  let a ← lift (core.num.U64.to_le_bytes i)
  lift (Array.to_slice a)

theorem bind_leBytes {α} (p : low.generic.poly1305.Poly1305) (len : Usize)
    (k : low.generic.poly1305.Poly1305 → Result α) :
    Aeneas.Std.bind (lift (UScalar.cast .U64 len)) (fun i =>
      Aeneas.Std.bind (lift (core.num.U64.to_le_bytes i)) (fun a =>
        Aeneas.Std.bind (lift (Array.to_slice a)) (fun s =>
          Aeneas.Std.bind (p.add_bytes s) (fun p' => k p')))) =
      Aeneas.Std.bind (leBytes len) (fun s =>
        Aeneas.Std.bind (p.add_bytes s) k) := by
  unfold leBytes
  simp only [Aeneas.Std.bind_assoc]

theorem leBytes_spec (len : Usize) :
    leBytes len ⦃ s => bvs s.val = (BitVec.ofNat 64 len.val).toLEBytes ⦄ := by
  unfold leBytes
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

noncomputable def macRun (key : Std.Array U8 32#usize) (aad padA ct padC lenA lenC : Slice U8) :
    Result (Std.Array U8 16#usize) := do
  let p ← low.generic.poly1305.Poly1305.new key
  let p ← low.generic.poly1305.Poly1305.add_bytes p aad
  let p ← low.generic.poly1305.Poly1305.add_bytes p padA
  let p ← low.generic.poly1305.Poly1305.add_bytes p ct
  let p ← low.generic.poly1305.Poly1305.add_bytes p padC
  let p ← low.generic.poly1305.Poly1305.add_bytes p lenA
  let p ← low.generic.poly1305.Poly1305.add_bytes p lenC
  low.generic.poly1305.Poly1305.finish p

/-- The right-nested binds the glue leaves are `macRun` with the tag paired
with the ciphertext it returns. -/
theorem macRun_ok (key : Std.Array U8 32#usize) (aad padA data padC lenA lenC out : Slice U8) :
    Aeneas.Std.bind (low.generic.poly1305.Poly1305.new key) (fun p =>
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

/-- The scalar Poly1305 calls compute RFC 8439's MAC when fed the padding and
length blocks the glue builds. The glue never concatenates that buffer.
`add`, `mul`, `full_reduce`, and `poly1305_sse2::blocks` are not proved, so
this is a hypothesis and no theorem that assumes it earns a ✓. -/
def Poly1305Mac : Prop :=
  ∀ (key : Std.Array U8 32#usize) (aad padA ct padC lenA lenC : Slice U8),
    bvs padA.val = chacha20poly1305.pad16 (bvs aad.val) →
    bvs padC.val = chacha20poly1305.pad16 (bvs ct.val) →
    bvs lenA.val = (BitVec.ofNat 64 (bvs aad.val).length).toLEBytes →
    bvs lenC.val = (BitVec.ofNat 64 (bvs ct.val).length).toLEBytes →
    macRun key aad padA ct padC lenA lenC ⦃ t =>
      bvs t.val = poly1305.mac (bvs key.val)
        (chacha20poly1305.macData (bvs aad.val) (bvs ct.val)) ⦄

theorem pad_is_pad16 (s pad : Slice U8)
    (h : bvs pad.val = List.replicate ((16 - s.len.val % 16) % 16) (0 : BitVec 8)) :
    bvs pad.val = chacha20poly1305.pad16 (bvs s.val) := by
  rw [h, chacha20poly1305.pad16, Slice.len_val, bvs_length]

theorem le_is_len (s lenS : Slice U8)
    (h : bvs lenS.val = (BitVec.ofNat 64 s.len.val).toLEBytes) :
    bvs lenS.val = (BitVec.ofNat 64 (bvs s.val).length).toLEBytes := by
  rw [h, Slice.len_val, bvs_length]

def padBytes (len : Usize) : Result (Slice U8) := do
  let a := Array.repeat 16#usize 0#u8
  let i ← len % 16#usize
  let i1 ← 16#usize - i
  let i2 ← i1 % 16#usize
  core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
      { «end» := i2 }

theorem closure_pad (p : low.generic.poly1305.Poly1305) (len : Usize) :
    low.generic.chacha20poly1305.cipher.closure.Insts.CoreOpsFunctionFnPairMut0Poly1305UsizeTuple.call
        () (p, len) =
      (do
        let s ← padBytes len
        low.generic.poly1305.Poly1305.add_bytes p s) := by
  unfold low.generic.chacha20poly1305.cipher.closure.Insts.CoreOpsFunctionFnPairMut0Poly1305UsizeTuple.call
    padBytes
  change (Aeneas.Std.bind (len % 16#usize) fun i =>
      Aeneas.Std.bind (16#usize - i) fun i1 =>
        Aeneas.Std.bind (i1 % 16#usize) fun i2 =>
          Aeneas.Std.bind (core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice U8))
              (Array.repeat 16#usize 0#u8) { «end» := i2 }) fun s =>
            low.generic.poly1305.Poly1305.add_bytes p s) =
    Aeneas.Std.bind (Aeneas.Std.bind (len % 16#usize) fun i =>
      Aeneas.Std.bind (16#usize - i) fun i1 =>
        Aeneas.Std.bind (i1 % 16#usize) fun i2 =>
          core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice U8))
              (Array.repeat 16#usize 0#u8) { «end» := i2 })
      (low.generic.poly1305.Poly1305.add_bytes p)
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


theorem generic_cipher_spec
    (hu : ∃ s, low.x86_64.chacha20.VgState.uninit = ok s)
    (va : Option low.x86_64.cpu.HaveAvx512Vl) (vb : Option low.x86_64.cpu.HaveAvx2)
    (vs : Option low.x86_64.cpu.HaveSsse3)
    (ha : low.x86_64.cpu.HaveAvx512Vl.check = ok va)
    (hb : low.x86_64.cpu.HaveAvx2.check = ok vb)
    (hs : low.x86_64.cpu.HaveSsse3.check = ok vs)
    (hlinux : ¬ (va.isSome ∨ vb.isSome) → vs.isSome → LinuxBuild)
    (hpoly : Poly1305Mac)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) («seal» : Bool) (hl : inout.length ≤ 2 ^ 38 - 64) :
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
  have hshort : s3.length < 65 := by omega
  apply WP.spec_bind (cipher_short_spec chacha s3 hshort)
  rintro ⟨chacha1, s4⟩ ⟨henc, hkeq, hvgeq, hsseq, hcn⟩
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
  have hs4len : s4.val.length = 32 := by
    have h := congrArg List.length henc
    simp only [bvs, List.length_map] at h
    have hk32 : (wordBytes chacha.key.val).length = 32 := by simp [length_wordBytes]
    have hn12 : (wordBytes (chacha.counter_nonce.val.drop 1)).length = 12 := by simp [length_wordBytes]
    rw [vg.length_encrypt _ _ _ _ hk32 hn12] at h
    have hm : (bvs s3.val).length = s3.length := by simp [bvs, Slice.length]
    rw [hm, hs3len] at h
    exact h
  have hpk : bvs (to_slice_mut_back s4).val =
      chacha20poly1305.otk (bvs key.val) (bvs nonce.val) := by
    rw [to_slice_mut_back_post, Array.from_slice_val _ _ hs4len, henc, chacha_post, hhead, hnonceW]
    have hzeros : bvs s3.val = List.replicate 32 (0 : BitVec 8) := by
      rw [s3_post, Array.repeat_val, bvs, List.map_replicate]; rfl
    rw [hzeros]
    exact encrypt_zeros_otk _ _ (by simp [bvs]) (by simp [bvs])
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
  have hval1 : chacha1.counter_nonce.val[0]!.val = 1 := by
    change chacha1.counter_nonce.val[0]!.bv.toNat = 1
    rw [hbv1]
    decide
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
  have hlin : chacha1.vg = none → chacha1.ssse3.isSome → LinuxBuild := by
    intro hvg hss
    apply hlinux
    · intro hor
      rw [hvgeq] at hvg
      have hsome : chacha.vg.isSome = true := chacha_post2.mpr hor
      rw [hvg] at hsome
      simp [Option.isSome, Bool.false_eq_true] at hsome
    · rw [hsseq, vs_post] at hss
      exact hss
  have hlcnt : chacha1.counter_nonce.val[0]!.val + (inout.length + 63) / 64 ≤ 2 ^ 32 := by
    rw [hval1]; exact one_block_covers _ hl
  obtain ⟨st, hcipher, hp⟩ := wp_spec_eq_ok _ _ (cipher_all_spec hu chacha1 hlin inout hlcnt)
  obtain ⟨ch2, ct⟩ := st
  have hct : bvs ct.val =
      chacha20.encrypt (wordBytes chacha1.key.val) chacha1.counter_nonce.val[0]!.bv
        (wordBytes (chacha1.counter_nonce.val.drop 1)) (bvs inout.val) := by
    simpa [WP.uncurry'_pair, uncurry_apply_pair] using hp
  have hct' : bvs ct.val =
      chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) := by
    rw [hct, hkey1, hbv1, hnonce1]
  have hctlen : ct.length = inout.length := by
    have h := congrArg List.length hct'
    simp only [bvs_length] at h
    have hk : (bvs key.val).length = 32 := by simp [bvs]
    have hn : (bvs nonce.val).length = 12 := by simp [bvs]
    rw [vg.length_encrypt _ _ _ _ hk hn] at h
    simpa [Slice.length, bvs_length] using h
  have hlenEq : ct.len = inout.len :=
    UScalar.eq_of_val_eq (by simp [Slice.length, hctlen])
  obtain ⟨padA, hpadA, hpadAp⟩ := wp_spec_eq_ok _ _ (padBytes_spec aad.len)
  rcases hpadAp with ⟨hpadAb, -⟩
  obtain ⟨lenA, hlenA, hlenAb⟩ := wp_spec_eq_ok _ _ (leBytes_spec aad.len)
  obtain ⟨padC, hpadC, hpadCp⟩ := wp_spec_eq_ok _ _ (padBytes_spec ct.len)
  rcases hpadCp with ⟨hpadCb, -⟩
  obtain ⟨lenC, hlenC, hlenCb⟩ := wp_spec_eq_ok _ _ (leBytes_spec ct.len)
  have hA16 := pad_is_pad16 aad padA hpadAb
  have hC16 := pad_is_pad16 ct padC hpadCb
  have hAlen := le_is_len aad lenA hlenAb
  have hClen := le_is_len ct lenC hlenCb
  have hC16i : bvs padC.val = chacha20poly1305.pad16 (bvs inout.val) :=
    pad_is_pad16 inout padC (by rw [hpadCb, hlenEq])
  have hCleni := le_is_len inout lenC (by rw [hlenCb, hlenEq])
  cases «seal» with
  | true =>
    simp only [eq_self, ite_true, hcipher, hpadA, bind_leBytes, hlenA, bind_ok, uncurry_apply_pair,
      Aeneas.Std.bind_assoc, hpadC, hlenC]
    rw [macRun_ok]
    change ((do
      let tag ← macRun (to_slice_mut_back s4) aad padA ct padC lenA lenC
      ok (tag, ct)) ⦃ r =>
      bvs r.2.val = chacha20.encrypt (bvs key.val) 1 (bvs nonce.val) (bvs inout.val) ∧
        r.2.length = inout.length ∧
        bvs r.1.val = poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
          (chacha20poly1305.macData (bvs aad.val) (bvs r.2.val)) ⦄)
    apply WP.spec_bind (hpoly (to_slice_mut_back s4) aad padA ct padC lenA lenC hA16 hC16 hAlen hClen)
    intro tag htag
    refine (WP.spec_ok _).2 ⟨hct', hctlen, ?_⟩
    rw [htag, hpk]
  | false =>
    simp only [Bool.false_eq_true, ite_false, hcipher, hpadA, bind_leBytes, hlenA, bind_ok,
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
      (hpoly (to_slice_mut_back s4) aad padA inout padC lenA lenC hA16 hC16i hAlen hCleni)
    intro tag htag
    refine (WP.spec_ok _).2 ⟨hct', hctlen, ?_⟩
    rw [htag, hpk]

/-- CPUs with neither VG ChaCha20-Poly1305 nor SSE4.1, sealing `len` bytes.
`Poly1305Mac` stands in for the scalar (and SSE2-lane) Poly1305 calls, so a
theorem that assumes this does not earn a ✓. -/
def RunsSeparateSeal (len : Nat) : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  (∃ s, low.x86_64.chacha20.VgState.uninit = ok s) ∧
  ∃ (va : Option low.x86_64.cpu.HaveAvx512Vl) (vb : Option low.x86_64.cpu.HaveAvx2)
    (vs : Option low.x86_64.cpu.HaveSsse3),
    low.x86_64.cpu.HaveAvx512Vl.check = ok va ∧
    low.x86_64.cpu.HaveAvx2.check = ok vb ∧
    low.x86_64.cpu.HaveSsse3.check = ok vs ∧
    (¬ (va.isSome ∨ vb.isSome) → vs.isSome → LinuxBuild) ∧
    low.x86_64.cpu.HaveSse41.check = ok none ∧
    (∀ l : Usize, l.val = len →
      low.x86_64.cpu.HaveVgChaCha20Poly1305.check_seal l = ok none) ∧
    Poly1305Mac

/-- As `RunsSeparateSeal`, for an open, which also reads `assert_held` to
compare tags. -/
def RunsSeparateOpen (len : Nat) : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  low.entry.Entry.assert_held = ok () ∧
  (∃ s, low.x86_64.chacha20.VgState.uninit = ok s) ∧
  ∃ (va : Option low.x86_64.cpu.HaveAvx512Vl) (vb : Option low.x86_64.cpu.HaveAvx2)
    (vs : Option low.x86_64.cpu.HaveSsse3),
    low.x86_64.cpu.HaveAvx512Vl.check = ok va ∧
    low.x86_64.cpu.HaveAvx2.check = ok vb ∧
    low.x86_64.cpu.HaveSsse3.check = ok vs ∧
    (¬ (va.isSome ∨ vb.isSome) → vs.isSome → LinuxBuild) ∧
    low.x86_64.cpu.HaveSse41.check = ok none ∧
    (∀ l : Usize, l.val = len →
      low.x86_64.cpu.HaveVgChaCha20Poly1305.check_open l = ok none) ∧
    Poly1305Mac

theorem separate_seal_spec
    (hu : ∃ s, low.x86_64.chacha20.VgState.uninit = ok s)
    (va : Option low.x86_64.cpu.HaveAvx512Vl) (vb : Option low.x86_64.cpu.HaveAvx2)
    (vs : Option low.x86_64.cpu.HaveSsse3)
    (ha : low.x86_64.cpu.HaveAvx512Vl.check = ok va)
    (hb : low.x86_64.cpu.HaveAvx2.check = ok vb)
    (hs : low.x86_64.cpu.HaveSsse3.check = ok vs)
    (hlinux : ¬ (va.isSome ∨ vb.isSome) → vs.isSome → LinuxBuild)
    (hpoly : Poly1305Mac)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.generic.chacha20poly1305.seal key nonce aad inout ⦃ r =>
      r.2.length = inout.length ∧
      (bvs r.2.val, bvs r.1.val) =
        chacha20poly1305.seal (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val) ⦄ := by
  unfold low.generic.chacha20poly1305.seal
  apply WP.spec_mono (generic_cipher_spec hu va vb vs ha hb hs hlinux hpoly key nonce aad inout true hl)
  rintro ⟨tag, ct⟩ ⟨hbytes, hlenr, htag⟩
  refine ⟨hlenr, ?_⟩
  have htag' : bvs tag.val =
      poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
        (chacha20poly1305.macData (bvs aad.val) (bvs ct.val)) := by
    simpa [eq_self, ite_true] using htag
  simp [chacha20poly1305.seal, hbytes, htag']

theorem separate_open_spec
    (hheld : low.entry.Entry.assert_held = ok ())
    (hu : ∃ s, low.x86_64.chacha20.VgState.uninit = ok s)
    (va : Option low.x86_64.cpu.HaveAvx512Vl) (vb : Option low.x86_64.cpu.HaveAvx2)
    (vs : Option low.x86_64.cpu.HaveSsse3)
    (ha : low.x86_64.cpu.HaveAvx512Vl.check = ok va)
    (hb : low.x86_64.cpu.HaveAvx2.check = ok vb)
    (hs : low.x86_64.cpu.HaveSsse3.check = ok vs)
    (hlinux : ¬ (va.isSome ∨ vb.isSome) → vs.isSome → LinuxBuild)
    (hpoly : Poly1305Mac)
    (key : Std.Array U8 32#usize) (nonce : Std.Array U8 12#usize)
    (aad inout : Slice U8) (tag : Std.Array U8 16#usize) (hl : inout.length ≤ 2 ^ 38 - 64) :
    low.generic.chacha20poly1305.open key nonce aad inout tag ⦃ r =>
      let o := chacha20poly1305.open (bvs key.val) (bvs nonce.val) (bvs aad.val) (bvs inout.val)
        (bvs tag.val)
      r.2.length = inout.length ∧ r.1 = o.2 ∧ (o.2 → bvs r.2.val = o.1) ⦄ := by
  unfold low.generic.chacha20poly1305.open
  apply WP.spec_bind
    (generic_cipher_spec hu va vb vs ha hb hs hlinux hpoly key nonce aad inout false hl)
  rintro ⟨actual, pt⟩ ⟨hpt, hlenr, htag⟩
  simp only [lift, bind_ok]
  apply WP.spec_bind (ct_equal_spec hheld (Array.to_slice actual) (Array.to_slice tag))
  intro b hb
  have htag' : bvs actual.val =
      poly1305.mac (chacha20poly1305.otk (bvs key.val) (bvs nonce.val))
        (chacha20poly1305.macData (bvs aad.val) (bvs inout.val)) := by
    simpa [Bool.false_eq_true, ite_false] using htag
  refine (WP.spec_ok _).2 ?_
  simp only [chacha20poly1305.open, Array.to_slice, Slice.from_val] at hb ⊢
  have hb' : b = (bvs actual.val == bvs tag.val) := by
    rw [hb]
    by_cases hv : actual.val = tag.val
    · simp [hv]
    · have hneq : (bvs actual.val == bvs tag.val) = false := by
        rw [Bool.eq_false_iff]
        intro hbeq
        exact hv ((bvs_inj _ _).1 (beq_iff_eq.1 hbeq))
      simp [hv, hneq]
  refine ⟨hlenr, ?_, fun _ => by rw [hpt]⟩
  rw [hb', htag']

theorem seals_separate (len : Nat) (h : RunsSeparateSeal len) : Seals len := by
  rcases h with ⟨he, ⟨su, hu⟩, ⟨va, vb, vs, ha, hb, hs, hlinux, hsse, hchk, hpoly⟩⟩
  refine ⟨he, fun key nonce aad inout hlen hl => ?_⟩
  unfold low.x86_64.chacha20poly1305.seal
  have hlenv : (Slice.len inout).val = len := by simp [hlen]
  simp only [hchk (Slice.len inout) hlenv, hsse, bind_ok]
  exact separate_seal_spec ⟨su, hu⟩ va vb vs ha hb hs hlinux hpoly key nonce aad inout (hlen.symm ▸ hl)

theorem opens_separate (len : Nat) (h : RunsSeparateOpen len) : Opens len := by
  rcases h with ⟨he, hheld, ⟨su, hu⟩, ⟨va, vb, vs, ha, hb, hs, hlinux, hsse, hchk, hpoly⟩⟩
  refine ⟨he, fun key nonce aad inout tag hlen hl => ?_⟩
  unfold low.x86_64.chacha20poly1305.open
  have hlenv : (Slice.len inout).val = len := by simp [hlen]
  simp only [hchk (Slice.len inout) hlenv, hsse, bind_ok]
  exact separate_open_spec hheld ⟨su, hu⟩ va vb vs ha hb hs hlinux hpoly key nonce aad inout tag
    (hlen.symm ▸ hl)

end rind.x86_64

