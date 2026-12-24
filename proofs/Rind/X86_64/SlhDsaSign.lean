module
public import Rind.X86_64.SlhDsaXmss
public import Rind.X86_64.SlhDsaApi
import Rind.Bytes
@[expose] public section

/-! SLH-DSA signing and key generation against FIPS 205, for every
parameter set of table 2: `ht_sign` is algorithm 12, `sign_internal` and
`KeyPair::sign_internal` are algorithm 19, `top_root`, `KeyPair::from_seeds`,
`public_key`, and `from_secret_key` are algorithm 18, and the API's
`KeyPair::sign` and `KeyPair::generate` are `slh_sign` (algorithm 22) and
`slh_keygen` (algorithm 21), of the bytes the system random source draws. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaSign

open rind.x86_64.slhdsa

open mid.slhdsa SlhDsaAddress SlhDsaDigits SlhDsaHash SlhDsaChains SlhDsaTreehash SlhDsaVerify
  SlhDsaFors SlhDsaXmss SlhDsaMessage SlhDsaApi SlhDsaGlue SlhDsaLanes

private theorem lift_eq_spec {α : Type} (x : α) : lift x ⦃ y => y = x ⦄ := by
  simp only [lift, WP.spec_ok]

theorem length_xmssSign (P : Params) (hn : P.n ≤ 32) (M skSeed : List Byte) (idx : Nat)
    (pkSeed ADRS : List Byte) : (xmssSign P M skSeed idx pkSeed ADRS).length = xmssLen P := by
  simp only [xmssSign, List.length_append]
  rw [length_wotsSign P hn, length_flatMap_range _ P.n P.hp (fun j _ => length_xmssNode P hn _ _ _ _ _),
    xmssLen, Nat.add_mul]

/-- Layer `j`'s XMSS signature in algorithm 12's hypertree signature. -/
def htLayer (P : Params) (skSeed pkSeed M : List Byte) (idxTree idxLeaf j : Nat) : List Byte :=
  xmssSign P (htRoot P skSeed pkSeed M idxTree j) skSeed (htLeaf P idxTree idxLeaf j) pkSeed
    (adrs j (idxTree / 2 ^ (j * P.hp)) 0 0 0 0)

theorem htLeaf_lt (P : Params) (idxTree idxLeaf : Nat) (h : idxLeaf < 2 ^ P.hp) (j : Nat) :
    htLeaf P idxTree idxLeaf j < 2 ^ P.hp := by
  cases j with
  | zero => exact h
  | succ j => exact Nat.mod_lt _ (by positivity)

set_option maxHeartbeats 1000000 in
private theorem ht_sign_loop_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK)
    (P : Params) (hP : SlhDsaHt.HtBounds P) (hhp3 : 3 ≤ P.hp) (hhp30 : P.hp ≤ 30)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n len hp xl : Usize) (hN : inst.N = ok n)
    (hn : n.val = P.n) (hLEN : inst.LEN = ok len) (hlen : len.val = P.len) (hHP : inst.HP = ok hp)
    (hhp : hp.val = P.hp) (hxl : xl.val = xmssLen P) (lanes : Usize)
    (hlanes : mid.slhdsa.lanes inst = ok lanes) (hL : lanes.val = 4 ∨ lanes.val = 8)
    (M : List Byte) (tree0 leaf0 : Nat) (hleaf0 : leaf0 < 2 ^ P.hp)
    (iter : core.ops.range.Range Usize) (layers : Slice U8) (root : Std.Array U8 32#usize)
    (tree : U64) (idx_leaf : U32) (wots_addr tree_addr : Address)
    (he : iter.end.val = P.d) (hi : iter.start.val ≤ P.d)
    (hll : layers.length = P.d * xmssLen P)
    (hl : ∀ j < iter.start.val, chunk (xmssLen P) j (bv layers.val) =
      htLayer P skSeed pkSeed M tree0 leaf0 j)
    (htr : tree.val = tree0 / 2 ^ (iter.start.val * P.hp))
    (hlf : idx_leaf.val = htLeaf P tree0 leaf0 iter.start.val)
    (hrt : nodeBytes P.n root = htRoot P skSeed pkSeed M tree0 iter.start.val)
    (hwa : ∃ l t ty kp c i, bytes wots_addr = adrs l t ty kp c i)
    (hta : ∃ l t ty kp c i, t < 2 ^ 64 ∧ bytes tree_addr = adrs l t ty kp c i) :
    mid.slhdsa.ht_sign_loop inst xl iter hasher layers root tree idx_leaf wots_addr tree_addr ⦃ r =>
      r.length = P.d * xmssLen P ∧
      ∀ j < P.d, chunk (xmssLen P) j (bv r.val) = htLayer P skSeed pkSeed M tree0 leaf0 j ⦄ := by
  have hhp32 := hP.hp32
  unfold mid.slhdsa.ht_sign_loop
  apply loop.spec_decr_nat (fun x => P.d - x.1.start.val)
    (fun x => x.1.end.val = P.d ∧ x.1.start.val ≤ P.d ∧ x.2.1.length = P.d * xmssLen P ∧
      (∀ j < x.1.start.val, chunk (xmssLen P) j (bv x.2.1.val) =
        htLayer P skSeed pkSeed M tree0 leaf0 j) ∧
      x.2.2.2.1.val = tree0 / 2 ^ (x.1.start.val * P.hp) ∧
      x.2.2.2.2.1.val = htLeaf P tree0 leaf0 x.1.start.val ∧
      nodeBytes P.n x.2.2.1 = htRoot P skSeed pkSeed M tree0 x.1.start.val ∧
      (∃ l t ty kp c i, bytes x.2.2.2.2.2.1 = adrs l t ty kp c i) ∧
      (∃ l t ty kp c i, t < 2 ^ 64 ∧ bytes x.2.2.2.2.2.2 = adrs l t ty kp c i))
  · rintro ⟨it, ly, rt, tr, lf, wa, ta⟩ ⟨he', hi', hll', hl', htr', hlf', hrt', hwa', hta'⟩
    simp only at he' hi' hll' hl' htr' hlf' hrt' hwa' hta' ⊢
    unfold mid.slhdsa.ht_sign_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj : it.start.val < P.d := by omega
      step with lift_eq_spec (UScalar.cast .U32 it.start) as ⟨i1, hi1⟩
      have hi1' : i1.val = it.start.val := by
        rw [hi1]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by simp; have := hP.d32; omega)
      obtain ⟨tl, tt, tty, tkp, tc, ti, htt, hta0⟩ := hta'
      step with set_layer_spec ta i1 as ⟨ta1, hta1⟩
      have hta1' : bytes ta1 = adrs it.start.val tt tty tkp tc ti := by
        rw [hta1, hta0, setLayerAddress_adrs, hi1']
      step with set_tree_spec ta1 tr (by rw [hta1']; exact SlhDsaHt.adrs_tree_hi _ _ _ _ _ _ htt) as
        ⟨ta2, hta2⟩
      have hta2' : bytes ta2 = adrs it.start.val tr.val tty tkp tc ti := by
        rw [hta2, hta1', setTreeAddress_adrs]
      obtain ⟨wl, wt, wty, wkp, wc, wi, hwa0⟩ := hwa'
      step with copy_subtree_spec wa ta2 as ⟨wa1, hwa1⟩
      have hwa1' : bytes wa1 = adrs it.start.val tr.val wty wkp wc wi := by
        rw [hwa1, hta2', hwa0, copySubtree_adrs]
      step with set_keypair_spec wa1 lf as ⟨wa2, hwa2⟩
      have hwa2' : bytes wa2 = adrs it.start.val tr.val wty lf.val wc wi := by
        rw [hwa2, hwa1', setKeyPairAddress_adrs]
      have hmax : P.d * xmssLen P ≤ Usize.max := by rw [← hll']; exact ly.property
      step with Usize.mul_spec (x := it.start) (y := xl) (by
        rw [hxl]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hmax) as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step with Usize.mul_spec (x := i3) (y := xl) (by
        rw [hxl, hi3]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hmax) as ⟨i4, hi4⟩
      have hi2' : i2.val = it.start.val * xmssLen P := by rw [hi2, hxl]
      have hi4' : i4.val = it.start.val * xmssLen P + xmssLen P := by rw [hi4, hi3, hxl]; ring
      have hle : it.start.val * xmssLen P + xmssLen P ≤ P.d * xmssLen P :=
        mul_add_le it.start.val P.d (xmssLen P) hj
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := i2, «end» := i4 } ly (by show i2.val ≤ i4.val; omega)
        (by show i4.val ≤ ly.length; omega) as ⟨s, back, hsv, hsl, hback⟩
      have hlflt : lf.val < 2 ^ P.hp := by rw [hlf']; exact htLeaf_lt P tree0 leaf0 hleaf0 _
      have hxl' : xmssLen P = (P.len + P.hp) * P.n := rfl
      step with merkle_sign_spec inst P hasher pkSeed skSeed hH n len hp hN hn hP.n hLEN hlen hHP hhp
        hhp3 hhp30 lanes hlanes hL s (by rw [hsl, ← hxl']; show i4.val - i2.val = _; omega) rt wa2 ta2
        it.start.val tr.val wty lf.val wc wi tty tkp tc ti hwa2' hta2' lf (Or.inl hlflt)
        as ⟨s1, root1, hs1l, hroot1, hs1⟩
      simp only [low.ct.into_public, hHP, bind_ok]
      step as ⟨i7, hi7⟩
      have hi7' : i7.val = 2 ^ P.hp := by
        have h64 : 2 ^ P.hp < U64.size := by
          rw [U64.size_def]
          exact Nat.pow_lt_pow_right (by norm_num) (by simp [U64.numBits]; omega)
        rw [hi7, Nat.shiftLeft_eq, Nat.one_mul, hhp]
        exact Nat.mod_eq_of_lt h64
      step as ⟨i8, hi8⟩
      step with lift_eq_spec (tr &&& i8) as ⟨i9, hi9⟩
      have hi9' : i9.val = tr.val % 2 ^ P.hp := by
        rw [hi9, UScalar.val_and, hi8, hi7', Nat.and_two_pow_sub_one_eq_mod]
      step with lift_eq_spec (UScalar.cast .U32 i9) as ⟨lf1, hlf1⟩
      have hlf1' : lf1.val = tr.val % 2 ^ P.hp := by
        have hlt2 : tr.val % 2 ^ P.hp < 2 ^ 32 :=
          lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hhp32)
        rw [hlf1, UScalar.cast_val_mod_pow_of_inBounds_eq .U32 i9 (by simp; omega), hi9']
      step as ⟨tr1, htr1⟩
      have htr1' : tr1.val = tr.val / 2 ^ P.hp := by
        rw [htr1, Nat.shiftRight_eq_div_pow, hhp]
      have hs1l' : s1.val.length = xmssLen P := by
        have : s1.length = xmssLen P := by rw [hs1l, hsl, hi4', hi2']; omega
        exact this
      have hlyl : ly.val.length = P.d * xmssLen P := hll'
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, ?_, ?_, ?_, ⟨_, _, _, _, _, _, hwa2'⟩,
        ⟨_, _, _, _, _, _, tr.hBounds, hta2'⟩, by omega⟩
      · show (back s1).val.length = _
        rw [hback, Slice.setSlice!_val, List.length_setSlice!]
        exact hlyl
      · intro j hj'
        rw [hk] at hj'
        rw [hback, Slice.setSlice!_val, hi2', chunk_write (xmssLen P) P.d it.start.val j ly.val s1.val hs1l' hj hlyl]
        by_cases hjj : j = it.start.val
        · rw [ite_eq_left hjj, hs1 hlflt, hrt', hlf', htr', hjj]
          rfl
        · rw [ite_eq_right hjj]
          exact hl' j (by omega)
      · rw [hk, htr1', htr', Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_mul, Nat.one_mul]
      · rw [hk, hlf1', htr']
        rfl
      · rw [hk, hroot1, htr']
        rfl
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = P.d := by omega
      rw [hst] at hl'
      exact ⟨hll', hl'⟩
  · exact ⟨he, hi, hll, hl, htr, hlf, hrt, hwa, hta⟩

/-- `ht_sign`: algorithm 12's hypertree signature of `root`'s first `n`
bytes, with the bottom layer's key pair `idx_leaf` of tree `tree`. -/
theorem ht_sign_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK)
    (P : Params) (hP : SlhDsaHt.HtBounds P) (hhp3 : 3 ≤ P.hp) (hhp30 : P.hp ≤ 30)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n len hp xl : Usize) (hN : inst.N = ok n)
    (hn : n.val = P.n) (hLEN : inst.LEN = ok len) (hlen : len.val = P.len) (hHP : inst.HP = ok hp)
    (hhp : hp.val = P.hp) (hXL : inst.XMSS_LEN = ok xl) (hxl : xl.val = xmssLen P) (lanes : Usize)
    (hlanes : mid.slhdsa.lanes inst = ok lanes) (hL : lanes.val = 4 ∨ lanes.val = 8)
    (layers : Slice U8) (hlayers : layers.length = P.d * xmssLen P) (root : Std.Array U8 32#usize)
    (tree : U64) (idx_leaf : U32) (hleaf : idx_leaf.val < 2 ^ P.hp) :
    mid.slhdsa.ht_sign inst hasher layers root tree idx_leaf ⦃ r =>
      r.length = layers.length ∧
      bv r.val = htSign P (nodeBytes P.n root) skSeed pkSeed tree.val idx_leaf.val ⦄ := by
  have hn32 : P.n ≤ 32 := by rcases hP.n with h | h | h <;> omega
  have hxl0 : 0 < xmssLen P := by
    simp only [xmssLen]
    exact Nat.mul_pos (by omega) (by rcases hP.n with h | h | h <;> omega)
  unfold mid.slhdsa.ht_sign
  step with SlhDsaAddress.new_spec mid.slhdsa.WOTS_HASH as ⟨wa, hwa⟩
  step with SlhDsaAddress.new_spec mid.slhdsa.TREE as ⟨ta, hta⟩
  simp only [hXL, bind_ok]
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = P.d := by
    rw [hi2]
    simp only [Slice.len_val, hxl]
    rw [hlayers, Nat.mul_div_cancel _ hxl0]
  apply WP.spec_mono (ht_sign_loop_spec inst P hP hhp3 hhp30 hasher pkSeed skSeed hH n len hp xl hN hn
    hLEN hlen hHP hhp hxl lanes hlanes hL (nodeBytes P.n root) tree.val idx_leaf.val hleaf
    { start := 0#usize, «end» := i2 } layers root tree idx_leaf wa ta hi2' (by simp) hlayers
    (by simp) (by simp) rfl rfl ⟨0, 0, _, 0, 0, 0, by rw [hwa, adrs0_eq, setTypeAndClear_adrs]⟩
    ⟨0, 0, _, 0, 0, 0, by norm_num, by rw [hta, adrs0_eq, setTypeAndClear_adrs]⟩)
  intro r ⟨hrl, hr⟩
  refine ⟨by rw [hrl, hlayers], ?_⟩
  rw [htSign_eq P hn32 hP.hp32 hP.d0 _ _ _ _ _ hleaf]
  apply eq_of_chunks (xmssLen P) P.d
  · simp only [bv, List.length_map]
    exact hrl
  · rw [length_flatMap_range _ (xmssLen P) P.d (fun j _ => length_xmssSign P hn32 _ _ _ _ _)]
  · intro j hj
    rw [chunk_flatMap _ (xmssLen P) P.d j (fun j _ => length_xmssSign P hn32 _ _ _ _ _) hj, hr j hj]
    rfl

/-! ## Signing -/

/-- Every set of table 2 builds trees of at least a group of eight lanes. -/
theorem signBounds (P : Params) (hP : P ∈ all) :
    3 ≤ P.a ∧ 3 ≤ P.hp ∧ P.hp ≤ 30 ∧ xmssLen P ≤ 2592 := by
  rcases mem_all P hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide, by decide, by decide⟩

theorem lanes_eq {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (b : Bool)
    (hS : inst.SHAKE = ok b) (h8 : ∃ b8, low.generic.keccak4x.sha3_keccak8x_available = ok b8) :
    ∃ lanes, mid.slhdsa.lanes inst = ok lanes ∧ (lanes.val = 4 ∨ lanes.val = 8) := by
  obtain ⟨b8, h8⟩ := h8
  unfold mid.slhdsa.lanes
  simp only [hS, h8, bind_ok]
  split <;> (try split) <;> exact ⟨_, rfl, by simp⟩

/-- `fors_sign` reads only the bytes that hold its `k a` bits. -/
theorem forsSign_take (P : Params) (ha : 0 < P.a) (md skSeed pkSeed ADRS : List Byte) (t : Nat)
    (ht : P.k * P.a ≤ 8 * t) :
    forsSign P (md.take t) skSeed pkSeed ADRS = forsSign P md skSeed pkSeed ADRS := by
  simp only [forsSign, base2b_take md P.a P.k t ha ht]

/-- `sign_internal`: FIPS 205's `slh_sign_internal(prefix || M, SK, addrnd)`
(algorithm 19), for any parameter set of table 2, given that the multilane
glue's CPU checks return (`Glue`). -/
theorem sign_internal_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params) (hP : P ∈ all)
    (hc : Consts inst P) (hg : Glue) (sk pre message addrnd signature : Slice U8)
    (hsk : sk.length = 4 * P.n) (haddrnd : addrnd.length = P.n)
    (hsig : signature.length = P.sigLen) (hmsg : pre.length + message.length ≤ maxInput - 256)
    /- armv7: (h32 : pre.length < 2 ^ 32 ∧ message.length < 2 ^ 32) -/ :
    mid.slhdsa.sign_internal inst sk pre message addrnd signature ⦃ r =>
      r.length = signature.length ∧
      bv r.val = signInternal P (bv pre.val ++ bv message.val) (bv sk.val) (bv addrnd.val) ⦄ := by
  have hS := hc.shake
  obtain ⟨n, hN, hn⟩ := hc.n
  obtain ⟨hz, hHz, hhz⟩ := hc.h
  obtain ⟨a, hA, ha⟩ := hc.a
  obtain ⟨k, hK, hk⟩ := hc.k
  obtain ⟨hp, hHP, hhp⟩ := hc.hp
  obtain ⟨len, hLEN, hlen⟩ := hc.len
  obtain ⟨fl, hFL, hfl⟩ := hc.fors_len
  obtain ⟨xl, hXL, hxl⟩ := hc.xmss_len
  have hM := msgBounds P hP
  have hF := forsBounds P hP
  have hT := htBounds P hP
  have hsl := sigLen_eq P hP
  obtain ⟨ha3, hhp3, hhp30, -⟩ := signBounds P hP
  obtain ⟨lanes, hlanes, hLn⟩ := lanes_eq inst _ hS (keccak8x_available_ok h3)
  have hn32 : P.n ≤ 32 := by rcases hM.n with h | h | h <;> omega
  have hm := hM.m
  have hm49 := hM.m49
  unfold mid.slhdsa.sign_internal
  simp only [hN, bind_ok]
  step with core.slice.Slice.split_at.spec sk n (by rw [hsk, hn]; omega)
    as ⟨sk_seed, sk1, hssl, hs1l, hss, hs1⟩
  step with core.slice.Slice.split_at.spec sk1 n (by rw [hs1l, hsk, hn]; omega)
    as ⟨sk_prf, pk, hspl, hpkl, hsp, hpk⟩
  step with core.slice.Slice.split_at.spec pk n (by rw [hpkl, hs1l, hsk, hn]; omega)
    as ⟨pk_seed, pk_root, hpsl, hprl, hps, hpr⟩
  step with SlhDsaHash.new_spec hb h512 inst P n hN hn hM.n hS pk_seed sk_seed (by rw [hpsl, hn])
    (by rw [hssl, hn]) as ⟨hasher, hhps, hhss, hkey⟩
  have hHs := hashes_of_keyed hg hb h512 h3 inst P hM.n n hN hn hS hasher hkey
  rw [hhps, hhss] at hHs
  step with prf_msg_spec hb h512 h3 inst P hM.n n hN hn hS sk_prf addrnd pre message
    (by rw [hspl, hn]) haddrnd hmsg /- armv7: h32 -/ as ⟨R, hR⟩
  simp only [low.ct.into_public, bind_ok]
  step as ⟨s, hs⟩
  step with core.slice.Slice.split_at.spec s n (by simp [Slice.length, hs]; omega)
    as ⟨r1, r1', hr1l, _, hr1, _⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := n } signature
    (by show n.val ≤ signature.length; rw [hsig, hsl, hn]; omega) as ⟨s1, back1, hs1v, hs1len, hback1⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s1 r1
    (by rw [hs1len, hr1l]) as ⟨s2, hs2⟩
  have hr1v : bv r1.val = nodeBytes P.n R := by
    rw [hr1, hs, hn]
    simp [nodeBytes, bv, List.map_take]
  step with hash_message_spec hb h512 h3 inst P hM n k a hz hp hN hn hK hk hA ha hHz hhz hHP hhp hS
    r1 pk_seed pk_root pre message (by rw [hr1l, hn]) (by rw [hpsl, hn])
    (by rw [hprl, hpkl, hs1l, hsk, hn]; omega) (by omega) /- armv7: h32 -/ as ⟨md, tree, idx_leaf, hmd, htree, hleaf⟩
  step with SlhDsaAddress.new_spec as ⟨fa, hfa⟩
  have hfa' : bytes fa = adrs 0 0 3 0 0 0 := by
    rw [hfa, adrs0_eq, setTypeAndClear_adrs]
    simp [mid.slhdsa.FORS_TREE]
  step with set_tree_spec fa tree (by rw [hfa']; simp [adrs, toByte_zero]) as ⟨fa1, hfa1⟩
  step with set_keypair_spec fa1 idx_leaf as ⟨fa2, hfa2⟩
  have hfa2' : bytes fa2 = adrs 0 tree.val 3 idx_leaf.val 0 0 := by
    rw [hfa2, hfa1, hfa', setTreeAddress_adrs, setKeyPairAddress_adrs]
  have hsig1len : (back1 s2).length = signature.length := by
    simp only [Slice.length, hback1, List.length_setSlice!]
  step with core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := n } (back1 s2)
    (by show n.val ≤ (back1 s2).length; rw [hsig1len, hsig, hsl, hn]; omega)
    as ⟨s3, back3, hs3v, hs3len, hback3⟩
  simp only [hFL, bind_ok]
  step with core.slice.Slice.split_at_mut.spec s3 fl (by rw [hs3len, hsig1len, hsig, hsl, hfl, hn]; omega)
    as ⟨fors, layers, back4, hforsl, hlayl, hforsv, hlayv, hback4⟩
  step as ⟨s4, hs4⟩
  have hs4v : s4.val = md.val := by rw [hs4]; simp
  have hs4l : s4.length = 49 := by simp [Slice.length, hs4v]
  have hleaf' : idx_leaf.val < 2 ^ P.hp := by
    rw [hleaf]
    exact Nat.mod_lt _ (by positivity)
  step with fors_sign_spec inst P hF ha3 hasher _ _ hHs n a k hN hn hA ha hK hk lanes hlanes hLn fors s4
    (by rw [hforsl, hfl, Nat.mul_assoc]) (by rw [hs4l]; omega) fa2 0 tree.val 3 idx_leaf.val 0 0
    (by scalar_tac) hfa2' as ⟨fpk, fors1, hfors1l, hfors1, hfpk⟩
  step with ht_sign_spec inst P hT hhp3 hhp30 hasher _ _ hHs n len hp xl hN hn hLEN hlen hHP hhp hXL
    hxl lanes hlanes hLn layers (by rw [hlayl, hs3len, hsig1len, hsig, hsl, hfl, hn]; omega) fpk tree
    idx_leaf hleaf' as ⟨layers1, hl1l, hl1⟩
  obtain ⟨hcatv, -⟩ := hback4 fors1 layers1 (by rw [hfors1l, hforsl]) (by rw [hl1l, hlayl])
  have hr1l' : r1.val.length = n.val := hr1l
  have hnsig : r1.val.length ≤ signature.val.length := by
    rw [hr1l']
    show n.val ≤ signature.length
    rw [hsig, hsl, hn]
    omega
  have hsig1v : (back1 s2).val = r1.val ++ signature.val.drop n.val := by
    rw [hback1, hs2, rind.spec.setSlice!_zero _ _ hnsig, hr1l']
  have hfin : (back3 (back4 (fors1, layers1))).val = r1.val ++ (fors1.val ++ layers1.val) := by
    have hl : (fors1.val ++ layers1.val).length = (signature.val.drop r1.val.length).length := by
      simp only [Slice.length] at *
      simp only [List.length_append, List.length_drop]
      omega
    rw [hback3, hcatv, hsig1v, ← hr1l']
    simpa using rind.spec.setSlice!_append r1.val (signature.val.drop r1.val.length) []
      (fors1.val ++ layers1.val) hl
  refine ⟨?_, ?_⟩
  · show (back3 _).val.length = signature.val.length
    rw [hback3, List.length_setSlice!]
    exact hsig1len
  -- The spec's pieces of `SK` are rind's slices.
  have hSKs : (bv sk.val).take P.n = bv sk_seed.val := by
    rw [hss, hn]
    simp [bv, List.map_take]
  have hSKp : ((bv sk.val).drop P.n).take P.n = bv sk_prf.val := by
    rw [hsp, hs1, hn]
    simp [bv, List.map_take, List.map_drop]
  have hPKs : ((bv sk.val).drop (2 * P.n)).take P.n = bv pk_seed.val := by
    rw [hps, hpk, hs1, hn]
    simp [bv, List.map_take, List.map_drop, List.drop_drop, two_mul]
  have hPKr : ((bv sk.val).drop (3 * P.n)).take P.n = bv pk_root.val := by
    have hskl : sk.val.length = 4 * P.n := hsk
    rw [hpr, hpk, hs1, hn, List.take_of_length_le (by simp [bv, hskl]; omega)]
    simp only [bv, List.map_drop, List.drop_drop]
    congr 1
    omega
  have hD : digestIndices P (Hmsg P (bv r1.val) (bv pk_seed.val) (bv pk_root.val)
      (bv pre.val ++ bv message.val)) =
      ((Hmsg P (bv r1.val) (bv pk_seed.val) (bv pk_root.val) (bv pre.val ++ bv message.val)).take
        ((P.k * P.a + 7) / 8), tree.val, idx_leaf.val) := by
    rw [htree, hleaf]
    rfl
  have hADRS : setKeyPairAddress (setTypeAndClear (setTreeAddress adrs0 tree.val)
      rind.spec.slhdsa.FORS_TREE) idx_leaf.val =
      adrs 0 tree.val rind.spec.slhdsa.FORS_TREE idx_leaf.val 0 0 := by
    rw [adrs0_eq, setTreeAddress_adrs, setTypeAndClear_adrs, setKeyPairAddress_adrs]
  have hmdt : (Hmsg P (bv r1.val) (bv pk_seed.val) (bv pk_root.val) (bv pre.val ++ bv message.val)).take
      ((P.k * P.a + 7) / 8) = (bv s4.val).take ((P.k * P.a + 7) / 8) := by
    rw [← hmd, List.take_take, Nat.min_eq_left (by omega), hs4v]
  rw [hfin, bv_cat, bv_cat, hr1v, hfors1, hl1, hfpk]
  unfold signInternal
  simp only [hSKs, hSKp, hPKs, hPKr, ← hR, ← hr1v, hD, hADRS, hmdt]
  rw [forsSign_take P hF.a0 _ _ _ _ _ (by omega), forsPkFromSig_take P hF.a0 _ _ _ _ _ (by omega),
    List.append_assoc]

/-- `KeyPair::sign_internal`: `slh_sign_internal(prefix || M, SK, addrnd)` of
the key's `SK`, an array of `4 n` bytes. -/
theorem key_pair_sign_internal_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X PK : Type} {m : Usize} (inst : mid.slhdsa.Params X PK (Std.Array U8 m)) (P : Params)
    (hP : P ∈ all) (hc : Consts inst P) (hg : Glue)
    (has : inst.utilByteArraySecretKeyInst.coreconvertAsRefSelfSliceU8Inst =
      Array.Insts.CoreConvertAsRefSlice U8 m) (hm : m.val = 4 * P.n)
    (self : mid.slhdsa.KeyPair X PK (Std.Array U8 m)) (pre message addrnd : Slice U8)
    (haddrnd : addrnd.length = P.n) (hmsg : pre.length + message.length ≤ maxInput - 256)
    /- armv7: (h32 : pre.length < 2 ^ 32 ∧ message.length < 2 ^ 32) -/ :
    mid.slhdsa.KeyPair.sign_internal inst self pre message addrnd ⦃ r =>
      r.length = P.sigLen ∧
      bv r.val = signInternal P (bv pre.val ++ bv message.val) (bv self.secret_key.val) (bv addrnd.val) ⦄ := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨sl, hSL, hsl⟩ := hc.sig_len
  unfold mid.slhdsa.KeyPair.sign_internal
  simp only [he, hSL, bind_ok]
  step with alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 sl rfl as ⟨v, hv, hvl⟩
  simp only [alloc.vec.Vec.into_boxed_slice, bind_ok]
  simp only [show inst.utilByteArrayInst (T := Std.Array U8 m) = inst.utilByteArraySecretKeyInst from rfl,
    has, Array.Insts.CoreConvertAsRefSlice, Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
  have hdl : v.deref.length = P.sigLen := by
    simpa [alloc.vec.Vec.deref, Slice.length, alloc.vec.Vec.length, hsl] using hvl
  have hskl : self.secret_key.val.length = 4 * P.n := by rw [← hm]; simp
  step with sign_internal_spec hb h512 h3 inst P hP hc hg
    (Slice.from self.secret_key.val (by scalar_tac)) pre message addrnd v.deref
    (by simp only [Slice.length, Slice.from_val, hskl]) haddrnd hdl hmsg /- armv7: h32 -/ as ⟨sig, hsigl, hsig⟩
  simp only [low.ct.public_slice, WP.spec_ok]
  exact ⟨by rw [hsigl, hdl], by simpa only [Slice.from_val] using hsig⟩

/-! ## Key generation -/

/-- `top_root`: algorithm 18's `PK.root`, the root of the top layer's XMSS
tree. -/
theorem top_root_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params) (hP : P ∈ all)
    (hc : Consts inst P) (hg : Glue) (sk_seed pk_seed : Slice U8)
    (hsk : sk_seed.length = P.n) (hpk : pk_seed.length = P.n) :
    mid.slhdsa.top_root inst sk_seed pk_seed ⦃ r =>
      nodeBytes P.n r = xmssNode P (bv sk_seed.val) 0 P.hp (bv pk_seed.val)
        (setLayerAddress adrs0 (P.d - 1)) ⦄ := by
  have hS := hc.shake
  obtain ⟨n, hN, hn⟩ := hc.n
  obtain ⟨d, hD, hd⟩ := hc.d
  obtain ⟨hp, hHP, hhp⟩ := hc.hp
  obtain ⟨len, hLEN, hlen⟩ := hc.len
  obtain ⟨xl, hXL, hxl⟩ := hc.xmss_len
  have hM := msgBounds P hP
  have hT := htBounds P hP
  obtain ⟨-, hhp3, hhp30, hxl2592⟩ := signBounds P hP
  obtain ⟨lanes, hlanes, hLn⟩ := lanes_eq inst _ hS (keccak8x_available_ok h3)
  have hd0 := hT.d0
  have hd32 := hT.d32
  unfold mid.slhdsa.top_root
  step with SlhDsaHash.new_spec hb h512 inst P n hN hn hM.n hS pk_seed sk_seed hpk hsk
    as ⟨hasher, hhps, hhss, hkey⟩
  have hHs := hashes_of_keyed hg hb h512 h3 inst P hM.n n hN hn hS hasher hkey
  rw [hhps, hhss] at hHs
  step with SlhDsaAddress.new_spec mid.slhdsa.TREE as ⟨ta, hta⟩
  step with SlhDsaAddress.new_spec mid.slhdsa.WOTS_HASH as ⟨wa, hwa⟩
  simp only [hD, bind_ok]
  step with lift_eq_spec (UScalar.cast .U32 d) as ⟨i1, hi1⟩
  have hi1' : i1.val = P.d := by
    rw [hi1, ← hd]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 d (by simp; omega)
  step as ⟨i2, hi2⟩
  step with set_layer_spec as ⟨ta1, hta1⟩
  step with lift_eq_spec (UScalar.cast .U32 d) as ⟨i3, hi3⟩
  have hi3' : i3.val = P.d := by
    rw [hi3, ← hd]
    exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 d (by simp; omega)
  step as ⟨i4, hi4⟩
  step with set_layer_spec as ⟨wa1, hwa1⟩
  have hta1' : bytes ta1 = adrs (P.d - 1) 0 mid.slhdsa.TREE.val 0 0 0 := by
    rw [hta1, hta, adrs0_eq, setTypeAndClear_adrs, setLayerAddress_adrs, hi2, hi1']
  have hwa1' : bytes wa1 = adrs (P.d - 1) 0 mid.slhdsa.WOTS_HASH.val 0 0 0 := by
    rw [hwa1, hwa, adrs0_eq, setTypeAndClear_adrs, setLayerAddress_adrs, hi4, hi3']
  simp only [lift, Std.Array.to_slice_mut, bind_ok, hXL]
  have hxl' : xl.val ≤ 2592 := by omega
  step as ⟨s1, s1', back, hs1l, _, _, _, _⟩
  step with merkle_sign_spec inst P hasher _ _ hHs n len hp hN hn hM.n hLEN hlen hHP hhp hhp3 hhp30
    lanes hlanes hLn s1 (by rw [hs1l, hxl, xmssLen]) _ wa1 ta1 (P.d - 1) 0 _ 0 0 0 _ 0 0 0 hwa1'
    hta1' core.num.U32.MAX (Or.inr (by
      have : 2 ^ (P.hp + 1) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp [U32.rMax]; omega)) as ⟨sig, root1, _, hroot1, _⟩
  simp only [low.ct.into_public, WP.spec_ok]
  rw [hroot1, adrs0_eq, setLayerAddress_adrs]

/-- The translation's name for `Params`'s bound on the private key's array. -/
theorem utilByteArrayInst_secretKey {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) :
    inst.utilByteArrayInst (T := SK) = inst.utilByteArraySecretKeyInst := rfl

/-- `KeyPair::from_seeds`: algorithm 18's private key, `SK.seed || SK.prf ||
PK.seed || PK.root`. -/
theorem from_seeds_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X PK : Type} {m : Usize} (inst : mid.slhdsa.Params X PK (Std.Array U8 m)) (P : Params)
    (hP : P ∈ all) (hc : Consts inst P) (hg : Glue)
    (hB : IsBytes inst.utilByteArraySecretKeyInst) (hm : m.val = 4 * P.n)
    (sk_seed sk_prf pk_seed : Slice U8) (hss : sk_seed.length = P.n) (hsp : sk_prf.length = P.n)
    (hps : pk_seed.length = P.n) :
    mid.slhdsa.KeyPair.from_seeds inst sk_seed sk_prf pk_seed ⦃ key =>
      bv key.secret_key.val = (keygenInternal P (bv sk_seed.val) (bv sk_prf.val) (bv pk_seed.val)).1 ⦄ := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨n, hN, hn⟩ := hc.n
  have hM := msgBounds P hP
  have hn32 : P.n ≤ 32 := by rcases hM.n with h | h | h <;> omega
  unfold mid.slhdsa.KeyPair.from_seeds
  simp only [he, hN, utilByteArrayInst_secretKey, hB.zeroed, hB.as_mut,
    Array.Insts.CoreConvertAsMutSlice, Array.Insts.CoreConvertAsMutSlice.as_mut, bind_ok]
  have hz : (Std.Array.repeat m 0#u8).val.length = m.val := by simp
  step as ⟨i, hi⟩
  step with core.slice.Slice.split_at_mut.spec (Slice.from (Std.Array.repeat m 0#u8).val (by scalar_tac)) i
    (by simp only [Slice.length, Slice.from_val, hz]; omega)
    as ⟨secret, pub, back, hsecl, hpubl, _, _, hback⟩
  have hpubl' : pub.length = 2 * P.n := by
    rw [hpubl]
    simp only [Slice.length, Slice.from_val, hz]
    omega
  step with core.slice.Slice.split_at_mut.spec secret n (by omega)
    as ⟨sso, spo, back1, hssol, hspol, _, _, hback1⟩
  step with core.slice.Slice.split_at_mut.spec pub n
    (by rw [hpubl]; simp only [Slice.length, Slice.from_val, hz]; omega)
    as ⟨pso, pro, back2, hpsol, hprol, _, _, hback2⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 sso sk_seed (by omega)
    as ⟨sso1, hsso1⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 spo sk_prf (by omega)
    as ⟨spo1, hspo1⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 pso pk_seed (by omega)
    as ⟨pso1, hpso1⟩
  subst sso1 spo1 pso1
  simp only [low.ct.secret_slice, bind_ok]
  obtain ⟨hsec2v, hsec2l⟩ := hback1 sk_seed sk_prf (by omega) (by omega)
  step with core.slice.Slice.split_at.spec (back1 (sk_seed, sk_prf)) n (by omega)
    as ⟨ss1, ss1', hss1l, _, hss1, _⟩
  have hss1v : ss1.val = sk_seed.val := by
    rw [hss1, hsec2v]
    exact List.take_left' (by rw [hn]; exact hss)
  step with top_root_spec hb h512 h3 inst P hP hc hg ss1 pk_seed (by omega) hps as ⟨root, hroot⟩
  step as ⟨s1, hs1⟩
  step with core.slice.Slice.split_at.spec s1 n (by simp [Slice.length, hs1]; omega)
    as ⟨s2, s2', hs2l, _, hs2, _⟩
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 pro s2 (by
    rw [hprol, hpubl, hs2l]; simp only [Slice.length, Slice.from_val, hz]; omega) as ⟨pr1, hpr1⟩
  subst pr1
  obtain ⟨hpub2v, hpub2l⟩ := hback2 pk_seed s2 (by omega) (by omega)
  obtain ⟨hallv, halll⟩ := hback (back1 (sk_seed, sk_prf)) (back2 (pk_seed, s2)) (by omega) (by omega)
  have hlm : (back (back1 (sk_seed, sk_prf), back2 (pk_seed, s2))).length = m.val := by
    rw [halll]
    simp only [Slice.length, Slice.from_val, hz]
  have hs2v : bv s2.val = nodeBytes P.n root := by
    rw [hs2, hs1, hn]
    simp [nodeBytes, bv, List.map_take]
  rw [dite_eq_left hlm, Std.Array.from_val, hallv, hsec2v, hpub2v]
  simp only [keygenInternal, bv_cat, hs2v, hroot, hss1v, List.append_assoc]

/-- `KeyPair::public_key`: the private key's last `2 n` bytes, `PK.seed ||
PK.root`. -/
theorem public_key_spec {X PK : Type} {m : Usize} (inst : mid.slhdsa.Params X PK (Std.Array U8 m))
    (P : Params) (hc : Consts inst P) (hB : IsBytes inst.utilByteArraySecretKeyInst)
    (hm : m.val = 4 * P.n) (self : mid.slhdsa.KeyPair X PK (Std.Array U8 m)) :
    mid.slhdsa.KeyPair.public_key inst self ⦃ r => r.val = self.secret_key.val.drop (2 * P.n) ⦄ := by
  obtain ⟨n, hN, hn⟩ := hc.n
  unfold mid.slhdsa.KeyPair.public_key
  simp only [utilByteArrayInst_secretKey, hB.as_ref, Array.Insts.CoreConvertAsRefSlice,
    Array.Insts.CoreConvertAsRefSlice.as_ref, hN, bind_ok]
  have hkl : self.secret_key.val.length = 4 * P.n := by rw [← hm]; simp
  step as ⟨i1, hi1⟩
  step with core.slice.Slice.split_at.spec (Slice.from self.secret_key.val (by scalar_tac)) i1
    (by simp only [Slice.length, Slice.from_val, hkl]; omega) as ⟨s0, s1, _, _, _, hs1⟩
  rw [hs1, Slice.from_val, hi1, hn]

/-- Algorithm 18's public key is its private key's last `2 n` bytes. -/
theorem keygenInternal_snd (P : Params) (skSeed skPrf pkSeed : List Byte) (h1 : skSeed.length = P.n)
    (h2 : skPrf.length = P.n) :
    (keygenInternal P skSeed skPrf pkSeed).2 = (keygenInternal P skSeed skPrf pkSeed).1.drop (2 * P.n) := by
  simp only [keygenInternal]
  rw [List.append_assoc (skSeed ++ skPrf), List.drop_left' (by simp [h1, h2]; omega)]

private theorem seeds_split (A B C D : List Byte) (n : Nat) (ha : A.length = n) (hb : B.length = n)
    (hc : C.length = n) :
    (A ++ B ++ C ++ D).take n = A ∧ ((A ++ B ++ C ++ D).drop n).take n = B ∧
      ((A ++ B ++ C ++ D).drop (2 * n)).take n = C := by
  simp only [List.append_assoc]
  refine ⟨List.take_left' ha, ?_, ?_⟩
  · rw [List.drop_left' ha, List.take_left' hb]
  · rw [← List.append_assoc A B, List.drop_left' (by simp [ha, hb]; omega), List.take_left' hc]

/-- `KeyPair::from_secret_key`: the key whose encoding is `sk`, when `sk` is
the `4 n` bytes algorithm 18 makes from `sk`'s own seeds. Otherwise
`WrongLength`, or `MismatchedPublicKey` for a `PK.root` its seeds do not
make. -/
theorem from_secret_key_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X PK : Type} {m : Usize} (inst : mid.slhdsa.Params X PK (Std.Array U8 m)) (P : Params)
    (hP : P ∈ all) (hc : Consts inst P) (hg : Glue)
    (hB : IsBytes inst.utilByteArraySecretKeyInst) (hm : m.val = 4 * P.n) (sk : Slice U8) :
    mid.slhdsa.KeyPair.from_secret_key inst sk ⦃ r =>
      if sk.length ≠ 4 * P.n then r = .Err (.KeyRejected .WrongLength)
      else if (keygenInternal P ((bv sk.val).take P.n) (((bv sk.val).drop P.n).take P.n)
          (((bv sk.val).drop (2 * P.n)).take P.n)).1 = bv sk.val then
        ∃ key, r = .Ok key ∧ key.secret_key.val = sk.val
      else r = .Err (.KeyRejected .MismatchedPublicKey) ⦄ := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨n, hN, hn⟩ := hc.n
  have hM := msgBounds P hP
  have hn32 : P.n ≤ 32 := by rcases hM.n with h | h | h <;> omega
  unfold mid.slhdsa.KeyPair.from_secret_key
  simp only [he, hN, bind_ok]
  step as ⟨i1, hi1⟩
  split
  · rename_i hne
    rw [bne_usize, len_val, hi1, hn] at hne
    simp [error.Error.Insts.CoreConvertFromKeyFormatError.from, hne]
  · rename_i hl
    have hl' : sk.length = 4 * P.n := by
      rw [bne_usize, len_val, hi1, hn] at hl
      omega
    step with core.slice.Slice.split_at.spec sk n (by omega) as ⟨sk_seed, rest, hssl, hrl, hss, hr⟩
    step with core.slice.Slice.split_at.spec rest n (by omega) as ⟨sk_prf, rest1, hspl, hr1l, hsp, hr1⟩
    step with core.slice.Slice.split_at.spec rest1 n (by omega) as ⟨pk_seed, pk_root, hpsl, hprl, hps, hpr⟩
    step with from_seeds_spec hb h512 h3 ⟨e, he⟩ inst P hP hc hg hB hm sk_seed sk_prf pk_seed
      (by omega) (by omega) (by omega) as ⟨key, hkey⟩
    step with public_key_spec inst P hc hB hm key as ⟨s, hs⟩
    have hkl : key.secret_key.val.length = 4 * P.n := by rw [← hm]; simp
    step with core.slice.Slice.split_at.spec s n (by
      simp only [Slice.length, hs, List.length_drop, hkl]; omega) as ⟨s0, s1, _, _, _, hs1⟩
    step with core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s1 pk_root
      (fun x y => by simp [liftFun2]) as ⟨b, hbq⟩
    have hskv : sk.val = sk_seed.val ++ sk_prf.val ++ pk_seed.val ++ pk_root.val := by
      simp only [List.append_assoc]
      rw [hps, hpr, List.take_append_drop, hr1, hsp, List.take_append_drop, hr, hss, List.take_append_drop]
    have hbsk : bv sk.val = bv sk_seed.val ++ bv sk_prf.val ++ bv pk_seed.val ++ bv pk_root.val := by
      rw [hskv]
      simp only [bv_cat]
    have l1 : (bv sk_seed.val).length = P.n := by
      rw [length_bv]
      show sk_seed.length = P.n
      omega
    have l2 : (bv sk_prf.val).length = P.n := by
      rw [length_bv]
      show sk_prf.length = P.n
      omega
    have l3 : (bv pk_seed.val).length = P.n := by
      rw [length_bv]
      show pk_seed.length = P.n
      omega
    obtain ⟨e1, e2, e3⟩ := seeds_split _ _ _ (bv pk_root.val) P.n l1 l2 l3
    set R' := xmssNode P (bv sk_seed.val) 0 P.hp (bv pk_seed.val) (setLayerAddress adrs0 (P.d - 1))
      with hR'
    have hkg : (keygenInternal P (bv sk_seed.val) (bv sk_prf.val) (bv pk_seed.val)).1 =
        bv sk_seed.val ++ bv sk_prf.val ++ bv pk_seed.val ++ R' := rfl
    have hs1v : bv s1.val = R' := by
      have : bv s1.val = ((bv key.secret_key.val).drop (2 * P.n)).drop P.n := by
        rw [hs1, hs, hn]
        simp [bv, List.map_drop]
      rw [this, hkey, hkg, List.drop_drop, List.drop_left' (by simp [l1, l2, l3]; omega)]
    have hcond : R' = bv pk_root.val ↔ b = true := by
      rw [hbq, Slice.eq_iff, ← hs1v]
      exact bv_inj _ _
    rw [hbsk, e1, e2, e3, hkg]
    simp only [show ¬ (sk.length ≠ 4 * P.n) from by omega, ↓reduceIte, List.append_cancel_left_eq]
    cases b
    · have hf : ¬ R' = bv pk_root.val := fun h => absurd (hcond.mp h) (by simp)
      simp [hf, error.Error.Insts.CoreConvertFromKeyFormatError.from]
    · have ht : R' = bv pk_root.val := hcond.mpr rfl
      simp only [ht, ↓reduceIte, WP.spec_ok]
      exact ⟨key, rfl, (bv_inj _ _).mp (by rw [hkey, hkg, ht, ← hbsk])⟩

/-! ## The signature API -/

private theorem repeat_slice (k : Usize) :
    (Std.Array.repeat k 0#u8).to_slice.val = List.replicate k.val 0#u8 := by
  simp [Std.Array.val_to_slice]

/-- `KeyPair::sign` (the mid layer's): `slh_sign_internal(prefix || M, SK,
addrnd)` of the `n` bytes `addrnd` the system random source draws, and
`RngFailed` for a failed draw. -/
theorem key_pair_sign_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X PK : Type} {m : Usize} (inst : mid.slhdsa.Params X PK (Std.Array U8 m)) (P : Params)
    (hP : P ∈ all) (hc : Consts inst P) (hg : Glue)
    (has : inst.utilByteArraySecretKeyInst.coreconvertAsRefSelfSliceU8Inst =
      Array.Insts.CoreConvertAsRefSlice U8 m) (hm : m.val = 4 * P.n)
    (self : mid.slhdsa.KeyPair X PK (Std.Array U8 m)) (pre message : Slice U8)
    (hmsg : pre.length + message.length ≤ maxInput - 256)
    /- armv7: (h32 : pre.length < 2 ^ 32 ∧ message.length < 2 ^ 32) -/
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = P.n)
    (hfill : ∀ s : Slice U8, s.val = List.replicate P.n 0#u8 → getrandom.fill s = ok (r, out)) :
    mid.slhdsa.KeyPair.sign inst self pre message ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ sig, res = .Ok sig ∧ sig.length = P.sigLen ∧
        bv sig.val = signInternal P (bv pre.val ++ bv message.val) (bv self.secret_key.val) (bv out.val)
      | .Err _ => res = .Err .RngFailed ⦄ := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨n, hN, hn⟩ := hc.n
  have hM := msgBounds P hP
  have hn32 : P.n ≤ 32 := by rcases hM.n with h | h | h <;> omega
  unfold mid.slhdsa.KeyPair.sign mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [he, hN, lift, Std.Array.to_slice_mut, bind_ok, Std.bind_assoc, uncurry_apply_pair]
  step with core.slice.Slice.split_at_mut.spec (Std.Array.repeat 32#usize 0#u8).to_slice n
    (by rw [Slice.length, repeat_slice]; simp; omega) as ⟨a1, a2, back, ha1l, _, ha1, _, _⟩
  have ha1v : a1.val = List.replicate P.n 0#u8 := by
    rw [ha1, repeat_slice, hn, List.take_replicate, Nat.min_eq_left (by simp; omega)]
  simp only [hfill a1 ha1v, bind_ok, uncurry_apply_pair]
  rcases r with _ | err
  · simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      low.ct.secret_slice, uncurry_apply_pair]
    refine WP.spec_bind (key_pair_sign_internal_spec hb h512 h3 ⟨e, he⟩ inst P hP hc hg has hm self pre
      message out hout hmsg /- armv7: h32 -/) fun s hs => ?_
    simp only [WP.spec_ok]
    exact ⟨s, rfl, hs⟩
  · simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- `KeyPair::sign` (the API's): FIPS 205's hedged `slh_sign(M, ctx, SK)`
(algorithm 22), with `addrnd` the `n` bytes the system random source draws.
Contexts over 255 bytes give `WrongLength`, and failed draws give `RngFailed`. -/
theorem api_sign_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X PK : Type} {m : Usize} (inst : high.signature.slh_dsa.ParameterSet X PK (Std.Array U8 m))
    (P : Params) (hP : P ∈ all) (hc : Consts inst.midslhdsaParamsInst P) (hg : Glue)
    (hsk : IsBytes inst.midslhdsaParamsInst.utilByteArraySecretKeyInst) (hm : m.val = 4 * P.n)
    (self : high.signature.slh_dsa.KeyPair X PK (Std.Array U8 m)) (ctx message : Slice U8)
    (hmsg : ctx.length ≤ 255 → 2 + ctx.length + message.length ≤ maxInput - 256)
    /- armv7: (h32 : message.length < 2 ^ 32) -/
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = P.n)
    (hfill : ∀ s : Slice U8, s.val = List.replicate P.n 0#u8 → getrandom.fill s = ok (r, out)) :
    high.signature.slh_dsa.KeyPair.sign inst self ctx message ⦃ res =>
      if ctx.length > 255 then res = .Err .WrongLength else
      match (generalizing := false) r with
      | .Ok _ => ∃ sig, res = .Ok sig ∧ rind.spec.slhdsa.sign P (bv message.val) (bv ctx.val)
        (bv self.pair.secret_key.val) (bv out.val) = some (bv sig.1.val)
      | .Err _ => res = .Err .RngFailed ⦄ := by
  unfold high.signature.slh_dsa.KeyPair.sign
  step with pure_prefix_spec ctx as ⟨o, ho⟩
  by_cases hctx : ctx.length ≤ 255
  · simp only [hctx, ↓reduceIte] at ho
    obtain ⟨p, e, rfl, he, hp⟩ := ho
    simp only [Nat.not_lt.mpr hctx, ↓reduceIte]
    step with prefix_slice_spec ctx p e hctx he hp as ⟨pre, hpre, hbytes⟩
    refine WP.spec_bind (key_pair_sign_spec hb h512 h3 hent inst.midslhdsaParamsInst P hP hc hg
      hsk.as_ref hm self.pair pre message (by rw [hpre]; exact hmsg hctx)
      /- armv7: ⟨by omega, h32⟩ -/ r out hout hfill)
      fun res hres => ?_
    rcases r with _ | err
    · obtain ⟨sig, rfl, _, hsig⟩ := hres
      refine WP.spec_mono (core.result.Result.map.spec_Ok _ sig () (post := fun _ y => y = (sig, ()))
        ((WP.spec_ok _).mpr rfl))
        fun y hy => ?_
      obtain ⟨_, rfl, rfl⟩ := hy
      refine ⟨(sig, ()), rfl, ?_⟩
      have hlen : (bv ctx.val).length = ctx.length := length_bv _
      simp [rind.spec.slhdsa.sign, hlen, Nat.not_lt.mpr hctx, hsig, hbytes, pureMessage_append]
    · subst hres
      simp [core.result.Result.map]
  · simp only [hctx, ↓reduceIte] at ho
    subst o
    simp [Nat.lt_of_not_ge hctx]

/-- `KeyPair::generate` (the mid layer's): algorithm 18's private key from
the `3 n` bytes the system random source draws, `SK.seed`, `SK.prf`, and
`PK.seed` in turn, as FIPS 205's `slh_keygen` (algorithm 21) draws them, and
`RngFailed` for a failed draw. -/
theorem generate_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X PK : Type} {m : Usize} (inst : mid.slhdsa.Params X PK (Std.Array U8 m)) (P : Params)
    (hP : P ∈ all) (hc : Consts inst P) (hg : Glue)
    (hB : IsBytes inst.utilByteArraySecretKeyInst) (hm : m.val = 4 * P.n)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 3 * P.n)
    (hfill : ∀ s : Slice U8, s.val = List.replicate (3 * P.n) 0#u8 → getrandom.fill s = ok (r, out)) :
    mid.slhdsa.KeyPair.generate inst ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key, res = .Ok key ∧ bv key.secret_key.val =
        (keygenInternal P ((bv out.val).take P.n) (((bv out.val).drop P.n).take P.n)
          ((bv out.val).drop (2 * P.n))).1
      | .Err _ => res = .Err .RngFailed ⦄ := by
  obtain ⟨e, he⟩ := hent
  obtain ⟨n, hN, hn⟩ := hc.n
  have hM := msgBounds P hP
  have hn32 : P.n ≤ 32 := by rcases hM.n with h | h | h <;> omega
  unfold mid.slhdsa.KeyPair.generate mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
  simp only [he, hN, lift, Std.Array.to_slice_mut, bind_ok, Std.bind_assoc, uncurry_apply_pair]
  step as ⟨i, hi⟩
  step with core.slice.Slice.split_at_mut.spec (Std.Array.repeat 96#usize 0#u8).to_slice i
    (by rw [Slice.length, repeat_slice]; simp; omega) as ⟨a1, a2, back, ha1l, _, ha1, _, _⟩
  have ha1v : a1.val = List.replicate (3 * P.n) 0#u8 := by
    rw [ha1, repeat_slice, hi, hn, List.take_replicate, Nat.min_eq_left (by simp; omega)]
  simp only [hfill a1 ha1v, bind_ok, uncurry_apply_pair]
  rcases r with _ | err
  · simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with core.slice.Slice.split_at.spec out n (by omega) as ⟨sk_seed, rest, hssl, hrl, hss, hr⟩
    step with core.slice.Slice.split_at.spec rest n (by omega) as ⟨sk_prf, pk_seed, hspl, hpsl, hsp, hps⟩
    step with from_seeds_spec hb h512 h3 ⟨e, he⟩ inst P hP hc hg hB hm sk_seed sk_prf pk_seed
      (by omega) (by omega) (by omega) as ⟨key, hkey⟩
    refine ⟨key, rfl, ?_⟩
    rw [hkey, hss, hsp, hps, hr, hn]
    simp [bv, List.map_take, List.map_drop, List.drop_drop, two_mul]
  · simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once]

/-- `KeyPair::from_pair`: the API's key pair, its public key the private
key's last `2 n` bytes. -/
theorem from_pair_spec {X : Type} {mp m : Usize}
    (inst : high.signature.slh_dsa.ParameterSet X (Std.Array U8 mp) (Std.Array U8 m))
    (P : Params) (hc : Consts inst.midslhdsaParamsInst P)
    (hpk : IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst) (hmp : mp.val = 2 * P.n)
    (hsk : IsBytes inst.midslhdsaParamsInst.utilByteArraySecretKeyInst) (hm : m.val = 4 * P.n)
    (pair : mid.slhdsa.KeyPair X (Std.Array U8 mp) (Std.Array U8 m)) :
    high.signature.slh_dsa.KeyPair.from_pair inst pair ⦃ kp =>
      kp.pair = pair ∧ kp.«public».val = pair.secret_key.val.drop (2 * P.n) ⦄ := by
  unfold high.signature.slh_dsa.KeyPair.from_pair
  simp only [show inst.midslhdsaParamsInst.utilByteArrayInst (T := Std.Array U8 mp) =
      inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst from rfl, hpk.zeroed, hpk.as_mut,
    Array.Insts.CoreConvertAsMutSlice, Array.Insts.CoreConvertAsMutSlice.as_mut, bind_ok]
  have hkl : pair.secret_key.val.length = 4 * P.n := by rw [← hm]; simp
  have hz : (Std.Array.repeat mp 0#u8).val.length = mp.val := by simp
  step with public_key_spec inst.midslhdsaParamsInst P hc hsk hm pair as ⟨s1, hs1⟩
  have hs1l : s1.length = mp.val := by
    simp only [Slice.length, hs1, List.length_drop, hkl]
    omega
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
    (Slice.from (Std.Array.repeat mp 0#u8).val (by scalar_tac)) s1
    (by simp only [Slice.length, Slice.from_val, hz] at hs1l ⊢; omega) as ⟨s2, hs2⟩
  subst s2
  rw [dite_eq_left hs1l, Std.Array.from_val, hs1]

/-- `KeyPair::generate` (the API's): FIPS 205's `slh_keygen` (algorithm 21),
algorithm 18's key pair from the `3 n` bytes the system random source draws,
`SK.seed`, `SK.prf`, and `PK.seed` in turn, and `RngFailed` for a failed
draw. -/
theorem api_generate_spec (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X : Type} {mp m : Usize}
    (inst : high.signature.slh_dsa.ParameterSet X (Std.Array U8 mp) (Std.Array U8 m))
    (P : Params) (hP : P ∈ all) (hc : Consts inst.midslhdsaParamsInst P) (hg : Glue)
    (hpk : IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst) (hmp : mp.val = 2 * P.n)
    (hsk : IsBytes inst.midslhdsaParamsInst.utilByteArraySecretKeyInst) (hm : m.val = 4 * P.n)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 3 * P.n)
    (hfill : ∀ s : Slice U8, s.val = List.replicate (3 * P.n) 0#u8 → getrandom.fill s = ok (r, out)) :
    high.signature.slh_dsa.KeyPair.generate inst ⦃ res =>
      match (generalizing := false) r with
      | .Ok _ => ∃ key, res = .Ok key ∧ (bv key.pair.secret_key.val, bv key.«public».val) =
        keygenInternal P ((bv out.val).take P.n) (((bv out.val).drop P.n).take P.n)
          ((bv out.val).drop (2 * P.n))
      | .Err _ => res = .Err .RngFailed ⦄ := by
  unfold high.signature.slh_dsa.KeyPair.generate
  refine WP.spec_bind (generate_spec hb h512 h3 hent inst.midslhdsaParamsInst P hP hc hg hsk hm r out
    hout hfill) fun res hres => ?_
  rcases r with _ | err
  · obtain ⟨key, rfl, hkey⟩ := hres
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    refine WP.spec_bind (from_pair_spec inst P hc hpk hmp hsk hm key) fun kp hkp => ?_
    obtain ⟨hp1, hp2⟩ := hkp
    simp only [WP.spec_ok]
    have hov : out.val.length = 3 * P.n := hout
    refine ⟨kp, rfl, Prod.ext ?_ ?_⟩
    · rw [hp1, hkey]
    · rw [keygenInternal_snd P _ _ _ (by simp [length_bv]; omega) (by simp [length_bv]; omega), ← hkey,
        hp2, hp1]
      simp [bv, List.map_drop]
  · subst hres
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end rind.x86_64.SlhDsaSign
