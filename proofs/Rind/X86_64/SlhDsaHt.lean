module
public import Rind.X86_64.SlhDsaChains
public import Rind.X86_64.SlhDsaVerify
import Rind.Bytes
@[expose] public section

/-! Hypertree verification, `ht_verify`, against FIPS 205's algorithm 13:
each layer's WOTS+ public key, its leaf, and its climb to the layer's root. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaHt

open mid.slhdsa SlhDsaAddress SlhDsaHash SlhDsaVerify SlhDsaChains

private theorem lift_eq_spec {α : Type} (x : α) : lift x ⦃ y => y = x ⦄ := by
  simp only [lift, WP.spec_ok]

/-! ## Algorithm 13 by layers -/

/-- Layer `j` of algorithm 13: its XMSS signature on the message `node`, from
tree `idxTree`'s leaf `idxLeaf`, then the next layer's tree and leaf. -/
def htStep (P : Params) (sigHt pkSeed : List Byte) (s : Nat × Nat × List Byte) (j : Nat) :
    Nat × Nat × List Byte :=
  (s.1 / 2 ^ P.hp, s.1 % 2 ^ P.hp,
    xmssPkFromSig P s.2.1 ((sigHt.drop (j * xmssLen P)).take (xmssLen P)) s.2.2 pkSeed
      (adrs j s.1 0 0 0 0))

/-- The tree, leaf, and node after layers `0..j`. -/
def htState (P : Params) (sigHt pkSeed : List Byte) (tree leaf : Nat) (M : List Byte) (j : Nat) :
    Nat × Nat × List Byte :=
  (List.range j).foldl (htStep P sigHt pkSeed) (tree, leaf, M)

theorem htState_succ (P : Params) (sigHt pkSeed : List Byte) (tree leaf : Nat) (M : List Byte)
    (j : Nat) :
    htState P sigHt pkSeed tree leaf M (j + 1) =
      htStep P sigHt pkSeed (htState P sigHt pkSeed tree leaf M j) j := by
  simp only [htState, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The root algorithm 13 compares with `PK.root`. -/
def htRoot (P : Params) (M sigHt pkSeed : List Byte) (idxTree idxLeaf : Nat) : List Byte :=
  (htState P sigHt pkSeed idxTree idxLeaf M P.d).2.2

/-- Algorithm 13's loop over layers `1..d`, from layer 0's tree and node,
tracks the uniform fold from layer 0's successors. -/
private theorem fold_spec_rel (P : Params) (sigHt pkSeed : List Byte)
    (F : Nat × List Byte → Nat → Nat × List Byte)
    (hF : ∀ t node j, F (t, node) j = (t / 2 ^ P.hp, xmssPkFromSig P (t % 2 ^ P.hp)
      ((sigHt.drop ((j + 1) * xmssLen P)).take (xmssLen P)) node pkSeed
      (adrs (j + 1) (t / 2 ^ P.hp) 0 0 0 0))) :
    ∀ (L : List Nat) (a : Nat × List Byte) (b : Nat × Nat × List Byte),
      b = (a.1 / 2 ^ P.hp, a.1 % 2 ^ P.hp, a.2) →
      (L.foldl (fun s j => htStep P sigHt pkSeed s (j + 1)) b).2.2 = (L.foldl F a).2 := by
  intro L
  induction L with
  | nil => intro a b h; subst h; rfl
  | cons j L ih =>
    intro a b h
    subst h
    obtain ⟨t, node⟩ := a
    simp only [List.foldl_cons]
    apply ih
    rw [hF]
    rfl

/-- Algorithm 13 compares `htRoot` with `PK.root`. -/
theorem htVerify_eq (P : Params) (hd : 0 < P.d) (M sigHt pkSeed : List Byte)
    (idxTree idxLeaf : Nat) (pkRoot : List Byte) :
    htVerify P M sigHt pkSeed idxTree idxLeaf pkRoot =
      (htRoot P M sigHt pkSeed idxTree idxLeaf == pkRoot) := by
  unfold htVerify htRoot htState
  rw [show List.range P.d = 0 :: (List.range (P.d - 1)).map Nat.succ by
      rw [← List.range_succ_eq_map, Nat.sub_add_cancel hd], List.foldl_cons, List.foldl_map]
  dsimp only
  rw [← fold_spec_rel P sigHt pkSeed _ ?hF _ _ (htStep P sigHt pkSeed (idxTree, idxLeaf, M) 0) ?hb]
  case hF =>
    intro t nd j
    simp only [adrs0_eq, setTreeAddress_adrs, setLayerAddress_adrs]
  case hb => simp only [htStep, Nat.zero_mul, List.drop_zero, adrs0_eq, setTreeAddress_adrs]

/-- An XMSS signature's root at layer `l`'s tree `t`, by the addresses rind
builds. -/
theorem xmssPkFromSig_adrs (P : Params) (idx : Nat) (sigXmss M pkSeed : List Byte) (l t : Nat)
    (hidx : idx < 2 ^ 32) :
    xmssPkFromSig P idx sigXmss M pkSeed (adrs l t 0 0 0 0) =
      climb P (T P pkSeed (adrs l t 1 idx 0 0)
          (pkChains P (sigXmss.take (P.len * P.n)) M pkSeed (adrs l t 0 idx 0 0)))
        idx P.hp ((sigXmss.drop (P.len * P.n)).take (P.hp * P.n)) pkSeed (adrs l t 2 0 0 0) := by
  simp only [xmssPkFromSig, wotsPkFromSig_eq, setTypeAndClear_adrs, setKeyPairAddress_adrs,
    getKeyPairAddress_adrs, Nat.mod_eq_of_lt hidx, rind.spec.slhdsa.WOTS_HASH,
    rind.spec.slhdsa.WOTS_PK, rind.spec.slhdsa.TREE]

/-! ## Addresses -/

/-- The upper four bytes of a tree address below `2^64` are zero. -/
theorem adrs_tree_hi (l t ty kp c i : Nat) (ht : t < 2 ^ 64) :
    ((adrs l t ty kp c i).drop 4).take 4 = toByte 0 4 := by
  have hz (k : Nat) (hk : t < k) : BitVec.ofNat 8 (t / k) = 0 := by
    rw [Nat.div_eq_of_lt hk]
    rfl
  rw [show adrs l t ty kp c i = toByte l 4 ++
      (toByte t 12 ++ (toByte ty 4 ++ (toByte kp 4 ++ (toByte c 4 ++ toByte i 4)))) from rfl,
    List.drop_left' (length_toByte l 4), List.take_append_of_le_length (by simp)]
  simp [toByte, List.range_succ]
  exact ⟨hz _ (by omega), hz _ (by omega), hz _ (by omega), hz _ (by omega)⟩

/-! ## The hypertree -/

/-- The parameter bounds the hypertree's arithmetic needs, which every FIPS
205 set meets. -/
structure HtBounds (P : Params) : Prop where
  n : P.n = 16 ∨ P.n = 24 ∨ P.n = 32
  d0 : 0 < P.d
  d32 : P.d ≤ 32
  hp32 : P.hp ≤ 32

set_option maxHeartbeats 1000000 in
private theorem ht_verify_loop_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK)
    (P : Params) (hP : HtBounds P) (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed)
    (hlanes : mid.slhdsa.lanes inst ⦃ v => 0 < v.val ∧ v.val ≤ 8 ⦄)
    (n len hp xl : Usize) (hN : inst.N = ok n) (hn : n.val = P.n) (hLEN : inst.LEN = ok len)
    (hlen : len.val = P.len) (hHP : inst.HP = ok hp) (hhp : hp.val = P.hp)
    (hXL : inst.XMSS_LEN = ok xl) (hxl : xl.val = xmssLen P)
    (sigHt M : List Byte) (tree0 leaf0 : Nat) (hsig : sigHt.length = P.d * xmssLen P)
    (iter : core.ops.range.Range Usize) (layers : Slice U8) (root : Std.Array U8 32#usize)
    (tree : U64) (idx_leaf : U32) (wots_addr tree_addr wots_pk_addr : Address)
    (he : iter.end.val = P.d) (hi : iter.start.val ≤ P.d)
    (hl : bv layers.val = sigHt.drop (iter.start.val * xmssLen P))
    (htr : tree.val = (htState P sigHt pkSeed tree0 leaf0 M iter.start.val).1)
    (hlf : idx_leaf.val = (htState P sigHt pkSeed tree0 leaf0 M iter.start.val).2.1)
    (hrt : nodeBytes P.n root = (htState P sigHt pkSeed tree0 leaf0 M iter.start.val).2.2)
    (hwa : ∃ l t kp c i, bytes wots_addr = adrs l t 0 kp c i)
    (hta : ∃ l t c i, t < 2 ^ 64 ∧ bytes tree_addr = adrs l t 2 0 c i)
    (hpa : ∃ l t kp, bytes wots_pk_addr = adrs l t 1 kp 0 0) :
    mid.slhdsa.ht_verify_loop inst iter hasher layers root tree idx_leaf wots_addr tree_addr
      wots_pk_addr ⦃ r => nodeBytes P.n r = (htState P sigHt pkSeed tree0 leaf0 M P.d).2.2 ⦄ := by
  have hn32 : P.n ≤ 32 := by rcases hP.n with h | h | h <;> omega
  have hn0 : 0 < P.n := by rcases hP.n with h | h | h <;> omega
  have hlen2 := checksum_width P hP.n
  have hlen1 : P.len1 = 2 * P.n := by simp [Params.len1, Params.lgw]; omega
  have hL : P.len = 2 * P.n + 3 := by simp [Params.len, hlen1, hlen2]
  have hxl' : xmssLen P = P.len * P.n + P.hp * P.n := by simp only [xmssLen]; ring
  have hhp32 := hP.hp32
  have hpow : 1 ≤ 2 ^ P.hp := Nat.one_le_two_pow
  have hLn : P.len * P.n ≤ 2144 := by rw [hL]; rcases hP.n with h | h | h <;> rw [h] <;> norm_num
  have hnl : P.n < P.len * P.n := by rw [hL]; nlinarith
  have hlnl : len.val * n.val ≤ 2144 := by rw [hlen, hn]; exact hLn
  unfold mid.slhdsa.ht_verify_loop
  apply loop.spec_decr_nat (fun x => P.d - x.1.start.val)
    (fun x => x.1.end.val = P.d ∧ x.1.start.val ≤ P.d ∧
      bv x.2.1.val = sigHt.drop (x.1.start.val * xmssLen P) ∧
      x.2.2.2.1.val = (htState P sigHt pkSeed tree0 leaf0 M x.1.start.val).1 ∧
      x.2.2.2.2.1.val = (htState P sigHt pkSeed tree0 leaf0 M x.1.start.val).2.1 ∧
      nodeBytes P.n x.2.2.1 = (htState P sigHt pkSeed tree0 leaf0 M x.1.start.val).2.2 ∧
      (∃ l t kp c i, bytes x.2.2.2.2.2.1 = adrs l t 0 kp c i) ∧
      (∃ l t c i, t < 2 ^ 64 ∧ bytes x.2.2.2.2.2.2.1 = adrs l t 2 0 c i) ∧
      (∃ l t kp, bytes x.2.2.2.2.2.2.2 = adrs l t 1 kp 0 0))
  · rintro ⟨it, ly, rt, tr, lf, wa, ta, pa⟩ ⟨he', hi', hl', htr', hlf', hrt', hwa', hta', hpa'⟩
    simp only at he' hi' hl' htr' hlf' hrt' hwa' hta' hpa' ⊢
    unfold mid.slhdsa.ht_verify_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj : it.start.val < P.d := by omega
      have hlyl : ly.length = (P.d - it.start.val) * xmssLen P := by
        have := congrArg List.length hl'
        simp only [bv, List.length_map, List.length_drop, hsig] at this
        rw [Nat.sub_mul]
        exact this
      have hxl_le : xmssLen P ≤ ly.length := by
        rw [hlyl]; exact Nat.le_mul_of_pos_left _ (by omega)
      simp only [hXL, bind_ok]
      step with core.slice.Slice.split_at.spec ly xl (by rw [hxl]; exact hxl_le) as
        ⟨xmss, rest, hxmssl, hrestl, hxmss, hrest⟩
      step with lift_eq_spec (UScalar.cast .U32 it.start) as ⟨i1, hi1⟩
      have hi1' : i1.val = it.start.val := by
        rw [hi1]
        exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 _ (by simp; have := hP.d32; omega)
      obtain ⟨tl, tt, tc, ti, htt, hta0⟩ := hta'
      step with set_layer_spec ta i1 as ⟨ta1, hta1⟩
      have hta1' : bytes ta1 = adrs it.start.val tt 2 0 tc ti := by
        rw [hta1, hta0, setLayerAddress_adrs, hi1']
      step with set_tree_spec ta1 tr (by rw [hta1']; exact adrs_tree_hi _ _ _ _ _ _ htt) as
        ⟨ta2, hta2⟩
      have hta2' : bytes ta2 = adrs it.start.val tr.val 2 0 tc ti := by
        rw [hta2, hta1', setTreeAddress_adrs]
      obtain ⟨wl, wt, wkp, wc, wi, hwa0⟩ := hwa'
      step with copy_subtree_spec wa ta2 as ⟨wa1, hwa1⟩
      have hwa1' : bytes wa1 = adrs it.start.val tr.val 0 wkp wc wi := by
        rw [hwa1, hta2', hwa0, copySubtree_adrs]
      step with set_keypair_spec wa1 lf as ⟨wa2, hwa2⟩
      have hwa2' : bytes wa2 = adrs it.start.val tr.val 0 lf.val wc wi := by
        rw [hwa2, hwa1', setKeyPairAddress_adrs]
      obtain ⟨pl, pt, pkp, hpa0⟩ := hpa'
      step with copy_keypair_spec pa wa2 as ⟨pa1, hpa1⟩
      have hpa1' : bytes pa1 = adrs it.start.val tr.val 1 lf.val 0 0 := by
        rw [hpa1, hwa2', hpa0, copyKeypair_adrs]
      simp only [hLEN, hN, bind_ok]
      step with Usize.mul_spec (x := len) (y := n) (by scalar_tac) as ⟨i4, hi4⟩
      have hi4' : i4.val = P.len * P.n := by rw [hi4, hlen, hn]
      step with core.slice.Slice.split_at.spec xmss i4 (by rw [hxmssl, hi4', hxl, hxl']; omega) as
        ⟨wots, auth, hwotsl, hauthl, hwots, hauth⟩
      step with Std.Array.to_slice_mut_spec as ⟨sb, sback, hsb, hsback⟩
      have hsbl : sb.length = 2144 := by
        show sb.val.length = 2144
        rw [hsb]
        exact (Std.Array.repeat 2144#usize 0#u8).property
      step with Usize.mul_spec (x := len) (y := n) (by scalar_tac) as ⟨i5, hi5⟩
      step with core.slice.Slice.split_at_mut.spec sb i5 (by rw [hsbl, hi5]; omega) as
        ⟨wpk, wrest, wback, hwpkl, _, _, _, _⟩
      step with wots_pk_from_sig_spec inst P hasher pkSeed skSeed hH n len hN hn hP.n hLEN hlen
        hlanes wpk wots (by rw [hwotsl, hi4']) (by rw [hwpkl, hi5, hlen, hn]) rt wa2 it.start.val
        tr.val 0 lf.val wc wi hwa2' as ⟨wpk2, hwpk2l, hwpk2⟩
      step with hH.thash1 wpk2 pa1 (by rw [hwpk2l]; omega) (by rw [hwpk2l]; exact hLn) as
        ⟨leaf, hleaf⟩
      simp only [hHP, bind_ok]
      step with compute_root_spec inst P hasher pkSeed skSeed hH n hN hn hn0 hn32 leaf lf 0#u32 auth
        hp (by rw [hhp]; exact hhp32) it.start.val tr.val 2 0 0 0 (by simp) (by scalar_tac)
        (by rw [hhp, hauthl, hxmssl, hi4', hxl, hxl']; omega) ta2 ⟨tc, ti, hta2'⟩ as
        ⟨root1, ta3, hroot1, c3, i3, hta3⟩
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
      -- The layer's signature, WOTS+ part, and authentication path.
      have hsx : bv xmss.val = (sigHt.drop (it.start.val * xmssLen P)).take (xmssLen P) := by
        rw [hxmss, ← hl', hxl]
        simp [bv, List.map_take]
      have hbw : bv wots.val =
          ((sigHt.drop (it.start.val * xmssLen P)).take (xmssLen P)).take (P.len * P.n) := by
        rw [hwots, ← hsx, hi4']
        simp [bv, List.map_take]
      have hba : bv auth.val =
          ((sigHt.drop (it.start.val * xmssLen P)).take (xmssLen P)).drop (P.len * P.n) := by
        rw [hauth, ← hsx, hi4']
        simp [bv, List.map_drop]
      have hbal : (bv auth.val).length = P.hp * P.n := by
        simp only [bv, List.length_map]
        change auth.length = _
        rw [hauthl, hxmssl, hi4', hxl, hxl']
        omega
      have hlf32 : lf.val < 2 ^ 32 := by scalar_tac
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, ?_, ?_, ⟨_, _, _, _, _, hwa2'⟩,
        ⟨_, _, _, _, by scalar_tac, hta3⟩, ⟨_, _, _, hpa1'⟩, by omega⟩
      · rw [hk, hrest, show bv (ly.val.drop xl.val) = (bv ly.val).drop xl.val by
          simp [bv, List.map_drop], hl', List.drop_drop, hxl, Nat.succ_mul]
      · rw [hk, htState_succ]
        simp only [htStep]
        rw [← htr']
        exact htr1'
      · rw [hk, htState_succ]
        simp only [htStep]
        rw [← htr', ← hlf1']
      · rw [hk, htState_succ]
        simp only [htStep]
        rw [← htr', ← hlf', ← hrt', xmssPkFromSig_adrs P lf.val _ _ _ _ _ hlf32, hroot1,
          Nat.zero_add, hhp, hleaf, Th_long P _ _ _ (by
            show P.n < (bv wpk2.val).length
            simp only [bv, List.length_map]
            change P.n < wpk2.length
            rw [hwpk2l]; exact hnl), hpa1']
        have hw : List.map (fun x => x.bv) wpk2.val = bv wpk2.val := rfl
        have hauth' : (((sigHt.drop (it.start.val * xmssLen P)).take (xmssLen P)).drop
            (P.len * P.n)).take (P.hp * P.n) =
            ((sigHt.drop (it.start.val * xmssLen P)).take (xmssLen P)).drop (P.len * P.n) :=
          List.take_of_length_le (by rw [← hba, hbal])
        rw [hw, hwpk2, hbw, pkChains_adrs P _ _ pkSeed _ _ _ _ wc wi 0 0, hba, hauth']
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      rw [hrt', show it.start.val = P.d by omega]
  · exact ⟨he, hi, hl, htr, hlf, hrt, hwa, hta, hpa⟩

/-- `ht_verify` computes algorithm 13's root from the layers' signatures, the
message `root`'s first `n` bytes, and the tree and leaf indices. -/
theorem ht_verify_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hP : HtBounds P) (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed)
    (hlanes : mid.slhdsa.lanes inst ⦃ v => 0 < v.val ∧ v.val ≤ 8 ⦄)
    (n len hp d xl : Usize) (hN : inst.N = ok n) (hn : n.val = P.n) (hLEN : inst.LEN = ok len)
    (hlen : len.val = P.len) (hHP : inst.HP = ok hp) (hhp : hp.val = P.hp) (hD : inst.D = ok d)
    (hd : d.val = P.d) (hXL : inst.XMSS_LEN = ok xl) (hxl : xl.val = xmssLen P)
    (layers : Slice U8) (hlayers : layers.length = P.d * xmssLen P) (root : Std.Array U8 32#usize)
    (tree : U64) (idx_leaf : U32) :
    mid.slhdsa.ht_verify inst hasher layers root tree idx_leaf ⦃ r =>
      nodeBytes P.n r = htRoot P (nodeBytes P.n root) (bv layers.val) pkSeed tree.val idx_leaf.val ⦄ := by
  unfold mid.slhdsa.ht_verify
  step with SlhDsaAddress.new_spec as ⟨wa, hwa⟩
  step with SlhDsaAddress.new_spec as ⟨ta, hta⟩
  step with SlhDsaAddress.new_spec as ⟨pa, hpa⟩
  simp only [hD, bind_ok]
  apply ht_verify_loop_spec inst P hP hasher pkSeed skSeed hH hlanes n len hp xl hN hn hLEN hlen hHP
    hhp hXL hxl (bv layers.val) (nodeBytes P.n root) tree.val idx_leaf.val
    (by simp only [bv, List.length_map]; exact hlayers) _ layers root tree idx_leaf wa ta pa
    (by rw [hd]) (by simp) (by simp) rfl rfl rfl
  · exact ⟨0, 0, 0, 0, 0, by rw [hwa, adrs0_eq, setTypeAndClear_adrs]; simp [mid.slhdsa.WOTS_HASH]⟩
  · exact ⟨0, 0, 0, 0, by norm_num, by
      rw [hta, adrs0_eq, setTypeAndClear_adrs]; simp [mid.slhdsa.TREE]⟩
  · exact ⟨0, 0, 0, by rw [hpa, adrs0_eq, setTypeAndClear_adrs]; simp [mid.slhdsa.WOTS_PK]⟩

end rind.x86_64.SlhDsaHt
