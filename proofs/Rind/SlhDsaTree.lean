module
public import Rind.SlhDsaWots
import Rind.Sha2Lemmas
import all Rind.SlhDsa
@[expose] public section

/-! FIPS 205's trees: addresses by their fields, the hashes' output lengths,
the bits `base_2b` reads, and the Merkle facts signing relies on. An XMSS or
FORS signature's authentication path climbs from its leaf to its tree's root,
so verifying a signature recomputes the root that signing computed directly. -/

namespace rind.spec.slhdsa

/-! ## Addresses by their fields -/

/-- The address of figure 2 whose fields are these, each `toByte` its width. -/
def adrs (layer tree type kp c i : Nat) : List Byte :=
  toByte layer 4 ++ (toByte tree 12 ++ (toByte type 4 ++ (toByte kp 4 ++ (toByte c 4 ++ toByte i 4))))

@[simp] theorem length_toByte (x n : Nat) : (toByte x n).length = n := by
  simp [toByte]

theorem length_adrs (l t ty kp c i : Nat) : (adrs l t ty kp c i).length = 32 := by
  simp [adrs]

theorem toByte_zero (n : Nat) : toByte 0 n = List.replicate n 0 := by
  apply List.ext_getElem (by simp)
  intro j _ _
  simp [toByte]

private theorem toInt_foldl (L : List Byte) (a : Nat) :
    L.foldl (fun t (x : Byte) => 256 * t + x.toNat) a = a * 256 ^ L.length + toInt L := by
  induction L generalizing a with
  | nil => simp [toInt]
  | cons x L ih =>
    simp only [List.foldl_cons, toInt, List.length_cons] at ih ⊢
    rw [ih, ih (256 * 0 + x.toNat), pow_succ]
    ring

theorem toInt_cons (x : Byte) (L : List Byte) : toInt (x :: L) = x.toNat * 256 ^ L.length + toInt L := by
  rw [show toInt (x :: L) = L.foldl (fun t (x : Byte) => 256 * t + x.toNat) (256 * 0 + x.toNat) from rfl,
    toInt_foldl]
  simp

theorem toInt_append (L R : List Byte) : toInt (L ++ R) = toInt L * 256 ^ R.length + toInt R := by
  simp only [toInt, List.foldl_append]
  rw [toInt_foldl]
  rfl

private theorem toByte_succ (x n : Nat) : toByte x (n + 1) = BitVec.ofNat 8 (x / 256 ^ n) :: toByte x n := by
  simp [toByte, List.range_succ]

theorem toInt_toByte (x n : Nat) : toInt (toByte x n) = x % 256 ^ n := by
  induction n with
  | zero => simp [toByte, toInt, Nat.mod_one]
  | succ n ih =>
    rw [toByte_succ, toInt_cons, ih, length_toByte, BitVec.toNat_ofNat,
      show (256 : Nat) ^ (n + 1) = 256 ^ n * 256 from pow_succ 256 n, Nat.mod_mul]
    rw [show (2 : Nat) ^ 8 = 256 from rfl]
    ring

/-- `put` replaces the field at `X`'s end. -/
private theorem put_append (X Y Z bs : List Byte) (off : Nat) (hX : X.length = off)
    (hY : Y.length = bs.length) : put (X ++ (Y ++ Z)) off bs = X ++ (bs ++ Z) := by
  subst hX
  have h1 : (X ++ (Y ++ Z)).take X.length = X := List.take_left' rfl
  have h2 : (X ++ (Y ++ Z)).drop (X.length + bs.length) = Z := by
    rw [← List.drop_drop, List.drop_left' rfl, ← hY, List.drop_left' rfl]
  simp only [put, h1, h2, List.append_assoc]

theorem adrs0_eq : adrs0 = adrs 0 0 0 0 0 0 := by
  simp only [adrs0, adrs, toByte_zero, ← List.replicate_add]

theorem setLayerAddress_adrs (l t ty kp c i x : Nat) :
    setLayerAddress (adrs l t ty kp c i) x = adrs x t ty kp c i := by
  have := put_append [] (toByte l 4)
    (toByte t 12 ++ (toByte ty 4 ++ (toByte kp 4 ++ (toByte c 4 ++ toByte i 4)))) (toByte x 4) 0 rfl
    (by simp)
  simpa [setLayerAddress, adrs] using this

theorem setTreeAddress_adrs (l t ty kp c i x : Nat) :
    setTreeAddress (adrs l t ty kp c i) x = adrs l x ty kp c i := by
  have := put_append (toByte l 4) (toByte t 12)
    (toByte ty 4 ++ (toByte kp 4 ++ (toByte c 4 ++ toByte i 4))) (toByte x 12) 4 (by simp) (by simp)
  simpa [setTreeAddress, adrs] using this

theorem setTypeAndClear_adrs (l t ty kp c i x : Nat) :
    setTypeAndClear (adrs l t ty kp c i) x = adrs l t x 0 0 0 := by
  have := put_append (toByte l 4 ++ toByte t 12)
    (toByte ty 4 ++ (toByte kp 4 ++ (toByte c 4 ++ toByte i 4))) []
    (toByte x 4 ++ toByte 0 12) 16 (by simp) (by simp)
  simp only [List.append_nil, List.append_assoc] at this
  simp only [setTypeAndClear, adrs]
  rw [this]
  simp [toByte_zero]

theorem setKeyPairAddress_adrs (l t ty kp c i x : Nat) :
    setKeyPairAddress (adrs l t ty kp c i) x = adrs l t ty x c i := by
  have := put_append (toByte l 4 ++ (toByte t 12 ++ toByte ty 4)) (toByte kp 4)
    (toByte c 4 ++ toByte i 4) (toByte x 4) 20 (by simp) (by simp)
  simpa [setKeyPairAddress, adrs] using this

theorem setChainAddress_adrs (l t ty kp c i x : Nat) :
    setChainAddress (adrs l t ty kp c i) x = adrs l t ty kp x i := by
  have := put_append (toByte l 4 ++ (toByte t 12 ++ (toByte ty 4 ++ toByte kp 4))) (toByte c 4)
    (toByte i 4) (toByte x 4) 24 (by simp) (by simp)
  simpa [setChainAddress, adrs] using this

theorem setTreeHeight_adrs (l t ty kp c i x : Nat) :
    setTreeHeight (adrs l t ty kp c i) x = adrs l t ty kp x i :=
  setChainAddress_adrs l t ty kp c i x

theorem setHashAddress_adrs (l t ty kp c i x : Nat) :
    setHashAddress (adrs l t ty kp c i) x = adrs l t ty kp c x := by
  have := put_append (toByte l 4 ++ (toByte t 12 ++ (toByte ty 4 ++ (toByte kp 4 ++ toByte c 4))))
    (toByte i 4) [] (toByte x 4) 28 (by simp) (by simp)
  simpa [setHashAddress, adrs] using this

theorem setTreeIndex_adrs (l t ty kp c i x : Nat) :
    setTreeIndex (adrs l t ty kp c i) x = adrs l t ty kp c x :=
  setHashAddress_adrs l t ty kp c i x

/-- `Address::copy_subtree`'s result: the layer and tree of the source, the
rest of the destination. -/
theorem copySubtree_adrs (l t ty kp c i l' t' ty' kp' c' i' : Nat) :
    (adrs l t ty kp c i).take 16 ++ (adrs l' t' ty' kp' c' i').drop 16 = adrs l t ty' kp' c' i' := by
  simp [adrs, List.take_append, List.drop_append]

/-- `Address::copy_keypair`'s result: the layer, tree, and key pair of the
source, the type and lower fields of the destination. -/
theorem copyKeypair_adrs (l t ty kp c i l' t' ty' kp' c' i' : Nat) :
    put ((adrs l t ty kp c i).take 16 ++ (adrs l' t' ty' kp' c' i').drop 16) 20
      (((adrs l t ty kp c i).drop 20).take 4) = adrs l t ty' kp c' i' := by
  have h2 : ((adrs l t ty kp c i).drop 20).take 4 = toByte kp 4 := by
    simp [adrs, List.drop_append]
  rw [copySubtree_adrs, h2]
  exact setKeyPairAddress_adrs l t ty' kp' c' i' kp

theorem getKeyPairAddress_adrs (l t ty kp c i : Nat) :
    getKeyPairAddress (adrs l t ty kp c i) = kp % 2 ^ 32 := by
  have h : ((adrs l t ty kp c i).drop 20).take 4 = toByte kp 4 := by
    simp [adrs, List.drop_append]
  rw [getKeyPairAddress, h, toInt_toByte]
  norm_num

theorem getTreeIndex_adrs (l t ty kp c i : Nat) :
    getTreeIndex (adrs l t ty kp c i) = i % 2 ^ 32 := by
  have h : ((adrs l t ty kp c i).drop 28).take 4 = toByte i 4 := by
    simp [adrs, List.drop_append]
  rw [getTreeIndex, h, toInt_toByte]
  norm_num

/-! ## Output lengths -/

theorem length_sha512 (M : List Byte) : (sha512 M).length = 64 := by
  simp only [sha512, List.length_map, rind.spec.sha512]
  exact rind.spec.sha512Words_length _ (by decide) _

theorem length_T (P : Params) (hn : P.n ≤ 32) (pkSeed ADRS M : List Byte) :
    (T P pkSeed ADRS M).length = P.n := by
  unfold T
  split
  · simp only [shake256, sponge, squeeze, List.length_map, List.length_range]
  · simp only [List.length_take, sha256_hash_length]; omega
  · simp only [List.length_take, length_sha512]; omega

theorem length_H (P : Params) (hn : P.n ≤ 32) (pkSeed ADRS M : List Byte) :
    (H P pkSeed ADRS M).length = P.n :=
  length_T P hn pkSeed ADRS M

theorem length_xmssNode (P : Params) (hn : P.n ≤ 32) (skSeed : List Byte) (i z : Nat)
    (pkSeed ADRS : List Byte) : (xmssNode P skSeed i z pkSeed ADRS).length = P.n := by
  cases z with
  | zero => exact length_T P hn _ _ _
  | succ z => exact length_T P hn _ _ _

theorem length_forsNode (P : Params) (hn : P.n ≤ 32) (skSeed : List Byte) (i z : Nat)
    (pkSeed ADRS : List Byte) : (forsNode P skSeed i z pkSeed ADRS).length = P.n := by
  cases z with
  | zero => exact length_F P hn _ _ _
  | succ z => exact length_T P hn _ _ _

theorem length_forsSkGen (P : Params) (hn : P.n ≤ 32) (skSeed pkSeed ADRS : List Byte) (i : Nat) :
    (forsSkGen P skSeed pkSeed ADRS i).length = P.n :=
  length_PRF P hn _ _ _

theorem length_wotsSign (P : Params) (hn : P.n ≤ 32) (M skSeed pkSeed ADRS : List Byte) :
    (wotsSign P M skSeed pkSeed ADRS).length = P.len * P.n := by
  unfold wotsSign
  exact flatMap_length _ P.n (fun _ => length_chain P hn _ (length_PRF P hn _ _ _) _ _ _ _) P.len

/-! ## Climbing a tree -/

/-- The `xor` with one that names a node's sibling. -/
theorem xor_one (m : Nat) : m ^^^ 1 = if m % 2 = 0 then m + 1 else m - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  cases j with
  | zero =>
    simp only [Nat.testBit_zero]
    split_ifs with h
    · have h1 : (m + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (m - 1) % 2 = 0 := by omega
      have h2 : m % 2 = 1 := by omega
      simp [h1, h2]
  | succ j =>
    have h1 : Nat.testBit 1 (j + 1) = false := by simp [Nat.testBit_succ]
    rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    split_ifs with h
    · rw [show (m + 1) / 2 = m / 2 by omega]
    · rw [show (m - 1) / 2 = m / 2 by omega]

/-- Halving an odd number and its predecessor agree. -/
private theorem pred_half (m : Nat) (h : ¬ m % 2 = 0) : (m - 1) / 2 = m / 2 := by omega

private theorem two_half_even (m : Nat) (h : m % 2 = 0) : 2 * (m / 2) = m := by omega

private theorem two_half_odd (m : Nat) (h : ¬ m % 2 = 0) : 2 * (m / 2) = m - 1 := by omega

private theorem pred_succ_odd (m : Nat) (h : ¬ m % 2 = 0) : m - 1 + 1 = m := by omega

/-- One step of `climb`, as `climb` writes it. -/
def climbStep (P : Params) (pkSeed AUTH : List Byte) (idx : Nat) :
    List Byte × List Byte → Nat → List Byte × List Byte :=
  fun (node, ADRS) k =>
    let ADRS := setTreeHeight ADRS (k + 1)
    let auth := (AUTH.drop (k * P.n)).take P.n
    if (idx / 2 ^ k) % 2 = 0 then
      let ADRS := setTreeIndex ADRS (getTreeIndex ADRS / 2)
      (H P pkSeed ADRS (node ++ auth), ADRS)
    else
      let ADRS := setTreeIndex ADRS ((getTreeIndex ADRS - 1) / 2)
      (H P pkSeed ADRS (auth ++ node), ADRS)

theorem climb_eq (P : Params) (node : List Byte) (idx height : Nat) (AUTH pkSeed ADRS : List Byte) :
    climb P node idx height AUTH pkSeed ADRS =
      ((List.range height).foldl (climbStep P pkSeed AUTH idx) (node, setTreeIndex ADRS idx)).1 :=
  rfl

/-- One step of `climb` from node `idx / 2^k`, whose address it overwrites
but for the index it reads. -/
theorem climbStep_adrs (P : Params) (pkSeed AUTH node : List Byte) (l t ty kp c idx k : Nat)
    (hidx : idx < 2 ^ 32) :
    climbStep P pkSeed AUTH idx (node, adrs l t ty kp c (idx / 2 ^ k)) k =
      (if (idx / 2 ^ k) % 2 = 0 then
        H P pkSeed (adrs l t ty kp (k + 1) (idx / 2 ^ (k + 1))) (node ++ (AUTH.drop (k * P.n)).take P.n)
      else
        H P pkSeed (adrs l t ty kp (k + 1) (idx / 2 ^ (k + 1))) ((AUTH.drop (k * P.n)).take P.n ++ node),
      adrs l t ty kp (k + 1) (idx / 2 ^ (k + 1))) := by
  have hlt : idx / 2 ^ k < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hidx
  have hdiv : idx / 2 ^ (k + 1) = idx / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  simp only [climbStep, setTreeHeight_adrs, getTreeIndex_adrs, Nat.mod_eq_of_lt hlt, setTreeIndex_adrs]
  split_ifs with hpar
  · rw [hdiv]
  · rw [hdiv, pred_half _ hpar]

/-- `climb`'s first `k` steps leave the address at the node they reached. -/
theorem climb_fold_adrs (P : Params) (pkSeed AUTH node : List Byte) (l t ty kp c i0 idx k : Nat)
    (hidx : idx < 2 ^ 32) :
    ∃ c', ((List.range k).foldl (climbStep P pkSeed AUTH idx)
      (node, setTreeIndex (adrs l t ty kp c i0) idx)).2 = adrs l t ty kp c' (idx / 2 ^ k) := by
  induction k with
  | zero => exact ⟨c, by simp [setTreeIndex_adrs]⟩
  | succ k ih =>
    obtain ⟨c', h⟩ := ih
    refine ⟨k + 1, ?_⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases hst : (List.range k).foldl (climbStep P pkSeed AUTH idx)
      (node, setTreeIndex (adrs l t ty kp c i0) idx) with ⟨nd, ad⟩
    rw [hst] at h
    simp only at h
    subst h
    rw [climbStep_adrs P pkSeed AUTH nd l t ty kp c' idx k hidx]

/-- Climbing from leaf `idx` of a tree whose nodes `node` names, by its
authentication path, reaches the node `height` levels above the leaf. -/
theorem climb_node (P : Params) (pkSeed : List Byte) (node : Nat → Nat → List Byte)
    (l t ty kp : Nat)
    (hnode : ∀ i z, node i (z + 1) =
      H P pkSeed (adrs l t ty kp (z + 1) i) (node (2 * i) z ++ node (2 * i + 1) z))
    (c i0 idx height : Nat) (hidx : idx < 2 ^ 32) (AUTH : List Byte)
    (hauth : ∀ k < height, (AUTH.drop (k * P.n)).take P.n = node ((idx / 2 ^ k) ^^^ 1) k) :
    climb P (node idx 0) idx height AUTH pkSeed (adrs l t ty kp c i0) =
      node (idx / 2 ^ height) height := by
  have key : ∀ k ≤ height, ∃ c', (List.range k).foldl (climbStep P pkSeed AUTH idx)
      (node idx 0, setTreeIndex (adrs l t ty kp c i0) idx) =
        (node (idx / 2 ^ k) k, adrs l t ty kp c' (idx / 2 ^ k)) := by
    intro k hk
    induction k with
    | zero => exact ⟨c, by simp [setTreeIndex_adrs]⟩
    | succ k ih =>
      obtain ⟨c', h⟩ := ih (by omega)
      refine ⟨k + 1, ?_⟩
      have hdiv : idx / 2 ^ (k + 1) = idx / 2 ^ k / 2 := by
        rw [pow_succ, Nat.div_div_eq_div_mul]
      rw [List.range_succ, List.foldl_append, h, List.foldl_cons, List.foldl_nil,
        climbStep_adrs P pkSeed AUTH _ l t ty kp c' idx k hidx, hauth k (by omega), xor_one]
      split_ifs with hpar
      · rw [hnode, hdiv, two_half_even _ hpar]
      · rw [hnode, hdiv, two_half_odd _ hpar, pred_succ_odd _ hpar]
  obtain ⟨c', h⟩ := key height le_rfl
  rw [climb_eq, h]

/-- `climb` overwrites its address's height and index before it reads them. -/
theorem climb_adrs (P : Params) (node : List Byte) (idx height : Nat) (AUTH pkSeed : List Byte)
    (l t ty kp c i c' i' : Nat) :
    climb P node idx height AUTH pkSeed (adrs l t ty kp c i) =
      climb P node idx height AUTH pkSeed (adrs l t ty kp c' i') := by
  rw [climb_eq, climb_eq, setTreeIndex_adrs, setTreeIndex_adrs]
  cases height with
  | zero => rfl
  | succ h =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_cons]
    have : climbStep P pkSeed AUTH idx (node, adrs l t ty kp c idx) 0 =
        climbStep P pkSeed AUTH idx (node, adrs l t ty kp c' idx) 0 := by
      simp only [climbStep, setTreeHeight_adrs]
    rw [this]

/-! ## XMSS -/

/-- An XMSS signature's authentication path and WOTS+ signature reconstruct
the root of its tree. -/
theorem xmssPkFromSig_xmssSign (P : Params) (hn : P.n ≤ 32) (hhp : P.hp ≤ 32)
    (M skSeed pkSeed : List Byte) (l t ty kp c i0 idx : Nat) (hidx : idx < 2 ^ P.hp) :
    xmssPkFromSig P idx (xmssSign P M skSeed idx pkSeed (adrs l t ty kp c i0)) M pkSeed
        (adrs l t ty kp c i0) =
      xmssNode P skSeed 0 P.hp pkSeed (adrs l t ty kp c i0) := by
  set ADRS := adrs l t ty kp c i0 with hADRS
  have hidx32 : idx < 2 ^ 32 := lt_of_lt_of_le hidx (Nat.pow_le_pow_right (by norm_num) hhp)
  let W := wotsSign P M skSeed pkSeed (setKeyPairAddress (setTypeAndClear ADRS WOTS_HASH) idx)
  let AUTH := (List.range P.hp).flatMap fun j => xmssNode P skSeed ((idx / 2 ^ j) ^^^ 1) j pkSeed ADRS
  have hW : W.length = P.len * P.n := length_wotsSign P hn _ _ _ _
  have hlen : ∀ j, (xmssNode P skSeed ((idx / 2 ^ j) ^^^ 1) j pkSeed ADRS).length = P.n :=
    fun j => length_xmssNode P hn _ _ _ _ _
  have hAUTH : AUTH.length = P.hp * P.n := flatMap_length _ P.n hlen P.hp
  unfold xmssPkFromSig xmssSign
  dsimp only
  change climb P (wotsPkFromSig P ((W ++ AUTH).take (P.len * P.n)) M pkSeed _) idx P.hp
    (((W ++ AUTH).drop (P.len * P.n)).take (P.hp * P.n)) pkSeed _ = _
  rw [← hW, List.take_left' rfl, List.drop_left' rfl, List.take_of_length_le hAUTH.le,
    wotsPkFromSig_wotsSign P hn]
  rw [hADRS, setTypeAndClear_adrs, setKeyPairAddress_adrs, setTypeAndClear_adrs]
  have hroot := climb_node P pkSeed (fun i z => xmssNode P skSeed i z pkSeed ADRS) l t TREE 0
    (fun i z => by simp only [xmssNode, hADRS, setTypeAndClear_adrs, setTreeHeight_adrs,
      setTreeIndex_adrs]) 0 0 idx P.hp hidx32 AUTH (fun k hk => flatMap_slice _ P.n hlen P.hp k hk)
  simp only [Nat.div_eq_of_lt hidx] at hroot
  rw [← hroot]
  rfl

/-! ## FORS -/

theorem base2b_getElem!_lt (X : List Byte) (b outLen i : Nat) : (base2b X b outLen)[i]! < 2 ^ b := by
  by_cases hi : i < (base2b X b outLen).length
  · rw [getElem!_pos _ i hi]
    exact base2b_lt X b outLen _ (List.getElem_mem hi)
  · rw [getElem!_neg _ i hi]
    exact Nat.two_pow_pos b

private theorem fors_sibling (i a j m : Nat) (hj : j < a) :
    (i * 2 ^ a + m) / 2 ^ j ^^^ 1 = i * 2 ^ (a - j) + (m / 2 ^ j ^^^ 1) := by
  have hsplit : (i * 2 ^ a + m) / 2 ^ j = i * 2 ^ (a - j) + m / 2 ^ j := by
    rw [show i * 2 ^ a = i * 2 ^ (a - j) * 2 ^ j by
      rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le]]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]
  have heven : (i * 2 ^ (a - j)) % 2 = 0 := by
    obtain ⟨e, he⟩ : ∃ e, a - j = e + 1 := ⟨a - j - 1, by omega⟩
    rw [he, pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
  rw [hsplit, xor_one, xor_one]
  generalize i * 2 ^ (a - j) = X at heven ⊢
  generalize m / 2 ^ j = y
  split_ifs <;> omega

/-- A FORS signature reconstructs the FORS public key: `T` of the roots of
its `k` trees. -/
theorem forsPkFromSig_forsSign (P : Params) (hn : P.n ≤ 32) (hk : P.k * 2 ^ P.a ≤ 2 ^ 32)
    (md skSeed pkSeed : List Byte) (l t ty kp c i0 : Nat) :
    forsPkFromSig P (forsSign P md skSeed pkSeed (adrs l t ty kp c i0)) md pkSeed (adrs l t ty kp c i0) =
      T P pkSeed (setKeyPairAddress (setTypeAndClear (adrs l t ty kp c i0) FORS_ROOTS)
        (getKeyPairAddress (adrs l t ty kp c i0)))
        ((List.range P.k).flatMap fun i => forsNode P skSeed i P.a pkSeed (adrs l t ty kp c i0)) := by
  set ADRS := adrs l t ty kp c i0 with hADRS
  set indices := base2b md P.a P.k with hindices
  let auth (i : Nat) := (List.range P.a).flatMap fun j =>
    forsNode P skSeed (i * 2 ^ (P.a - j) + (indices[i]! / 2 ^ j ^^^ 1)) j pkSeed ADRS
  let block (i : Nat) := forsSkGen P skSeed pkSeed ADRS (i * 2 ^ P.a + indices[i]!) ++ auth i
  have hlen : ∀ i j, (forsNode P skSeed (i * 2 ^ (P.a - j) + (indices[i]! / 2 ^ j ^^^ 1)) j pkSeed
      ADRS).length = P.n := fun _ _ => length_forsNode P hn _ _ _ _ _
  have hauthLen : ∀ i, (auth i).length = P.a * P.n := fun i => flatMap_length _ P.n (hlen i) P.a
  have hblock : ∀ i, (block i).length = P.n + P.a * P.n := by
    intro i
    simp only [block, List.length_append, length_forsSkGen P hn, hauthLen]
  unfold forsPkFromSig forsSign
  dsimp only
  apply congrArg (T P pkSeed _)
  apply List.flatMap_congr
  intro i hi
  have hik : i < P.k := List.mem_range.mp hi
  have hind : indices[i]! < 2 ^ P.a := base2b_getElem!_lt _ _ _ _
  set sig := (List.range P.k).flatMap block with hsig
  have hslice : (sig.drop (i * (P.n + P.a * P.n))).take (P.n + P.a * P.n) = block i :=
    flatMap_slice block _ hblock P.k i hik
  have hsk : (sig.drop (i * (P.a + 1) * P.n)).take P.n =
      forsSkGen P skSeed pkSeed ADRS (i * 2 ^ P.a + indices[i]!) := by
    have h1 : i * (P.a + 1) * P.n = i * (P.n + P.a * P.n) := by ring
    have h2 : (sig.drop (i * (P.n + P.a * P.n))).take P.n = (block i).take P.n := by
      rw [← hslice, List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    rw [h1, h2]
    exact List.take_left' (length_forsSkGen P hn _ _ _ _)
  have hauth : (sig.drop ((i * (P.a + 1) + 1) * P.n)).take (P.a * P.n) = auth i := by
    have h1 : (i * (P.a + 1) + 1) * P.n = i * (P.n + P.a * P.n) + P.n := by ring
    have h2 : (block i).drop P.n = (sig.drop (i * (P.n + P.a * P.n) + P.n)).take (P.a * P.n) := by
      rw [← hslice, List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
    rw [h1, ← h2]
    exact List.drop_left' (length_forsSkGen P hn _ _ _ _)
  have hidx : i * 2 ^ P.a + indices[i]! < 2 ^ 32 := by
    have : (i + 1) * 2 ^ P.a ≤ P.k * 2 ^ P.a := Nat.mul_le_mul_right _ hik
    nlinarith
  rw [hsk, hauth]
  have hroot := climb_node P pkSeed (fun j z => forsNode P skSeed j z pkSeed ADRS) l t ty kp
    (fun j z => by simp only [forsNode, hADRS, setTreeHeight_adrs, setTreeIndex_adrs]) c i0
    (i * 2 ^ P.a + indices[i]!) P.a hidx (auth i) (by
      intro k hk
      rw [flatMap_slice _ P.n (hlen i) P.a k hk, fors_sibling i P.a k _ hk])
  rw [show (i * 2 ^ P.a + indices[i]!) / 2 ^ P.a = i by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hind, Nat.zero_add]]
    at hroot
  rw [← hroot]
  simp only [forsNode, hADRS, hindices]

/-! ## The bits `base_2b` reads -/

/-- Bit `j` of the bytes `X`, most significant first, or zero past their end. -/
def bitAt (X : List Byte) (j : Nat) : Nat := X[j / 8]!.toNat / 2 ^ (7 - j % 8) % 2

/-- The `b` bits of `X` from bit `off`, as an integer, most significant first. -/
def bitsAt (X : List Byte) (off b : Nat) : Nat :=
  (List.range b).foldl (fun t j => 2 * t + bitAt X (off + j)) 0

theorem bitAt_lt (X : List Byte) (j : Nat) : bitAt X j < 2 := Nat.mod_lt _ (by norm_num)

theorem bitsAt_succ (X : List Byte) (off b : Nat) :
    bitsAt X off (b + 1) = 2 * bitsAt X off b + bitAt X (off + b) := by
  simp only [bitsAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem bitsAt_lt (X : List Byte) (off b : Nat) : bitsAt X off b < 2 ^ b := by
  induction b with
  | zero => simp [bitsAt]
  | succ b ih =>
    rw [bitsAt_succ, pow_succ]
    have := bitAt_lt X (off + b)
    omega

theorem bitsAt_add (X : List Byte) (off p q : Nat) :
    bitsAt X off (p + q) = bitsAt X off p * 2 ^ q + bitsAt X (off + p) q := by
  induction q with
  | zero => simp [bitsAt]
  | succ q ih =>
    rw [← Nat.add_assoc, bitsAt_succ, ih, bitsAt_succ, pow_succ, Nat.add_assoc off p q]
    ring

theorem bitsAt_congr (X Y : List Byte) (off off' b : Nat)
    (h : ∀ j < b, bitAt X (off + j) = bitAt Y (off' + j)) : bitsAt X off b = bitsAt Y off' b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [bitsAt_succ, bitsAt_succ, ih (fun j hj => h j (by omega)), h b (by omega)]

theorem bitsAt_byte (X : List Byte) (i : Nat) : bitsAt X (8 * i) 8 = X[i]!.toNat := by
  have hb (j : Nat) (hj : j < 8) : bitAt X (8 * i + j) = X[i]!.toNat / 2 ^ (7 - j) % 2 := by
    simp only [bitAt]
    rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]
  have hx : X[i]!.toNat < 256 := X[i]!.isLt
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  simp only [bitsAt, hr, List.foldl_cons, List.foldl_nil]
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega),
    hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  norm_num
  omega

/-- The bits of whole bytes are their big-endian integer. -/
theorem toInt_eq_bitsAt (L : List Byte) : toInt L = bitsAt L 0 (8 * L.length) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L x ih =>
    rw [toInt_append, ih, List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one,
      bitsAt_add, Nat.zero_add]
    have hl : bitsAt (L ++ [x]) 0 (8 * L.length) = bitsAt L 0 (8 * L.length) := by
      apply bitsAt_congr
      intro j hj
      simp only [bitAt, Nat.zero_add]
      rw [getElem!_pos (L ++ [x]) (j / 8) (by simp; omega), getElem!_pos L (j / 8) (by omega),
        List.getElem_append_left]
    have hx : bitsAt (L ++ [x]) (8 * L.length) 8 = x.toNat := by
      rw [bitsAt_byte, getElem!_pos _ _ (by simp)]
      simp
    rw [hl, hx, toInt]
    simp

/-- The bytes `base_2b` takes from `i`, padded with zeros past `X`'s end. -/
private theorem toInt_window (X : List Byte) (i m : Nat) :
    toInt ((X.drop i).take m ++ List.replicate (m - (X.length - i)) 0) = bitsAt X (8 * i) (8 * m) := by
  rw [toInt_eq_bitsAt]
  have hl : ((X.drop i).take m ++ List.replicate (m - (X.length - i)) 0).length = m := by
    simp; omega
  rw [hl]
  apply bitsAt_congr
  intro j hj
  simp only [bitAt, Nat.zero_add]
  rw [show (8 * i + j) / 8 = i + j / 8 by omega, show (8 * i + j) % 8 = j % 8 by omega]
  congr 3
  have hq : j / 8 < m := by omega
  by_cases hx : i + j / 8 < X.length
  · rw [getElem!_pos ((X.drop i).take m ++ List.replicate (m - (X.length - i)) 0) (j / 8)
        (by rw [hl]; exact hq), getElem!_pos X (i + j / 8) hx, List.getElem_append_left
      (by simp; omega)]
    simp
  · rw [getElem!_pos ((X.drop i).take m ++ List.replicate (m - (X.length - i)) 0) (j / 8)
        (by rw [hl]; exact hq), getElem!_neg X (i + j / 8) hx, List.getElem_append_right
      (by simp; omega)]
    simp
    rfl

private theorem mod_two_pow_append (a r p k : Nat) (hr : r < 2 ^ k) :
    (a * 2 ^ k + r) % 2 ^ (p + k) = a % 2 ^ p * 2 ^ k + r := by
  have hlt : a % 2 ^ p * 2 ^ k + r < 2 ^ (p + k) := by
    have := Nat.mod_lt a (show 0 < 2 ^ p by positivity)
    rw [pow_add]
    nlinarith
  conv_lhs => rw [← Nat.div_add_mod a (2 ^ p)]
  rw [show (2 ^ p * (a / 2 ^ p) + a % 2 ^ p) * 2 ^ k + r =
      a % 2 ^ p * 2 ^ k + r + 2 ^ (p + k) * (a / 2 ^ p) by rw [pow_add]; ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem base2b_go_bits (X : List Byte) (b : Nat) (hb : 0 < b) :
    ∀ out i bits total, bits ≤ 8 * i → total % 2 ^ bits = bitsAt X (8 * i - bits) bits →
      base2b.go X b out i bits total =
        (List.range out).map fun m => bitsAt X (8 * i - bits + m * b) b := by
  intro out
  induction out with
  | zero => intro _ _ _ _ _; rfl
  | succ out ih =>
    intro i bits total hbits htotal
    rw [base2b.go]
    set take := if bits < b then (b - bits + 7) / 8 else 0 with htake
    have hcover : b ≤ bits + 8 * take := by
      rw [htake]; split_ifs with h <;> omega
    set pos := 8 * i - bits with hpos
    set bits' := bits + 8 * take - b with hbits'
    have hfold : ((X.drop i).take take ++ List.replicate (take - (X.length - i)) 0).foldl
        (fun t (x : Byte) => 256 * t + x.toNat) total =
        total * 2 ^ (8 * take) + bitsAt X (8 * i) (8 * take) := by
      rw [toInt_foldl, toInt_window]
      simp only [List.length_append, List.length_take, List.length_drop, List.length_replicate]
      rw [show min take (X.length - i) + (take - (X.length - i)) = take by omega, pow_mul]
      norm_num
    rw [hfold]
    set total' := total * 2 ^ (8 * take) + bitsAt X (8 * i) (8 * take)
    have hwin : total' % 2 ^ (bits + 8 * take) = bitsAt X pos (bits + 8 * take) := by
      rw [mod_two_pow_append _ _ _ _ (bitsAt_lt _ _ _), htotal, bitsAt_add,
        show pos + bits = 8 * i by omega]
    have hsplit : bitsAt X pos (bits + 8 * take) = bitsAt X pos b * 2 ^ bits' + bitsAt X (pos + b) bits' := by
      rw [show bits + 8 * take = b + bits' by omega, bitsAt_add]
    have hR := bitsAt_lt X (pos + b) bits'
    have hhead : total' / 2 ^ bits' % 2 ^ b = bitsAt X pos b := by
      rw [← Nat.mod_mul_right_div_self, ← pow_add, show bits' + b = bits + 8 * take by omega, hwin,
        hsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hR,
        Nat.zero_add]
    have hnext : total' % 2 ^ bits' = bitsAt X (8 * (i + take) - bits') bits' := by
      rw [show 8 * (i + take) - bits' = pos + b by omega,
        ← Nat.mod_mod_of_dvd total' (pow_dvd_pow 2 (show bits' ≤ bits + 8 * take by omega)), hwin,
        hsplit, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hR]
    rw [hhead, ih (i + take) bits' total' (by omega) hnext, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · simp
    · apply List.map_congr_left
      intro m _
      simp only [Function.comp_apply]
      congr 1
      rw [show 8 * (i + take) - bits' = pos + b by omega, Nat.succ_eq_add_one]
      ring

/-- `base_2b` reads `outLen` integers of `b` bits each, one after another. -/
theorem base2b_eq_bitsAt (X : List Byte) (b outLen : Nat) (hb : 0 < b) :
    base2b X b outLen = (List.range outLen).map fun m => bitsAt X (m * b) b := by
  rw [base2b, base2b_go_bits X b hb outLen 0 0 0 le_rfl (by simp [bitsAt])]
  simp


/-! ## The hypertree -/

/-- The key pair that signs at layer `j`: `idxLeaf` at the bottom, and above
it the low `h'` bits of the tree index below. -/
def htLeaf (P : Params) (idxTree idxLeaf : Nat) : Nat → Nat
  | 0 => idxLeaf
  | j + 1 => idxTree / 2 ^ (j * P.hp) % 2 ^ P.hp

/-- What layer `j` signs: `M` at the bottom, and above it the root of the
XMSS tree below, which is the same whatever that tree signed. -/
def htRoot (P : Params) (skSeed pkSeed M : List Byte) (idxTree : Nat) : Nat → List Byte
  | 0 => M
  | j + 1 => xmssNode P skSeed 0 P.hp pkSeed (adrs j (idxTree / 2 ^ (j * P.hp)) 0 0 0 0)

/-- Algorithm 12's hypertree signature, layer by layer: each layer's XMSS
tree signs the root of the tree below it. -/
theorem htSign_eq (P : Params) (hn : P.n ≤ 32) (hhp : P.hp ≤ 32) (hd : 1 ≤ P.d)
    (M skSeed pkSeed : List Byte) (idxTree idxLeaf : Nat) (hleaf : idxLeaf < 2 ^ P.hp) :
    htSign P M skSeed pkSeed idxTree idxLeaf =
      (List.range P.d).flatMap fun j =>
        xmssSign P (htRoot P skSeed pkSeed M idxTree j) skSeed (htLeaf P idxTree idxLeaf j) pkSeed
          (adrs j (idxTree / 2 ^ (j * P.hp)) 0 0 0 0) := by
  have hmod (x : Nat) : x % 2 ^ P.hp < 2 ^ P.hp := Nat.mod_lt _ (by positivity)
  have hADRS : setTreeAddress adrs0 idxTree = adrs 0 idxTree 0 0 0 0 := by
    rw [adrs0_eq, setTreeAddress_adrs]
  let layer (j : Nat) := xmssSign P (htRoot P skSeed pkSeed M idxTree j) skSeed
    (htLeaf P idxTree idxLeaf j) pkSeed (adrs j (idxTree / 2 ^ (j * P.hp)) 0 0 0 0)
  let step := fun (st : Nat × List Byte × List Byte) (j' : Nat) =>
    let j := j' + 1
    let idxLeaf := st.1 % 2 ^ P.hp
    let idxTree' := st.1 / 2 ^ P.hp
    let ADRS := setTreeAddress (setLayerAddress (setTreeAddress adrs0 idxTree) j) idxTree'
    let sigTmp := xmssSign P st.2.1 skSeed idxLeaf pkSeed ADRS
    let root := if j < P.d - 1 then xmssPkFromSig P idxLeaf sigTmp st.2.1 pkSeed ADRS else st.2.1
    (idxTree', root, st.2.2 ++ sigTmp)
  have key : ∀ m ≤ P.d - 1, ∃ root, (List.range m).foldl step
      (idxTree, htRoot P skSeed pkSeed M idxTree 1, layer 0) =
        (idxTree / 2 ^ (m * P.hp), root, (List.range (m + 1)).flatMap layer) ∧
      (m < P.d - 1 → root = htRoot P skSeed pkSeed M idxTree (m + 1)) := by
    intro m hm
    induction m with
    | zero => exact ⟨htRoot P skSeed pkSeed M idxTree 1, by simp, fun _ => rfl⟩
    | succ m ih =>
      obtain ⟨root, h, hroot⟩ := ih (by omega)
      have hr := hroot (by omega)
      subst hr
      have hdiv : idxTree / 2 ^ (m * P.hp) / 2 ^ P.hp = idxTree / 2 ^ ((m + 1) * P.hp) := by
        rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_mul, Nat.one_mul]
      have hA : setTreeAddress (setLayerAddress (setTreeAddress adrs0 idxTree) (m + 1))
          (idxTree / 2 ^ ((m + 1) * P.hp)) = adrs (m + 1) (idxTree / 2 ^ ((m + 1) * P.hp)) 0 0 0 0 := by
        rw [hADRS, setLayerAddress_adrs, setTreeAddress_adrs]
      rw [List.range_succ, List.foldl_append, h, List.foldl_cons, List.foldl_nil]
      simp only [step, hdiv, hA]
      refine ⟨_, Prod.ext rfl (Prod.ext rfl ?_), fun hlt => ?_⟩
      · rw [List.range_succ (n := m + 1), List.flatMap_append, List.flatMap_singleton]
        rfl
      · simp only [hlt, ↓reduceIte]
        rw [xmssPkFromSig_xmssSign P hn hhp _ _ _ _ _ _ _ _ _ _ (hmod _)]
        rfl
  obtain ⟨root, h, _⟩ := key (P.d - 1) le_rfl
  have hinit : xmssSign P M skSeed idxLeaf pkSeed (setTreeAddress adrs0 idxTree) = layer 0 := by
    simp only [layer, htRoot, htLeaf, Nat.zero_mul, pow_zero, Nat.div_one, hADRS]
  have hroot1 : xmssPkFromSig P idxLeaf (xmssSign P M skSeed idxLeaf pkSeed
      (setTreeAddress adrs0 idxTree)) M pkSeed (setTreeAddress adrs0 idxTree) =
      htRoot P skSeed pkSeed M idxTree 1 := by
    rw [hADRS, xmssPkFromSig_xmssSign P hn hhp _ _ _ _ _ _ _ _ _ _ hleaf]
    simp [htRoot]
  unfold htSign
  dsimp only
  rw [hroot1, hinit]
  change ((List.range (P.d - 1)).foldl step (idxTree, htRoot P skSeed pkSeed M idxTree 1, layer 0)).2.2 = _
  rw [h, Nat.sub_add_cancel hd]

end rind.spec.slhdsa
