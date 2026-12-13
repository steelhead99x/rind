module
public import Rind.X86_64.SlhDsaTreehash
public import Rind.X86_64.SlhDsaVerify
import Rind.Bytes
@[expose] public section

/-! FORS signing, `mid::slhdsa::fors_sign`, against FIPS 205's algorithm 16:
each tree's leaves come from `ForsLeaves`, a group of lanes at a time, for
TreeHash, which returns the tree's root and the signed leaf's authentication
path. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaFors

open mid.slhdsa SlhDsaAddress SlhDsaDigits SlhDsaHash SlhDsaChains SlhDsaTreehash SlhDsaVerify

private theorem lift_eq_spec {α : Type} (x : α) : lift x ⦃ y => y = x ⦄ := by
  simp only [lift, WP.spec_ok]

/-- `Address::set_type`, which writes the type's low byte, sets a type below
256 over another. -/
theorem set_type_adrs (l t ty kp c i : Nat) (k : U8) (hty : ty < 256) :
    (adrs l t ty kp c i).set 19 k.bv = adrs l t k.val kp c i := by
  have hk : k.val < 256 := k.hBounds
  have hb : BitVec.ofNat 8 k.val = k.bv := by simp
  simp [adrs, toByte, List.range_succ, Nat.div_eq_of_lt (show ty < 16777216 by omega),
    Nat.div_eq_of_lt (show ty < 65536 by omega), Nat.div_eq_of_lt hty,
    Nat.div_eq_of_lt (show k.val < 16777216 by omega), Nat.div_eq_of_lt (show k.val < 65536 by omega),
    Nat.div_eq_of_lt hk, hb]

/-- `PRF` is `F` of `SK.seed`, as every set instantiates both. -/
theorem PRF_eq_F (P : Params) (pkSeed skSeed ADRS : List Byte) :
    PRF P pkSeed skSeed ADRS = F P pkSeed ADRS skSeed := by
  unfold PRF F
  cases P.family <;> rfl

/-! ## FORS's leaves -/

/-- Each lane's address is the key pair's, at tree height 0, of any type. -/
def ForsAddrs (l t kp : Nat) (addrs : Std.Array Address 8#usize) : Prop :=
  ∀ j < 8, ∃ ty i, ty < 256 ∧ bytes addrs.val[j]! = adrs l t ty kp 0 i

private theorem leaves_loop0_spec (l t kp : Nat) (leaf_idx : U32) (L : Nat) (hL : L ≤ 8)
    (hb : leaf_idx.val + L < 2 ^ 32) (iter : core.ops.range.Range Usize) (self : ForsLeaves)
    (he : iter.end.val = L) (hs : iter.start.val ≤ L) (ha : ForsAddrs l t kp self.addrs)
    (hd : ∀ j < iter.start.val, bytes self.addrs.val[j]! =
      adrs l t rind.spec.slhdsa.FORS_PRF kp 0 (leaf_idx.val + j)) :
    mid.slhdsa.ForsLeaves.leaves_loop0 iter self leaf_idx ⦃ r =>
      ForsAddrs l t kp r.addrs ∧ ∀ j < L, bytes r.addrs.val[j]! =
        adrs l t rind.spec.slhdsa.FORS_PRF kp 0 (leaf_idx.val + j) ⦄ := by
  unfold mid.slhdsa.ForsLeaves.leaves_loop0
  apply loop.spec_decr_nat (fun x => L - x.1.start.val)
    (fun x => x.1.end.val = L ∧ x.1.start.val ≤ L ∧ ForsAddrs l t kp x.2.addrs ∧
      ∀ j < x.1.start.val, bytes x.2.addrs.val[j]! =
        adrs l t rind.spec.slhdsa.FORS_PRF kp 0 (leaf_idx.val + j))
  · rintro ⟨it, sf⟩ ⟨he', hs', ha', hd'⟩
    simp only at he' hs' ha' hd' ⊢
    unfold mid.slhdsa.ForsLeaves.leaves_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj8 : it.start.val < 8 := by omega
      have hal : it.start.val < sf.addrs.val.length := by rw [sf.addrs.property]; simp; omega
      step with Std.Array.index_mut_usize_spec sf.addrs it.start (by simp; omega) as ⟨a, back, ha0, hback⟩
      step with lift_eq_spec (UScalar.cast .U32 it.start) as ⟨i, hi⟩
      have hi' : i.val = it.start.val := by
        rw [hi]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 it.start (by simp; omega)
      step as ⟨i1, hi1⟩
      step with set_tree_index_spec a i1 as ⟨a1, ha1⟩
      step with Std.Array.index_mut_usize_spec (back a1) it.start (by simp; omega)
        as ⟨a3, back1, ha3, hback1⟩
      step with set_type_spec a3 mid.slhdsa.FORS_PRF as ⟨a4, ha4⟩
      subst hback hback1
      have ha3' : a3 = a1 := by rw [ha3]; simp
      have hnew : bytes a4 = adrs l t rind.spec.slhdsa.FORS_PRF kp 0 (leaf_idx.val + it.start.val) := by
        obtain ⟨ty0, i0, hty0, h0⟩ := ha' it.start.val hj8
        rw [ha4, ha3', ha1, ha0, ← getElem!_pos sf.addrs.val it.start.val hal, h0, setTreeIndex_adrs,
          set_type_adrs _ _ _ _ _ _ _ hty0, hi1, hi']
        simp [mid.slhdsa.FORS_PRF, rind.spec.slhdsa.FORS_PRF]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, by omega⟩
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · exact ⟨_, _, by decide, hnew⟩
        · rw [get_set _ _ _ _ (by simp; omega)]
          simp only [h, ↓reduceIte]
          exact ha' j hj
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [h]; exact hnew
        · rw [get_set _ _ _ _ (by simp; omega)]
          simp only [h, ↓reduceIte]
          exact hd' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = L := by omega
      rw [hst] at hd'
      exact ⟨ha', hd'⟩
  · exact ⟨he, hs, ha, hd⟩

private theorem leaves_loop1_spec (l t kp : Nat) (leaf_idx : U32) (L : Nat) (hL : L ≤ 8)
    (iter : core.ops.range.Range Usize) (addrs : Std.Array Address 8#usize)
    (he : iter.end.val = L) (hs : iter.start.val ≤ L) (ha : ForsAddrs l t kp addrs)
    (hd : ∀ j < iter.start.val, bytes addrs.val[j]! =
      adrs l t rind.spec.slhdsa.FORS_TREE kp 0 (leaf_idx.val + j))
    (hp : ∀ j, iter.start.val ≤ j → j < L → bytes addrs.val[j]! =
      adrs l t rind.spec.slhdsa.FORS_PRF kp 0 (leaf_idx.val + j)) :
    mid.slhdsa.ForsLeaves.leaves_loop1 iter addrs ⦃ r =>
      ForsAddrs l t kp r ∧ ∀ j < L, bytes r.val[j]! =
        adrs l t rind.spec.slhdsa.FORS_TREE kp 0 (leaf_idx.val + j) ⦄ := by
  unfold mid.slhdsa.ForsLeaves.leaves_loop1
  apply loop.spec_decr_nat (fun x => L - x.1.start.val)
    (fun x => x.1.end.val = L ∧ x.1.start.val ≤ L ∧ ForsAddrs l t kp x.2 ∧
      (∀ j < x.1.start.val, bytes x.2.val[j]! =
        adrs l t rind.spec.slhdsa.FORS_TREE kp 0 (leaf_idx.val + j)) ∧
      ∀ j, x.1.start.val ≤ j → j < L → bytes x.2.val[j]! =
        adrs l t rind.spec.slhdsa.FORS_PRF kp 0 (leaf_idx.val + j))
  · rintro ⟨it, ad⟩ ⟨he', hs', ha', hd', hp'⟩
    simp only at he' hs' ha' hd' hp' ⊢
    unfold mid.slhdsa.ForsLeaves.leaves_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj8 : it.start.val < 8 := by omega
      have hal : it.start.val < ad.val.length := by rw [ad.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ad it.start (by simp; omega) as ⟨a, back, ha0, hback⟩
      step with set_type_spec a mid.slhdsa.FORS_TREE as ⟨a2, ha2⟩
      subst hback
      have hnew : bytes a2 = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 (leaf_idx.val + it.start.val) := by
        rw [ha2, ha0, ← getElem!_pos ad.val it.start.val hal, hp' it.start.val le_rfl (by omega),
          set_type_adrs _ _ _ _ _ _ _ (by decide)]
        simp [mid.slhdsa.FORS_TREE, rind.spec.slhdsa.FORS_TREE]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, ?_, by omega⟩
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · exact ⟨_, _, by decide, hnew⟩
        · exact ha' j hj
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [h]; exact hnew
        · exact hd' j (by omega)
      · intro j hj1 hj2
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        simp only [show ¬ j = it.start.val by omega, ↓reduceIte]
        exact hp' j (by omega) hj2
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = L := by omega
      rw [hst] at hd'
      exact ⟨ha', hd'⟩
  · exact ⟨he, hs, ha, hd, hp⟩

/-- `PRF` of each of the first `lanes` addresses. -/
theorem prf_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hn32 : P.n ≤ 32) (lanes : Usize) (h0 : 0 < lanes.val) (h8 : lanes.val ≤ 8)
    (addrs : Std.Array Address 8#usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize) :
    mid.slhdsa.Hasher.prf inst hasher lanes addrs out ⦃ r => ∀ j < lanes.val,
      nodeBytes P.n r.val[j]! = PRF P pkSeed skSeed (bytes addrs.val[j]!) ⦄ := by
  unfold mid.slhdsa.Hasher.prf
  simp only [hN, bind_ok]
  apply WP.spec_mono (hH.thash _ n lanes addrs out h0 h8 (by omega) (by simp; omega) (by simp))
  intro r hr j hj
  have hsk : (Std.Array.repeat 8#usize hasher.sk_seed).val[j]! = hasher.sk_seed :=
    repeat_get _ _ j (by simp; omega)
  have hl : hasher.sk_seed.val.length = 32 := hasher.sk_seed.property
  rw [hr j hj, hsk, Th_n P _ _ _ (by simp [hl, hn]; omega), PRF_eq_F, ← hH.sk_seed]
  simp only [nodeBytes, List.map_take, hn]

/-- FORS's leaves from `leaf_idx`, one a lane: `F` of each leaf's secret
value, algorithm 15's `fors_node` at height 0. -/
theorem fors_leaves_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hn32 : P.n ≤ 32) (lanes : Usize) (hlanes : mid.slhdsa.lanes inst = ok lanes)
    (h0 : 0 < lanes.val) (h8 : lanes.val ≤ 8) (l t kp : Nat) (self : ForsLeaves)
    (ha : ForsAddrs l t kp self.addrs) (leaves : Std.Array (Std.Array U8 32#usize) 8#usize)
    (leaf_idx : U32) (hb : leaf_idx.val + lanes.val < 2 ^ 32) :
    mid.slhdsa.ForsLeaves.leaves inst self hasher leaves leaf_idx ⦃ r =>
      ForsAddrs l t kp r.1.addrs ∧ ∀ j < lanes.val, nodeBytes P.n r.2.val[j]! =
        F P pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 (leaf_idx.val + j))
          (PRF P pkSeed skSeed (adrs l t rind.spec.slhdsa.FORS_PRF kp 0 (leaf_idx.val + j))) ⦄ := by
  unfold mid.slhdsa.ForsLeaves.leaves
  simp only [hlanes, bind_ok]
  step with leaves_loop0_spec l t kp leaf_idx lanes.val h8 hb { start := 0#usize, «end» := lanes } self
    rfl (by simp) ha (by simp) as ⟨s1, ha1, hd1⟩
  step with prf_spec inst P hasher pkSeed skSeed hH n hN hn hn32 lanes h0 h8 s1.addrs _ as ⟨sks, hsks⟩
  step with leaves_loop1_spec l t kp leaf_idx lanes.val h8 { start := 0#usize, «end» := lanes } s1.addrs
    rfl (by simp) ha1 (by simp) (fun j _ hj => hd1 j hj) as ⟨a1, ha2, hd2⟩
  step with f_spec inst P hasher pkSeed skSeed hH n hN hn hn32 sks lanes h0 h8 a1 leaves as ⟨out, hout⟩
  refine ⟨ha2, fun j hj => ?_⟩
  rw [hout j hj, hd2 j hj, hsks j hj, hd1 j hj]

/-- `PRF` of one address. -/
theorem prf1_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hn32 : P.n ≤ 32) (addr : Address) :
    mid.slhdsa.Hasher.prf1 inst hasher addr ⦃ out =>
      nodeBytes P.n out = PRF P pkSeed skSeed (bytes addr) ⦄ := by
  unfold mid.slhdsa.Hasher.prf1
  step with lift_eq_spec (Std.Array.to_slice hasher.sk_seed) as ⟨s, hs⟩
  simp only [hN, bind_ok]
  have hl : hasher.sk_seed.val.length = 32 := hasher.sk_seed.property
  step with core.slice.Slice.split_at.spec s n (by rw [hs]; simp [Slice.length, hl]; omega)
    as ⟨s1, s1', hs1l, _, hs1, _⟩
  apply WP.spec_mono (hH.thash1 s1 addr (by rw [hs1l]; omega) (by rw [hs1l]; omega))
  intro r hr
  rw [hr, Th_n P _ _ _ (by simp only [List.length_map]; change s1.length = P.n; rw [hs1l, hn]),
    PRF_eq_F, ← hH.sk_seed, hs1, hs, Array.val_to_slice]
  simp only [nodeBytes, List.map_take, hn]

/-! ## FORS's trees -/

/-- FORS tree `i` of the key pair `kp`: algorithm 15's nodes, numbered from
the tree's first leaf, `i * 2^a`. -/
def forsTree (P : Params) (pkSeed skSeed : List Byte) (l t kp i : Nat) : Tree where
  P := P
  pkSeed := pkSeed
  l := l
  t := t
  ty := rind.spec.slhdsa.FORS_TREE
  kp := kp
  off := i * 2 ^ P.a
  th := P.a
  node z j := forsNode P skSeed (i * 2 ^ (P.a - z) + j) z pkSeed
    (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0)

theorem forsTree_grows (P : Params) (pkSeed skSeed : List Byte) (l t kp i : Nat) :
    (forsTree P pkSeed skSeed l t kp i).Grows := by
  intro z hz j
  simp only [forsTree] at hz ⊢
  have h1 : i * 2 ^ P.a / 2 ^ (z + 1) = i * 2 ^ (P.a - (z + 1)) := by
    rw [show 2 ^ P.a = 2 ^ (P.a - (z + 1)) * 2 ^ (z + 1) by rw [← Nat.pow_add]; congr 1; omega,
      ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
  have h2 : 2 * (i * 2 ^ (P.a - (z + 1)) + j) = i * 2 ^ (P.a - z) + 2 * j := by
    rw [show P.a - z = P.a - (z + 1) + 1 by omega, Nat.pow_succ]
    ring
  rw [forsNode, setTreeHeight_adrs, setTreeIndex_adrs, h1, h2, Nat.add_assoc]

/-- The leaf producer's state for FORS: its lanes' addresses are the key
pair's. -/
def ForsOk (l t kp : Nat) (st : mid.slhdsa.Leaves) (_g : Nat) : Prop :=
  ∃ f, st = .Fors f ∧ ForsAddrs l t kp f.addrs

theorem fors_leaves_tree {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hn32 : P.n ≤ 32) (lanes : Usize) (hlanes : mid.slhdsa.lanes inst = ok lanes)
    (h0 : 0 < lanes.val) (h8 : lanes.val ≤ 8) (l t kp i : Nat) (hkp : kp < 2 ^ 32)
    (hb : (i + 1) * 2 ^ P.a < 2 ^ 32) :
    LeavesSpec inst hasher (forsTree P pkSeed skSeed l t kp i) lanes.val (ForsOk l t kp) := by
  intro st g nodes gi ⟨f, hst, hfa⟩ _ hg hgi
  subst hst
  simp only [forsTree] at hg hgi ⊢
  unfold mid.slhdsa.Leaves.leaves
  have hb' : gi.val + lanes.val < 2 ^ 32 := by
    rw [hgi]
    have : i * 2 ^ P.a + 2 ^ P.a = (i + 1) * 2 ^ P.a := by ring
    omega
  step with fors_leaves_spec inst P hasher pkSeed skSeed hH n hN hn hn32 lanes hlanes h0 h8 l t kp f hfa
    nodes gi hb' as ⟨f1, out, ha1, hout⟩
  refine ⟨⟨f1, rfl, ha1⟩, fun j hj => ?_⟩
  rw [hout j hj, hgi]
  simp only [forsNode, forsSkGen, setTreeHeight_adrs, setTreeIndex_adrs, setTypeAndClear_adrs,
    getKeyPairAddress_adrs, setKeyPairAddress_adrs, Nat.mod_eq_of_lt hkp, Nat.add_assoc, Nat.sub_zero]

/-! ## FORS's signature -/

private theorem sign_loop0_spec (fors_addr : Address) (l t ty kp c i : Nat)
    (hfa : bytes fors_addr = adrs l t ty kp c i) (iter : core.ops.range.Range Usize)
    (tree_addrs leaf_addrs : Std.Array Address 8#usize)
    (he : iter.end.val = 8) (hs : iter.start.val ≤ 8)
    (h0 : ∀ j < 8, (∃ l' t' kp', bytes tree_addrs.val[j]! =
        adrs l' t' rind.spec.slhdsa.FORS_TREE kp' 0 0) ∧
      ∃ l' t' kp', bytes leaf_addrs.val[j]! = adrs l' t' rind.spec.slhdsa.FORS_TREE kp' 0 0)
    (hd : ∀ j < iter.start.val,
      bytes tree_addrs.val[j]! = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0 ∧
      bytes leaf_addrs.val[j]! = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0) :
    mid.slhdsa.fors_sign_loop0 iter fors_addr tree_addrs leaf_addrs ⦃ r => ∀ j < 8,
      bytes r.1.val[j]! = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0 ∧
      bytes r.2.val[j]! = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0 ⦄ := by
  unfold mid.slhdsa.fors_sign_loop0
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.end.val = 8 ∧ x.1.start.val ≤ 8 ∧
      (∀ j < 8, (∃ l' t' kp', bytes x.2.1.val[j]! = adrs l' t' rind.spec.slhdsa.FORS_TREE kp' 0 0) ∧
        ∃ l' t' kp', bytes x.2.2.val[j]! = adrs l' t' rind.spec.slhdsa.FORS_TREE kp' 0 0) ∧
      ∀ j < x.1.start.val,
        bytes x.2.1.val[j]! = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0 ∧
        bytes x.2.2.val[j]! = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0)
  · rintro ⟨it, ta, la⟩ ⟨he', hs', h0', hd'⟩
    simp only at he' hs' h0' hd' ⊢
    unfold mid.slhdsa.fors_sign_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj8 : it.start.val < 8 := by omega
      have htl : it.start.val < ta.val.length := by rw [ta.property]; simp; omega
      have hll : it.start.val < la.val.length := by rw [la.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ta it.start (by simp; omega) as ⟨a, back, ha0, hback⟩
      step with copy_keypair_spec a fors_addr as ⟨a1, ha1⟩
      step with Std.Array.index_mut_usize_spec la it.start (by simp; omega) as ⟨a2, back1, ha2, hback1⟩
      step with copy_keypair_spec a2 fors_addr as ⟨a3, ha3⟩
      subst hback hback1
      obtain ⟨⟨lt, tt, kt, hkt⟩, ⟨ll, tl, kl, hkl⟩⟩ := h0' it.start.val hj8
      have hn1 : bytes a1 = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0 := by
        rw [ha1, ha0, ← getElem!_pos ta.val it.start.val htl, hkt, hfa, copyKeypair_adrs]
      have hn3 : bytes a3 = adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0 := by
        rw [ha3, ha2, ← getElem!_pos la.val it.start.val hll, hkl, hfa, copyKeypair_adrs]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, by omega⟩
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega), get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · exact ⟨⟨_, _, _, hn1⟩, ⟨_, _, _, hn3⟩⟩
        · exact h0' j hj
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega), get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · exact ⟨hn1, hn3⟩
        · exact hd' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = 8 := by omega
      rw [hst] at hd'
      exact hd'
  · exact ⟨he, hs, h0, hd⟩

/-- FORS tree `i`'s part of algorithm 16's signature: the secret value of
the leaf `md` picks, and its authentication path. -/
def forsBlock (P : Params) (md skSeed pkSeed ADRS : List Byte) (i : Nat) : List Byte :=
  let indices := base2b md P.a P.k
  forsSkGen P skSeed pkSeed ADRS (i * 2 ^ P.a + indices[i]!) ++
    (List.range P.a).flatMap fun j =>
      let s := (indices[i]! / 2 ^ j) ^^^ 1
      forsNode P skSeed (i * 2 ^ (P.a - j) + s) j pkSeed ADRS

theorem forsSign_eq (P : Params) (md skSeed pkSeed ADRS : List Byte) :
    forsSign P md skSeed pkSeed ADRS = (List.range P.k).flatMap (forsBlock P md skSeed pkSeed ADRS) :=
  rfl

theorem length_forsBlock (P : Params) (hn : P.n ≤ 32) (md skSeed pkSeed ADRS : List Byte) (i : Nat) :
    (forsBlock P md skSeed pkSeed ADRS i).length = (P.a + 1) * P.n := by
  simp only [forsBlock, List.length_append, length_forsSkGen P hn]
  rw [length_flatMap_range _ P.n P.a (fun j _ => length_forsNode P hn _ _ _ _ _)]
  ring

private theorem bv_slice_zero_take (n : Nat) (a : Std.Array U8 32#usize) :
    bv (a.val.take n) = nodeBytes n a := by
  simp [bv, nodeBytes, List.map_take]

set_option maxHeartbeats 1000000 in
private theorem sign_loop1_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hP : ForsBounds P) (ha3 : 3 ≤ P.a) (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (aU : Usize) (ha : aU.val = P.a) (lanes : Usize) (hlanes : mid.slhdsa.lanes inst = ok lanes)
    (hL : lanes.val = 4 ∨ lanes.val = 8) (md : List Byte) (tree_len : Usize)
    (htl : tree_len.val = (P.a + 1) * P.n) (indices : Std.Array U32 35#usize)
    (hind : ∀ i < P.k, indices.val[i]!.val = (base2b md P.a P.k)[i]!) (l t kp : Nat)
    (hkp : kp < 2 ^ 32) (iter : core.ops.range.Range Usize) (sig : Slice U8)
    (tree_addrs : Std.Array Address 8#usize) (leaves : mid.slhdsa.Leaves) (sk_addr : Address)
    (roots : Std.Array U8 1120#usize) (hsig : sig.length = P.k * ((P.a + 1) * P.n))
    (he : iter.end.val = P.k) (hs : iter.start.val ≤ P.k)
    (hta : AddrsAt l t rind.spec.slhdsa.FORS_TREE kp tree_addrs) (hlv : ForsOk l t kp leaves 0)
    (hska : ∃ x, bytes sk_addr = adrs l t rind.spec.slhdsa.FORS_PRF kp 0 x)
    (hblk : ∀ i < iter.start.val, chunk ((P.a + 1) * P.n) i (bv sig.val) =
      forsBlock P md skSeed pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0) i)
    (hroots : ∀ i < iter.start.val, chunk P.n i (bv roots.val) =
      forsNode P skSeed i P.a pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0)) :
    mid.slhdsa.fors_sign_loop1 inst aU iter hasher sig n tree_len tree_addrs leaves sk_addr indices
      roots ⦃ r => r.1.length = sig.length ∧
        (∀ i < P.k, chunk ((P.a + 1) * P.n) i (bv r.1.val) =
          forsBlock P md skSeed pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0) i) ∧
        ∀ i < P.k, chunk P.n i (bv r.2.val) =
          forsNode P skSeed i P.a pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0) ⦄ := by
  have hn32 : P.n ≤ 32 := by rcases hP.n with h | h | h <;> omega
  have hn0 : 0 < P.n := by rcases hP.n with h | h | h <;> omega
  have hk35 := hP.k35
  have ha14 := hP.a14
  have hkl := hP.leaves
  set ADRS := adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0 with hADRS
  unfold mid.slhdsa.fors_sign_loop1
  apply loop.spec_decr_nat (fun x => P.k - x.1.start.val)
    (fun x => x.1.end.val = P.k ∧ x.1.start.val ≤ P.k ∧ x.2.1.length = sig.length ∧
      AddrsAt l t rind.spec.slhdsa.FORS_TREE kp x.2.2.1 ∧ ForsOk l t kp x.2.2.2.1 0 ∧
      (∃ y, bytes x.2.2.2.2.1 = adrs l t rind.spec.slhdsa.FORS_PRF kp 0 y) ∧
      (∀ i < x.1.start.val, chunk ((P.a + 1) * P.n) i (bv x.2.1.val) =
        forsBlock P md skSeed pkSeed ADRS i) ∧
      ∀ i < x.1.start.val, chunk P.n i (bv x.2.2.2.2.2.val) = forsNode P skSeed i P.a pkSeed ADRS)
  · rintro ⟨it, sg, ta, lv, ska, rts⟩ ⟨he', hs', hsgl, hta', hlv', hska', hblk', hrts'⟩
    simp only at he' hs' hsgl hta' hlv' hska' hblk' hrts' ⊢
    unfold mid.slhdsa.fors_sign_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hik : it.start.val < P.k := by omega
      have hm1 : it.start.val * tree_len.val ≤ 35 * (15 * 32) :=
        Nat.mul_le_mul (by omega) (by rw [htl]; exact Nat.mul_le_mul (by omega) hn32)
      step with Usize.mul_spec (x := it.start) (y := tree_len) (by scalar_tac) as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hm2 : i3.val * tree_len.val ≤ 36 * (15 * 32) :=
        Nat.mul_le_mul (by omega) (by rw [htl]; exact Nat.mul_le_mul (by omega) hn32)
      step with Usize.mul_spec (x := i3) (y := tree_len) (by scalar_tac) as ⟨i4, hi4⟩
      have hi2' : i2.val = it.start.val * ((P.a + 1) * P.n) := by rw [hi2, htl]
      have hi4' : i4.val = (it.start.val + 1) * ((P.a + 1) * P.n) := by rw [hi4, hi3, htl]
      have hle : (it.start.val + 1) * ((P.a + 1) * P.n) ≤ P.k * ((P.a + 1) * P.n) :=
        Nat.mul_le_mul_right _ (by omega)
      have hsucc : (it.start.val + 1) * ((P.a + 1) * P.n) =
          it.start.val * ((P.a + 1) * P.n) + ((P.a + 1) * P.n) := by ring
      step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
        { start := i2, «end» := i4 } sg (by show i2.val ≤ i4.val; omega)
        (by show i4.val ≤ sg.length; omega) as ⟨blk, back, hblkv, hblkl, hback⟩
      have hblkl' : blk.length = (P.a + 1) * P.n := by rw [hblkl]; show i4.val - i2.val = _; omega
      step with core.slice.Slice.split_at_mut.spec blk n (by rw [hblkl', hn]; nlinarith)
        as ⟨sk, ap, back1, hskl, hapl, hsk, hap, hback1⟩
      have hil : it.start.val < indices.val.length := by rw [indices.property]; simp; omega
      step as ⟨index, hindex⟩
      have hidx : index.val = (base2b md P.a P.k)[it.start.val]! := by
        rw [hindex, ← getElem!_pos indices.val it.start.val hil, hind _ hik]
      have hidxlt : index.val < 2 ^ P.a := by rw [hidx]; exact base2b_getElem!_lt _ _ _ _
      step with lift_eq_spec (UScalar.cast .U32 it.start) as ⟨i5, hi5⟩
      have hi5' : i5.val = it.start.val := by
        rw [hi5]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 it.start (by simp; omega)
      have hkla : (it.start.val + 1) * 2 ^ P.a ≤ P.k * 2 ^ P.a := Nat.mul_le_mul_right _ (by omega)
      have hsa : it.start.val * 2 ^ P.a + 2 ^ P.a = (it.start.val + 1) * 2 ^ P.a := by ring
      step with U32.ShiftLeft_spec i5 aU (by rw [ha]; omega) as ⟨off, hoff, _⟩
      have h32 : U32.size = 2 ^ 32 := by rw [U32.size_def]; simp [U32.numBits]
      have hoff' : off.val = it.start.val * 2 ^ P.a := by
        rw [hoff, hi5', ha, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [h32]; omega)]
      step with U32.add_spec (x := index) (y := off) (by scalar_tac) as ⟨i6, hi6⟩
      step with set_tree_index_spec ska i6 as ⟨ska1, hska1⟩
      obtain ⟨y0, hy0⟩ := hska'
      have hska1' : bytes ska1 = adrs l t rind.spec.slhdsa.FORS_PRF kp 0
          (it.start.val * 2 ^ P.a + index.val) := by
        rw [hska1, hy0, setTreeIndex_adrs, hi6, hoff', Nat.add_comm]
      step with prf1_spec inst P hasher pkSeed skSeed hH n hN hn hn32 ska1 as ⟨pa, hpa⟩
      step with lift_eq_spec (Std.Array.to_slice pa) as ⟨s1, hs1⟩
      have hpal : pa.val.length = 32 := pa.property
      step with core.slice.Slice.split_at.spec s1 n (by rw [hs1]; simp [Slice.length, hpal]; omega)
        as ⟨s2, s2', hs2l, _, hs2, _⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ sk s2 (by rw [hskl, hs2l]) as ⟨sk1, hsk1⟩
      subst sk1
      step with lift_eq_spec (UScalar.cast .U32 aU) as ⟨i7, hi7⟩
      have hi7' : i7.val = P.a := by
        rw [hi7, ← ha]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 aU (by simp; omega)
      have hlb : lanes.val ≤ 2 ^ P.a :=
        le_trans (show lanes.val ≤ 2 ^ 3 by omega) (Nat.pow_le_pow_right (by norm_num) ha3)
      have hapl' : ap.length = P.a * P.n := by rw [hapl, hblkl', hn]; ring_nf; omega
      step with treehash_spec inst (forsTree P pkSeed skSeed l t kp it.start.val)
        (forsTree_grows P pkSeed skSeed l t kp it.start.val) hasher skSeed hH n hN hn hn0 hn32 lanes
        hlanes hL (ForsOk l t kp)
        (fors_leaves_tree inst P hasher pkSeed skSeed hH n hN hn hn32 lanes hlanes (by omega) (by omega)
          l t kp it.start.val hkp (by omega))
        lv ap index off i7 ta hoff' hi7' (by simp only [forsTree]; omega) hlb (Or.inl hidxlt) hlv'
        (by simp only [forsTree]; omega) hta' as ⟨root, lv1, ap1, ta1, hroot, hlv1, hap1l, hap1, hta1⟩
      simp only [forsTree] at hroot hap1
      have hm3 : it.start.val * n.val ≤ 35 * 32 := Nat.mul_le_mul (by omega) (by omega)
      step with Usize.mul_spec (x := it.start) (y := n) (by scalar_tac) as ⟨i8, hi8⟩
      have hm4 : i3.val * n.val ≤ 36 * 32 := Nat.mul_le_mul (by omega) (by omega)
      step with Usize.mul_spec (x := i3) (y := n) (by scalar_tac) as ⟨i9, hi9⟩
      have hi8' : i8.val = it.start.val * P.n := by rw [hi8, hn]
      have hi9' : i9.val = (it.start.val + 1) * P.n := by rw [hi9, hi3, hn]
      have hkn : (it.start.val + 1) * P.n ≤ 1120 :=
        le_trans (Nat.mul_le_mul (show it.start.val + 1 ≤ 35 by omega) hn32) (by norm_num)
      have hsn : (it.start.val + 1) * P.n = it.start.val * P.n + P.n := by ring
      step with Array.index_mut_SliceIndexRangeUsizeSlice.step rts { start := i8, «end» := i9 }
        (by show i8.val ≤ i9.val; omega) (by show i9.val ≤ 1120; omega) as ⟨s3, back2, hs3, hs3l, hback2⟩
      step with lift_eq_spec (Std.Array.to_slice root) as ⟨s4, hs4⟩
      have hrl : root.val.length = 32 := root.property
      step with core.slice.Slice.split_at.spec s4 n (by rw [hs4]; simp [Slice.length, hrl]; omega)
        as ⟨s5, s5', hs5l, _, hs5, _⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s3 s5 (by
        rw [hs3l, hs5l]; show i9.val - i8.val = n.val; omega) as ⟨s6, hs6⟩
      subst s6
      have hs2v : bv s2.val = forsSkGen P skSeed pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0)
          (it.start.val * 2 ^ P.a + (base2b md P.a P.k)[it.start.val]!) := by
        rw [hs2, hs1, Array.val_to_slice, bv_slice_zero_take, hn, hpa, hska1', hidx]
        simp only [forsSkGen, setTypeAndClear_adrs, getKeyPairAddress_adrs, setKeyPairAddress_adrs,
          setTreeIndex_adrs, Nat.mod_eq_of_lt hkp]
      have hap1v : bv ap1.val = (List.range P.a).flatMap fun j =>
          forsNode P skSeed (it.start.val * 2 ^ (P.a - j) +
            ((base2b md P.a P.k)[it.start.val]! / 2 ^ j ^^^ 1)) j pkSeed
            (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0) := by
        apply eq_of_chunks P.n P.a
        · simp only [bv, List.length_map]; change ap1.length = _; rw [hap1l, hapl']
        · rw [length_flatMap_range _ P.n P.a (fun j _ => length_forsNode P hn32 _ _ _ _ _)]
        · intro c hc
          rw [chunk_flatMap _ P.n P.a c (fun j _ => length_forsNode P hn32 _ _ _ _ _) hc, ← hidx]
          exact hap1 hidxlt c hc
      have hs5v : bv s5.val = forsNode P skSeed it.start.val P.a pkSeed
          (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0) := by
        rw [hs5, hs4, Array.val_to_slice, bv_slice_zero_take, hn, hroot]
        simp
      have hs2l' : s2.val.length = P.n := by
        have : s2.length = P.n := by rw [hs2l, hn]
        exact this
      have hap1l' : ap1.val.length = P.a * P.n := by
        have : ap1.length = P.a * P.n := by rw [hap1l, hapl']
        exact this
      have hsg' : (back (back1 (s2, ap1))).val = sg.val.setSlice! (it.start.val * ((P.a + 1) * P.n))
          (s2.val ++ ap1.val) := by
        rw [hback, hi2', (hback1 s2 ap1 hs2l (by rw [hap1l, hapl])).1]
        simp
      refine ⟨by rw [hEnd, he'], by omega, ?_, hta1, hlv1, ⟨_, hska1'⟩, ?_, ?_, by omega⟩
      · simp only [Slice.length] at hsgl ⊢
        rw [hsg', List.length_setSlice!]
        exact hsgl
      · intro i hi
        rw [hsg', chunk_write ((P.a + 1) * P.n) P.k it.start.val i sg.val (s2.val ++ ap1.val)
          (by rw [List.length_append, hs2l', hap1l']; ring) hik
          (by change sg.length = _; rw [hsgl, hsig])]
        split_ifs with h
        · rw [h, bv_cat, hs2v, hap1v]
          rfl
        · exact hblk' i (by omega)
      · intro i hi
        rw [hback2, show bv (rts.val.setSlice! i8.val s5.val) =
            (bv rts.val).setSlice! (it.start.val * P.n) (bv s5.val) by
              rw [hi8']; simp [bv, List.map_setSlice!],
          chunk_setSlice P.n it.start.val i _ _ (by simp [bv, hs5l, hn]) (by
            simp only [bv, List.length_map]; rw [rts.property]; simp; omega)]
        split_ifs with h
        · rw [h, hs5v]
        · exact hrts' i (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = P.k := by omega
      rw [hst] at hblk' hrts'
      exact ⟨hsgl, hblk', hrts'⟩
  · exact ⟨he, hs, rfl, hta, hlv, hska, hblk, hroots⟩

/-- FIPS 205's `fors_sign` of `md` under the key pair `fors_addr` names,
written to `sig`, and the FORS public key, which `fors_pkFromSig` recovers
from that signature. -/
theorem fors_sign_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hP : ForsBounds P) (ha3 : 3 ≤ P.a) (hasher : mid.slhdsa.Hasher X PK SK)
    (pkSeed skSeed : List Byte) (hH : Hashes inst P hasher pkSeed skSeed) (n a k : Usize)
    (hN : inst.N = ok n) (hn : n.val = P.n) (hA : inst.A = ok a) (ha : a.val = P.a)
    (hK : inst.K = ok k) (hk : k.val = P.k) (lanes : Usize) (hlanes : mid.slhdsa.lanes inst = ok lanes)
    (hL : lanes.val = 4 ∨ lanes.val = 8) (sig md : Slice U8)
    (hsig : sig.length = P.k * ((P.a + 1) * P.n)) (hmd : P.k * P.a ≤ 8 * md.length)
    (fors_addr : Address) (l t ty kp c i : Nat) (hkp : kp < 2 ^ 32)
    (hfa : bytes fors_addr = adrs l t ty kp c i) :
    mid.slhdsa.fors_sign inst hasher sig md fors_addr ⦃ r =>
      r.2.length = sig.length ∧
      bv r.2.val = forsSign P (bv md.val) skSeed pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0) ∧
      nodeBytes P.n r.1 = forsPkFromSig P
        (forsSign P (bv md.val) skSeed pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0)) (bv md.val)
        pkSeed (adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0) ⦄ := by
  have hn32 : P.n ≤ 32 := by rcases hP.n with h | h | h <;> omega
  have hn0 : 0 < P.n := by rcases hP.n with h | h | h <;> omega
  have ha14 := hP.a14
  set ADRS := adrs l t rind.spec.slhdsa.FORS_TREE kp 0 0 with hADRS
  unfold mid.slhdsa.fors_sign
  simp only [hN, hA, bind_ok]
  step as ⟨i1, hi1⟩
  have hm : i1.val * n.val ≤ Usize.max := by
    have : (P.a + 1) * P.n ≤ 15 * 32 := Nat.mul_le_mul (by omega) hn32
    rw [hi1, ha, hn]
    scalar_tac
  step with Usize.mul_spec hm as ⟨i2, hi2⟩
  step with SlhDsaAddress.new_spec as ⟨a0, ha0⟩
  have ha0' : bytes a0 = adrs 0 0 rind.spec.slhdsa.FORS_TREE 0 0 0 := by
    rw [ha0, adrs0_eq, setTypeAndClear_adrs]
    simp [mid.slhdsa.FORS_TREE, rind.spec.slhdsa.FORS_TREE]
  have hrep : ∀ j < 8, bytes (Std.Array.repeat 8#usize a0).val[j]! =
      adrs 0 0 rind.spec.slhdsa.FORS_TREE 0 0 0 := fun j hj => by
    rw [repeat_get _ _ j (by simp; omega), ha0']
  step with sign_loop0_spec fors_addr l t ty kp c i hfa { start := 0#usize, «end» := mid.slhdsa.MAX_LANES }
    _ _ (by simp [mid.slhdsa.MAX_LANES]) (by simp)
    (fun j hj => ⟨⟨_, _, _, hrep j hj⟩, ⟨_, _, _, hrep j hj⟩⟩) (by simp) as ⟨ta, la, hta⟩
  step with SlhDsaAddress.new_spec as ⟨ska, hska⟩
  step with copy_keypair_spec ska fors_addr as ⟨ska1, hska1⟩
  step with SlhDsaAddress.new_spec as ⟨ra, hra⟩
  step with copy_keypair_spec ra fors_addr as ⟨ra1, hra1⟩
  step with fors_indices_spec inst P k a hK hA hk ha hP.k35 hP.a14 hP.a0 md hmd as ⟨ind, hind⟩
  simp only [hK, bind_ok]
  have hska1' : bytes ska1 = adrs l t rind.spec.slhdsa.FORS_PRF kp 0 0 := by
    rw [hska1, hska, hfa, adrs0_eq, setTypeAndClear_adrs, copyKeypair_adrs]
    simp [mid.slhdsa.FORS_PRF, rind.spec.slhdsa.FORS_PRF]
  have hra1' : bytes ra1 = adrs l t rind.spec.slhdsa.FORS_ROOTS kp 0 0 := by
    rw [hra1, hra, hfa, adrs0_eq, setTypeAndClear_adrs, copyKeypair_adrs]
    simp [mid.slhdsa.FORS_ROOTS, rind.spec.slhdsa.FORS_ROOTS]
  step with sign_loop1_spec inst P hP ha3 hasher pkSeed skSeed hH n hN hn a ha lanes hlanes hL
    (bv md.val) i2 (by rw [hi2, hi1, ha, hn]) ind hind l t kp hkp { start := 0#usize, «end» := k } sig ta
    (.Fors { addrs := la }) ska1 (Std.Array.repeat 1120#usize 0#u8) hsig (by simp [hk]) (by simp)
    (fun j hj => ⟨0, 0, (hta j hj).1⟩) ⟨_, rfl, fun j hj => ⟨_, 0, by decide, (hta j hj).2⟩⟩
    ⟨0, hska1'⟩ (fun j hj => by simp at hj) (fun j hj => by simp at hj)
    as ⟨sig1, roots, hsgl, hblk, hrts⟩
  step as ⟨s, hs⟩
  have hkn : P.k * P.n ≤ 1120 := by
    rcases hP.n with h | h | h <;> rw [h] <;> nlinarith [hP.k35]
  step with Usize.mul_spec (x := k) (y := n) (by rw [hk, hn]; scalar_tac) as ⟨i4, hi4⟩
  step with core.slice.Slice.split_at.spec s i4 (by rw [hs, hi4, hk, hn]; simpa using hkn)
    as ⟨s1, s1', hs1l, _, hs1, _⟩
  have hs1l' : s1.length = P.k * P.n := by rw [hs1l, hi4, hk, hn]
  have hnk : P.n < P.k * P.n := by have := hP.k2; nlinarith
  step with hH.thash1 s1 ra1 (by rw [hs1l']; omega) (by omega) as ⟨r, hr⟩
  have hblkLen : ∀ j < P.k, (forsBlock P (bv md.val) skSeed pkSeed ADRS j).length = (P.a + 1) * P.n :=
    fun j _ => length_forsBlock P hn32 _ _ _ _ j
  have hsigv : bv sig1.val = forsSign P (bv md.val) skSeed pkSeed ADRS := by
    rw [forsSign_eq]
    apply eq_of_chunks ((P.a + 1) * P.n) P.k
    · simp only [bv, List.length_map]; change sig1.length = _; rw [hsgl, hsig]
    · exact length_flatMap_range _ _ _ hblkLen
    · intro c hc
      rw [hblk c hc, chunk_flatMap _ _ _ c hblkLen hc]
  refine ⟨hsgl, hsigv, ?_⟩
  rw [hr, forsPkFromSig_forsSign P hn32 (by have := hP.leaves; omega), Th_long P _ _ _
    (by rw [List.length_map]; change P.n < s1.length; rw [hs1l']; exact hnk), hra1',
    setTypeAndClear_adrs, getKeyPairAddress_adrs, setKeyPairAddress_adrs, Nat.mod_eq_of_lt hkp]
  congr 1
  rw [hs1, hs, Array.val_to_slice, hi4, hk, hn]
  apply eq_of_chunks P.n P.k
  · simp only [List.length_map, List.length_take, roots.property]; simp; omega
  · exact length_flatMap_range _ _ _ (fun j _ => length_forsNode P hn32 _ _ _ _ _)
  · intro c hc
    rw [List.map_take, chunk_take _ _ _ _ (by nlinarith), ← bv, hrts c hc,
      chunk_flatMap _ _ _ c (fun j _ => length_forsNode P hn32 _ _ _ _ _) hc]

end rind.x86_64.SlhDsaFors
