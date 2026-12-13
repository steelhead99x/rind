module
public import Rind.X86_64.SlhDsaFors
public import Rind.X86_64.SlhDsaHt
import Rind.Bytes
@[expose] public section

/-! XMSS signing, `mid::slhdsa::merkle_sign`, against FIPS 205's algorithm 10:
the tree's leaves are WOTS+ public keys from `WotsLeaves`, a group of lanes at
a time, whose chains also capture the signed leaf's WOTS+ signature, for
TreeHash, which returns the tree's root and the authentication path. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaXmss

open mid.slhdsa SlhDsaAddress SlhDsaDigits SlhDsaHash SlhDsaChains SlhDsaTreehash SlhDsaVerify
  SlhDsaFors

private theorem lift_eq_spec {α : Type} (x : α) : lift x ⦃ y => y = x ⦄ := by
  simp only [lift, WP.spec_ok]

/-! ## WOTS+ chains -/

/-- Chain `c` of the WOTS+ key pair `kp` in XMSS tree `t` of layer `l`,
after `k` hashes from its secret: algorithm 5 as algorithms 6 and 7 run it. -/
def wotsNode (P : Params) (pkSeed skSeed : List Byte) (l t kp c k : Nat) : List Byte :=
  chain P (PRF P pkSeed skSeed (adrs l t rind.spec.slhdsa.WOTS_PRF kp c 0)) 0 k pkSeed
    (adrs l t rind.spec.slhdsa.WOTS_HASH kp c 0)

theorem wotsNode_zero (P : Params) (pkSeed skSeed : List Byte) (l t kp c : Nat) :
    wotsNode P pkSeed skSeed l t kp c 0 =
      PRF P pkSeed skSeed (adrs l t rind.spec.slhdsa.WOTS_PRF kp c 0) := by
  simp [wotsNode, chain]

theorem wotsNode_succ (P : Params) (pkSeed skSeed : List Byte) (l t kp c k : Nat) :
    wotsNode P pkSeed skSeed l t kp c (k + 1) =
      F P pkSeed (adrs l t rind.spec.slhdsa.WOTS_HASH kp c k) (wotsNode P pkSeed skSeed l t kp c k) := by
  rw [wotsNode, chain_succ, setHashAddress_adrs, Nat.zero_add]
  rfl

theorem length_wotsNode (P : Params) (hn : P.n ≤ 32) (pkSeed skSeed : List Byte) (l t kp c k : Nat) :
    (wotsNode P pkSeed skSeed l t kp c k).length = P.n :=
  length_chain P hn _ (length_PRF P hn _ _ _) _ _ _ _

/-- Algorithm 6's public key, from the ends of the key pair's chains. -/
theorem wotsPkGen_eq (P : Params) (pkSeed skSeed : List Byte) (l t kp : Nat) (hkp : kp < 2 ^ 32) :
    wotsPkGen P skSeed pkSeed (adrs l t rind.spec.slhdsa.WOTS_HASH kp 0 0) =
      T P pkSeed (adrs l t rind.spec.slhdsa.WOTS_PK kp 0 0)
        ((List.range P.len).flatMap fun c => wotsNode P pkSeed skSeed l t kp c 15) := by
  simp only [wotsPkGen, setTypeAndClear_adrs, getKeyPairAddress_adrs, setKeyPairAddress_adrs,
    setChainAddress_adrs, Nat.mod_eq_of_lt hkp, wotsNode]
  rfl

/-- Algorithm 7's signature, each chain taken as many steps as its digit. -/
theorem wotsSign_eq (P : Params) (M pkSeed skSeed : List Byte) (l t kp : Nat) (hkp : kp < 2 ^ 32) :
    wotsSign P M skSeed pkSeed (adrs l t rind.spec.slhdsa.WOTS_HASH kp 0 0) =
      (List.range P.len).flatMap fun c => wotsNode P pkSeed skSeed l t kp c (wotsMsg P M)[c]! := by
  simp only [wotsSign, setTypeAndClear_adrs, getKeyPairAddress_adrs, setKeyPairAddress_adrs,
    setChainAddress_adrs, Nat.mod_eq_of_lt hkp, wotsNode]

/-! ## The lanes' addresses -/

/-- Each lane's address is in XMSS tree `t` of layer `l`, of a type below 256. -/
def TreeAddrs (l t : Nat) (a : Std.Array Address 8#usize) : Prop :=
  ∀ j < 8, ∃ ty kp c i, ty < 256 ∧ bytes a.val[j]! = adrs l t ty kp c i

/-- Each lane's public key compression address is in the tree. -/
def PkAddrs (l t : Nat) (a : Std.Array Address 8#usize) : Prop :=
  ∀ j < 8, ∃ kp, bytes a.val[j]! = adrs l t rind.spec.slhdsa.WOTS_PK kp 0 0

/-- Lanes `lo` to `L` hold the key pairs from `g`. -/
def KeyPairs (l t g lo L : Nat) (a : Std.Array Address 8#usize) : Prop :=
  ∀ j, lo ≤ j → j < L → ∃ ty c i, ty < 256 ∧ bytes a.val[j]! = adrs l t ty (g + j) c i

private theorem leaves_loop0_spec (l t : Nat) (leaf_idx : U32) (L : Nat) (hL : L ≤ 8)
    (hb : leaf_idx.val + L < 2 ^ 32) (iter : core.ops.range.Range Usize)
    (la pa : Std.Array Address 8#usize)
    (he : iter.end.val = L) (hs : iter.start.val ≤ L) (hla : TreeAddrs l t la) (hpa : PkAddrs l t pa)
    (hd : ∀ j < iter.start.val, (∃ ty c i, ty < 256 ∧
      bytes la.val[j]! = adrs l t ty (leaf_idx.val + j) c i) ∧
      bytes pa.val[j]! = adrs l t rind.spec.slhdsa.WOTS_PK (leaf_idx.val + j) 0 0) :
    mid.slhdsa.WotsLeaves.leaves_loop0 iter la pa leaf_idx ⦃ r =>
      TreeAddrs l t r.1 ∧ PkAddrs l t r.2 ∧ KeyPairs l t leaf_idx.val 0 L r.1 ∧
      ∀ j < L, bytes r.2.val[j]! = adrs l t rind.spec.slhdsa.WOTS_PK (leaf_idx.val + j) 0 0 ⦄ := by
  unfold mid.slhdsa.WotsLeaves.leaves_loop0
  apply loop.spec_decr_nat (fun x => L - x.1.start.val)
    (fun x => x.1.end.val = L ∧ x.1.start.val ≤ L ∧ TreeAddrs l t x.2.1 ∧ PkAddrs l t x.2.2 ∧
      ∀ j < x.1.start.val, (∃ ty c i, ty < 256 ∧
        bytes x.2.1.val[j]! = adrs l t ty (leaf_idx.val + j) c i) ∧
        bytes x.2.2.val[j]! = adrs l t rind.spec.slhdsa.WOTS_PK (leaf_idx.val + j) 0 0)
  · rintro ⟨it, a, a1⟩ ⟨he', hs', ha', hp', hd'⟩
    simp only at he' hs' ha' hp' hd' ⊢
    unfold mid.slhdsa.WotsLeaves.leaves_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj8 : it.start.val < 8 := by omega
      have hal : it.start.val < a.val.length := by rw [a.property]; simp; omega
      have hal1 : it.start.val < a1.val.length := by rw [a1.property]; simp; omega
      step with Std.Array.index_mut_usize_spec a it.start (by simp; omega) as ⟨a2, back, ha2, hback⟩
      step with lift_eq_spec (UScalar.cast .U32 it.start) as ⟨i, hi⟩
      have hi' : i.val = it.start.val := by
        rw [hi]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 it.start (by simp; omega)
      step as ⟨i1, hi1⟩
      step with set_keypair_spec a2 i1 as ⟨a3, ha3⟩
      step with Std.Array.index_mut_usize_spec a1 it.start (by simp; omega) as ⟨a4, back1, ha4, hback1⟩
      step with lift_eq_spec (UScalar.cast .U32 it.start) as ⟨i2, hi2⟩
      have hi2' : i2.val = it.start.val := by
        rw [hi2]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 it.start (by simp; omega)
      step as ⟨i3, hi3⟩
      step with set_keypair_spec a4 i3 as ⟨a5, ha5⟩
      subst hback hback1
      obtain ⟨ty0, kp0, c0, i0, hty0, h0⟩ := ha' it.start.val hj8
      obtain ⟨kp1, h1⟩ := hp' it.start.val hj8
      have hnew : bytes a3 = adrs l t ty0 (leaf_idx.val + it.start.val) c0 i0 := by
        rw [ha3, ha2, ← getElem!_pos a.val it.start.val hal, h0, setKeyPairAddress_adrs, hi1, hi']
      have hnew1 : bytes a5 = adrs l t rind.spec.slhdsa.WOTS_PK (leaf_idx.val + it.start.val) 0 0 := by
        rw [ha5, ha4, ← getElem!_pos a1.val it.start.val hal1, h1, setKeyPairAddress_adrs, hi3, hi2']
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, ?_, by omega⟩
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · exact ⟨_, _, _, _, hty0, hnew⟩
        · exact ha' j hj
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · exact ⟨_, hnew1⟩
        · exact hp' j hj
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega), get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · subst h; exact ⟨⟨_, _, _, hty0, hnew⟩, hnew1⟩
        · exact hd' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = L := by omega
      rw [hst] at hd'
      exact ⟨ha', hp', fun j _ hj => (hd' j hj).1, fun j hj => (hd' j hj).2⟩
  · exact ⟨he, hs, hla, hpa, hd⟩

/-- Before a chain's secrets: each lane's address names the chain's secret. -/
private theorem chain_loop0_spec (l t g : Nat) (chain : Usize) (hch : chain.val < 67) (L : Nat)
    (hL : L ≤ 8) (iter : core.ops.range.Range Usize) (a : Std.Array Address 8#usize)
    (he : iter.end.val = L) (hs : iter.start.val ≤ L) (ha : TreeAddrs l t a)
    (hk : KeyPairs l t g iter.start.val L a)
    (hd : ∀ j < iter.start.val, bytes a.val[j]! =
      adrs l t rind.spec.slhdsa.WOTS_PRF (g + j) chain.val 0) :
    mid.slhdsa.WotsLeaves.leaves_loop1_loop0 iter a chain ⦃ r =>
      TreeAddrs l t r ∧ ∀ j < L, bytes r.val[j]! =
        adrs l t rind.spec.slhdsa.WOTS_PRF (g + j) chain.val 0 ⦄ := by
  unfold mid.slhdsa.WotsLeaves.leaves_loop1_loop0
  apply loop.spec_decr_nat (fun x => L - x.1.start.val)
    (fun x => x.1.end.val = L ∧ x.1.start.val ≤ L ∧ TreeAddrs l t x.2 ∧
      KeyPairs l t g x.1.start.val L x.2 ∧
      ∀ j < x.1.start.val, bytes x.2.val[j]! = adrs l t rind.spec.slhdsa.WOTS_PRF (g + j) chain.val 0)
  · rintro ⟨it, ad⟩ ⟨he', hs', ha', hk', hd'⟩
    simp only at he' hs' ha' hk' hd' ⊢
    unfold mid.slhdsa.WotsLeaves.leaves_loop1_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hkk, hEnd⟩
      subst o
      have hj8 : it.start.val < 8 := by omega
      have hal : it.start.val < ad.val.length := by rw [ad.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ad it.start (by simp; omega) as ⟨a1, back, ha1, hback⟩
      step with lift_eq_spec (UScalar.cast .U32 chain) as ⟨i, hi⟩
      have hi' : i.val = chain.val := by
        rw [hi]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 chain (by simp; omega)
      step with set_chain_spec a1 i as ⟨a2, ha2⟩
      step with Std.Array.index_mut_usize_spec (back a2) it.start (by simp; omega)
        as ⟨a4, back1, ha4, hback1⟩
      step with set_hash_spec a4 0#u32 as ⟨a5, ha5⟩
      step with Std.Array.index_mut_usize_spec (back1 a5) it.start (by simp; omega)
        as ⟨a7, back2, ha7, hback2⟩
      step with set_type_spec a7 mid.slhdsa.WOTS_PRF as ⟨a8, ha8⟩
      subst hback hback1 hback2
      obtain ⟨ty0, c0, i0, hty0, h0⟩ := hk' it.start.val le_rfl (by omega)
      have ha4' : a4 = a2 := by rw [ha4]; simp
      have ha7' : a7 = a5 := by rw [ha7]; simp
      have hnew : bytes a8 = adrs l t rind.spec.slhdsa.WOTS_PRF (g + it.start.val) chain.val 0 := by
        rw [ha8, ha7', ha5, ha4', ha2, ha1, ← getElem!_pos ad.val it.start.val hal, h0,
          setChainAddress_adrs, setHashAddress_adrs, set_type_adrs _ _ _ _ _ _ _ hty0, hi']
        simp [mid.slhdsa.WOTS_PRF, rind.spec.slhdsa.WOTS_PRF]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, ?_, by omega⟩
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · exact ⟨_, _, _, _, by decide, hnew⟩
        · rw [get_set _ _ _ _ (by simp; omega)]
          simp only [h, ↓reduceIte]
          rw [get_set _ _ _ _ (by simp; omega)]
          simp only [h, ↓reduceIte]
          exact ha' j hj
      · intro j hj1 hj2
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        simp only [show ¬ j = it.start.val by omega, ↓reduceIte]
        rw [get_set _ _ _ _ (by simp; omega)]
        simp only [show ¬ j = it.start.val by omega, ↓reduceIte]
        rw [get_set _ _ _ _ (by simp; omega)]
        simp only [show ¬ j = it.start.val by omega, ↓reduceIte]
        exact hk' j (by omega) hj2
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [h]; exact hnew
        · rw [get_set _ _ _ _ (by simp; omega)]
          simp only [h, ↓reduceIte]
          rw [get_set _ _ _ _ (by simp; omega)]
          simp only [h, ↓reduceIte]
          exact hd' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = L := by omega
      rw [hst] at hd'
      exact ⟨ha', hd'⟩
  · exact ⟨he, hs, ha, hk, hd⟩

/-- After a chain's secrets: each lane's address names the chain's hashes. -/
private theorem chain_loop1_spec (l t g c : Nat) (L : Nat) (hL : L ≤ 8)
    (iter : core.ops.range.Range Usize) (a : Std.Array Address 8#usize)
    (he : iter.end.val = L) (hs : iter.start.val ≤ L) (ha : TreeAddrs l t a)
    (hp : ∀ j, iter.start.val ≤ j → j < L → bytes a.val[j]! =
      adrs l t rind.spec.slhdsa.WOTS_PRF (g + j) c 0)
    (hd : ∀ j < iter.start.val, bytes a.val[j]! = adrs l t rind.spec.slhdsa.WOTS_HASH (g + j) c 0) :
    mid.slhdsa.WotsLeaves.leaves_loop1_loop1 iter a ⦃ r =>
      TreeAddrs l t r ∧ ∀ j < L, bytes r.val[j]! = adrs l t rind.spec.slhdsa.WOTS_HASH (g + j) c 0 ⦄ := by
  unfold mid.slhdsa.WotsLeaves.leaves_loop1_loop1
  apply loop.spec_decr_nat (fun x => L - x.1.start.val)
    (fun x => x.1.end.val = L ∧ x.1.start.val ≤ L ∧ TreeAddrs l t x.2 ∧
      (∀ j, x.1.start.val ≤ j → j < L → bytes x.2.val[j]! =
        adrs l t rind.spec.slhdsa.WOTS_PRF (g + j) c 0) ∧
      ∀ j < x.1.start.val, bytes x.2.val[j]! = adrs l t rind.spec.slhdsa.WOTS_HASH (g + j) c 0)
  · rintro ⟨it, ad⟩ ⟨he', hs', ha', hp', hd'⟩
    simp only at he' hs' ha' hp' hd' ⊢
    unfold mid.slhdsa.WotsLeaves.leaves_loop1_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj8 : it.start.val < 8 := by omega
      have hal : it.start.val < ad.val.length := by rw [ad.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ad it.start (by simp; omega) as ⟨a1, back, ha1, hback⟩
      step with set_type_spec a1 mid.slhdsa.WOTS_HASH as ⟨a2, ha2⟩
      subst hback
      have hnew : bytes a2 = adrs l t rind.spec.slhdsa.WOTS_HASH (g + it.start.val) c 0 := by
        rw [ha2, ha1, ← getElem!_pos ad.val it.start.val hal, hp' it.start.val le_rfl (by omega),
          set_type_adrs _ _ _ _ _ _ _ (by decide)]
        simp [mid.slhdsa.WOTS_HASH, rind.spec.slhdsa.WOTS_HASH]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, ?_, by omega⟩
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · exact ⟨_, _, _, _, by decide, hnew⟩
        · exact ha' j hj
      · intro j hj1 hj2
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        simp only [show ¬ j = it.start.val by omega, ↓reduceIte]
        exact hp' j (by omega) hj2
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [h]; exact hnew
        · exact hd' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = L := by omega
      rw [hst] at hd'
      exact ⟨ha', hd'⟩
  · exact ⟨he, hs, ha, hp, hd⟩

/-- Before a chain's hash `k`: each lane's address names it. -/
private theorem hash_set_loop_spec (l t g c : Nat) (k : U32) (L : Nat) (hL : L ≤ 8)
    (iter : core.ops.range.Range Usize) (a : Std.Array Address 8#usize)
    (he : iter.end.val = L) (hs : iter.start.val ≤ L) (ha : TreeAddrs l t a)
    (hp : ∀ j, iter.start.val ≤ j → j < L → ∃ i, bytes a.val[j]! =
      adrs l t rind.spec.slhdsa.WOTS_HASH (g + j) c i)
    (hd : ∀ j < iter.start.val, bytes a.val[j]! =
      adrs l t rind.spec.slhdsa.WOTS_HASH (g + j) c k.val) :
    mid.slhdsa.WotsLeaves.leaves_loop1_loop2_loop0 iter a k ⦃ r =>
      TreeAddrs l t r ∧ ∀ j < L, bytes r.val[j]! =
        adrs l t rind.spec.slhdsa.WOTS_HASH (g + j) c k.val ⦄ := by
  unfold mid.slhdsa.WotsLeaves.leaves_loop1_loop2_loop0
  apply loop.spec_decr_nat (fun x => L - x.1.start.val)
    (fun x => x.1.end.val = L ∧ x.1.start.val ≤ L ∧ TreeAddrs l t x.2 ∧
      (∀ j, x.1.start.val ≤ j → j < L → ∃ i, bytes x.2.val[j]! =
        adrs l t rind.spec.slhdsa.WOTS_HASH (g + j) c i) ∧
      ∀ j < x.1.start.val, bytes x.2.val[j]! =
        adrs l t rind.spec.slhdsa.WOTS_HASH (g + j) c k.val)
  · rintro ⟨it, ad⟩ ⟨he', hs', ha', hp', hd'⟩
    simp only at he' hs' ha' hp' hd' ⊢
    unfold mid.slhdsa.WotsLeaves.leaves_loop1_loop2_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hkk, hEnd⟩
      subst o
      have hj8 : it.start.val < 8 := by omega
      have hal : it.start.val < ad.val.length := by rw [ad.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ad it.start (by simp; omega) as ⟨a1, back, ha1, hback⟩
      step with set_hash_spec a1 k as ⟨a2, ha2⟩
      subst hback
      obtain ⟨i0, h0⟩ := hp' it.start.val le_rfl (by omega)
      have hnew : bytes a2 = adrs l t rind.spec.slhdsa.WOTS_HASH (g + it.start.val) c k.val := by
        rw [ha2, ha1, ← getElem!_pos ad.val it.start.val hal, h0, setHashAddress_adrs]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, ?_, by omega⟩
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · exact ⟨_, _, _, _, by decide, hnew⟩
        · exact ha' j hj
      · intro j hj1 hj2
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        simp only [show ¬ j = it.start.val by omega, ↓reduceIte]
        exact hp' j (by omega) hj2
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [h]; exact hnew
        · exact hd' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = L := by omega
      rw [hst] at hd'
      exact ⟨ha', hd'⟩
  · exact ⟨he, hs, ha, hp, hd⟩

/-- Each of the first `L` lanes' address names a hash of chain `c` of its
key pair. -/
def HashAddrs (l t g c L : Nat) (a : Std.Array Address 8#usize) : Prop :=
  ∀ j < L, ∃ i, bytes a.val[j]! = adrs l t rind.spec.slhdsa.WOTS_HASH (g + j) c i

/-- Copying a lane's node into chain `chain` of a signature. -/
private theorem copy_chain_spec (P : Params) (n : Usize) (hn : n.val = P.n) (hn32 : P.n ≤ 32)
    (chain : Usize) (hchain : chain.val < 67) (sig : Std.Array U8 2144#usize)
    (src : Std.Array (Std.Array U8 32#usize) 8#usize) (lane : Usize) (hlane : lane.val < 8) :
    (do
      let i1 ← chain * n
      let i2 ← chain + 1#usize
      let i3 ← i2 * n
      let (s, index_mut_back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) sig { start := i1, «end» := i3 }
      let a3 ← Std.Array.index_usize src lane
      let s1 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a3 { «end» := n }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      ok (index_mut_back s2) : Result (Std.Array U8 2144#usize)) ⦃ r =>
      ∀ c, chunk P.n c (bv r.val) =
        if c = chain.val then nodeBytes P.n src.val[lane.val]! else chunk P.n c (bv sig.val) ⦄ := by
  have hm1 : chain.val * n.val ≤ 66 * 32 := Nat.mul_le_mul (by omega) (by omega)
  step with Usize.mul_spec (x := chain) (y := n) (by scalar_tac) as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hm3 : i2.val * n.val ≤ 67 * 32 := Nat.mul_le_mul (by omega) (by omega)
  step with Usize.mul_spec (x := i2) (y := n) (by scalar_tac) as ⟨i3, hi3⟩
  have hi1' : i1.val = chain.val * P.n := by rw [hi1, hn]
  have hi3' : i3.val = chain.val * P.n + P.n := by rw [hi3, hi2, hn]; ring
  have hkn : chain.val * P.n + P.n ≤ 2144 :=
    le_trans (mul_add_le chain.val 67 P.n hchain) (by have := Nat.mul_le_mul_left 67 hn32; omega)
  step with Array.index_mut_SliceIndexRangeUsizeSlice.step sig { start := i1, «end» := i3 }
    (by show i1.val ≤ i3.val; omega) (by show i3.val ≤ 2144; omega) as ⟨s0, back, hs0, hs0l, hback⟩
  have hfl : lane.val < src.val.length := by rw [src.property]; simp; omega
  step with Std.Array.index_usize_spec src lane hfl as ⟨a3, ha3⟩
  have hal : a3.val.length = 32 := a3.property
  step as ⟨s1, hs1, hs1l⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s0 s1 (by
    rw [hs0l, hs1l]; show i3.val - i1.val = n.val; omega) as ⟨s2, hs2⟩
  subst s2
  intro c
  have hs1l' : s1.val.length = P.n := by
    have : s1.length = P.n := by rw [hs1l, hn]
    exact this
  rw [hback, show bv (sig.val.setSlice! i1.val s1.val) =
      (bv sig.val).setSlice! (chain.val * P.n) (bv s1.val) by rw [hi1']; simp [bv, List.map_setSlice!],
    chunk_setSlice P.n chain.val c _ _ (by simp [bv, hs1l']) (by
      simp only [bv, List.length_map]; rw [sig.property]; simp; omega)]
  have hsv : bv s1.val = nodeBytes P.n src.val[lane.val]! := by
    rw [hs1, Array.val_to_slice, bv_slice_zero, ha3, ← getElem!_pos src.val lane.val hfl, hn]
  simp only [hsv]

/-- A chain's hashes from `k`: `F` from one buffer to the other, capturing
the signed lane's node at its step. -/
private theorem hash_loop_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hn32 : P.n ≤ 32) (lanes : Usize) (h0 : 0 < lanes.val) (h8 : lanes.val ≤ 8)
    (l t g s : Nat) (signing : Bool) (lane chain : Usize) (hchain : chain.val < 67)
    (hlane : signing = true → lane.val < lanes.val ∧ g + lane.val = s)
    (step : U32) (sig0 : Std.Array U8 2144#usize)
    (iter : core.ops.range.Range U32) (a : Std.Array Address 8#usize) (sig : Std.Array U8 2144#usize)
    (even odd : Std.Array (Std.Array U8 32#usize) 8#usize)
    (he : iter.end.val = 15) (hs : iter.start.val ≤ 15)
    (ha : TreeAddrs l t a) (hh : HashAddrs l t g chain.val lanes.val a)
    (hcur : ∀ j < lanes.val, nodeBytes P.n (if iter.start.val % 2 = 0 then even else odd).val[j]! =
      wotsNode P pkSeed skSeed l t (g + j) chain.val iter.start.val)
    (hsig : ∀ c, chunk P.n c (bv sig.val) =
      if c = chain.val ∧ signing = true ∧ step.val < iter.start.val then
        wotsNode P pkSeed skSeed l t s chain.val step.val
      else chunk P.n c (bv sig0.val)) :
    mid.slhdsa.WotsLeaves.leaves_loop1_loop2 inst iter a sig hasher lanes n signing lane chain
      even odd step ⦃ r =>
      TreeAddrs l t r.1 ∧ HashAddrs l t g chain.val lanes.val r.1 ∧
      (∀ c, chunk P.n c (bv r.2.1.val) =
        if c = chain.val ∧ signing = true ∧ step.val < 15 then
          wotsNode P pkSeed skSeed l t s chain.val step.val
        else chunk P.n c (bv sig0.val)) ∧
      ∀ j < lanes.val, nodeBytes P.n r.2.2.val[j]! =
        wotsNode P pkSeed skSeed l t (g + j) chain.val 15 ⦄ := by
  unfold mid.slhdsa.WotsLeaves.leaves_loop1_loop2
  apply loop.spec_decr_nat (fun x => 15 - x.1.start.val)
    (fun x => x.1.end.val = 15 ∧ x.1.start.val ≤ 15 ∧ TreeAddrs l t x.2.1 ∧
      HashAddrs l t g chain.val lanes.val x.2.1 ∧
      (∀ j < lanes.val, nodeBytes P.n (if x.1.start.val % 2 = 0 then x.2.2.2.1 else x.2.2.2.2).val[j]! =
        wotsNode P pkSeed skSeed l t (g + j) chain.val x.1.start.val) ∧
      ∀ c, chunk P.n c (bv x.2.2.1.val) =
        if c = chain.val ∧ signing = true ∧ step.val < x.1.start.val then
          wotsNode P pkSeed skSeed l t s chain.val step.val
        else chunk P.n c (bv sig0.val))
  · rintro ⟨it, ad, sg, ev, od⟩ ⟨he', hs', ha', hh', hcur', hsig'⟩
    simp only at he' hs' ha' hh' hcur' hsig' ⊢
    unfold mid.slhdsa.WotsLeaves.leaves_loop1_loop2.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_U32_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      step as ⟨i, hi⟩
      have hfrom : (if i = 0#u32 then (ok ev : Result (Std.Array (Std.Array U8 32#usize) 8#usize))
          else ok od) = ok (if it.start.val % 2 = 0 then ev else od) := by
        by_cases hpar : it.start.val % 2 = 0
        · have : i = 0#u32 := UScalar.eq_of_val_eq (by rw [hi]; simpa using hpar)
          simp [this, hpar]
        · have : ¬ i = 0#u32 := fun h => hpar (by
            have := hi; rw [h] at this; simpa using this.symm)
          simp [this, hpar]
      simp only [hfrom, bind_ok]
      apply WP.spec_bind (Pₘ := fun (a2 : Std.Array U8 2144#usize) => ∀ c, chunk P.n c (bv a2.val) =
          if c = chain.val ∧ signing = true ∧ step.val < it.start.val + 1 then
            wotsNode P pkSeed skSeed l t s chain.val step.val
          else chunk P.n c (bv sig0.val))
      · split
        · rename_i hsgn
          obtain ⟨hl1, hl2⟩ := hlane hsgn
          split
          · rename_i hks
            apply WP.spec_mono (copy_chain_spec P n hn hn32 chain hchain sg _ lane (by omega))
            intro r hr c
            rw [hr c]
            by_cases hc : c = chain.val
            · have hkv : it.start.val = step.val := by rw [hks]
              simp only [hc, hsgn, true_and, ↓reduceIte, show step.val < it.start.val + 1 by omega]
              rw [hcur' lane.val hl1, hl2, hkv]
            · simp only [hc, false_and, ↓reduceIte]
              rw [hsig' c]
              simp only [hc, false_and, ↓reduceIte]
          · rename_i hks
            simp only [WP.spec_ok]
            intro c
            rw [hsig' c]
            have hne : it.start.val ≠ step.val := fun h => hks (UScalar.eq_of_val_eq h)
            have hiff : (step.val < it.start.val + 1) ↔ (step.val < it.start.val) := by omega
            simp only [hiff]
        · rename_i hsgn
          simp only [WP.spec_ok]
          intro c
          rw [hsig' c]
          simp [hsgn]
      · intro a2 ha2
        step with hash_set_loop_spec l t g chain.val it.start lanes.val h8
          { start := 0#usize, «end» := lanes } ad rfl (by simp) ha' (fun j _ hj => hh' j hj) (by simp)
          as ⟨a3, ha3, hd3⟩
        step as ⟨i1, hi1⟩
        have hh3 : HashAddrs l t g chain.val lanes.val a3 := fun j hj => ⟨_, hd3 j hj⟩
        split
        · rename_i hz
          have hpar : it.start.val % 2 = 0 := by
            have := congrArg UScalar.val hz; rw [hi1] at this; simpa using this
          step with f_spec inst P hasher pkSeed skSeed hH n hN hn hn32 ev lanes h0 h8 a3 od
            as ⟨odd1, hodd1⟩
          refine ⟨by rw [hEnd, he'], by omega, ha3, hh3, ?_, ?_, by omega⟩
          · intro j hj
            rw [hk]
            simp only [show ¬ (it.start.val + 1) % 2 = 0 by omega, ↓reduceIte]
            have hc := hcur' j hj
            simp only [hpar, ↓reduceIte] at hc
            rw [hodd1 j hj, hd3 j hj, hc, wotsNode_succ]
          · intro c
            rw [hk, ha2 c]
        · rename_i hz
          have hpar : ¬ it.start.val % 2 = 0 := fun h => hz (UScalar.eq_of_val_eq (by
            rw [hi1]; simpa using h))
          step with f_spec inst P hasher pkSeed skSeed hH n hN hn hn32 od lanes h0 h8 a3 ev
            as ⟨even1, heven1⟩
          refine ⟨by rw [hEnd, he'], by omega, ha3, hh3, ?_, ?_, by omega⟩
          · intro j hj
            rw [hk]
            simp only [show (it.start.val + 1) % 2 = 0 by omega, ↓reduceIte]
            have hc := hcur' j hj
            simp only [hpar, ↓reduceIte] at hc
            rw [heven1 j hj, hd3 j hj, hc, wotsNode_succ]
          · intro c
            rw [hk, ha2 c]
    · step with core.iter.range.IteratorRange.next_U32_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = 15 := by omega
      rw [hst] at hcur' hsig'
      refine ⟨ha', hh', hsig', fun j hj => ?_⟩
      have hc := hcur' j hj
      simpa using hc
  · exact ⟨he, hs, ha, hh, hcur, hsig⟩

/-- Copying the chains' ends into each lane's public key. -/
private theorem pk_loop_spec (P : Params) (n : Usize) (hn : n.val = P.n) (hn32 : P.n ≤ 32)
    (chain : Usize) (hchain : chain.val < 67) (L : Nat) (hL : L ≤ 8)
    (odd : Std.Array (Std.Array U8 32#usize) 8#usize) (pk0 : Std.Array (Std.Array U8 2144#usize) 8#usize)
    (iter : core.ops.range.Range Usize) (pks : Std.Array (Std.Array U8 2144#usize) 8#usize)
    (he : iter.end.val = L) (hs : iter.start.val ≤ L)
    (hd : ∀ j < iter.start.val, ∀ c, chunk P.n c (bv pks.val[j]!.val) =
      if c = chain.val then nodeBytes P.n odd.val[j]! else chunk P.n c (bv pk0.val[j]!.val))
    (hr : ∀ j, iter.start.val ≤ j → pks.val[j]! = pk0.val[j]!) :
    mid.slhdsa.WotsLeaves.leaves_loop1_loop3 iter n pks chain odd ⦃ r =>
      ∀ j < L, ∀ c, chunk P.n c (bv r.val[j]!.val) =
        if c = chain.val then nodeBytes P.n odd.val[j]! else chunk P.n c (bv pk0.val[j]!.val) ⦄ := by
  unfold mid.slhdsa.WotsLeaves.leaves_loop1_loop3
  apply loop.spec_decr_nat (fun x => L - x.1.start.val)
    (fun x => x.1.end.val = L ∧ x.1.start.val ≤ L ∧
      (∀ j < x.1.start.val, ∀ c, chunk P.n c (bv x.2.val[j]!.val) =
        if c = chain.val then nodeBytes P.n odd.val[j]! else chunk P.n c (bv pk0.val[j]!.val)) ∧
      ∀ j, x.1.start.val ≤ j → x.2.val[j]! = pk0.val[j]!)
  · rintro ⟨it, pk⟩ ⟨he', hs', hd', hr'⟩
    simp only at he' hs' hd' hr' ⊢
    unfold mid.slhdsa.WotsLeaves.leaves_loop1_loop3.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj8 : it.start.val < 8 := by omega
      have hpl : it.start.val < pk.val.length := by rw [pk.property]; simp; omega
      step with Std.Array.index_mut_usize_spec pk it.start (by simp; omega) as ⟨a, back, ha, hback⟩
      have hm1 : chain.val * n.val ≤ 66 * 32 := Nat.mul_le_mul (by omega) (by omega)
      step with Usize.mul_spec (x := chain) (y := n) (by scalar_tac) as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hm3 : i2.val * n.val ≤ 67 * 32 := Nat.mul_le_mul (by omega) (by omega)
      step with Usize.mul_spec (x := i2) (y := n) (by scalar_tac) as ⟨i3, hi3⟩
      have hi1' : i1.val = chain.val * P.n := by rw [hi1, hn]
      have hi3' : i3.val = chain.val * P.n + P.n := by rw [hi3, hi2, hn]; ring
      have hkn : chain.val * P.n + P.n ≤ 2144 :=
        le_trans (mul_add_le chain.val 67 P.n hchain) (by have := Nat.mul_le_mul_left 67 hn32; omega)
      step with Array.index_mut_SliceIndexRangeUsizeSlice.step a { start := i1, «end» := i3 }
        (by show i1.val ≤ i3.val; omega) (by show i3.val ≤ 2144; omega) as ⟨s0, back1, hs0, hs0l, hback1⟩
      have hol : it.start.val < odd.val.length := by rw [odd.property]; simp; omega
      step with Std.Array.index_usize_spec odd it.start hol as ⟨a1, ha1⟩
      have hal : a1.val.length = 32 := a1.property
      step as ⟨s1, hs1, hs1l⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s0 s1 (by
        rw [hs0l, hs1l]; show i3.val - i1.val = n.val; omega) as ⟨s2, hs2⟩
      subst s2 hback
      have hs1l' : s1.val.length = P.n := by
        have : s1.length = P.n := by rw [hs1l, hn]
        exact this
      have hsv : bv s1.val = nodeBytes P.n odd.val[it.start.val]! := by
        rw [hs1, Array.val_to_slice, bv_slice_zero, ha1, ← getElem!_pos odd.val it.start.val hol, hn]
      have hnew : ∀ c, chunk P.n c (bv (back1 s1).val) =
          if c = chain.val then nodeBytes P.n odd.val[it.start.val]! else
            chunk P.n c (bv pk0.val[it.start.val]!.val) := by
        intro c
        rw [hback1, show bv (a.val.setSlice! i1.val s1.val) =
            (bv a.val).setSlice! (chain.val * P.n) (bv s1.val) by rw [hi1']; simp [bv, List.map_setSlice!],
          chunk_setSlice P.n chain.val c _ _ (by simp [bv, hs1l']) (by
            simp only [bv, List.length_map]; rw [a.property]; simp; omega), hsv, ha,
          ← getElem!_pos pk.val it.start.val hpl, hr' it.start.val le_rfl]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, by omega⟩
      · intro j hj c
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        by_cases h : j = it.start.val
        · rw [ite_eq_left h, h]; exact hnew c
        · rw [ite_eq_right h]; exact hd' j (by omega) c
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        simp only [show ¬ j = it.start.val by omega, ↓reduceIte]
        exact hr' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = L := by omega
      rw [hst] at hd'
      exact hd'
  · exact ⟨he, hs, hd, hr⟩

/-- The chains from `chain`: each lane's chain end goes into its public key,
and the signing lane's node at the chain's step into the signature. -/
private theorem chains_loop_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hn32 : P.n ≤ 32) (hL67 : P.len ≤ 67) (lanes : Usize) (h0 : 0 < lanes.val) (h8 : lanes.val ≤ 8)
    (l t g s : Nat) (signing : Bool) (lane : Usize)
    (hlane : signing = true → lane.val < lanes.val ∧ g + lane.val = s)
    (steps : Std.Array U8 67#usize) (hsteps : ∀ c < P.len, steps.val[c]!.val ≤ 15)
    (sig0 : Std.Array U8 2144#usize)
    (iter : core.ops.range.Range Usize) (a : Std.Array Address 8#usize) (sig : Std.Array U8 2144#usize)
    (pks : Std.Array (Std.Array U8 2144#usize) 8#usize)
    (he : iter.end.val = P.len) (hs : iter.start.val ≤ P.len)
    (ha : TreeAddrs l t a) (hg : KeyPairs l t g 0 lanes.val a)
    (hsig : ∀ c, chunk P.n c (bv sig.val) =
      if c < iter.start.val ∧ signing = true then wotsNode P pkSeed skSeed l t s c steps.val[c]!.val
      else chunk P.n c (bv sig0.val))
    (hpk : ∀ j < lanes.val, ∀ c < iter.start.val, chunk P.n c (bv pks.val[j]!.val) =
      wotsNode P pkSeed skSeed l t (g + j) c 15) :
    mid.slhdsa.WotsLeaves.leaves_loop1 inst iter a steps sig hasher lanes n signing lane pks ⦃ r =>
      TreeAddrs l t r.1 ∧ KeyPairs l t g 0 lanes.val r.1 ∧
      (∀ c, chunk P.n c (bv r.2.1.val) =
        if c < P.len ∧ signing = true then wotsNode P pkSeed skSeed l t s c steps.val[c]!.val
        else chunk P.n c (bv sig0.val)) ∧
      ∀ j < lanes.val, ∀ c < P.len, chunk P.n c (bv r.2.2.val[j]!.val) =
        wotsNode P pkSeed skSeed l t (g + j) c 15 ⦄ := by
  have hW : mid.slhdsa.W.val = 16 := by simp [mid.slhdsa.W]
  unfold mid.slhdsa.WotsLeaves.leaves_loop1
  apply loop.spec_decr_nat (fun x => P.len - x.1.start.val)
    (fun x => x.1.end.val = P.len ∧ x.1.start.val ≤ P.len ∧ TreeAddrs l t x.2.1 ∧
      KeyPairs l t g 0 lanes.val x.2.1 ∧
      (∀ c, chunk P.n c (bv x.2.2.1.val) =
        if c < x.1.start.val ∧ signing = true then wotsNode P pkSeed skSeed l t s c steps.val[c]!.val
        else chunk P.n c (bv sig0.val)) ∧
      ∀ j < lanes.val, ∀ c < x.1.start.val, chunk P.n c (bv x.2.2.2.val[j]!.val) =
        wotsNode P pkSeed skSeed l t (g + j) c 15)
  · rintro ⟨it, ad, sg, pk⟩ ⟨he', hs', ha', hg', hsig', hpk'⟩
    simp only at he' hs' ha' hg' hsig' hpk' ⊢
    unfold mid.slhdsa.WotsLeaves.leaves_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hch : it.start.val < P.len := by omega
      step with chain_loop0_spec l t g it.start (by omega) lanes.val h8
        { start := 0#usize, «end» := lanes } ad rfl (by simp) ha' (fun j _ hj => hg' j (by omega) hj)
        (by simp) as ⟨a3, ha3, hd3⟩
      step with prf_spec inst P hasher pkSeed skSeed hH n hN hn hn32 lanes h0 h8 a3 _ as ⟨ev1, hev1⟩
      step with chain_loop1_spec l t g it.start.val lanes.val h8 { start := 0#usize, «end» := lanes } a3
        rfl (by simp) ha3 (fun j _ hj => hd3 j hj) (by simp) as ⟨a6, ha6, hd6⟩
      have hsl : it.start.val < steps.val.length := by rw [steps.property]; simp; omega
      step with Std.Array.index_usize_spec steps it.start hsl as ⟨i, hi⟩
      step with lift_eq_spec (core.convert.num.FromU32U8.from i) as ⟨st, hst⟩
      have hst' : st.val = steps.val[it.start.val]!.val := by
        rw [hst, getElem!_pos steps.val it.start.val hsl, ← hi, core.convert.num.FromU32U8.from_val_eq]
      have hst15 : st.val ≤ 15 := by rw [hst']; exact hsteps _ hch
      step with U32.sub_spec (x := mid.slhdsa.W) (y := 1#u32) (by rw [hW]; decide) as ⟨i1, hi1⟩
      have hi1' : i1.val = 15 := by rw [hi1, hW]
      step with hash_loop_spec inst P hasher pkSeed skSeed hH n hN hn hn32 lanes h0 h8 l t g s signing
        lane it.start (by omega) hlane st sg { start := 0#u32, «end» := i1 } a6 sg ev1 _ hi1'
        (by simp) ha6 (fun j hj => ⟨_, hd6 j hj⟩) (fun j hj => by
          simp only [show (0#u32 : U32).val = 0 from rfl, Nat.zero_mod, ↓reduceIte]
          rw [hev1 j hj, hd3 j hj, wotsNode_zero])
        (fun c => by simp) as ⟨a7, a8, last, ha7, hh7, hsig8, hlast⟩
      apply WP.spec_bind (Pₘ := fun (a9 : Std.Array U8 2144#usize) => ∀ c, chunk P.n c (bv a9.val) =
          if c < it.start.val + 1 ∧ signing = true then wotsNode P pkSeed skSeed l t s c steps.val[c]!.val
          else chunk P.n c (bv sig0.val))
      · have hcur : ∀ c, chunk P.n c (bv a8.val) =
            if c = it.start.val ∧ signing = true ∧ st.val < 15 then
              wotsNode P pkSeed skSeed l t s c steps.val[c]!.val
            else if c < it.start.val ∧ signing = true then
              wotsNode P pkSeed skSeed l t s c steps.val[c]!.val
            else chunk P.n c (bv sig0.val) := by
          intro c
          rw [hsig8 c]
          by_cases hc : c = it.start.val
          · subst hc
            rw [hsig' it.start.val]
            simp only [true_and, hst', lt_irrefl, false_and, ↓reduceIte]
          · simp only [hc, false_and, ↓reduceIte]
            rw [hsig' c]
        split
        · rename_i hsgn
          obtain ⟨hl1, hl2⟩ := hlane hsgn
          split
          · rename_i hks
            apply WP.spec_mono (copy_chain_spec P n hn hn32 it.start (by omega) a8 last lane (by omega))
            intro r hr c
            rw [hr c]
            by_cases hc : c = it.start.val
            · have hkv : st.val = 15 := by rw [hks, hi1']
              simp only [hc, hsgn, lt_add_one, and_self, ↓reduceIte]
              rw [hlast lane.val hl1, hl2, ← hkv, hst']
            · rw [ite_eq_right hc, hcur c]
              simp only [hc, false_and, ↓reduceIte]
              by_cases hc' : c < it.start.val
              · simp only [hc', true_and, show c < it.start.val + 1 by omega]
              · simp only [hc', false_and, ↓reduceIte, show ¬ c < it.start.val + 1 by omega]
          · rename_i hks
            simp only [WP.spec_ok]
            intro c
            rw [hcur c]
            have hne : st.val < 15 := by
              have : st.val ≠ i1.val := fun h => hks (UScalar.eq_of_val_eq h)
              omega
            by_cases hc : c = it.start.val
            · subst hc
              simp only [hsgn, hne, and_self, ↓reduceIte, lt_add_one]
            · simp only [hc, false_and, ↓reduceIte]
              by_cases hc' : c < it.start.val
              · simp only [hc', true_and, show c < it.start.val + 1 by omega]
              · simp only [hc', false_and, ↓reduceIte, show ¬ c < it.start.val + 1 by omega]
        · rename_i hsgn
          simp only [WP.spec_ok]
          intro c
          rw [hcur c]
          simp [hsgn]
      · intro a9 ha9
        step with pk_loop_spec P n hn hn32 it.start (by omega) lanes.val h8 last pk
          { start := 0#usize, «end» := lanes } pk rfl (by simp) (by simp) (fun j _ => rfl) as ⟨pk1, hpk1⟩
        refine ⟨by rw [hEnd, he'], by omega, ha7, fun j _ hj => ?_, ?_, ?_, by omega⟩
        · obtain ⟨i0, h0⟩ := hh7 j hj
          exact ⟨_, _, _, by decide, h0⟩
        · intro c
          rw [hk, ha9 c]
        · intro j hj c hc
          rw [hk] at hc
          rw [hpk1 j hj c]
          by_cases hc' : c = it.start.val
          · rw [ite_eq_left hc', hlast j hj, hc']
          · rw [ite_eq_right hc']
            exact hpk' j hj c (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = P.len := by omega
      rw [hst] at hsig' hpk'
      exact ⟨ha', hg', hsig', hpk'⟩
  · exact ⟨he, hs, ha, hg, hsig, hpk⟩

/-! ## Which lanes sign -/

private theorem xor_eq_zero_iff (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a ^^^ b ^^^ b := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      _ = b := by rw [h, Nat.zero_xor]
  · rintro rfl
    exact Nat.xor_self a

/-- The lanes from `x` hold leaf `s` when the bits of `x ^ s` above the lane
mask are clear. -/
theorem signing_iff (x s k : Nat) (hk : k = 2 ∨ k = 3) (hx : x < 2 ^ 32) (hs : s < 2 ^ 32) :
    (x ^^^ s) &&& (2 ^ 32 - 1 - (2 ^ k - 1)) = 0 ↔ x / 2 ^ k = s / 2 ^ k := by
  have hz : x ^^^ s < 2 ^ 32 := Nat.xor_lt_two_pow hx hs
  have hsplit : 2 ^ 32 - 1 = (2 ^ 32 - 1 - (2 ^ k - 1)) ^^^ (2 ^ k - 1) := by
    rcases hk with rfl | rfl <;> decide
  have h1 : (x ^^^ s) &&& (2 ^ 32 - 1) = x ^^^ s := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hz]
  rw [hsplit, Nat.and_xor_distrib_left, Nat.and_two_pow_sub_one_eq_mod] at h1
  have h2 : (x ^^^ s) &&& (2 ^ 32 - 1 - (2 ^ k - 1)) = (x ^^^ s) ^^^ (x ^^^ s) % 2 ^ k :=
    calc (x ^^^ s) &&& (2 ^ 32 - 1 - (2 ^ k - 1))
        = ((x ^^^ s) &&& (2 ^ 32 - 1 - (2 ^ k - 1))) ^^^ (x ^^^ s) % 2 ^ k ^^^ (x ^^^ s) % 2 ^ k := by
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      _ = (x ^^^ s) ^^^ (x ^^^ s) % 2 ^ k := by rw [h1]
  rw [h2, xor_eq_zero_iff, ← xor_eq_zero_iff (x / 2 ^ k), ← Nat.xor_div_two_pow]
  have hp : 0 < 2 ^ k := by positivity
  constructor
  · intro h
    have : x ^^^ s < 2 ^ k := by rw [h]; exact Nat.mod_lt _ hp
    exact Nat.div_eq_of_lt this
  · intro h
    have : x ^^^ s < 2 ^ k := by
      by_contra hc
      have := Nat.div_pos (Nat.le_of_not_lt hc) hp
      omega
    exact (Nat.mod_eq_of_lt this).symm

/-- With `g` the first of a group of `L` lanes, the group holds `s` when
they share a quotient. -/
private theorem group_iff (g s L : Nat) (hL : L = 4 ∨ L = 8) (hg : g % L = 0) :
    g / L = s / L ↔ g ≤ s ∧ s < g + L := by
  rcases hL with rfl | rfl <;> omega

private theorem group_lane (g s L : Nat) (hL : L = 4 ∨ L = 8) (hg : g % L = 0)
    (h : g ≤ s ∧ s < g + L) : g + s % L = s := by
  rcases hL with rfl | rfl <;> omega

/-! ## WOTS+ leaves -/

/-- WOTS+ public keys from `leaf_idx`, one a lane: algorithm 9's leaves. The
lanes that hold leaf `sign_leaf` also write its chains, each at its step. -/
theorem wots_leaves_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n len : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hwidths : P.n = 16 ∨ P.n = 24 ∨ P.n = 32) (hLEN : inst.LEN = ok len) (hlen : len.val = P.len)
    (lanes : Usize) (hlanes : mid.slhdsa.lanes inst = ok lanes) (hL : lanes.val = 4 ∨ lanes.val = 8)
    (l t : Nat) (self : WotsLeaves) (ha : TreeAddrs l t self.leaf_addrs)
    (hp : PkAddrs l t self.pk_addrs) (hsteps : ∀ c < P.len, self.steps.val[c]!.val ≤ 15)
    (leaves : Std.Array (Std.Array U8 32#usize) 8#usize) (leaf_idx : U32)
    (hg : leaf_idx.val % lanes.val = 0) (hb : leaf_idx.val + lanes.val < 2 ^ 32) :
    mid.slhdsa.WotsLeaves.leaves inst self hasher leaves leaf_idx ⦃ r =>
      TreeAddrs l t r.1.leaf_addrs ∧ PkAddrs l t r.1.pk_addrs ∧ r.1.sign_leaf = self.sign_leaf ∧
      r.1.steps = self.steps ∧
      (∀ c, chunk P.n c (bv r.1.sig.val) =
        if c < P.len ∧ leaf_idx.val ≤ self.sign_leaf.val ∧
            self.sign_leaf.val < leaf_idx.val + lanes.val then
          wotsNode P pkSeed skSeed l t self.sign_leaf.val c self.steps.val[c]!.val
        else chunk P.n c (bv self.sig.val)) ∧
      ∀ j < lanes.val, nodeBytes P.n r.2.val[j]! =
        xmssNode P skSeed (leaf_idx.val + j) 0 pkSeed (adrs l t 0 0 0 0) ⦄ := by
  have hlen1 : P.len1 = 2 * P.n := by simp [Params.len1, Params.lgw]; omega
  have hlen2 := checksum_width P hwidths
  have hLn : P.len = 2 * P.n + 3 := by simp [Params.len, hlen1, hlen2]
  have hn32 : P.n ≤ 32 := by omega
  have h0 : 0 < lanes.val := by omega
  have h8 : lanes.val ≤ 8 := by omega
  obtain ⟨k, hk23, hLk⟩ : ∃ k, (k = 2 ∨ k = 3) ∧ lanes.val = 2 ^ k := by
    rcases hL with h | h
    · exact ⟨2, Or.inl rfl, h⟩
    · exact ⟨3, Or.inr rfl, h⟩
  have hs32 : self.sign_leaf.val < 2 ^ 32 := self.sign_leaf.hBounds
  unfold mid.slhdsa.WotsLeaves.leaves
  simp only [hlanes, hN, hLEN, bind_ok]
  step with lift_eq_spec (UScalar.cast .U32 lanes) as ⟨i, hi⟩
  have hi' : i.val = lanes.val := by
    rw [hi]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 lanes (by simp; omega)
  step as ⟨mask, hmask⟩
  step with lift_eq_spec (leaf_idx ^^^ self.sign_leaf) as ⟨i1, hi1⟩
  step with lift_eq_spec (~~~mask) as ⟨i2, hi2⟩
  step with lift_eq_spec (i1 &&& i2) as ⟨i3, hi3⟩
  step with lift_eq_spec (self.sign_leaf &&& mask) as ⟨i4, hi4⟩
  step with lift_eq_spec (UScalar.cast .Usize i4) as ⟨lane, hlane⟩
  have hmask' : mask.val = 2 ^ k - 1 := by rw [hmask, hi', hLk]
  have hi4' : i4.val = self.sign_leaf.val % lanes.val := by
    rw [hi4, UScalar.val_and, hmask', Nat.and_two_pow_sub_one_eq_mod, hLk]
  have hlane' : lane.val = self.sign_leaf.val % lanes.val := by
    rw [hlane, UScalar.cast_val_mod_pow_of_inBounds_eq .Usize i4 (by
      rw [hi4']; have := Nat.mod_lt self.sign_leaf.val h0; scalar_tac), hi4']
  have hi2' : i2.val = 2 ^ 32 - 1 - mask.val := by
    rw [hi2]
    show (~~~mask.bv).toNat = _
    rw [BitVec.toNat_not]
    rfl
  have hi3' : i3.val = (leaf_idx.val ^^^ self.sign_leaf.val) &&& (2 ^ 32 - 1 - (2 ^ k - 1)) := by
    rw [hi3, UScalar.val_and, hi1, UScalar.val_xor, hi2', hmask']
  have hsgn : decide (i3 = 0#u32) = true ↔
      leaf_idx.val ≤ self.sign_leaf.val ∧ self.sign_leaf.val < leaf_idx.val + lanes.val := by
    rw [decide_eq_true_iff]
    have hz : i3 = 0#u32 ↔ i3.val = 0 :=
      ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
    rw [hz, hi3', signing_iff _ _ k hk23 (by omega) hs32, ← hLk]
    exact group_iff _ _ _ hL hg
  have hlaneP : decide (i3 = 0#u32) = true →
      lane.val < lanes.val ∧ leaf_idx.val + lane.val = self.sign_leaf.val := by
    intro h
    rw [hlane']
    exact ⟨Nat.mod_lt _ h0, group_lane _ _ _ hL hg (hsgn.mp h)⟩
  step with leaves_loop0_spec l t leaf_idx lanes.val h8 hb { start := 0#usize, «end» := lanes }
    self.leaf_addrs self.pk_addrs rfl (by simp) ha hp (by simp) as ⟨la, pa, hla, hpa, hkp, hpk⟩
  step with chains_loop_spec inst P hasher pkSeed skSeed hH n hN hn hn32 (by omega) lanes h0 h8 l t
    leaf_idx.val self.sign_leaf.val (decide (i3 = 0#u32)) lane hlaneP self.steps hsteps self.sig
    { start := 0#usize, «end» := len } la self.sig _ hlen (by simp) hla hkp (fun c => by simp)
    (fun j _ c hc => by simp at hc) as ⟨a3, a4, pks, ha3, hg3, hsig4, hpks⟩
  have hm : len.val * n.val ≤ 67 * 32 := Nat.mul_le_mul (by omega) (by omega)
  step with Usize.mul_spec (x := len) (y := n) (by scalar_tac) as ⟨i6, hi6⟩
  have hi6' : i6.val = P.len * P.n := by rw [hi6, hlen, hn]
  have hLN : P.len * P.n ≤ 2144 := by
    have := Nat.mul_le_mul (show P.len ≤ 67 by omega) hn32
    omega
  step with hH.thash pks i6 lanes pa leaves h0 h8 (by rw [hi6', hLn]; nlinarith)
    (by rw [hi6']; simpa using hLN) (by simp) as ⟨out, hout⟩
  refine ⟨ha3, hpa, fun c => ?_, fun j hj => ?_⟩
  · rw [hsig4 c]
    simp only [hsgn]
  · rw [hout j hj, hpk j hj]
    have hpl : (pks.val[j]!.val).length = 2144 := (pks.val[j]!).property
    have hbv : (pks.val[j]!.val.take i6.val).map (·.bv) =
        (List.range P.len).flatMap fun c => wotsNode P pkSeed skSeed l t (leaf_idx.val + j) c 15 := by
      apply eq_of_chunks P.n P.len
      · simp only [List.length_map, List.length_take, hpl, hi6']
        omega
      · rw [length_flatMap_range _ P.n P.len (fun c _ => length_wotsNode P hn32 _ _ _ _ _ _ _)]
      · intro c hc
        rw [chunk_flatMap _ P.n P.len c (fun c _ => length_wotsNode P hn32 _ _ _ _ _ _ _) hc,
          show (pks.val[j]!.val.take i6.val).map (·.bv) = (bv pks.val[j]!.val).take (P.len * P.n) by
            simp [bv, List.map_take, hi6'],
          chunk_take _ _ _ _ (mul_add_le c P.len P.n hc)]
        exact hpks j hj c hc
    rw [hbv, Th_long P _ _ _ (by
      rw [length_flatMap_range _ P.n P.len (fun c _ => length_wotsNode P hn32 _ _ _ _ _ _ _), hLn]
      have : 1 ≤ P.n := by omega
      nlinarith)]
    simp only [xmssNode, setTypeAndClear_adrs, setKeyPairAddress_adrs]
    rw [wotsPkGen_eq P pkSeed skSeed l t _ (by omega)]

private theorem new_loop_spec (l t ty kp c i : Nat) (wots_addr : Address)
    (hw : bytes wots_addr = adrs l t ty kp c i) (iter : core.ops.range.Range Usize)
    (la pa : Std.Array Address 8#usize) (he : iter.end.val = 8) (hs : iter.start.val ≤ 8)
    (hrest : ∀ j, iter.start.val ≤ j → j < 8 →
      bytes la.val[j]! = adrs 0 0 rind.spec.slhdsa.WOTS_HASH 0 0 0 ∧
      bytes pa.val[j]! = adrs 0 0 rind.spec.slhdsa.WOTS_PK 0 0 0)
    (hd : ∀ j < iter.start.val, bytes la.val[j]! = adrs l t rind.spec.slhdsa.WOTS_HASH 0 0 0 ∧
      bytes pa.val[j]! = adrs l t rind.spec.slhdsa.WOTS_PK 0 0 0) :
    mid.slhdsa.WotsLeaves.new_loop iter wots_addr la pa ⦃ r => TreeAddrs l t r.1 ∧ PkAddrs l t r.2 ⦄ := by
  unfold mid.slhdsa.WotsLeaves.new_loop
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.end.val = 8 ∧ x.1.start.val ≤ 8 ∧
      (∀ j, x.1.start.val ≤ j → j < 8 →
        bytes x.2.1.val[j]! = adrs 0 0 rind.spec.slhdsa.WOTS_HASH 0 0 0 ∧
        bytes x.2.2.val[j]! = adrs 0 0 rind.spec.slhdsa.WOTS_PK 0 0 0) ∧
      ∀ j < x.1.start.val, bytes x.2.1.val[j]! = adrs l t rind.spec.slhdsa.WOTS_HASH 0 0 0 ∧
        bytes x.2.2.val[j]! = adrs l t rind.spec.slhdsa.WOTS_PK 0 0 0)
  · rintro ⟨it, a, a1⟩ ⟨he', hs', hr', hd'⟩
    simp only at he' hs' hr' hd' ⊢
    unfold mid.slhdsa.WotsLeaves.new_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hal : it.start.val < a.val.length := by rw [a.property]; simp; omega
      have hal1 : it.start.val < a1.val.length := by rw [a1.property]; simp; omega
      step with Std.Array.index_mut_usize_spec a it.start (by simp; omega) as ⟨a2, back, ha2, hback⟩
      step with copy_subtree_spec a2 wots_addr as ⟨a3, ha3⟩
      step with Std.Array.index_mut_usize_spec a1 it.start (by simp; omega) as ⟨a4, back1, ha4, hback1⟩
      step with copy_subtree_spec a4 wots_addr as ⟨a5, ha5⟩
      subst hback hback1
      obtain ⟨h0, h1⟩ := hr' it.start.val le_rfl (by omega)
      have hnew : bytes a3 = adrs l t rind.spec.slhdsa.WOTS_HASH 0 0 0 := by
        rw [ha3, ha2, ← getElem!_pos a.val it.start.val hal, h0, hw, copySubtree_adrs]
      have hnew1 : bytes a5 = adrs l t rind.spec.slhdsa.WOTS_PK 0 0 0 := by
        rw [ha5, ha4, ← getElem!_pos a1.val it.start.val hal1, h1, hw, copySubtree_adrs]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, by omega⟩
      · intro j hj1 hj2
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega), get_set _ _ _ _ (by simp; omega)]
        simp only [show ¬ j = it.start.val by omega, ↓reduceIte]
        exact hr' j (by omega) hj2
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega), get_set _ _ _ _ (by simp; omega)]
        by_cases h : j = it.start.val
        · rw [ite_eq_left h, ite_eq_left h]; exact ⟨hnew, hnew1⟩
        · rw [ite_eq_right h, ite_eq_right h]; exact hd' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = 8 := by omega
      rw [hst] at hd'
      exact ⟨fun j hj => ⟨_, _, _, _, by decide, (hd' j hj).1⟩, fun j hj => ⟨_, (hd' j hj).2⟩⟩
  · exact ⟨he, hs, hrest, hd⟩

/-- `WotsLeaves::new`: every lane's addresses in the tree of `wots_addr`. -/
theorem wots_new_spec (l t ty kp c i : Nat) (wots_addr : Address)
    (hw : bytes wots_addr = adrs l t ty kp c i) (sign_leaf : U32) (steps : Std.Array U8 67#usize) :
    mid.slhdsa.WotsLeaves.new wots_addr sign_leaf steps ⦃ w =>
      TreeAddrs l t w.leaf_addrs ∧ PkAddrs l t w.pk_addrs ∧ w.sign_leaf = sign_leaf ∧
      w.steps = steps ⦄ := by
  unfold mid.slhdsa.WotsLeaves.new
  step with new_spec mid.slhdsa.WOTS_HASH as ⟨a, ha⟩
  step with new_spec mid.slhdsa.WOTS_PK as ⟨a2, ha2⟩
  have ha' : bytes a = adrs 0 0 rind.spec.slhdsa.WOTS_HASH 0 0 0 := by
    rw [ha, adrs0_eq, setTypeAndClear_adrs]; simp [mid.slhdsa.WOTS_HASH, rind.spec.slhdsa.WOTS_HASH]
  have ha2' : bytes a2 = adrs 0 0 rind.spec.slhdsa.WOTS_PK 0 0 0 := by
    rw [ha2, adrs0_eq, setTypeAndClear_adrs]; simp [mid.slhdsa.WOTS_PK, rind.spec.slhdsa.WOTS_PK]
  step with new_loop_spec l t ty kp c i wots_addr hw { start := 0#usize, «end» := mid.slhdsa.MAX_LANES }
    _ _ (by simp [mid.slhdsa.MAX_LANES]) (by simp)
    (fun j _ hj => ⟨by rw [repeat_get _ _ j (by simp; omega)]; exact ha',
      by rw [repeat_get _ _ j (by simp; omega)]; exact ha2'⟩)
    (by simp) as ⟨la, pa, hla, hpa⟩
  exact ⟨hla, hpa⟩

private theorem tree_addrs_loop_spec (l t ty kp c i : Nat) (tree_addr : Address)
    (ht : bytes tree_addr = adrs l t ty kp c i) (iter : core.ops.range.Range Usize)
    (ta : Std.Array Address 8#usize) (he : iter.end.val = 8) (hs : iter.start.val ≤ 8)
    (hrest : ∀ j, iter.start.val ≤ j → j < 8 →
      bytes ta.val[j]! = adrs 0 0 rind.spec.slhdsa.TREE 0 0 0)
    (hd : ∀ j < iter.start.val, bytes ta.val[j]! = adrs l t rind.spec.slhdsa.TREE 0 0 0) :
    mid.slhdsa.merkle_sign_loop iter tree_addr ta ⦃ r =>
      AddrsAt l t rind.spec.slhdsa.TREE 0 r ⦄ := by
  unfold mid.slhdsa.merkle_sign_loop
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.end.val = 8 ∧ x.1.start.val ≤ 8 ∧
      (∀ j, x.1.start.val ≤ j → j < 8 → bytes x.2.val[j]! = adrs 0 0 rind.spec.slhdsa.TREE 0 0 0) ∧
      ∀ j < x.1.start.val, bytes x.2.val[j]! = adrs l t rind.spec.slhdsa.TREE 0 0 0)
  · rintro ⟨it, a⟩ ⟨he', hs', hr', hd'⟩
    simp only at he' hs' hr' hd' ⊢
    unfold mid.slhdsa.merkle_sign_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hal : it.start.val < a.val.length := by rw [a.property]; simp; omega
      step with Std.Array.index_mut_usize_spec a it.start (by simp; omega) as ⟨a2, back, ha2, hback⟩
      step with copy_subtree_spec a2 tree_addr as ⟨a3, ha3⟩
      subst hback
      have hnew : bytes a3 = adrs l t rind.spec.slhdsa.TREE 0 0 0 := by
        rw [ha3, ha2, ← getElem!_pos a.val it.start.val hal, hr' it.start.val le_rfl (by omega), ht,
          copySubtree_adrs]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, by omega⟩
      · intro j hj1 hj2
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        simp only [show ¬ j = it.start.val by omega, ↓reduceIte]
        exact hr' j (by omega) hj2
      · intro j hj
        simp only [Std.Array.set_val_eq]
        rw [get_set _ _ _ _ (by simp; omega)]
        by_cases h : j = it.start.val
        · rw [ite_eq_left h]; exact hnew
        · rw [ite_eq_right h]; exact hd' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      have hst : it.start.val = 8 := by omega
      rw [hst] at hd'
      exact fun j hj => ⟨_, _, hd' j hj⟩
  · exact ⟨he, hs, hrest, hd⟩

/-! ## XMSS trees -/

/-- XMSS tree `t` of layer `l`: algorithm 9's nodes. -/
def xmssTree (P : Params) (pkSeed skSeed : List Byte) (l t : Nat) : Tree where
  P := P
  pkSeed := pkSeed
  l := l
  t := t
  ty := rind.spec.slhdsa.TREE
  kp := 0
  off := 0
  th := P.hp
  node z j := xmssNode P skSeed j z pkSeed (adrs l t 0 0 0 0)

theorem xmssTree_grows (P : Params) (pkSeed skSeed : List Byte) (l t : Nat) :
    (xmssTree P pkSeed skSeed l t).Grows := by
  intro z _ j
  simp only [xmssTree]
  rw [xmssNode, setTypeAndClear_adrs, setTreeHeight_adrs, setTreeIndex_adrs, Nat.zero_div,
    Nat.zero_add]

/-- The leaf producer's state for XMSS tree `t` of layer `l`, signing leaf
`s` with chain lengths `steps`: once its group of lanes is done, the
signature's chains. -/
def WotsOk (P : Params) (pkSeed skSeed : List Byte) (l t s : Nat) (steps : Std.Array U8 67#usize)
    (st : mid.slhdsa.Leaves) (g : Nat) : Prop :=
  ∃ w, st = .Wots w ∧ TreeAddrs l t w.leaf_addrs ∧ PkAddrs l t w.pk_addrs ∧ w.sign_leaf.val = s ∧
    w.steps = steps ∧ (s < g → ∀ c < P.len, chunk P.n c (bv w.sig.val) =
      wotsNode P pkSeed skSeed l t s c steps.val[c]!.val)

theorem wots_leaves_tree {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n len : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hwidths : P.n = 16 ∨ P.n = 24 ∨ P.n = 32) (hLEN : inst.LEN = ok len) (hlen : len.val = P.len)
    (lanes : Usize) (hlanes : mid.slhdsa.lanes inst = ok lanes) (hL : lanes.val = 4 ∨ lanes.val = 8)
    (l t s : Nat) (steps : Std.Array U8 67#usize) (hsteps : ∀ c < P.len, steps.val[c]!.val ≤ 15)
    (hhp : 2 ^ P.hp < 2 ^ 32) :
    LeavesSpec inst hasher (xmssTree P pkSeed skSeed l t) lanes.val
      (WotsOk P pkSeed skSeed l t s steps) := by
  intro st g nodes gi ⟨w, hst, hla, hpa, hs, hsteps', hsig⟩ hgL hg hgi
  subst hst hsteps'
  simp only [xmssTree] at hg hgi ⊢
  unfold mid.slhdsa.Leaves.leaves
  have hgi' : gi.val = g := by rw [hgi, Nat.zero_add]
  step with wots_leaves_spec inst P hasher pkSeed skSeed hH n len hN hn hwidths hLEN hlen lanes hlanes
    hL l t w hla hpa hsteps nodes gi (by rw [hgi']; exact hgL) (by rw [hgi']; omega)
    as ⟨w1, out, hla1, hpa1, hsl1, hst1, hsig1, hout⟩
  refine ⟨⟨w1, rfl, hla1, hpa1, by rw [hsl1, hs], hst1, ?_⟩, fun j hj => ?_⟩
  · intro hsg c hc
    rw [hsig1 c, hgi', hs]
    by_cases hin : g ≤ s
    · simp only [hc, hin, show s < g + lanes.val by omega, and_self, ↓reduceIte]
    · simp only [hin, false_and, and_false, ↓reduceIte]
      exact hsig (by omega) c hc
  · rw [hout j hj, hgi']

/-! ## XMSS signing -/

/-- `merkle_sign`: algorithm 10's signature of `root`'s first `n` bytes by
leaf `idx_leaf` of the XMSS tree `tree_addr` names, and the tree's root,
algorithm 9's `xmss_node(SK.seed, 0, h', PK.seed, ADRS)`. A leaf index past
the tree signs nothing, as key generation's does. -/
theorem merkle_sign_spec {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (pkSeed skSeed : List Byte)
    (hH : Hashes inst P hasher pkSeed skSeed) (n len hp : Usize) (hN : inst.N = ok n)
    (hn : n.val = P.n) (hwidths : P.n = 16 ∨ P.n = 24 ∨ P.n = 32) (hLEN : inst.LEN = ok len)
    (hlen : len.val = P.len) (hHP : inst.HP = ok hp) (hhpv : hp.val = P.hp) (hhp3 : 3 ≤ P.hp)
    (hhp30 : P.hp ≤ 30) (lanes : Usize) (hlanes : mid.slhdsa.lanes inst = ok lanes)
    (hL : lanes.val = 4 ∨ lanes.val = 8) (xmss : Slice U8)
    (hx : xmss.length = (P.len + P.hp) * P.n) (root : Std.Array U8 32#usize)
    (wots_addr tree_addr : Address) (l t ty kp c i ty' kp' c' i' : Nat)
    (hw : bytes wots_addr = adrs l t ty kp c i) (ht : bytes tree_addr = adrs l t ty' kp' c' i')
    (idx_leaf : U32) (hidx : idx_leaf.val < 2 ^ P.hp ∨ 2 ^ (P.hp + 1) ≤ idx_leaf.val) :
    mid.slhdsa.merkle_sign inst hasher xmss root wots_addr tree_addr idx_leaf ⦃ r =>
      r.1.length = xmss.length ∧
      nodeBytes P.n r.2 = xmssNode P skSeed 0 P.hp pkSeed (adrs l t 0 0 0 0) ∧
      (idx_leaf.val < 2 ^ P.hp → bv r.1.val =
        xmssSign P (nodeBytes P.n root) skSeed idx_leaf.val pkSeed (adrs l t 0 0 0 0)) ⦄ := by
  have hlen1 : P.len1 = 2 * P.n := by simp [Params.len1, Params.lgw]; omega
  have hlen2 := checksum_width P hwidths
  have hLn : P.len = 2 * P.n + 3 := by simp [Params.len, hlen1, hlen2]
  have hn32 : P.n ≤ 32 := by omega
  have hn0 : 0 < P.n := by omega
  have hhp32 : 2 ^ P.hp < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold mid.slhdsa.merkle_sign
  simp only [hLEN, hN, hHP, bind_ok]
  have hm : len.val * n.val ≤ 67 * 32 := Nat.mul_le_mul (by omega) (by omega)
  step with Usize.mul_spec (x := len) (y := n) (by scalar_tac) as ⟨i2, hi2⟩
  have hi2' : i2.val = P.len * P.n := by rw [hi2, hlen, hn]
  step with core.slice.Slice.split_at_mut.spec xmss i2 (by rw [hi2', hx]; nlinarith)
    as ⟨ws, ap, back, hwsl0, hapl, hws, hap, hback⟩
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index, bind_ok]
  have hrl : root.val.length = 32 := root.property
  step with chain_lengths_spec inst P n hN hn hwidths root.to_slice (by simp [Slice.length, hrl]; omega)
    as ⟨steps, hsteps⟩
  have hmsg : wotsMsg P (root.to_slice.val.map (·.bv)) = wotsMsg P (nodeBytes P.n root) := by
    rw [Array.val_to_slice, nodeBytes, wotsMsg_take P _ (by simp; omega) hlen2]
  rw [hmsg] at hsteps
  have hstart : ∀ c' < P.len, steps.val[c']!.val = (wotsMsg P (nodeBytes P.n root))[c']! := by
    intro c' hc'
    have hcl : c' < steps.val.length := by rw [steps.property]; simp; omega
    have hcl2 : c' < ((steps.val.take (2 * P.n + 3)).map (·.val)).length := by simp; omega
    rw [getElem!_pos steps.val c' hcl, ← hsteps, getElem!_pos _ c' hcl2, List.getElem_map,
      List.getElem_take]
  have hle15 : ∀ c' < P.len, steps.val[c']!.val ≤ 15 := fun c' hc' => by
    rw [hstart c' hc']
    have := wotsMsg_digit_le P (nodeBytes P.n root) c'
    simpa [Params.w, Params.lgw] using this
  step with wots_new_spec l t ty kp c i wots_addr hw idx_leaf steps as ⟨w, hwla, hwpa, hwsl, hwst⟩
  step with new_spec mid.slhdsa.TREE as ⟨a1, ha1⟩
  have ha1' : bytes a1 = adrs 0 0 rind.spec.slhdsa.TREE 0 0 0 := by
    rw [ha1, adrs0_eq, setTypeAndClear_adrs]; simp [mid.slhdsa.TREE, rind.spec.slhdsa.TREE]
  step with tree_addrs_loop_spec l t ty' kp' c' i' tree_addr ht
    { start := 0#usize, «end» := mid.slhdsa.MAX_LANES } _ (by simp [mid.slhdsa.MAX_LANES]) (by simp)
    (fun j _ hj => by rw [repeat_get _ _ j (by simp; omega)]; exact ha1') (by simp) as ⟨ta, hta⟩
  step with lift_eq_spec (UScalar.cast .U32 hp) as ⟨i4, hi4⟩
  have hi4' : i4.val = P.hp := by
    rw [hi4, UScalar.cast_val_mod_pow_of_inBounds_eq .U32 hp (by simp; omega), hhpv]
  have hlb : lanes.val ≤ 2 ^ P.hp :=
    le_trans (show lanes.val ≤ 2 ^ 3 by omega) (Nat.pow_le_pow_right (by norm_num) hhp3)
  have hapl' : ap.length = P.hp * P.n := by
    rw [hapl, hx, hi2']
    rw [Nat.add_mul, Nat.add_sub_cancel_left]
  step with treehash_spec inst (xmssTree P pkSeed skSeed l t) (xmssTree_grows P pkSeed skSeed l t)
    hasher skSeed hH n hN hn hn0 hn32 lanes hlanes hL (WotsOk P pkSeed skSeed l t idx_leaf.val steps)
    (wots_leaves_tree inst P hasher pkSeed skSeed hH n len hN hn hwidths hLEN hlen lanes hlanes hL l t
      idx_leaf.val steps hle15 hhp32)
    (.Wots w) ap idx_leaf 0#u32 i4 ta rfl hi4' (by simp only [xmssTree]; omega) hlb hidx
    ⟨w, rfl, hwla, hwpa, by rw [hwsl], hwst, fun h => absurd h (Nat.not_lt_zero _)⟩
    (by simp only [xmssTree]; omega) hta as ⟨root1, lv1, ap1, ta1, hroot, hlv1, hap1l, hap1, hta1⟩
  obtain ⟨w1, hw1, _, _, _, hwst1, hsig1⟩ := hlv1
  subst hw1 hwst1
  simp only
  step with lift_eq_spec (Std.Array.to_slice w1.sig) as ⟨s1, hs1⟩
  step with Usize.mul_spec (x := len) (y := n) (by scalar_tac) as ⟨i5, hi5⟩
  have hi5' : i5.val = P.len * P.n := by rw [hi5, hlen, hn]
  have hsgl : w1.sig.val.length = 2144 := w1.sig.property
  have hLN : P.len * P.n ≤ 2144 := by
    have := Nat.mul_le_mul (show P.len ≤ 67 by omega) hn32
    omega
  step with core.slice.Slice.split_at.spec s1 i5 (by rw [hs1]; simp [Slice.length, hsgl]; omega)
    as ⟨s2, s2', hs2l, _, hs2, _⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ ws s2 (by rw [hwsl0, hs2l, hi2', hi5']) as ⟨ws1, hws1⟩
  subst ws1
  have hap1l' : ap1.length = ap.length := hap1l
  obtain ⟨hb1, hb2⟩ := hback s2 ap1 (by rw [hs2l, hi2', hi5']) (by rw [hap1l', hapl])
  refine ⟨hb2, hroot, fun hidx' => ?_⟩
  rw [hb1, bv_cat]
  unfold xmssSign
  simp only [setTypeAndClear_adrs, setKeyPairAddress_adrs]
  rw [wotsSign_eq P _ pkSeed skSeed l t idx_leaf.val (by omega)]
  congr 1
  · apply eq_of_chunks P.n P.len
    · simp only [bv, List.length_map]
      change s2.length = _
      rw [hs2l, hi5']
    · rw [length_flatMap_range _ P.n P.len (fun c _ => length_wotsNode P hn32 _ _ _ _ _ _ _)]
    · intro c hc
      rw [chunk_flatMap _ P.n P.len c (fun c _ => length_wotsNode P hn32 _ _ _ _ _ _ _) hc, hs2, hs1,
        Array.val_to_slice,
        show bv (w1.sig.val.take i5.val) = (bv w1.sig.val).take (P.len * P.n) by
          simp [bv, List.map_take, hi5'],
        chunk_take _ _ _ _ (mul_add_le c P.len P.n hc), hsig1 hidx' c hc, hstart c hc]
  · apply eq_of_chunks P.n P.hp
    · simp only [bv, List.length_map]
      change ap1.length = _
      rw [hap1l', hapl']
    · rw [length_flatMap_range _ P.n P.hp (fun j _ => length_xmssNode P hn32 _ _ _ _ _)]
    · intro h hh
      rw [chunk_flatMap _ P.n P.hp h (fun j _ => length_xmssNode P hn32 _ _ _ _ _) hh]
      have := hap1 hidx' h hh
      simpa only [xmssTree, Tree.Auth, sib] using this

end rind.x86_64.SlhDsaXmss
