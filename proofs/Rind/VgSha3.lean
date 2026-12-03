import Rind.Sha3
import VerifiedGarbage.Spec.Sha3

/-!
# pyca/verified-garbage's SHAKE is rind's

VG's FIPS 204 spec (`Spec/MlDsa.lean`), which rind's ML-DSA theorems state,
hashes with VG's own FIPS 202 spec (`Spec/Sha3.lean`), which
`admin/import-vg-models` vendors under `proofs/verified-garbage/`. This
proves its SHAKE128 and SHAKE256 `Rind.Sha3`'s, which rind's sponge proofs
state (`shake128_eq_vg`, `shake256_eq_vg`), so a theorem in VG's terms is
one about rind's sponge.

VG keeps a state as 25 lanes, lane `(x, y)` at `x + 5y`, and rind's
`keccakRound` as the same 25 lanes in a list: each of VG's step mappings is
`Rind.Keccak`'s on lanes (`θL` and the rest), so a round is s2n-bignum's
`keccakRound` with the same round constant (`rnd_toList`). VG's sponge then
holds the bytes of rind's state, lane by lane, least significant byte first
(`toBytes_eq`), and absorbs, pads, and squeezes as rind's does.
-/

namespace rind.spec.vgSha3

open rind.spec (Lanes θL ρL πL χL ιL keccakRound keccakRoundConstants)

/-! ## Keccak-f on lanes -/

/-- The state whose lane `(x, y)` is `f x y`, at `x + 5y`. -/
def ofLanes (f : Lanes) : VG.Spec.Sha3.State :=
  Vector.ofFn fun i => f ⟨i.val % 5, by omega⟩ ⟨i.val / 5, by omega⟩

/-- The lanes of `A`. -/
def toLanes (A : VG.Spec.Sha3.State) : Lanes := fun x y => A[x.val + 5 * y.val]

theorem ofLanes_toLanes (A : VG.Spec.Sha3.State) : ofLanes (toLanes A) = A := by
  apply Vector.ext; intro i hi
  simp only [ofLanes, toLanes, Vector.getElem_ofFn]
  congr 1; omega

theorem lane_ofLanes (f : Lanes) (x y : Nat) :
    VG.Spec.Sha3.lane (ofLanes f) x y = f ⟨x % 5, by omega⟩ ⟨y % 5, by omega⟩ := by
  simp only [VG.Spec.Sha3.lane, ofLanes]
  rw [getElem!_pos _ _ (by omega), Vector.getElem_ofFn]
  congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

theorem theta_ofLanes (f : Lanes) : VG.Spec.Sha3.theta (ofLanes f) = ofLanes (θL f) := by
  apply Vector.ext; intro i hi
  simp only [VG.Spec.Sha3.theta, Vector.getElem_ofFn, lane_ofLanes, Fin.getElem_fin]
  simp only [ofLanes, θL, Vector.getElem_ofFn]
  have : i < 25 := hi
  interval_cases i <;> simp only [BitVec.xor_assoc] <;> rfl

/-- The `t` that VG's ρ finds for each lane, as `ρL.offset`: lane `(0, 0)`
is the one it does not. -/
theorem rho_find (i : Fin 25) :
    (match (List.range 24).find? (fun t => VG.Spec.Sha3.rhoPos t == (i.val % 5, i.val / 5)) with
      | some t => (t + 1) * (t + 2) / 2 % 64
      | none => 0) = ρL.offset ⟨i.val % 5, by omega⟩ ⟨i.val / 5, by omega⟩ := by
  revert i; decide

theorem rotateLeft_zero (x : BitVec 64) : x.rotateLeft 0 = x := by
  simp [BitVec.rotateLeft, BitVec.rotateLeftAux, BitVec.ushiftRight_eq_zero]

theorem rho_ofLanes (f : Lanes) : VG.Spec.Sha3.rho (ofLanes f) = ofLanes (ρL f) := by
  apply Vector.ext; intro i hi
  simp only [VG.Spec.Sha3.rho, ofLanes, ρL, Vector.getElem_ofFn, Fin.getElem_fin]
  have h := rho_find ⟨i, hi⟩
  simp only at h
  revert h
  cases List.find? (fun t => VG.Spec.Sha3.rhoPos t == (i % 5, i / 5)) (List.range 24) with
  | none => intro h; simp only at h ⊢; rw [← h, rotateLeft_zero]
  | some t => intro h; simp only at h ⊢; rw [h]

theorem pi_ofLanes (f : Lanes) : VG.Spec.Sha3.pi (ofLanes f) = ofLanes (πL f) := by
  apply Vector.ext; intro i hi
  simp only [VG.Spec.Sha3.pi, Vector.getElem_ofFn, lane_ofLanes]
  simp only [ofLanes, πL, Vector.getElem_ofFn]
  have : i < 25 := hi
  interval_cases i <;> rfl

theorem chi_ofLanes (f : Lanes) : VG.Spec.Sha3.chi (ofLanes f) = ofLanes (χL f) := by
  apply Vector.ext; intro i hi
  simp only [VG.Spec.Sha3.chi, Vector.getElem_ofFn, lane_ofLanes]
  simp only [ofLanes, χL, Vector.getElem_ofFn]
  have : i < 25 := hi
  interval_cases i <;> rfl

set_option maxHeartbeats 4000000 in
/-- VG's round constants, from Algorithm 5's LFSR, are s2n-bignum's. -/
theorem RC_eq (ir : Nat) (h : ir < 24) : VG.Spec.Sha3.RC ir = keccakRoundConstants[ir]! := by
  interval_cases ir <;> decide +kernel

theorem iota_ofLanes (f : Lanes) (ir : Nat) (h : ir < 24) :
    VG.Spec.Sha3.iota (ofLanes f) ir = ofLanes (ιL keccakRoundConstants[ir]! f) := by
  apply Vector.ext; intro i hi
  simp only [VG.Spec.Sha3.iota, RC_eq ir h, Vector.getElem_set]
  by_cases h0 : i = 0
  · subst h0; simp [ofLanes, ιL]
  · rw [ite_eq_right (Ne.symm h0)]
    simp only [ofLanes, ιL, Vector.getElem_ofFn]
    rw [ite_eq_right]
    intro ⟨hx, hy⟩
    simp only [Fin.ext_iff, Fin.val_zero] at hx hy
    omega

/-- The lanes of a list, lane `(x, y)` at `x + 5y`. -/
def listLanes (L : List (BitVec 64)) : Lanes := fun x y => L[x.val + 5 * y.val]!

theorem toList_ofLanes_listLanes (L : List (BitVec 64)) (h : L.length = 25) :
    (ofLanes (listLanes L)).toList = L := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [Vector.getElem_toList, ofLanes, listLanes, Vector.getElem_ofFn]
  rw [getElem!_pos _ _ (by omega)]
  congr 1; omega

/-- s2n-bignum's round on lanes, as `Rind.Keccak` proves it for SymCrypt's. -/
theorem keccakRound_eq (rc : BitVec 64) (L : List (BitVec 64)) :
    keccakRound rc L = (ofLanes (ιL rc (χL (πL (ρL (θL (listLanes L))))))).toList := by
  apply List.ext_getElem (by simp [rind.spec.length_keccakRound])
  intro i h1 h2
  simp only [rind.spec.length_keccakRound] at h1
  simp only [Vector.getElem_toList, ofLanes, Vector.getElem_ofFn]
  interval_cases i <;> rfl

/-- A round of VG's Keccak-f is s2n-bignum's with the same constant. -/
theorem rnd_toList (A : VG.Spec.Sha3.State) (ir : Nat) (h : ir < 24) :
    (VG.Spec.Sha3.rnd A ir).toList = keccakRound keccakRoundConstants[ir]! A.toList := by
  have hA : A = ofLanes (listLanes A.toList) := by
    apply Vector.ext; intro i hi
    simp only [ofLanes, listLanes, Vector.getElem_ofFn]
    rw [getElem!_pos _ _ (by simp; omega)]
    simp only [Vector.getElem_toList]
    congr 1; omega
  rw [keccakRound_eq]
  conv_lhs => rw [hA]
  rw [VG.Spec.Sha3.rnd, theta_ofLanes, rho_ofLanes, pi_ofLanes, chi_ofLanes, iota_ofLanes _ _ h]

theorem foldl_rnd_toList (A : VG.Spec.Sha3.State) (n : Nat) (hn : n ≤ 24) :
    ((List.range n).foldl VG.Spec.Sha3.rnd A).toList = rind.spec.keccak n A.toList := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      rnd_toList _ _ (by omega), ih (by omega), rind.spec.keccak]

/-- VG's Keccak-f[1600] is s2n-bignum's `keccak 24`. -/
theorem keccakF_toList (A : VG.Spec.Sha3.State) :
    (VG.Spec.Sha3.keccakF A).toList = rind.spec.keccak 24 A.toList :=
  foldl_rnd_toList A 24 le_rfl

/-! ## The state's bytes -/

theorem length_flatMap8 {α : Type} (L : List α) (f : α → List Byte) (hf : ∀ a, (f a).length = 8) :
    (L.flatMap f).length = 8 * L.length := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; ring

/-- Byte `m` of a list of lanes' bytes, each `f`'s eight. -/
theorem getElem_flatMap8 {α : Type} (L : List α) (f : α → List Byte) (hf : ∀ a, (f a).length = 8)
    (m : Nat) (hm : m < (L.flatMap f).length) :
    (L.flatMap f)[m] =
      (f (L[m / 8]'(by rw [length_flatMap8 L f hf] at hm; omega)))[m % 8]'(by rw [hf]; omega) := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a L ih =>
    have hm' : m < 8 + (L.flatMap f).length := by
      simpa only [List.flatMap_cons, List.length_append, hf] using hm
    simp only [List.flatMap_cons]
    by_cases h : m < 8
    · rw [List.getElem_append_left (by rw [hf]; omega)]
      have e1 : m / 8 = 0 := Nat.div_eq_of_lt h
      have e2 : m % 8 = m := Nat.mod_eq_of_lt h
      simp only [e1, e2, List.getElem_cons_zero]
    · rw [List.getElem_append_right (by rw [hf]; omega)]
      simp only [hf]
      rw [ih _ (by omega)]
      have e1 : m / 8 = (m - 8) / 8 + 1 := by omega
      have e2 : (m - 8) % 8 = m % 8 := by omega
      simp only [e1, e2, List.getElem_cons_succ]

/-- A lane's little-endian bytes, as VG's `toBytes` takes them. -/
theorem toLEBytes_eq (a : BitVec 64) :
    a.toLEBytes = (List.range 8).map fun k => a.extractLsb' (8 * k) 8 := by
  have hl : a.toLEBytes.length = 8 := by simp [BitVec.toLEBytes_length]
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ h1 hj (by omega)]
  simp only [List.getElem_map, List.getElem_range, BitVec.getElem_extractLsb']
  rw [BitVec.getLsbD_eq_getElem (by omega)]

/-- VG's bytes of a state are rind's. -/
theorem toBytes_eq (A : VG.Spec.Sha3.State) :
    VG.Spec.Sha3.toBytes A = rind.spec.stateBytes A.toList := by
  simp only [VG.Spec.Sha3.toBytes, rind.spec.stateBytes]
  congr 1; funext a; exact (toLEBytes_eq a).symm

theorem length_toBytes (A : VG.Spec.Sha3.State) : (VG.Spec.Sha3.toBytes A).length = 200 := by
  rw [VG.Spec.Sha3.toBytes, length_flatMap8 _ _ (by simp)]; simp

theorem getElem_toBytes (A : VG.Spec.Sha3.State) (m : Nat) (hm : m < (VG.Spec.Sha3.toBytes A).length) :
    (VG.Spec.Sha3.toBytes A)[m] =
      (A[m / 8]'(by rw [length_toBytes] at hm; omega)).extractLsb' (8 * (m % 8)) 8 := by
  simp only [VG.Spec.Sha3.toBytes] at hm ⊢
  rw [getElem_flatMap8 _ _ (by simp) _ hm]
  simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList]

theorem setWidth_fromLEBytes (l : List Byte) (x : BitVec 64) (h : l = x.toLEBytes) :
    (BitVec.fromLEBytes l).setWidth 64 = x := by
  subst h
  rw [BitVec.fromLEBytes_toLEBytes (by decide : 64 % 8 = 0)]
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp

theorem stateLanes_stateBytes (L : List (BitVec 64)) (h : L.length = 25) :
    rind.spec.stateLanes (rind.spec.stateBytes L) = L := by
  apply List.ext_getElem (by simp [rind.spec.stateLanes, h])
  intro i h1 h2
  simp only [rind.spec.stateLanes, List.length_map, List.length_range] at h1
  simp only [rind.spec.stateLanes, List.getElem_map]
  have hb : ((rind.spec.stateBytes L).drop (8 * i)).take 8 = L[i].toLEBytes := by
    have hlen : (rind.spec.stateBytes L).length = 200 := by
      rw [rind.spec.stateBytes, length_flatMap8 _ _ (by simp [BitVec.toLEBytes_length]), h]
    apply List.ext_getElem (by simp [hlen, BitVec.toLEBytes_length]; omega)
    intro j hj1 hj2
    simp only [List.getElem_take, List.getElem_drop, rind.spec.stateBytes]
    rw [getElem_flatMap8 _ _ (by simp [BitVec.toLEBytes_length])]
    simp only [BitVec.toLEBytes_length] at hj2
    have e1 : (8 * i + j) / 8 = i := by omega
    have e2 : (8 * i + j) % 8 = j := by omega
    simp only [e1, e2]
  apply setWidth_fromLEBytes
  simp only [List.getElem_range]
  exact hb

/-- KECCAK-f on VG's state is rind's on its bytes. -/
theorem keccakF_toBytes (A : VG.Spec.Sha3.State) :
    rind.spec.keccakF (VG.Spec.Sha3.toBytes A) = VG.Spec.Sha3.toBytes (VG.Spec.Sha3.keccakF A) := by
  rw [toBytes_eq, toBytes_eq, rind.spec.keccakF, stateLanes_stateBytes _ (by simp), keccakF_toList]

theorem iterate_keccakF_toBytes (A : VG.Spec.Sha3.State) (j : Nat) :
    rind.spec.keccakF^[j] (VG.Spec.Sha3.toBytes A) = VG.Spec.Sha3.toBytes (VG.Spec.Sha3.keccakF^[j] A) := by
  induction j generalizing A with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, keccakF_toBytes, ih, Function.iterate_succ_apply]

/-! ## Absorbing -/

/-- Byte `k` of the lane VG builds from bytes `b 0 … b 7`. -/
theorem extractLsb'_laneOfBytes (b : Nat → Byte) (k : Nat) (hk : k < 8) :
    (VG.Spec.Sha3.laneOfBytes b).extractLsb' (8 * k) 8 = b k := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [VG.Spec.Sha3.laneOfBytes, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and]
  interval_cases k <;>
  · simp only [BitVec.getLsbD_append]
    split_ifs <;> first | omega | (congr 1; omega)

theorem xorBytes_toBytes (A : VG.Spec.Sha3.State) (bs : List Byte) :
    VG.Spec.Sha3.toBytes (VG.Spec.Sha3.xorBytes A bs) = rind.spec.xorAt (VG.Spec.Sha3.toBytes A) 0 bs := by
  apply List.ext_getElem (by rw [length_toBytes, rind.spec.length_xorAt, length_toBytes])
  intro m h1 h2
  rw [length_toBytes] at h1
  simp only [getElem_toBytes, rind.spec.xorAt, List.getElem_mapIdx]
  simp only [VG.Spec.Sha3.xorBytes, Vector.getElem_ofFn, BitVec.extractLsb'_xor,
    extractLsb'_laneOfBytes _ _ (Nat.mod_lt _ (by omega))]
  have e : 8 * (m / 8) + m % 8 = m := by omega
  rw [e]
  split <;> rename_i hm
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      getElem!_pos _ _ (by omega)]
    simp
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    simp

theorem toBytes_zero : VG.Spec.Sha3.toBytes VG.Spec.Sha3.zero = List.replicate 200 0 := by
  apply List.ext_getElem (by rw [length_toBytes, List.length_replicate])
  intro m h1 h2
  rw [getElem_toBytes, List.getElem_replicate]
  simp only [VG.Spec.Sha3.zero, Vector.getElem_replicate]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp

theorem absorb_toBytes (rate : Nat) (hr : 0 < rate) (P : List Byte) :
    VG.Spec.Sha3.toBytes (VG.Spec.Sha3.absorb rate P) =
      rind.spec.absorb rate (List.replicate 200 0) P := by
  rw [VG.Spec.Sha3.absorb, rind.spec.absorb, rind.spec.blocks_eq_map _ hr, List.foldl_map,
    ← toBytes_zero]
  refine (rind.spec.foldl_hom _ _ _ VG.Spec.Sha3.toBytes (fun _ => True) ?_ _ trivial).2
  intro S i _ _
  refine ⟨trivial, ?_⟩
  rw [← keccakF_toBytes, xorBytes_toBytes,
    VG.Spec.Sha3.block, Nat.mul_comm]

/-! ## Padding and squeezing -/

theorem xorAt_last (L : List Byte) (x y : Byte) :
    rind.spec.xorAt (L ++ [x]) L.length [y] = L ++ [x ^^^ y] := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [rind.spec.xorAt, List.getElem_mapIdx, List.length_cons, List.length_nil]
  by_cases hi : i < L.length
  · rw [ite_eq_right (by omega), List.getElem_append_left hi, List.getElem_append_left hi]
  · have : i = L.length := by simp at h1; omega
    subst this
    simp

theorem pad_eq (rate : Nat) (hr : 0 < rate) (d : Byte) (M : List Byte) :
    VG.Spec.Sha3.pad rate d M = rind.spec.keccakPad rate d M := by
  simp only [VG.Spec.Sha3.pad, VG.Spec.Sha3.padding, rind.spec.keccakPad]
  have hq : 1 ≤ rate - M.length % rate := by have := Nat.mod_lt M.length hr; omega
  split <;> rename_i h1
  · rw [h1, Nat.sub_self, List.replicate_zero, Nat.add_sub_cancel, xorAt_last]
  · obtain ⟨r, hr2⟩ : ∃ r, rate - M.length % rate = r + 2 := ⟨rate - M.length % rate - 2, by omega⟩
    rw [hr2]
    have e1 : M ++ d :: List.replicate (r + 2 - 1) 0 = (M ++ d :: List.replicate r 0) ++ [0] := by
      simp [List.replicate_succ']
    have e2 : M.length + (r + 2) - 1 = (M ++ d :: List.replicate r 0).length := by
      simp only [List.length_append, List.length_cons, List.length_replicate]; omega
    rw [e1, e2, xorAt_last, show r + 2 - 2 = r by omega]
    simp

theorem length_squeezeBlocks (rate : Nat) (hr : rate ≤ 200) (S : VG.Spec.Sha3.State) (m : Nat) :
    (VG.Spec.Sha3.squeezeBlocks rate S m).length = m * rate := by
  induction m generalizing S with
  | zero => simp [VG.Spec.Sha3.squeezeBlocks]
  | succ m ih =>
    rw [VG.Spec.Sha3.squeezeBlocks, List.length_append, List.length_take, length_toBytes, ih]
    rw [Nat.min_eq_left hr]; ring

theorem getElem_squeezeBlocks (rate : Nat) (hr : 0 < rate) (hr' : rate ≤ 200)
    (S : VG.Spec.Sha3.State) (m k : Nat) (hk : k < (VG.Spec.Sha3.squeezeBlocks rate S m).length) :
    (VG.Spec.Sha3.squeezeBlocks rate S m)[k] =
      (VG.Spec.Sha3.toBytes (VG.Spec.Sha3.keccakF^[k / rate] S))[k % rate]! := by
  induction m generalizing S k with
  | zero => simp [VG.Spec.Sha3.squeezeBlocks] at hk
  | succ m ih =>
    simp only [VG.Spec.Sha3.squeezeBlocks]
    have ht : ((VG.Spec.Sha3.toBytes S).take rate).length = rate := by
      simp [length_toBytes]; omega
    by_cases h : k < rate
    · rw [List.getElem_append_left (by rw [ht]; exact h), List.getElem_take,
        Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Function.iterate_zero_apply,
        getElem!_pos _ _ (by rw [length_toBytes]; omega)]
    · rw [List.getElem_append_right (by rw [ht]; omega)]
      simp only [ht]
      rw [ih]
      · have e1 : k / rate = (k - rate) / rate + 1 := by
          rw [← Nat.sub_add_cancel (show rate ≤ k by omega)]
          rw [Nat.add_div_right _ hr]; simp
        have e2 : (k - rate) % rate = k % rate := by
          rw [← Nat.sub_add_cancel (show rate ≤ k by omega), Nat.add_mod_right]; simp
        rw [e1, e2, Function.iterate_succ_apply]

theorem squeeze_eq (rate : Nat) (hr : 0 < rate) (hr' : rate ≤ 200) (S : VG.Spec.Sha3.State) (d : Nat) :
    VG.Spec.Sha3.squeeze rate S d = rind.spec.squeeze rate d (VG.Spec.Sha3.toBytes S) := by
  have hlen : d ≤ ((d + rate - 1) / rate) * rate := by
    have := Nat.div_add_mod (d + rate - 1) rate
    have := Nat.mod_lt (d + rate - 1) hr
    rw [Nat.mul_comm]; omega
  apply List.ext_getElem
  · simp [VG.Spec.Sha3.squeeze, rind.spec.squeeze, length_squeezeBlocks _ hr', hlen]
  intro k h1 h2
  simp only [VG.Spec.Sha3.squeeze, List.getElem_take, rind.spec.squeeze, List.getElem_map,
    List.getElem_range]
  rw [getElem_squeezeBlocks _ hr hr', iterate_keccakF_toBytes]

/-! ## SHAKE -/

theorem sponge_eq (rate : Nat) (hr : 0 < rate) (hr' : rate ≤ 200) (d : Byte) (M : List Byte) (n : Nat) :
    VG.Spec.Sha3.sponge rate d M n = rind.spec.sponge rate d M n := by
  rw [VG.Spec.Sha3.sponge, rind.spec.sponge, squeeze_eq _ hr hr', absorb_toBytes _ hr, pad_eq _ hr]

/-- VG's SHAKE128 is rind's. -/
theorem shake128_eq_vg (M : List Byte) (n : Nat) : VG.Spec.Sha3.shake128 M n = rind.spec.shake128 M n :=
  sponge_eq 168 (by decide) (by decide) _ M n

/-- VG's SHAKE256 is rind's. -/
theorem shake256_eq_vg (M : List Byte) (n : Nat) : VG.Spec.Sha3.shake256 M n = rind.spec.shake256 M n :=
  sponge_eq 136 (by decide) (by decide) _ M n

end rind.spec.vgSha3
