module
public import Rind.X86_64.MlDsaPack
public import Rind.X86_64.Sha3
public import Rind.VgSha3
@[expose] public section

/-!
# ML-DSA's `SampleInBall` on x86_64

`sample_in_ball` computes FIPS 204's `SampleInBall` (Algorithm 29) whenever it
finishes within the bytes of SHAKE256 output a bound allows, reading the same
stream byte by byte.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

namespace MlDsaBall

open MlKemCoding MlDsaRoutines MlDsaPack

/-- A loop runs to its end when each turn that continues lowers `B - n` for a
ghost count `n` the invariant ties to its state. -/
theorem loop_ghost {α β : Type} (inv : ℕ → α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β)) (B : ℕ)
    (hBody : ∀ n x, inv n x → body x ⦃ r => match r with
      | .done y => post y
      | .cont x' => ∃ n', inv n' x' ∧ B - n' < B - n ⦄) :
    ∀ n x, inv n x → loop body x ⦃ post ⦄ := by
  intro n
  induction hm : B - n using Nat.strong_induction_on generalizing n with
  | _ m ih =>
    intro x h
    unfold loop
    apply WP.spec_bind (hBody n x h)
    intro r hr
    cases r with
    | done z => simpa using hr
    | cont x' =>
      obtain ⟨n', hinv', hlt⟩ := hr
      exact ih (B - n') (by omega) n' rfl x' hinv'

/-- A loop whose every turn keeps `inv` meets `post` if it returns: no
termination argument. -/
theorem loop_dspec {α β : Type} (inv : α → Prop) (post : β → Prop)
    (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → body x ⦃ r => match r with
      | .done y => post y
      | .cont x' => inv x' ⦄div) :
    ∀ x, inv x → loop body x ⦃ post ⦄div := by
  suffices h : ∀ x : {x // inv x}, loop body x.1 ⦃ post ⦄div from fun x hx => h ⟨x, hx⟩
  dspec_induction loop
  intro loop' ih x
  apply WP.dspec_bind (hBody x.1 x.2)
  intro r hr
  cases r with
  | cont x' => exact ih ⟨x', hr⟩
  | done y => simpa using hr

/-- `range_loop'` without termination: if the loop returns, it meets `post`. -/
theorem range_loop_dspec {σ τ : Type} (n : ℕ) (inv : ℕ → σ → Prop) (post : τ → Prop)
    (body : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) τ))
    (hbody : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end.val = n → it.start.val ≤ n →
      inv it.start.val s →
      body (it, s) ⦃ r => match r with
        | .done y => post y
        | .cont x => x.1.end.val = n ∧ x.1.start.val = it.start.val + 1 ∧ it.start.val < n ∧
            inv x.1.start.val x.2 ⦄div)
    (it : core.ops.range.Range Usize) (s : σ) (he : it.end.val = n) (hs : it.start.val ≤ n)
    (hinv : inv it.start.val s) :
    loop body (it, s) ⦃ post ⦄div := by
  refine loop_dspec (fun x => x.1.end.val = n ∧ x.1.start.val ≤ n ∧ inv x.1.start.val x.2) post body ?_
    (it, s) ⟨he, hs, hinv⟩
  rintro ⟨it, s⟩ ⟨he, hs, hinv⟩
  apply WP.dspec_mono (hbody it s he hs hinv)
  rintro (x | y) h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, by omega, h4⟩
  · exact h

/-- `loop_dspec` with a postcondition that depends on the starting state: each turn
that continues hands its own on. -/
theorem loop_dspec_dep {α β : Type} (inv : α → Prop) (post : α → β → Prop) (body : α → Result (ControlFlow α β))
    (hBody : ∀ x, inv x → body x ⦃ r => match r with
      | .done y => post x y
      | .cont x' => inv x' ∧ ∀ y, post x' y → post x y ⦄div) :
    ∀ x, inv x → loop body x ⦃ post x ⦄div := by
  suffices h : ∀ x : {x // inv x}, loop body x.1 ⦃ post x.1 ⦄div from fun x hx => h ⟨x, hx⟩
  dspec_induction loop
  intro loop' ih x
  apply WP.dspec_bind (hBody x.1 x.2)
  intro r hr
  cases r with
  | cont x' => exact WP.dspec_mono (ih ⟨x', hr.1⟩) hr.2
  | done y => simpa using hr

/-! ## `SampleInBall`'s loop, step by step -/

section ball

variable (τ : ℕ) (hb : Array Bool)

theorem ballLoop_done (c : IPoly) (i : ℕ) (hi : 256 ≤ i) (l : List Byte) : ballLoop τ hb c i l = some c := by
  cases l <;> simp [ballLoop, show i ≥ n by simp only [n]; omega]

theorem ballLoop_nil (c : IPoly) (i : ℕ) (hi : i < 256) : ballLoop τ hb c i [] = none := by
  simp [ballLoop, show ¬ i ≥ n by simp only [n]; omega]

theorem ballLoop_skip (c : IPoly) (i : ℕ) (j : Byte) (l : List Byte) (hi : i < 256) (hj : i < j.toNat) :
    ballLoop τ hb c i (j :: l) = ballLoop τ hb c i l := by
  rw [ballLoop, ite_eq_right (by simp only [n]; omega), ite_eq_left hj]

theorem ballLoop_take (c : IPoly) (i : ℕ) (j : Byte) (l : List Byte) (hi : i < 256) (hj : j.toNat ≤ i) :
    ballLoop τ hb c i (j :: l) = ballLoop τ hb ((c.set! i c[j.toNat]!).set! j.toNat
      (if hb.getD (i + τ - 256) false then -1 else 1)) (i + 1) l := by
  rw [ballLoop, ite_eq_right (by simp only [n]; omega), ite_eq_right (by omega)]

/-- A loop that finishes before index 256 has a byte left to read. -/
theorem lt_of_ballLoop (c x : IPoly) (i : ℕ) (hi : i < 256) (l : List Byte) (t : ℕ)
    (h : ballLoop τ hb c i (l.drop t) = some x) : t < l.length := by
  by_contra hc
  rw [List.drop_eq_nil_of_le (by omega), ballLoop_nil τ hb c i hi] at h
  cases h

end ball

theorem drop_cons {α : Type} [Inhabited α] (l : List α) (t : ℕ) (ht : t < l.length) :
    l.drop t = l[t]! :: l.drop (t + 1) := by
  rw [List.drop_eq_getElem_cons ht, getElem!_pos l t ht]

theorem length_sponge (R : ℕ) (d : Byte) (M : List Byte) (k : ℕ) : (sponge R d M k).length = k := by
  unfold sponge
  exact length_squeeze _ _ _

/-- Byte `t` of the output, read on its own, is byte `t` of any longer output. -/
theorem sponge_drop_one (R : ℕ) (d : Byte) (M : List Byte) (t k : ℕ) (ht : t < k) :
    (sponge R d M (t + 1)).drop t = [(sponge R d M k)[t]!] := by
  unfold sponge
  rw [← squeeze_take R (t + 1) k _ (by omega), List.drop_take, show t + 1 - t = 1 by omega,
    drop_cons _ t (by rw [length_squeeze]; omega)]
  rfl

/-- The 1-byte array `back s` holds `s`'s byte. -/
theorem from_slice_one (a : Std.Array U8 1#usize) (s : Slice U8) (hs : s.length = 1) :
    (a.from_slice s).val[0]! = s.val[0]! := by
  rw [Std.Array.from_slice_val a s hs]

/-- `sample_in_ball`'s inner loop reads bytes until one is at most `i`, as
`SampleInBall` rejects each above it. -/
theorem inner_spec (h : RunsSha3) (M : List Byte) (bound τ : ℕ) (hb : Array Bool) (cs cfinal : IPoly)
    (i : Usize) (hi : i.val < 256) (xof : mid.sha3.Shake 136#usize) (j : Std.Array U8 1#usize) (t : ℕ)
    (hx : Reading xof M t) (ht1 : 1 ≤ t) (htb : t ≤ bound)
    (hj : (j.val[0]!).bv = (sponge 136 shakePad M bound)[t - 1]!)
    (hl : ballLoop τ hb cs i.val ((sponge 136 shakePad M bound).drop (t - 1)) = some cfinal) :
    mid.mldsa.sample_in_ball_loop0_loop0 xof i j ⦃ r => ∃ t', Reading r.1 M t' ∧ t ≤ t' ∧ t' ≤ bound ∧
      (r.2.val[0]!).val ≤ i.val ∧
      ballLoop τ hb cs i.val ((r.2.val[0]!).bv :: (sponge 136 shakePad M bound).drop t') = some cfinal ⦄ := by
  have hlen := length_sponge 136 shakePad M bound
  unfold mid.mldsa.sample_in_ball_loop0_loop0
  refine loop_ghost (fun t' (x : mid.sha3.Shake 136#usize × Std.Array U8 1#usize) => Reading x.1 M t' ∧
      t ≤ t' ∧ 1 ≤ t' ∧ t' ≤ bound ∧ (x.2.val[0]!).bv = (sponge 136 shakePad M bound)[t' - 1]! ∧
      ballLoop τ hb cs i.val ((sponge 136 shakePad M bound).drop (t' - 1)) = some cfinal) _ _ bound ?_ t
    (xof, j) ⟨hx, le_rfl, ht1, htb, hj, hl⟩
  rintro t' ⟨x, j'⟩ ⟨hx', htt, ht1', htb', hj', hl'⟩
  simp only at hx' hj' hl'
  have hlt := lt_of_ballLoop τ hb cs cfinal i.val hi _ _ hl'
  rw [drop_cons _ _ hlt, ← hj'] at hl'
  unfold mid.mldsa.sample_in_ball_loop0_loop0.body
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  have hv : (core.convert.num.FromUsizeU8.from i1).val = (j'.val[0]!).val := by
    rw [core.convert.num.FromUsizeU8.from_val_eq, hi1, getElem!_pos j'.val 0 (by simp)]
  split_ifs with hgt
  · have hgt' : i.val < (j'.val[0]!).val := by
      have : i.val < (core.convert.num.FromUsizeU8.from i1).val := hgt
      omega
    rw [ballLoop_skip τ hb cs i.val _ _ hi hgt', show t' - 1 + 1 = t' by omega] at hl'
    have hlt2 := lt_of_ballLoop τ hb cs cfinal i.val hi _ _ hl'
    simp only [Std.Array.to_slice_mut]
    step with shake_read_spec h (by decide) x M t' hx' j'.to_slice as ⟨x1, s1, hs1l, hs1, hx1⟩
    have hsl : j'.to_slice.length = 1 := by
      show j'.to_slice.val.length = 1
      rw [Std.Array.val_to_slice]; simp
    refine ⟨t' + 1, by rw [hsl] at hx1; exact hx1, by omega, by omega, by omega, ?_, ?_, by omega⟩
    · rw [from_slice_one _ _ (by rw [hs1l, hsl]), show t' + 1 - 1 = t' by omega]
      rw [hsl, sponge_drop_one 136 shakePad M t' bound (by rw [hlen] at hlt2; exact hlt2)] at hs1
      have hl1 : s1.val.length = 1 := by
        have : s1.length = 1 := by rw [hs1l, hsl]
        exact this
      have e0 : (bv s1.val)[0]! = (s1.val[0]!).bv := by
        rw [getElem!_pos _ 0 (by simp [bv]; omega), getElem!_pos s1.val 0 (by omega)]
        simp [bv]
      rw [← e0, hs1]
      rfl
    · simpa using hl'
  · simp only [WP.spec_ok]
    have hle : (j'.val[0]!).val ≤ i.val := by
      have : ¬ i.val < (core.convert.num.FromUsizeU8.from i1).val := hgt
      omega
    exact ⟨t', hx', htt, htb', hle, by rw [show t' - 1 + 1 = t' by omega] at hl'; exact hl'⟩

theorem vec_set!_getElem! (v : IPoly) (i k : ℕ) (x : ℤ) (_hi : i < 256) (hk : k < 256) :
    (v.set! i x)[k]! = if i = k then x else v[k]! := by
  rw [getElem!_pos _ k hk, getElem!_pos v k hk]
  simp only [Vector.set!, Vector.getElem_mk]
  split_ifs <;> simp_all

/-- `sample_in_ball`'s outer loop: each index from `256 - τ` on takes the next
byte at most it, as `SampleInBall`'s loop does, and the next sign bit. -/
theorem outer_spec (h : RunsSha3) (M : List Byte) (bound τ : ℕ) (hτ : τ ≤ 256) (L : ℕ) (cfinal : IPoly)
    (hb : Array Bool) (hhb : ∀ k, hb.getD k false = L.testBit k)
    (iter : core.ops.range.Range Usize) (xof : mid.sha3.Shake 136#usize) (signs : U64)
    (c : low.generic.mldsa_poly.MldsaPoly) (t : ℕ) (cs : IPoly)
    (he : iter.end.val = 256) (hs : iter.start.val = 256 - τ)
    (hx : Reading xof M t) (ht1 : 1 ≤ t) (htb : t ≤ bound) (hsg : signs.val = L)
    (hc : ∀ k < 256, (c.val[k]!).val = cs[k]!)
    (hl : ballLoop τ hb cs (256 - τ) ((sponge 136 shakePad M bound).drop t) = some cfinal) :
    mid.mldsa.sample_in_ball_loop0 iter xof signs c ⦃ r => ∀ k < 256, (r.val[k]!).val = cfinal[k]! ⦄ := by
  have hlen := length_sponge 136 shakePad M bound
  unfold mid.mldsa.sample_in_ball_loop0
  apply range_loop' (σ := mid.sha3.Shake 136#usize × U64 × low.generic.mldsa_poly.MldsaPoly) 256
    (fun i s => 256 - τ ≤ i ∧ ∃ t cs, Reading s.1 M t ∧ 1 ≤ t ∧ t ≤ bound ∧
      s.2.1.val = L / 2 ^ (i - (256 - τ)) ∧ (∀ k < 256, (s.2.2.val[k]!).val = cs[k]!) ∧
      ballLoop τ hb cs i ((sponge 136 shakePad M bound).drop t) = some cfinal) _
    (fun x => mid.mldsa.sample_in_ball_loop0.body x.1 x.2.1 x.2.2.1 x.2.2.2) _ iter (xof, signs, c) he
    (by omega) ⟨by omega, t, cs, hx, ht1, htb, by rw [hs, hsg]; simp, hc, by rw [hs]; exact hl⟩
  rintro it ⟨x, sg, c'⟩ he' hs' ⟨hi0, t', cs', hx', ht1', htb', hsg', hc', hl'⟩
  simp only at hx' hsg' hc' hl'
  unfold mid.mldsa.sample_in_ball_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < 256 := by omega
    have hlt2 := lt_of_ballLoop τ hb cs' cfinal it.start.val hi _ _ hl'
    rw [hlen] at hlt2
    simp only [lift, bind_ok, Std.Array.to_slice_mut]
    set A : Std.Array U8 1#usize := Array.make 1#usize [0#u8] (by simp) with hA
    step with shake_read_spec h (by decide) x M t' hx' _ as ⟨x1, s1, hs1l, hs1, hx1⟩
    have h1 : A.to_slice.length = 1 := rfl
    rw [h1] at hs1l hs1 hx1
    have hsl : s1.length = 1 := hs1l
    rw [sponge_drop_one 136 shakePad M t' bound hlt2] at hs1
    have hl1 : s1.val.length = 1 := hsl
    have e0 : (bv s1.val)[0]! = (s1.val[0]!).bv := by
      rw [getElem!_pos _ 0 (by simp [bv]; omega), getElem!_pos s1.val 0 (by omega)]
      simp [bv]
    have e1 : (s1.val[0]!).bv = (sponge 136 shakePad M bound)[t']! := by
      rw [← e0, hs1]
      rfl
    have hj : (A.from_slice s1).val[0]!.bv =
        (sponge 136 shakePad M bound)[t' + 1 - 1]! := by
      rw [from_slice_one _ _ hsl, show t' + 1 - 1 = t' by omega]
      exact e1
    step with inner_spec h M bound τ hb cs' cfinal it.start hi x1
      (A.from_slice s1) (t' + 1) hx1
      (by omega) (by omega) hj (by simpa using hl') as ⟨x2, j1, t'', hx2, ht2, htb2, hjle, hl2⟩
    step as ⟨i1, i1_post⟩
    have e2 : i1.val = (j1.val[0]!).val := by
      rw [i1_post, getElem!_pos j1.val 0 (by simp)]
    have hfi := core.convert.num.FromUsizeU8.from_val_eq i1
    step as ⟨i2, i2_post⟩
    step as ⟨a, a_post⟩
    have hand : (sg &&& 1#u64).val = sg.val % 2 := by
      rw [UScalar.val_and]
      exact Nat.and_one_is_mod _
    have hcv : (UScalar.hcast IScalarTy.I32 (sg &&& 1#u64)).val = ((sg.val % 2 : ℕ) : ℤ) := by
      rw [UScalar.hcast_val_eq, hand, show IScalarTy.I32.numBits = 32 from rfl]
      have : sg.val % 2 < 2 := Nat.mod_lt _ (by omega)
      apply Int.bmod_eq_of_le <;> push_cast <;> omega
    step as ⟨i5, i5_post⟩
    step as ⟨i6, i6_post⟩
    step as ⟨a1, a1_post⟩
    step as ⟨signs1, hsig1, hsig2⟩
    have hjv : (j1.val[0]!).bv.toNat = (j1.val[0]!).val := rfl
    have hj8 : (j1.val[0]!).val < 256 := (j1.val[0]!).hBounds
    rw [ballLoop_take τ hb cs' it.start.val _ _ hi (by rw [hjv]; exact hjle), hjv] at hl2
    refine ⟨by rw [he1]; exact he', hst, hi, by omega, t'', _, hx2, by omega, htb2, ?_, ?_, by rw [hst]; exact hl2⟩
    · rw [hsig1, hsg', Nat.shiftRight_eq_div_pow, pow_one, hst,
        show it.start.val + 1 - (256 - τ) = (it.start.val - (256 - τ)) + 1 by omega, pow_succ,
        Nat.div_div_eq_div_mul]
    · intro k hk
      have hl256 : c'.val.length = 256 := by simp
      have hal : (c'.val.set it.start.val i2).length = 256 := by simp
      rw [a1_post, Std.Array.set_val_eq, a_post, Std.Array.set_val_eq, hfi, e2,
        list_set_getElem! _ _ _ (by rw [hal]; omega), list_set_getElem! _ _ _ (by rw [hl256]; omega),
        vec_set!_getElem! _ _ _ _ hj8 hk, vec_set!_getElem! _ _ _ _ hi hk]
      have hbit : hb.getD (it.start.val + τ - 256) false = decide (sg.val % 2 = 1) := by
        rw [hhb, show it.start.val + τ - 256 = it.start.val - (256 - τ) by omega, Nat.testBit_eq_decide_div_mod_eq, ← hsg']
      rw [hbit]
      split_ifs with h1 h2 h3
      · simp only [decide_eq_true_eq] at h2
        rw [i6_post, i5_post, hcv, h2]
        rfl
      · simp only [decide_eq_true_eq] at h2
        rw [i6_post, i5_post, hcv, show sg.val % 2 = 0 by omega]
        rfl
      · rw [i2_post, ← getElem!_pos c'.val _ (by omega), hfi, e2]
        exact hc' _ hj8
      · exact hc' k hk
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = 256 := by omega
    rw [this, ballLoop_done τ hb cs' 256 le_rfl] at hl'
    cases hl'
    exact hc'

/-- `u64::from_le_bytes` reads its bytes as a little-endian number. -/
theorem val_of_fromLEBytes64 (a : List U8) (i : U64) {h}
    (hi : i.bv = (BitVec.fromLEBytes (a.map U8.bv)).cast h) : i.val = leNat a := by
  show i.bv.toNat = _
  rw [hi, BitVec.toNat_cast, toNat_fromLEBytes]
  simp [leNat, List.map_map, Function.comp_def]

theorem zero_val (k : ℕ) (hk : k < 256) :
    (low.generic.mldsa_poly.MldsaPoly.ZERO.val[k]!).val = (Vector.replicate n (0 : ℤ))[k]! := by
  unfold low.generic.mldsa_poly.MldsaPoly.ZERO
  rw [Std.Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; exact hk),
    List.getElem_replicate, getElem!_pos _ k (by simp only [n]; omega)]
  simp

/-- `sample_in_ball` is `SampleInBall(c̃)` (Algorithm 29), for any bound on the
SHAKE256 output within which `SampleInBall` finishes. -/
theorem sample_in_ball_spec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (TAU : Usize) (hT : P.TAU = ok TAU) (hTv : TAU.val ≤ 256) (ct : Slice U8) (bound : ℕ) (c : IPoly)
    (hc : sampleInBall TAU.val bound (bv ct.val) = some c) :
    mid.mldsa.sample_in_ball P ct ⦃ r => ∀ k < 256, (r.val[k]!).val = c[k]! ⦄ := by
  unfold sampleInBall H at hc
  rw [vgSha3.shake256_eq_vg] at hc
  simp only [shake256] at hc
  have hlen := length_sponge 136 shakePad (bv ct.val) bound
  simp only [hlen] at hc
  by_cases h8 : bound < 8
  · simp only [h8, ite_true] at hc
    cases hc
  simp only [h8, ite_false] at hc
  unfold mid.mldsa.sample_in_ball
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step with sponge_absorb_spec h (by decide) sp [] hsp ct as ⟨sp1, hsp1⟩
  rw [List.nil_append] at hsp1
  step with shake_new_spec (by decide) sp1 _ hsp1 as ⟨xof, hxof⟩
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  step with shake_read_spec h (by decide) xof _ 0 hxof _ as ⟨xof1, s1, hs1l, hs1, hxof1⟩
  have h8l : (Array.repeat 8#usize 0#u8).to_slice.length = 8 := rfl
  rw [h8l] at hs1l hxof1 hs1
  rw [Nat.zero_add] at hxof1 hs1
  rw [List.drop_zero] at hs1
  have hs8 : s1.val.length = 8 := hs1l
  have hsig : (core.num.U64.from_le_bytes ((Array.repeat 8#usize 0#u8).from_slice s1)).val = leNat s1.val := by
    have hstep := core.num.U64.from_le_bytes.step_spec ((Array.repeat 8#usize 0#u8).from_slice s1)
    simp only [lift, WP.spec_ok] at hstep
    rw [val_of_fromLEBytes64 _ _ hstep, Std.Array.from_slice_val _ _ hs8]
  have htake : sponge 136 shakePad (bv ct.val) 8 = (sponge 136 shakePad (bv ct.val) bound).take 8 := by
    unfold sponge
    rw [squeeze_take _ _ _ _ (by omega)]
  simp only [hT, bind_ok, mid.mldsa.N]
  step as ⟨i1, hi1⟩
  apply outer_spec h (bv ct.val) bound TAU.val hTv (leNat s1.val) c _ _ { start := i1, «end» := 256#usize }
    xof1 _ _ 8 (Vector.replicate n 0) rfl (by omega)
    hxof1 (by omega) (by omega) hsig zero_val hc
  intro k
  rw [← htake, ← hs1, bytesToBits_getD]
  exact bitOf_bv _ _

/-! ## What `sample_in_ball` returns, without termination -/

/-- Byte `t` of the output is the same in any output longer than `t`. -/
theorem sponge_get (R : ℕ) (d : Byte) (M : List Byte) (t a b : ℕ) (ha : t < a) (hb : t < b) :
    (sponge R d M a)[t]! = (sponge R d M b)[t]! := by
  have h1 := sponge_drop_one R d M t a ha
  rw [sponge_drop_one R d M t b hb] at h1
  simpa using h1.symm

/-- If `sample_in_ball`'s inner loop returns, the bytes it read from `t - 1`
up to the one it stops at are those `SampleInBall` skips at index `i`. -/
theorem inner_dspec (h : RunsSha3) (M : List Byte) (τ : ℕ) (hb : Array Bool) (cs : IPoly)
    (i : Usize) (hi : i.val < 256) (xof : mid.sha3.Shake 136#usize) (j : Std.Array U8 1#usize) (t : ℕ)
    (hx : Reading xof M t) (ht1 : 1 ≤ t) (hj : (j.val[0]!).bv = (sponge 136 shakePad M t)[t - 1]!) :
    mid.mldsa.sample_in_ball_loop0_loop0 xof i j ⦃ r => ∃ t', Reading r.1 M t' ∧ t ≤ t' ∧
      (r.2.val[0]!).val ≤ i.val ∧ (r.2.val[0]!).bv = (sponge 136 shakePad M t')[t' - 1]! ∧
      ∀ K, t' ≤ K → ballLoop τ hb cs i.val ((sponge 136 shakePad M K).drop (t - 1)) =
        ballLoop τ hb cs i.val ((sponge 136 shakePad M K).drop (t' - 1)) ⦄div := by
  unfold mid.mldsa.sample_in_ball_loop0_loop0
  refine loop_dspec (fun (x : mid.sha3.Shake 136#usize × Std.Array U8 1#usize) => ∃ t', Reading x.1 M t' ∧
      t ≤ t' ∧ 1 ≤ t' ∧ (x.2.val[0]!).bv = (sponge 136 shakePad M t')[t' - 1]! ∧
      ∀ K, t' ≤ K → ballLoop τ hb cs i.val ((sponge 136 shakePad M K).drop (t - 1)) =
        ballLoop τ hb cs i.val ((sponge 136 shakePad M K).drop (t' - 1))) _ _ ?_ (xof, j)
    ⟨t, hx, le_rfl, ht1, hj, fun _ _ => rfl⟩
  rintro ⟨x, j'⟩ ⟨t', hx', htt, ht1', hj', hl'⟩
  simp only at hx' hj' hl'
  unfold mid.mldsa.sample_in_ball_loop0_loop0.body
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok]
  have hv : (core.convert.num.FromUsizeU8.from i1).val = (j'.val[0]!).val := by
    rw [core.convert.num.FromUsizeU8.from_val_eq, hi1, getElem!_pos j'.val 0 (by simp)]
  split_ifs with hgt
  · have hgt' : i.val < (j'.val[0]!).val := by
      have : i.val < (core.convert.num.FromUsizeU8.from i1).val := hgt
      omega
    simp only [Std.Array.to_slice_mut]
    step with shake_read_spec h (by decide) x M t' hx' j'.to_slice as ⟨x1, s1, hs1l, hs1, hx1⟩
    have hsl : j'.to_slice.length = 1 := by
      show j'.to_slice.val.length = 1
      rw [Std.Array.val_to_slice]; simp
    refine (WP.dspec_ok _).mpr ⟨t' + 1, by rw [hsl] at hx1; exact hx1, by omega, by omega, ?_, ?_⟩
    · rw [from_slice_one _ _ (by rw [hs1l, hsl]), show t' + 1 - 1 = t' by omega]
      rw [hsl, sponge_drop_one 136 shakePad M t' (t' + 1) (by omega)] at hs1
      have hl1 : s1.val.length = 1 := by
        have : s1.length = 1 := by rw [hs1l, hsl]
        exact this
      have e0 : (bv s1.val)[0]! = (s1.val[0]!).bv := by
        rw [getElem!_pos _ 0 (by simp [bv]; omega), getElem!_pos s1.val 0 (by omega)]
        simp [bv]
      rw [← e0, hs1]
      rfl
    · intro K hK
      have hjK : i.val < ((sponge 136 shakePad M K)[t' - 1]!).toNat := by
        rw [sponge_get 136 shakePad M (t' - 1) K t' (by omega) (by omega), ← hj']
        exact hgt'
      rw [hl' K (by omega), drop_cons _ _ (by rw [length_sponge]; omega),
        ballLoop_skip τ hb cs i.val _ _ hi hjK, show t' - 1 + 1 = t' + 1 - 1 by omega]
  · simp only [WP.dspec_ok]
    have hle : (j'.val[0]!).val ≤ i.val := by
      have : ¬ i.val < (core.convert.num.FromUsizeU8.from i1).val := hgt
      omega
    exact ⟨t', hx', htt, hle, hj', hl'⟩


/-- If `sample_in_ball`'s outer loop returns, `SampleInBall`'s loop finishes
on the bytes it read, with the polynomial it returns. -/
theorem outer_dspec (h : RunsSha3) (M : List Byte) (τ : ℕ) (hτ : τ ≤ 256) (L : ℕ)
    (hb : Array Bool) (hhb : ∀ k, hb.getD k false = L.testBit k) (cs0 : IPoly)
    (iter : core.ops.range.Range Usize) (xof : mid.sha3.Shake 136#usize) (signs : U64)
    (c : low.generic.mldsa_poly.MldsaPoly) (t : ℕ)
    (he : iter.end.val = 256) (hs : iter.start.val = 256 - τ)
    (hx : Reading xof M t) (hsg : signs.val = L) (hc : ∀ k < 256, (c.val[k]!).val = cs0[k]!) :
    mid.mldsa.sample_in_ball_loop0 iter xof signs c ⦃ r => ∃ K cfinal, t ≤ K ∧
      ballLoop τ hb cs0 (256 - τ) ((sponge 136 shakePad M K).drop t) = some cfinal ∧
      ∀ k < 256, (r.val[k]!).val = cfinal[k]! ⦄div := by
  unfold mid.mldsa.sample_in_ball_loop0
  apply range_loop_dspec (σ := mid.sha3.Shake 136#usize × U64 × low.generic.mldsa_poly.MldsaPoly) 256
    (fun i s => 256 - τ ≤ i ∧ ∃ t' cs, Reading s.1 M t' ∧ t ≤ t' ∧
      s.2.1.val = L / 2 ^ (i - (256 - τ)) ∧ (∀ k < 256, (s.2.2.val[k]!).val = cs[k]!) ∧
      ∀ K, t' ≤ K → ballLoop τ hb cs0 (256 - τ) ((sponge 136 shakePad M K).drop t) =
        ballLoop τ hb cs i ((sponge 136 shakePad M K).drop t')) _
    (fun x => mid.mldsa.sample_in_ball_loop0.body x.1 x.2.1 x.2.2.1 x.2.2.2) _ iter (xof, signs, c) he
    (by omega) ⟨by omega, t, cs0, hx, le_rfl, by rw [hs, hsg]; simp, hc, fun K _ => by rw [hs]⟩
  rintro it ⟨x, sg, c'⟩ he' hs' ⟨hi0, t', cs', hx', htt, hsg', hc', hl'⟩
  simp only at hx' hsg' hc' hl'
  unfold mid.mldsa.sample_in_ball_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < 256 := by omega
    simp only [lift, bind_ok, Std.Array.to_slice_mut]
    set A : Std.Array U8 1#usize := Array.make 1#usize [0#u8] (by simp) with hA
    step with shake_read_spec h (by decide) x M t' hx' _ as ⟨x1, s1, hs1l, hs1, hx1⟩
    have h1 : A.to_slice.length = 1 := rfl
    rw [h1] at hs1l hs1 hx1
    have hsl : s1.length = 1 := hs1l
    rw [sponge_drop_one 136 shakePad M t' (t' + 1) (by omega)] at hs1
    have hl1 : s1.val.length = 1 := hsl
    have e0 : (bv s1.val)[0]! = (s1.val[0]!).bv := by
      rw [getElem!_pos _ 0 (by simp [bv]; omega), getElem!_pos s1.val 0 (by omega)]
      simp [bv]
    have hj : (A.from_slice s1).val[0]!.bv = (sponge 136 shakePad M (t' + 1))[t' + 1 - 1]! := by
      rw [from_slice_one _ _ hsl, show t' + 1 - 1 = t' by omega, ← e0, hs1]
      rfl
    step with inner_dspec h M τ hb cs' it.start hi x1 (A.from_slice s1) (t' + 1) hx1 (by omega) hj
      as ⟨x2, j1, t'', hx2, ht2, hjle, hj1, hl2⟩
    step as ⟨i1, i1_post⟩
    have e2 : i1.val = (j1.val[0]!).val := by
      rw [i1_post, getElem!_pos j1.val 0 (by simp)]
    have hfi := core.convert.num.FromUsizeU8.from_val_eq i1
    step as ⟨i2, i2_post⟩
    step as ⟨a, a_post⟩
    have hand : (sg &&& 1#u64).val = sg.val % 2 := by
      rw [UScalar.val_and]
      exact Nat.and_one_is_mod _
    have hcv : (UScalar.hcast IScalarTy.I32 (sg &&& 1#u64)).val = ((sg.val % 2 : ℕ) : ℤ) := by
      rw [UScalar.hcast_val_eq, hand, show IScalarTy.I32.numBits = 32 from rfl]
      have : sg.val % 2 < 2 := Nat.mod_lt _ (by omega)
      apply Int.bmod_eq_of_le <;> push_cast <;> omega
    step as ⟨i5, i5_post⟩
    step as ⟨i6, i6_post⟩
    step as ⟨a1, a1_post⟩
    step as ⟨signs1, hsig1, hsig2⟩
    have hjv : (j1.val[0]!).bv.toNat = (j1.val[0]!).val := rfl
    have hj8 : (j1.val[0]!).val < 256 := (j1.val[0]!).hBounds
    refine (WP.dspec_ok _).mpr ⟨by rw [he1]; exact he', hst, hi, by simp only [hst]; omega, t'',
      (cs'.set! it.start.val cs'[(j1.val[0]!).val]!).set! (j1.val[0]!).val
        (if hb.getD (it.start.val + τ - 256) false then -1 else 1), hx2, by omega, ?_, ?_, fun K hK => ?_⟩
    · rw [hsig1, hsg', Nat.shiftRight_eq_div_pow, pow_one, hst,
        show it.start.val + 1 - (256 - τ) = (it.start.val - (256 - τ)) + 1 by omega, pow_succ,
        Nat.div_div_eq_div_mul]
    · intro k hk
      have hl256 : c'.val.length = 256 := by simp
      have hal : (c'.val.set it.start.val i2).length = 256 := by simp
      rw [a1_post, Std.Array.set_val_eq, a_post, Std.Array.set_val_eq, hfi, e2,
        list_set_getElem! _ _ _ (by rw [hal]; omega), list_set_getElem! _ _ _ (by rw [hl256]; omega),
        vec_set!_getElem! _ _ _ _ hj8 hk, vec_set!_getElem! _ _ _ _ hi hk]
      have hbit : hb.getD (it.start.val + τ - 256) false = decide (sg.val % 2 = 1) := by
        rw [hhb, show it.start.val + τ - 256 = it.start.val - (256 - τ) by omega, Nat.testBit_eq_decide_div_mod_eq, ← hsg']
      rw [hbit]
      split_ifs with h1 h2 h3
      · simp only [decide_eq_true_eq] at h2
        rw [i6_post, i5_post, hcv, h2]
        rfl
      · simp only [decide_eq_true_eq] at h2
        rw [i6_post, i5_post, hcv, show sg.val % 2 = 0 by omega]
        rfl
      · rw [i2_post, ← getElem!_pos c'.val _ (by omega), hfi, e2]
        exact hc' _ hj8
      · exact hc' k hk
    · have hjK : ((sponge 136 shakePad M K)[t'' - 1]!).toNat ≤ it.start.val := by
        rw [sponge_get 136 shakePad M (t'' - 1) K t'' (by omega) (by omega), ← hj1, hjv]
        exact hjle
      rw [hl' K (by omega), show t' = t' + 1 - 1 by omega, hl2 K hK,
        drop_cons _ _ (by rw [length_sponge]; omega), ballLoop_take τ hb cs' it.start.val _ _ hi hjK,
        show t'' - 1 + 1 = t'' by omega, hst,
        sponge_get 136 shakePad M (t'' - 1) K t'' (by omega) (by omega), ← hj1, hjv]
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.dspec_ok]
    have hend : it.start.val = 256 := by omega
    refine ⟨t', cs', htt, ?_, hc'⟩
    rw [hl' t' le_rfl, hend, ballLoop_done τ hb cs' 256 le_rfl]

/-- If `sample_in_ball` returns, `SampleInBall(c̃)` finishes within some bound on
the SHAKE256 output, with the polynomial it returns. -/
theorem sample_in_ball_dspec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (TAU : Usize) (hT : P.TAU = ok TAU) (hTv : TAU.val ≤ 256) (ct : Slice U8) :
    mid.mldsa.sample_in_ball P ct ⦃ r => ∃ bound c, sampleInBall TAU.val bound (bv ct.val) = some c ∧
      ∀ k < 256, (r.val[k]!).val = c[k]! ⦄div := by
  unfold mid.mldsa.sample_in_ball
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step with sponge_absorb_spec h (by decide) sp [] hsp ct as ⟨sp1, hsp1⟩
  rw [List.nil_append] at hsp1
  step with shake_new_spec (by decide) sp1 _ hsp1 as ⟨xof, hxof⟩
  simp only [lift, bind_ok, Std.Array.to_slice_mut]
  step with shake_read_spec h (by decide) xof _ 0 hxof _ as ⟨xof1, s1, hs1l, hs1, hxof1⟩
  have h8l : (Array.repeat 8#usize 0#u8).to_slice.length = 8 := rfl
  rw [h8l] at hs1l hxof1 hs1
  rw [Nat.zero_add] at hxof1 hs1
  rw [List.drop_zero] at hs1
  have hs8 : s1.val.length = 8 := hs1l
  have hsig : (core.num.U64.from_le_bytes ((Array.repeat 8#usize 0#u8).from_slice s1)).val = leNat s1.val := by
    have hstep := core.num.U64.from_le_bytes.step_spec ((Array.repeat 8#usize 0#u8).from_slice s1)
    simp only [lift, WP.spec_ok] at hstep
    rw [val_of_fromLEBytes64 _ _ hstep, Std.Array.from_slice_val _ _ hs8]
  simp only [hT, bind_ok, mid.mldsa.N]
  step as ⟨i1, hi1⟩
  apply WP.dspec_mono (outer_dspec h (bv ct.val) TAU.val hTv (leNat s1.val)
    (bytesToBits (sponge 136 shakePad (bv ct.val) 8)) (fun k => by rw [← hs1, bytesToBits_getD]; exact bitOf_bv _ _)
    (Vector.replicate n 0) { start := i1, «end» := 256#usize } xof1 _ _ 8 rfl (by omega) hxof1 hsig zero_val)
  rintro r ⟨K, cf, hK, hl, hr⟩
  refine ⟨K, cf, ?_, hr⟩
  unfold sampleInBall H
  rw [vgSha3.shake256_eq_vg]
  simp only [shake256]
  have htake : (sponge 136 shakePad (bv ct.val) K).take 8 = sponge 136 shakePad (bv ct.val) 8 := by
    unfold sponge
    rw [squeeze_take _ _ _ _ hK]
  have hlen := length_sponge 136 shakePad (bv ct.val) K
  simp only [hlen, show ¬ K < 8 by omega, ↓reduceIte, htake]
  exact hl

end MlDsaBall

end rind.x86_64
