module
public import Rind.X86_64.KeccakDispatch
public import Rind.X86_64.Sha3
public import Rind.SliceInhabited
import Rind.Bytes
@[expose] public section

/-! SLH-DSA's multi-way SHAKE256. Aeneas translates the batch eligibility
test, dispatch, both batch adapters and the four-state fallback. This proves
the fallback, the contract the adapters' kernels meet, and how the in-place
adapters' views of the outputs write back. -/

open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64.SlhDsaShake

/-- A SHAKE256 kernel of `L` lanes of `P` parts: it hashes the lanes to 32
bytes each and returns whether the CPU has it. -/
abbrev KernelFn (L P : Usize) : Type :=
  Std.Array (Std.Array (Slice U8) P) L →
    Std.Array (Std.Array U8 32#usize) L → Result (Bool × Std.Array (Std.Array U8 32#usize) L)

theorem shake_rate : mid.sha3.SHAKE_256_R_BYTES ⦃ r => r = 136#usize ⦄ := by
  unfold mid.sha3.SHAKE_256_R_BYTES
  step*

/-! ### Four states -/

theorem sbl_states4 (a r : Std.Array (Std.Array U64 25#usize) 4#usize) (N : Nat)
    (h : (states r).take N = ((states a).take N).map (keccak 24)) (j : Nat) (hj : j < N)
    (hj4 : j < 4) : sbl (r.val[j]!).val = keccakF (sbl (a.val[j]!).val) := by
  apply keccakF_sbl
  have := congrArg (·[j]?) h
  simp only [List.getElem?_take, List.getElem?_map, ite_eq_left hj, states,
    List.getElem?_eq_getElem (show j < r.val.length by simp; omega),
    List.getElem?_eq_getElem (show j < a.val.length by simp; omega), Option.map_some,
    Option.some.injEq] at this
  rw [getElem!_pos r.val j (by simp; omega), getElem!_pos a.val j (by simp; omega), this]

/-- The translated dispatch permutes the first `lanes` states. -/
theorem permute_spec (h : RunsSha3) (lanes : Usize) (hl : 1 ≤ lanes.val ∧ lanes.val ≤ 4)
    (a : Std.Array (Std.Array U64 25#usize) 4#usize) :
    mid.sha3.permute_x4 lanes a ⦃ r => ∀ j < lanes.val, sbl (r.val[j]!).val = keccakF (sbl (a.val[j]!).val) ⦄ := by
  unfold mid.sha3.permute_x4
  split
  · apply WP.spec_mono (keccak4_f1600_spec h a)
    intro r hr j hj
    exact sbl_states4 a r 4 (by rw [hr]; simp) j (by omega) (by omega)
  · apply WP.spec_mono (keccak_nof4_f1600_spec h 3#usize (by scalar_tac) a)
    intro r hr j hj
    exact sbl_states4 a r 3 hr j (by omega) (by omega)
  · apply WP.spec_mono (keccak_nof4_f1600_spec h 2#usize (by scalar_tac) a)
    intro r hr j hj
    exact sbl_states4 a r 2 hr j (by omega) (by omega)
  · apply WP.spec_mono (keccak_nof4_f1600_spec h 1#usize (by scalar_tac) a)
    intro r hr j hj
    exact sbl_states4 a r 1 hr j (by grind) (by omega)

/-- Lane `j`'s part `q`. -/
def part {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (j q : Nat) : Slice U8 :=
  (inputs.val[j]!).val[q]!

/-- `add_lanes` adds bytes `start` to `stop` of each lane's part `q` to its
state, from lane `j` on. -/
theorem addLanes_spec {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (q used start stop : Usize)
    (hq : q.val < P.val) (hss : start.val ≤ stop.val) (hu : used.val + (stop.val - start.val) ≤ 200)
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 4) (len : Usize)
    (hlen : ∀ j < inputs.length, (part inputs j q.val).val.length = len.val) (hstop : stop.val ≤ len.val) :
    ∀ (n : Nat) (j : Usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize), 4 - j.val = n →
    mid.sha3.add_lanes inputs q ⟨start, stop⟩ states used j ⦃ r => ∀ i < 4,
      sbl (r.val[i]!).val = if j.val ≤ i ∧ i < inputs.length then
        xorAt (sbl (states.val[i]!).val) used.val (bv ((part inputs i q.val).val.slice start.val stop.val))
      else sbl (states.val[i]!).val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro j states hn
    rw [mid.sha3.add_lanes]
    simp only [ite_eq_right (show ¬j < Slice.len inputs by scalar_tac)]
    simp only [WP.spec_ok]
    intro i hi
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro j states hn
    rw [mid.sha3.add_lanes]
    simp only []
    split
    · rename_i hj
      step as ⟨input, hinput⟩
      step as ⟨p, hp⟩
      have hpj : p = part inputs j.val q.val := by
        rw [part, getElem!_pos inputs.val j.val (by scalar_tac), ← hinput,
          getElem!_pos input.val q.val (by rw [input.property]; exact hq), hp]
      have hjl : j.val < inputs.length := hj
      have hpl : p.val.length = len.val := by rw [hpj]; exact hlen j.val hjl
      step as ⟨a, ha⟩
      step as ⟨p0, hp0⟩
      step
      have h0 : p0 = part inputs 0 q.val := by
        rw [part, getElem!_pos inputs.val 0 (by scalar_tac), ← ha,
          getElem!_pos a.val q.val (by rw [a.property]; exact hq), hp0]
      step with massert_spec (Slice.len p = Slice.len p0) (by
        apply UScalar.eq_of_val_eq
        rw [h0]
        exact hpl.trans (hlen 0 hl.1).symm)
      step as ⟨bytes, hbytes, hbl⟩
      step as ⟨s, back, hs, hb⟩
      step with add_bytes_spec s used bytes (by rw [hbl]; omega) as ⟨s1, hs1⟩
      step as ⟨j1, hj1⟩
      let states1 := back s1
      have hst1 : states1 = states.set j s1 := by rw [show states1 = back s1 from rfl, hb]
      apply WP.spec_mono (ih j1 states1 (by scalar_tac))
      intro r hr i hi
      rw [hr i hi]
      by_cases hij : i = j.val
      · subst hij
        have h1 : states1.val[j.val]! = s1 := by
          rw [hst1]; simp [hi]
        have h0 : states.val[j.val]! = s := by
          rw [hs, getElem!_pos states.val j.val (by scalar_tac)]
        rw [ite_eq_right (by omega), h1, hs1, h0, ite_eq_left ⟨le_refl _, hjl⟩, hbytes, hpj]
      · have h1 : states1.val[i]! = states.val[i]! := by
          rw [hst1]; simp [Ne.symm hij]
        rw [h1]
        by_cases hji : j.val ≤ i ∧ i < inputs.length
        · rw [ite_eq_left ⟨by omega, hji.2⟩, ite_eq_left hji]
        · rw [ite_eq_right (by omega), ite_eq_right hji]
    · rename_i hj
      have : inputs.length ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      intro i hi
      rw [ite_eq_right (by omega)]

/-! ### Absorbing -/

/-- XORing in a chunk that leaves the block short extends what a state has
absorbed. -/
theorem absorbed_add (R : Nat) (s s' : Std.Array U64 25#usize) (used : Nat) (m c : List Byte)
    (hm : SpongeAbsorbed R s used m) (hc : used + c.length < R)
    (hs : sbl s'.val = xorAt (sbl s.val) used c) :
    SpongeAbsorbed R s' (used + c.length) (m ++ c) := by
  obtain ⟨P0, r0, rfl, hP0, hr0, rfl, h0⟩ := hm
  refine ⟨P0, r0 ++ c, by rw [List.append_assoc], hP0, by rw [List.length_append]; omega,
    by rw [List.length_append], ?_⟩
  rw [hs, h0, ← xorAt_xorAt, Nat.zero_add]

/-- XORing in a chunk that fills the block, then Keccak-f, absorbs the block. -/
theorem absorbed_full (R : Nat) (hR : 0 < R) (s s' s'' : Std.Array U64 25#usize) (used : Nat)
    (m c : List Byte) (hm : SpongeAbsorbed R s used m) (hc : used + c.length = R)
    (hs : sbl s'.val = xorAt (sbl s.val) used c) (hs'' : sbl s''.val = keccakF (sbl s'.val)) :
    SpongeAbsorbed R s'' 0 (m ++ c) := by
  obtain ⟨P0, r0, rfl, hP0, hr0, rfl, h0⟩ := hm
  have hblk : (r0 ++ c).length = R := by rw [List.length_append]; exact hc
  refine ⟨P0 ++ (r0 ++ c), [], by simp, ?_, by simpa using hR, rfl, ?_⟩
  · rw [List.length_append, hblk, Nat.add_mod, hP0, Nat.mod_self]; simp
  · rw [hs'', hs, h0, xorAt_xorAt' _ 0 _ _ _ (fun _ => by simp), xorAt_nil,
      absorb_append_block R hR _ _ _ hP0 hblk]

theorem take_append_slice {α : Type} (l : List α) (a b : Nat) (h : a ≤ b) :
    l.take a ++ l.slice a b = l.take b := by
  rw [List.slice, ← List.take_add, Nat.add_sub_cancel' h]

/-- Lane `j`'s first `q` parts, in turn. -/
def laneMsg {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (j q : Nat) : List Byte :=
  (((inputs.val[j]!).val.take q).map fun s => bv s.val).flatten

theorem laneMsg_zero {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (j : Nat) :
    laneMsg inputs j 0 = [] := by
  simp [laneMsg]

theorem laneMsg_succ {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (j k : Nat)
    (hk : k < P.val) : laneMsg inputs j (k + 1) = laneMsg inputs j k ++ bv (part inputs j k).val := by
  have hl : k < (inputs.val[j]!).val.length := by rw [(inputs.val[j]!).property]; exact hk
  simp only [laneMsg, part, List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some,
    List.map_append, List.flatten_append, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  rw [getElem!_pos (inputs.val[j]!).val k hl]

/-- `absorb_part` absorbs the rest of each lane's part `q`, from byte `start`,
`len` bytes long in every lane. -/
theorem absorbPart_spec (h : RunsSha3) {P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (q len : Usize) (hq : q.val < P.val) (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 4)
    (hlen : ∀ j < inputs.length, (part inputs j q.val).val.length = len.val) (m : Nat → List Byte) :
    ∀ (n : Nat) (states : Std.Array (Std.Array U64 25#usize) 4#usize) (used start : Usize),
    len.val - start.val ≤ n → start.val ≤ len.val → used.val < 136 →
    (∀ j < inputs.length, SpongeAbsorbed 136 (states.val[j]!) used.val
      (m j ++ bv ((part inputs j q.val).val.take start.val))) →
    mid.sha3.absorb_part inputs q ⟨start, len⟩ states used ⦃ r => r.1.val < 136 ∧
      ∀ j < inputs.length, SpongeAbsorbed 136 (r.2.val[j]!) r.1.val
        (m j ++ bv (part inputs j q.val).val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro states used start hn hs hu hm
    rw [mid.sha3.absorb_part]
    simp only [ite_eq_right (show ¬start < len by scalar_tac)]
    simp only [WP.spec_ok]
    refine ⟨hu, fun j hj => ?_⟩
    have := hm j hj
    rwa [List.take_of_length_le (by rw [hlen j hj]; omega)] at this
  | succ n ih =>
    intro states used start hn hs hu hm
    rw [mid.sha3.absorb_part]
    simp only [lift, bind_ok]
    split
    · rename_i hlt
      have : start.val < len.val := hlt
      step with shake_rate as ⟨rate, hr⟩
      subst rate
      step as ⟨room, hroom⟩
      step as ⟨left, hleft⟩
      have htake : (core.cmp.impls.OrdUsize.min room left).val =
          min (136 - used.val) (len.val - start.val) := by
        rw [core.cmp.impls.OrdUsize.min_val, hroom, hleft]
      step as ⟨stop, hstop⟩
      step with addLanes_spec inputs q used start stop hq (by omega) (by omega)
        hl len hlen (by omega)
        _ 0#usize states rfl as ⟨states1, hst1⟩
      step as ⟨used1, hused1⟩
      have hc : ∀ j < inputs.length,
          (bv ((part inputs j q.val).val.slice start.val stop.val)).length = stop.val - start.val := by
        intro j hj
        simp only [bv, List.length_map, List.slice_length, hlen j hj]
        omega
      have hx : ∀ j < inputs.length, sbl (states1.val[j]!).val =
          xorAt (sbl (states.val[j]!).val) used.val
            (bv ((part inputs j q.val).val.slice start.val stop.val)) := by
        intro j hj
        rw [hst1 j (by omega), ite_eq_left ⟨by simp, hj⟩]
      split
      · rename_i heq
        have h136 : used1.val = 136 := by rw [heq]; rfl
        step with permute_spec h (Slice.len inputs) (by scalar_tac) states1 as ⟨states2, hst2⟩
        refine ih states2 0#usize stop (by omega) (by omega) (by simp) ?_
        intro j hj
        have e := absorbed_full 136 (by norm_num) _ _ (states2.val[j]!) used.val
          (m j ++ bv ((part inputs j q.val).val.take start.val))
          (bv ((part inputs j q.val).val.slice start.val stop.val)) (hm j hj)
          (by rw [hc j hj]; omega) (hx j hj) (hst2 j (by scalar_tac))
        rw [List.append_assoc, bv, bv, ← List.map_append, take_append_slice _ _ _ (by omega)] at e
        exact e
      · rename_i hne
        have h136 : used1.val ≠ 136 := fun e => hne (UScalar.eq_of_val_eq (by rw [e]; rfl))
        refine ih states1 used1 stop (by omega) (by omega) (by omega) ?_
        intro j hj
        have e := absorbed_add 136 _ _ used.val
          (m j ++ bv ((part inputs j q.val).val.take start.val))
          (bv ((part inputs j q.val).val.slice start.val stop.val)) (hm j hj)
          (by rw [hc j hj]; omega) (hx j hj)
        rw [hc j hj, show used.val + (stop.val - start.val) = used1.val by omega, List.append_assoc,
          bv, bv, ← List.map_append, take_append_slice _ _ _ (by omega)] at e
        exact e
    · rename_i hge
      have : len.val ≤ start.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hu, fun j hj => ?_⟩
      have := hm j hj
      rwa [List.take_of_length_le (by rw [hlen j hj]; omega)] at this

/-- Each lane's parts are as long as lane 0's. -/
def PartsAgree {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) : Prop :=
  ∀ j < inputs.length, ∀ q < P.val, (part inputs j q).val.length = (part inputs 0 q).val.length

/-- `absorb_parts` absorbs each lane's parts from part `k` on. -/
theorem absorbParts_spec (h : RunsSha3) {P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 4) (ha : PartsAgree inputs) :
    ∀ (n : Nat) (k : Usize) (states : Std.Array (Std.Array U64 25#usize) 4#usize) (used : Usize),
    P.val - k.val = n → k.val ≤ P.val → used.val < 136 →
    (∀ j < inputs.length, SpongeAbsorbed 136 (states.val[j]!) used.val (laneMsg inputs j k.val)) →
    mid.sha3.absorb_parts inputs k states used ⦃ r => r.1.val < 136 ∧
      ∀ j < inputs.length, SpongeAbsorbed 136 (r.2.val[j]!) r.1.val (laneMsg inputs j P.val) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k states used hn hk hu hm
    rw [mid.sha3.absorb_parts, ite_eq_right (by scalar_tac)]
    simp only [WP.spec_ok]
    have hkP : k.val = P.val := by omega
    exact ⟨hu, fun j hj => hkP ▸ hm j hj⟩
  | succ n ih =>
    intro k states used hn hk hu hm
    rw [mid.sha3.absorb_parts, ite_eq_left (by scalar_tac)]
    step as ⟨input, hinput⟩
    step as ⟨p, hp⟩
    step
    have hp0 : p = part inputs 0 k.val := by
      rw [part, getElem!_pos inputs.val 0 (by scalar_tac), ← hinput,
        getElem!_pos input.val k.val (by rw [input.property]; omega), hp]
    step with absorbPart_spec h inputs k (Slice.len p) (by omega) hl
      (fun j hj => by rw [ha j hj k.val (by omega), hp0]; simp) (fun j => laneMsg inputs j k.val)
      _ states used 0#usize le_rfl (by simp) hu (fun j hj => by simpa [bv] using hm j hj)
      as ⟨used1, states1, hu1, hm1⟩
    step as ⟨k1, hk1⟩
    refine ih k1 states1 used1 (by omega) (by omega) hu1 ?_
    intro j hj
    rw [hk1, laneMsg_succ inputs j k.val (by omega)]
    exact hm1 j hj

/-- Padding closes the last block of every active lane, including an empty block. -/
theorem padLanes_spec (lanes used : Usize) (hl : lanes.val ≤ 4) (m : Nat → List Byte)
    (states : Std.Array (Std.Array U64 25#usize) 4#usize)
    (hm : ∀ i < lanes.val, SpongeAbsorbed 136 (states.val[i]!) used.val (m i)) :
    mid.sha3.finish_x4_loop0 lanes used states 0#usize ⦃ r => ∀ i < lanes.val,
      keccakF (sbl (r.val[i]!).val) = absorb 136 zeros (keccakPad 136 (31#u8).bv (m i)) ⦄ := by
  unfold mid.sha3.finish_x4_loop0
  apply loop.spec_decr_nat (fun x => lanes.val - x.2.val)
    (fun x => ∀ i < lanes.val, if i < x.2.val then
      keccakF (sbl (x.1.val[i]!).val) = absorb 136 zeros (keccakPad 136 (31#u8).bv (m i))
      else SpongeAbsorbed 136 (x.1.val[i]!) used.val (m i))
  · rintro ⟨st, j⟩ inv
    simp only at inv ⊢
    unfold mid.sha3.finish_x4_loop0.body
    split
    · rename_i hj
      have hjl : j.val < lanes.val := hj
      have hj4 : j.val < st.length := by simp; omega
      step as ⟨s, back, hs, hb⟩
      step with sponge_pad_spec 136#usize 31#u8 (by simp) s used (m j.val)
        (by rw [hs, ← getElem!_pos st.val j.val (by scalar_tac)]; simpa using inv j.val hjl)
        as ⟨s1, hs1⟩
      step as ⟨j1, hj1⟩
      refine ⟨?_, by omega⟩
      intro i hi
      rw [hb, array_set_getElem! _ _ _ _ hj4]
      by_cases e : i = j.val
      · subst i
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        exact hs1
      · rw [ite_eq_right e]
        simpa only [show i < j1.val ↔ i < j.val by omega] using inv i hi
    · rename_i hj
      have : lanes.val ≤ j.val := by scalar_tac
      simp only [WP.spec_ok]
      intro i hi
      simpa only [ite_eq_left (show i < j.val by omega)] using inv i hi
  · simpa using hm

/-- The output loop writes one digest per active lane and preserves the tail. -/
theorem storeLanes_spec {OUT : Usize} (lanes : Usize) (hl : lanes.val ≤ 4) (hOUT : OUT.val ≤ 200)
    (states : Std.Array (Std.Array U64 25#usize) 4#usize) (outputs : Slice (Std.Array U8 OUT))
    (ho : lanes.val ≤ outputs.length) :
    mid.sha3.finish_x4_loop1 lanes states outputs 0#usize ⦃ r => r.length = outputs.length ∧
      ∀ i < r.length, (i < lanes.val → bv (r.val[i]!).val = (sbl (states.val[i]!).val).take OUT.val) ∧
        (lanes.val ≤ i → r.val[i]! = outputs.val[i]!) ⦄ := by
  unfold mid.sha3.finish_x4_loop1
  apply loop.spec_decr_nat (fun x => lanes.val - x.2.val)
    (fun x => x.2.val ≤ lanes.val ∧ x.1.length = outputs.length ∧ ∀ i < outputs.length,
      (i < x.2.val → bv (x.1.val[i]!).val = (sbl (states.val[i]!).val).take OUT.val) ∧
      (x.2.val ≤ i → x.1.val[i]! = outputs.val[i]!))
  · rintro ⟨out, j⟩ ⟨hj, hlen, inv⟩
    simp only at hj hlen inv ⊢
    unfold mid.sha3.finish_x4_loop1.body
    split
    · rename_i hlt
      have hjl : j.val < lanes.val := hlt
      step as ⟨s, hs⟩
      step as ⟨output, put, houtput, hput⟩
      step as ⟨o, back, ho1, hback⟩
      have hol : o.length = OUT.val := by
        rw [show o.length = o.val.length from rfl, ho1, output.property]
      step with store_bytes_spec s o (by omega) as ⟨o1, ho1l, ho1v⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by rw [hput]; simp [hlen], ?_, by omega⟩
      intro i hi
      rw [hput, Slice.set_val_eq, getElem!_list_set _ _ _ _ (by scalar_tac)]
      by_cases e : j.val = i
      · subst i
        rw [ite_eq_left rfl]
        refine ⟨fun _ => ?_, fun h => by omega⟩
        rw [hback, Std.Array.from_slice_val _ _ (by
          rw [show o1.val.length = o1.length from rfl, ho1l, hol]), ho1v, hol, hs,
          ← getElem!_pos states.val j.val (by scalar_tac)]
      · rw [ite_eq_right e]
        exact ⟨fun h => (inv i hi).1 (by omega), fun h => (inv i hi).2 (by omega)⟩
    · rename_i hlt
      have e : j.val = lanes.val := by scalar_tac
      rw [e] at inv
      simp only [WP.spec_ok]
      exact ⟨hlen, fun i hi => inv i (by omega)⟩
  · simp

theorem absorbed_init (j : Nat) (hj : j < 4) :
    SpongeAbsorbed 136 ((Std.Array.repeat 4#usize (Std.Array.repeat 25#usize 0#u64)).val[j]!) 0 [] := by
  have hr : (Std.Array.repeat 4#usize (Std.Array.repeat 25#usize 0#u64)).val =
      List.replicate 4 (Std.Array.repeat 25#usize 0#u64) := rfl
  rw [hr, getElem!_pos _ j (by simp; omega), List.getElem_replicate]
  refine ⟨[], [], rfl, by simp, by norm_num, rfl, ?_⟩
  rw [sbl_zero]
  simp [absorb, blocks_nil]

/-- `shake256_x4` is SHAKE256 of each of one to four lanes' parts, to the
first `OUT` bytes of its output. -/
theorem shake256X4_spec (h : RunsSha3) {OUT P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (outputs : Slice (Std.Array U8 OUT)) (hOUT : OUT.val ≤ 136)
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 4) (hlo : inputs.length ≤ outputs.length)
    (ha : PartsAgree inputs) :
    mid.sha3.shake256_x4 inputs outputs ⦃ r => r.length = outputs.length ∧ ∀ i < r.length,
      (i < inputs.length → bv (r.val[i]!).val = shake256 (laneMsg inputs i P.val) OUT.val) ∧
      (inputs.length ≤ i → r.val[i]! = outputs.val[i]!) ⦄ := by
  unfold mid.sha3.shake256_x4
  simp only []
  step with absorbParts_spec h inputs hl ha _ 0#usize
    (Std.Array.repeat 4#usize (Std.Array.repeat 25#usize 0#u64)) 0#usize rfl (by simp) (by simp)
    (fun j hj => by
      rw [show (0#usize).val = 0 from rfl, laneMsg_zero]; exact absorbed_init j (by omega))
    as ⟨used, states1, hu, hm⟩
  unfold mid.sha3.finish_x4
  step with padLanes_spec (Slice.len inputs) used (by scalar_tac) (fun j => laneMsg inputs j P.val)
    states1 hm as ⟨states2, hst2⟩
  step with permute_spec h (Slice.len inputs) (by scalar_tac) states2 as ⟨states3, hst3⟩
  step with storeLanes_spec (Slice.len inputs) (by scalar_tac) (by omega) states3 outputs
    (by scalar_tac) as ⟨r, hrl, hr⟩
  refine ⟨hrl, fun i hi => ⟨fun hii => ?_, fun hii => ?_⟩⟩
  · rw [(hr i hi).1 (by scalar_tac), hst3 i (by scalar_tac),
      hst2 i (by scalar_tac), shake256, sponge,
      squeeze_block 136 OUT.val _ hOUT (by rw [length_absorb 136 zeros _ (List.length_replicate ..)]; omega)]
    rfl
  · exact (hr i hi).2 (by scalar_tac)

/-! ### Batches -/

/-- Lane `i`'s first `p` parts, of a kernel's array of lanes, in turn. -/
def arrayMsg {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N) (i p : Nat) : List Byte :=
  (((inputs.val[i]!).val.take p).map fun s => bv s.val).flatten

/-- A kernel's lanes' parts `q` agree in length, a whole number of words. -/
def ArrayParts {P N : Usize} (inputs : Std.Array (Std.Array (Slice U8) P) N) : Prop :=
  ∀ q < P.val, ∀ i < N.val, ((inputs.val[i]!).val[q]!).length = ((inputs.val[0]!).val[q]!).length ∧
    ((inputs.val[0]!).val[q]!).length % 8 = 0

/-- A kernel of `L` lanes that, when it reports it ran, wrote each lane's
SHAKE256 to 32 bytes. -/
def Kernel {L P : Usize} (hash : KernelFn L P) : Prop :=
  ∀ (full : Std.Array (Std.Array (Slice U8) P) L) (out : Std.Array (Std.Array U8 32#usize) L),
    ArrayParts full → (arrayMsg full 0 P.val).length < 136 →
    hash full out ⦃ r => r.1 = true →
      ∀ i < L.val, bv (r.2.val[i]!).val = shake256 (arrayMsg full i P.val) 32 ⦄

theorem shake256_take (M : List Byte) (k n : Nat) (h : k ≤ n) :
    (shake256 M n).take k = shake256 M k := by
  simp only [shake256, sponge, squeeze, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem laneMsg_congr {P : Usize} {a b : Slice (Std.Array (Slice U8) P)} {j k : Nat}
    (h : a.val[j]! = b.val[k]!) (q : Nat) : laneMsg a j q = laneMsg b k q := by
  simp only [laneMsg, h]

theorem part_congr {P : Usize} {a b : Slice (Std.Array (Slice U8) P)} {j k : Nat}
    (h : a.val[j]! = b.val[k]!) (q : Nat) : part a j q = part b k q := by
  simp only [part, h]

/-- A kernel's lanes that hold the inputs, the last repeated past them, as
both adapters pass them, meet the kernel's conditions and hash each input's
parts. -/
theorem repeat_lanes {L P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (full : Std.Array (Std.Array (Slice U8) P) L)
    (hfull : ∀ i < L.val, full.val[i]! = inputs.val[min i (inputs.length - 1)]!)
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ L.val)
    (hP : ∀ q < P.val, ∀ j < inputs.length, (part inputs j q).val.length =
      (part inputs 0 q).val.length ∧ (part inputs 0 q).val.length % 8 = 0)
    (htot : (laneMsg inputs 0 P.val).length < 136) :
    ArrayParts full ∧ (arrayMsg full 0 P.val).length < 136 ∧
      ∀ i < inputs.length, arrayMsg full i P.val = laneMsg inputs i P.val := by
  have hmsg : ∀ i < L.val, arrayMsg full i P.val =
      laneMsg inputs (min i (inputs.length - 1)) P.val := by
    intro i hi
    simp only [arrayMsg, laneMsg, hfull i hi]
  refine ⟨?_, ?_, fun i hi => by rw [hmsg i (by omega), Nat.min_eq_left (by omega)]⟩
  · intro q hq i hi
    rw [hfull i hi, hfull 0 (by omega), Nat.zero_min]
    exact hP q hq _ (by omega)
  · rw [hmsg 0 (by omega), Nat.zero_min]
    exact htot

/-! ### The in-place views -/

theorem length_flatMap_arrays {T : Type} {N : Usize} (l : List (Std.Array T N)) :
    (l.flatMap (·.val)).length = N.val * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih, a.property, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

/-- Array `i` of arrays of `N`, flattened, is the `N` elements from `i * N`. -/
theorem flatMap_chunk {T : Type} {N : Usize} (l : List (Std.Array T N)) :
    ∀ i (hi : i < l.length), ((l.flatMap (·.val)).drop (i * N.val)).take N.val = (l[i]).val := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    have ha : a.val.length = N.val := a.property
    cases i with
    | zero => simp [List.take_left' ha]
    | succ i =>
      rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
        List.drop_left' ha, List.getElem_cons_succ]
      exact ih i (by simpa using hi)

/-- `as_flattened_mut` of arrays whose elements fit a slice: the elements in
order, and a write-back that splits any arrays' elements back into them. -/
theorem as_flattened_mut_back_spec {T : Type} {N : Usize} (s : Slice (Std.Array T N))
    (h : N.val * s.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut s ⦃ t back =>
      t.val = s.val.flatMap (·.val) ∧
      ∀ (l : List (Std.Array T N)) (t' : Slice T), l.length = s.length →
        t'.val = l.flatMap (·.val) → (back t').val = l ⦄ := by
  unfold core.slice.SliceArray.as_flattened_mut
  have hl : (s.val.flatMap (·.val)).length ≤ Usize.max := by
    rw [length_flatMap_arrays]; exact h
  simp only [hl, ↓reduceDIte, WP.spec_ok, WP.uncurry'_pair, Slice.from_val, true_and]
  intro l t' hls ht
  apply List.ext_getElem (by simp [hls, Slice.length])
  intro i h1 h2
  rw [List.getElem_mapIdx]
  apply Std.Array.ext
  rw [Std.Array.from_slice_val _ _ (by
    simp only [Slice.from_val, List.length_take, List.length_drop, ht, length_flatMap_arrays]
    have : i < l.length := h2
    have : (i + 1) * N.val ≤ l.length * N.val := Nat.mul_le_mul_right _ this
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm]
    omega)]
  rw [Slice.from_val, ht, flatMap_chunk l i h2]

/-- `first_chunk_mut` of a slice of at least `N`: a chunk, whose write-back
overwrites the first `N` elements. -/
theorem first_chunk_mut_spec {T : Type} (N : Usize) (s : Slice T) (h : N.val ≤ s.length) :
    core.slice.Slice.first_chunk_mut N s ⦃ o back =>
      o.isSome ∧ ∀ b : Std.Array T N, (back (some b)).val = s.val.setSlice! 0 b.val ⦄ := by
  unfold core.slice.Slice.first_chunk_mut
  simp [h, Slice.from_val]

private theorem spec_ok_exists {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | _ => simp_all

/-- The in-place adapters' views of the outputs: flattened, then rechunked
by the arrays' own size, they are the outputs again, so writing `L` arrays
back through the first `L` chunks writes the first `L` outputs and keeps the
rest. -/
theorem in_place_views {T : Type} [Inhabited T] {N L : Usize} (hN : 0 < N.val)
    (outputs : Slice (Std.Array T N)) (hL : L.val ≤ outputs.length)
    (hmax : N.val * outputs.length ≤ Usize.max) :
    core.slice.SliceArray.as_flattened_mut outputs ⦃ s back1 =>
      core.slice.Slice.as_chunks_mut N s ⦃ c back2 =>
        core.slice.Slice.first_chunk_mut L c.1 ⦃ o back3 => o.isSome ∧
          ∀ out : Std.Array (Std.Array T N) L,
            (back1 (back2 (back3 (some out), c.2))).val = outputs.val.setSlice! 0 out.val ⦄ ⦄ ⦄ := by
  have hlen := length_flatMap_arrays outputs.val
  obtain ⟨⟨s, back1⟩, e1, hs, hback1⟩ := spec_ok_exists (as_flattened_mut_back_spec outputs hmax)
  have hsl : s.length = N.val * outputs.length := by
    rw [Slice.length, hs, hlen]
  obtain ⟨⟨⟨s1, s2⟩, back2⟩, e2, hc, hci, hr, hback2⟩ := spec_ok_exists (as_chunks_mut_spec N s hN)
  have hk : s.length / N.val = outputs.length := by
    rw [hsl, Nat.mul_div_cancel_left _ hN]
  have hs1 : s1.val = outputs.val := by
    apply List.ext_getElem (by simp only at hc; rw [hc, hk])
    intro i h1 h2
    apply Std.Array.ext
    have := hci i h1
    rw [getElem!_pos _ i h1] at this
    rw [this, hs, flatMap_chunk outputs.val i h2]
  have hs2 : s2.val = [] := by
    simp only at hr
    rw [hr, hk, List.drop_eq_nil_iff, hs, hlen, Nat.mul_comm]
  obtain ⟨⟨o, back3⟩, e3, hsome, hback3⟩ := spec_ok_exists
    (first_chunk_mut_spec L s1 (by rw [Slice.length, hs1]; exact hL))
  rw [e1, WP.spec_ok, WP.uncurry'_pair, e2, WP.spec_ok, WP.uncurry'_pair, e3, WP.spec_ok,
    WP.uncurry'_pair]
  refine ⟨hsome, fun out => ?_⟩
  have hv : (back3 (some out)).val = outputs.val.setSlice! 0 out.val := by rw [hback3, hs1]
  apply hback1 _ _ (by simp [Slice.length])
  rw [hback2 _ _ (by
    rw [hv, hs2, List.append_nil, length_flatMap_arrays, List.length_setSlice!]; exact hmax),
    hv, hs2, List.append_nil]

theorem length_laneMsg {P : Usize} (inputs : Slice (Std.Array (Slice U8) P)) (j : Nat) :
    (laneMsg inputs j P.val).length = ((inputs.val[j]!).val.map (·.length)).sum := by
  simp only [laneMsg, List.length_flatten, List.map_map]
  rw [List.take_of_length_le (by rw [(inputs.val[j]!).property])]
  congr 1
  apply List.map_congr_left
  intro s _
  simp [bv, Slice.length]

/-- A successful eligibility check leaves room for padding and admits only whole words. -/
theorem fits_batch_spec {P : Usize} (input : Std.Array (Slice U8) P) :
    ∀ (n : Nat) (k room : Usize), P.val - k.val = n → k.val ≤ P.val → 0 < room.val →
    mid.sha3.fits_batch input k room ⦃ b => b = true →
      (((input.val.drop k.val).map (·.length)).sum < room.val ∧
        ∀ x ∈ input.val.drop k.val, x.length % 8 = 0) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k room hn hk hr
    have e : k = P := UScalar.eq_of_val_eq (by omega)
    rw [mid.sha3.fits_batch, ite_eq_left e]
    simp [e, hr]
  | succ n ih =>
    intro k room hn hk hr
    have hlt : k.val < input.val.length := by rw [input.property]; omega
    rw [mid.sha3.fits_batch, ite_eq_right (show k ≠ P by intro e; subst k; omega)]
    step as ⟨s, hs⟩
    split
    · rename_i hroom
      have hlen : s.length < room.val := hroom
      step as ⟨rem, hrem⟩
      split
      · rename_i he
        step as ⟨k1, hk1⟩
        step as ⟨room1, hr1⟩
        apply WP.spec_mono (ih k1 room1 (by omega) (by omega) (by scalar_tac))
        intro b hb h
        obtain ⟨ht, hw⟩ := hb h
        rw [hk1] at ht hw
        rw [List.drop_eq_getElem_cons hlt, ← hs, List.map_cons, List.sum_cons]
        refine ⟨by scalar_tac, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · change (Slice.len x).val % 8 = (0#usize).val
          rw [← hrem, he]
        · exact hw x hx
      · simp
    · simp

theorem getElem!_take_lt {α : Type} [Inhabited α] (l : List α) (n i : Nat) (h : i < n) :
    (l.take n)[i]! = l[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, h, ↓reduceIte]

theorem getElem!_drop_add {α : Type} [Inhabited α] (l : List α) (n i : Nat) :
    (l.drop n)[i]! = l[n + i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

/-- `by_fours`: SHAKE256 of each lane, four at a time. -/
theorem byFours_spec (h : RunsSha3) {OUT P : Usize} (inputs : Slice (Std.Array (Slice U8) P))
    (outputs : Slice (Std.Array U8 OUT)) (hOUT : OUT.val ≤ 136)
    (hl : 1 ≤ inputs.length ∧ inputs.length ≤ 8) (hlo : inputs.length ≤ outputs.length)
    (ha : PartsAgree inputs) :
    mid.sha3.by_fours inputs outputs ⦃ r => r.length = outputs.length ∧ ∀ i < inputs.length,
      bv (r.val[i]!).val = shake256 (laneMsg inputs i P.val) OUT.val ⦄ := by
  unfold mid.sha3.by_fours
  simp only []
  split
  · rename_i h4
    have : 4 < inputs.length := by scalar_tac
    step as ⟨i1, hi1, hi1l⟩
    step as ⟨s1, back1, hs1, hs1l, hback1⟩
    have hg1 : ∀ j < 4, i1.val[j]! = inputs.val[j]! := by
      intro j hj
      rw [hi1, List.slice_zero_j, getElem!_take_lt _ _ _ (by simpa using hj)]
    have hi1n : i1.length = 4 := by simpa using hi1l
    have hs1n : s1.length = 4 := by simpa using hs1l
    step with shake256X4_spec h i1 s1 hOUT (by omega) (by omega)
      (fun j hj q hq => by
        rw [part_congr (hg1 j (by omega)), part_congr (hg1 0 (by omega))]
        exact ha j (by omega) q hq)
      as ⟨o1, ho1l, ho1⟩
    step as ⟨i2, hi2, hi2l⟩
    have hg2 : ∀ j, i2.val[j]! = inputs.val[4 + j]! := by
      intro j
      rw [hi2, getElem!_drop_add]
    have hb1v : (back1 o1).val = outputs.val.setSlice! 0 o1.val := hback1 o1
    have hb1l : (back1 o1).length = outputs.length := by
      simp only [Slice.length, hb1v, List.length_setSlice!]
    step as ⟨s2, back2, hs2, hs2l, hback2⟩
    have hs2n : s2.length = inputs.length - 4 := by scalar_tac
    step with shake256X4_spec h i2 s2 hOUT (by omega) (by omega)
      (fun j hj q hq => by
        rw [part_congr (hg2 j), part_congr (hg2 0), ha (4 + j) (by omega) q hq,
          ha (4 + 0) (by omega) q hq])
      as ⟨o2, ho2l, ho2⟩
    have hb2v : (back2 o2).val = (back1 o1).val.setSlice! 4 o2.val := by
      rw [hback2, Slice.setSlice!_val]
    simp only [Slice.length] at *
    refine ⟨by rw [hb2v, List.length_setSlice!, hb1v, List.length_setSlice!], fun i hi => ?_⟩
    rw [hb2v]
    by_cases hi4 : i < 4
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ hi4, hb1v,
        List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, Nat.sub_zero,
        (ho1 i (by omega)).1 (by omega), laneMsg_congr (hg1 i hi4)]
    · rw [List.getElem!_setSlice!_middle _ _ _ _
          ⟨by omega, by omega, by rw [hb1v, List.length_setSlice!]; omega⟩,
        (ho2 (i - 4) (by omega)).1 (by omega), laneMsg_congr (hg2 (i - 4)),
        Nat.add_sub_cancel' (by omega)]
  · rename_i h4
    have : inputs.length ≤ 4 := by scalar_tac
    step with shake256X4_spec h inputs outputs hOUT ⟨hl.1, by omega⟩ hlo ha as ⟨r, hrl, hr⟩
    exact ⟨hrl, fun i hi => (hr i (by omega)).1 hi⟩

end rind.x86_64.SlhDsaShake
