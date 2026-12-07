module
public import Rind.Aarch64.S2nBignum
public import Rind.KeccakStates
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Keccak-f[1600]'s dispatch on aarch64

What the routines rind's sponge calls compute, from s2n-bignum's contracts in
`Rind.Aarch64.S2nBignum`: `keccak_f1600_spec`, one state; `keccak4_f1600_spec`,
four; `keccak_nof4_f1600_spec`, the first `N` of four; and
`keccak_nof8_f1600_spec`, the first `n` of eight. The sponge's proof,
which `admin/prove` writes from x86_64's, uses these names, which
`Rind.X86_64.KeccakDispatch` proves for x86_64.
-/

namespace rind.aarch64

/-- rind's SHA-3 runs on this CPU: its entry guard, the debug build's check
that one is held, its check of whether Keccak-f runs on the SHA3 instructions
alone, its check of whether the CPU has them, and its check of whether one
state runs `_alt2` pass. None reads an input. -/
def RunsSha3 : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ low.entry.Entry.assert_held = ok () ∧
    (∃ t, low.aarch64.cpu.HaveSha3.check_fast = ok t) ∧
    (∃ t, low.aarch64.cpu.HaveSha3.check = ok t) ∧
    ∃ b, low.aarch64.cpu.keccak_alt2 = ok b

theorem sha3_new_secret_spec (h : RunsSha3) : low.entry.Entry.new_secret ⦃ _ => True ⦄ := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  simp [he]

theorem sha3_assert_held_spec (h : RunsSha3) : low.entry.Entry.assert_held ⦃ _ => True ⦄ := by
  obtain ⟨-, he, -⟩ := h
  simp [he]

theorem rc_bv : mid.sha3.RC.val.map (·.bv) = keccakRoundConstants := by
  simp [mid.sha3.RC, keccakRoundConstants]

/-- `keccak_f1600_spec`: one state. -/
theorem keccak_f1600_spec (h : RunsSha3) (a : Std.Array U64 25#usize) :
    low.aarch64.sha3_keccak_f1600_mux.sha3_keccak_f1600 a mid.sha3.RC ⦃ r =>
      lanes r = keccak 24 (lanes a) ⦄ := by
  obtain ⟨-, -, ⟨t, ht⟩, -, ⟨b, hb⟩⟩ := h
  unfold low.aarch64.sha3_keccak_f1600_mux.sha3_keccak_f1600
  rw [ht, bind_ok]
  cases t
  · simp only
    rw [hb, bind_ok]
    cases b
    · exact sha3_keccak_f1600_spec a _ rc_bv
    · exact sha3_keccak_f1600_alt2_spec a _ rc_bv
  · exact sha3_keccak_f1600_alt_spec a _ rc_bv

/-- The fallback permutes states `iter.start` to `N - 1` in turn. -/
theorem keccak_loop_spec (h : RunsSha3) (S : List (List (BitVec 64))) (N : Nat) (hN : N ≤ 4)
    (iter : core.ops.range.Range Usize) (a : Std.Array (Std.Array U64 25#usize) 4#usize)
    (hs : iter.start.val ≤ N) (he : iter.end.val = N)
    (ha : states a = (S.take iter.start.val).map (keccak 24) ++ S.drop iter.start.val) :
    low.aarch64.sha3_keccak_nof4_f1600.sha3_keccak_nof4_f1600_loop iter a mid.sha3.RC ⦃ r =>
      states r = (S.take N).map (keccak 24) ++ S.drop N ⦄ := by
  unfold low.aarch64.sha3_keccak_nof4_f1600.sha3_keccak_nof4_f1600_loop
  apply loop.spec_decr_nat (fun x => N - x.1.start.val)
    (fun x => x.1.start.val ≤ N ∧ x.1.end.val = N ∧
      states x.2 = (S.take x.1.start.val).map (keccak 24) ++ S.drop x.1.start.val)
  · rintro ⟨it, st⟩ ⟨hs, he, hst⟩
    simp only at hs he hst ⊢
    unfold low.aarch64.sha3_keccak_nof4_f1600.sha3_keccak_nof4_f1600_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step with Array.index_mut_usize_spec st it.start (by simp; omega) as ⟨x, back, hx, hback⟩
      step with keccak_f1600_spec h x as ⟨y, hy⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hback, hst', states_set S st it.start (by omega) hst y (by
        rw [hy, hx, getElem!_pos st.val it.start.val (by simp; omega)])]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have hN' : it.start.val = N := by omega
      simpa [hN'] using hst
  · exact ⟨hs, he, ha⟩

/-- `as_chunks_mut::<2>` of four states: two pairs, nothing left, and a view
that writes pairs back in order. -/
theorem as_chunks_mut_two_spec {T : Type} (s : Slice T) (hs : s.length = 4) :
    core.slice.Slice.as_chunks_mut 2#usize s ⦃ v back =>
      v.1.val.map (·.val) = [s.val.take 2, s.val.drop 2] ∧ v.2.val = [] ∧
      ∀ p : Slice (Std.Array T 2#usize), p.length = 2 →
        (back (p, v.2)).val = p.val.flatMap (·.val) ⦄ := by
  have hl : s.val.length = 4 := hs
  simp only [core.slice.Slice.as_chunks_mut, core.slice.Slice.as_chunks, Slice.length, hl,
    show (2#usize : Usize).val = 2 from rfl, show ¬(2 = 0) from by decide, ite_false]
  simp only [bind_ok, WP.spec_ok, List.ofFn_succ, List.ofFn_zero]
  refine ⟨?_, ?_, ?_⟩
  · simp; omega
  · simp [List.drop_of_length_le (show s.val.length ≤ 2 * 2 by omega)]
  · intro p hp
    have hp' : p.val.length = 2 := hp
    have hd : List.drop (4 / 2 * 2) s.val = [] := List.drop_of_length_le (by omega)
    have hlen : (p.val.flatMap (·.val)).length = 4 := by
      simp [List.length_flatMap, hp']
    simp only []
    split
    · simp [hd]
    · rename_i h
      exfalso; apply h
      simp only [List.length_append, hlen]
      simp [hd]; scalar_tac

/-- Each of a pair permuted. -/
theorem pair_lanes {z x : Std.Array (Std.Array U64 25#usize) 2#usize}
    (h : z.val.map (·.val.map (·.bv)) = (x.val.map (·.val.map (·.bv))).map (keccak 24))
    (i : Nat) (hi : i < 2) : lanes (z.val[i]!) = keccak 24 (lanes (x.val[i]!)) := by
  have hz : z.val.length = 2 := by simp
  have hx : x.val.length = 2 := by simp
  have := congrArg (·[i]!) h
  simp only at this
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i (by simp; omega)] at this
  simp only [List.getElem_map] at this
  rw [getElem!_pos _ i (by omega), getElem!_pos _ i (by omega)]
  exact this

/-- `keccak_nof4_f1600_spec`: the first `N` of four states. -/
theorem keccak_nof4_f1600_spec (h : RunsSha3) (N : Usize) (hN : 1 ≤ N.val ∧ N.val ≤ 4)
    (a : Std.Array (Std.Array U64 25#usize) 4#usize) :
    low.aarch64.sha3_keccak_nof4_f1600.sha3_keccak_nof4_f1600 N a mid.sha3.RC ⦃ r =>
      (states r).take N.val = ((states a).take N.val).map (keccak 24) ⦄ := by
  have hl : (states a).length = 4 := by simp
  obtain ⟨-, -, ⟨t, ht⟩, ⟨u, hu⟩, -⟩ := id h
  unfold low.aarch64.sha3_keccak_nof4_f1600.sha3_keccak_nof4_f1600
  rw [ht, bind_ok]
  cases t with
  | none =>
    simp only
    split
    · -- Four states run on one of the hybrids, which permute all four.
      rename_i hN4
      have hN4' : N.val = 4 := by rw [hN4]; rfl
      have hfour : ∀ r : Std.Array (Std.Array U64 25#usize) 4#usize,
          r.val.map (·.val.map (·.bv)) = (a.val.map (·.val.map (·.bv))).map (keccak 24) →
          (states r).take N.val = ((states a).take N.val).map (keccak 24) := by
        intro r hr
        have hr4 : (states r).length = 4 := by simp
        rw [hN4', List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        exact hr
      rw [hu, bind_ok]
      cases u
      · exact WP.spec_mono (sha3_keccak4_f1600_alt_spec a _ rc_bv) hfour
      · exact WP.spec_mono (sha3_keccak4_f1600_spec a _ rc_bv) hfour
    · apply WP.spec_mono (keccak_loop_spec h (states a) N.val hN.2 _ a (by simp) rfl (by simp))
      intro r hr
      rw [hr, take_loop _ _ (by omega)]
  | some t =>
    simp only
    step with Std.Array.to_slice_mut_spec a as ⟨s, back, hs, hback⟩
    step with as_chunks_mut_two_spec s (by simp [Slice.length, hs]) as
      ⟨pairs, rest, cback, hpairs, hrest, hcback⟩
    have ha4 : a.val.length = 4 := by simp
    have hp2 : pairs.val.length = 2 := by
      have := congrArg List.length hpairs; simpa using this
    have hpe : ∀ i (hi : i < 2), (pairs.val[i]!).val = [a.val.take 2, a.val.drop 2][i]! := by
      intro i hi
      have := congrArg (·[i]!) hpairs
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show i < pairs.val.length by omega), Option.map_some,
        Option.getD_some, hs] at this ⊢
      exact this
    have hp0 : (pairs.val[0]!).val = a.val.take 2 := hpe 0 (by omega)
    have hp1 : (pairs.val[1]!).val = a.val.drop 2 := hpe 1 (by omega)
    -- The view writes two pairs back in order.
    have hflat : ∀ p : Slice (Std.Array (Std.Array U64 25#usize) 2#usize), p.val.length = 2 →
        (back (cback (p, rest))).val = (p.val[0]!).val ++ (p.val[1]!).val := by
      intro p hp
      obtain ⟨p0, p1, hp'⟩ := List.length_eq_two.1 hp
      have hc := hcback p hp
      rw [hp'] at hc
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
      rw [hback, Std.Array.from_slice_val _ _ (by rw [hc]; simp), hc, hp']
      rfl
    have hfull : (back (cback (pairs, rest))).val = a.val := by
      rw [hflat pairs hp2, hp0, hp1, List.take_append_drop]
    obtain hN1 | hN2 | hN3 | hN' : N.val = 1 ∨ N.val = 2 ∨ N.val = 3 ∨ N.val = 4 := by omega
    · simp only [hN1]
      step with Std.Array.index_mut_usize_spec as ⟨x, imb, hx, himb⟩
      step with sha3_keccak_f1600_alt_spec x _ rc_bv as ⟨y, hy⟩
      apply take_eq_map_take _ _ _ _ (by simp) (by simp)
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      rw [states_getElem! _ 0 (by omega), states_getElem! a 0 (by omega), himb, Std.Array.set_val_eq,
        getElem!_set' _ _ _ _ (by simp), show (0#usize : Usize).val = 0 from rfl, ite_eq_left rfl, lanes,
        hy, hx, ← getElem!_pos, hfull]
    · simp only [hN2]
      step with Slice.index_mut_usize_spec as ⟨x, imb, hx, himb⟩
      step with sha3_keccak2_f1600_spec x _ rc_bv as ⟨z, hz⟩
      have hp' : (imb z).val.length = 2 := by rw [himb]; simp [hp2]
      have hx0 : x.val = a.val.take 2 := by rw [hx, ← getElem!_pos, hp0]
      apply take_eq_map_take _ _ _ _ (by simp) (by simp)
      intro i hi
      rw [states_getElem! _ i (by omega), states_getElem! a i (by omega), hflat _ hp', himb,
        Slice.set_val_eq, getElem!_set' _ _ _ _ (by omega), getElem!_set' _ _ _ _ (by omega)]
      simp only [show (0#usize : Usize).val = 0 from rfl, ite_true, show ¬((0 : Nat) = 1) by omega,
        ite_false, getElem!_append_cond]
      rw [ite_eq_left (by simp; omega), pair_lanes hz i (by omega), hx0, getElem!_take' _ _ _ (by omega)]
    · simp only [hN3]
      step with Slice.index_mut_usize_spec as ⟨x, imb, hx, himb⟩
      step with sha3_keccak2_f1600_spec x _ rc_bv as ⟨z, hz⟩
      have hp' : (imb z).val.length = 2 := by rw [himb]; simp [hp2]
      have hx0 : x.val = a.val.take 2 := by rw [hx, ← getElem!_pos, hp0]
      have hr1 : (back (cback (imb z, rest))).val = z.val ++ a.val.drop 2 := by
        rw [hflat _ hp', himb, Slice.set_val_eq, getElem!_set' _ _ _ _ (by omega),
          getElem!_set' _ _ _ _ (by omega)]
        simp only [show (0#usize : Usize).val = 0 from rfl, ite_true,
          show ¬((0 : Nat) = 1) by omega, ite_false, hp1]
      step with Std.Array.index_mut_usize_spec as ⟨y, imb2, hy, himb2⟩
      step with sha3_keccak_f1600_alt_spec y _ rc_bv as ⟨w, hw⟩
      apply take_eq_map_take _ _ _ _ (by simp) (by simp)
      intro i hi
      rw [states_getElem! _ i (by omega), states_getElem! a i (by omega), himb2,
        Std.Array.set_val_eq, getElem!_set' _ _ _ _ (by simp; omega)]
      simp only [show (2#usize : Usize).val = 2 from rfl]
      by_cases hi2 : i = 2
      · subst hi2
        rw [ite_eq_left rfl, lanes, hw, hy, ← getElem!_pos, hr1, getElem!_append_cond, ite_eq_right (by simp),
          getElem!_drop']
        simp
      · rw [ite_eq_right (Ne.symm hi2), hr1, getElem!_append_cond, ite_eq_left (by simp; omega),
          pair_lanes hz i (by omega), hx0, getElem!_take' _ _ _ (by omega)]
    · simp only [hN']
      step with Slice.index_mut_usize_spec as ⟨x, imb, hx, himb⟩
      step with sha3_keccak2_f1600_spec x _ rc_bv as ⟨z, hz⟩
      step with Slice.index_mut_usize_spec (imb z) 1#usize (by rw [himb]; simp [Slice.length, hp2])
        as ⟨x2, imb2, hx2, himb2⟩
      step with sha3_keccak2_f1600_spec x2 _ rc_bv as ⟨z2, hz2⟩
      have hx0 : x.val = a.val.take 2 := by rw [hx, ← getElem!_pos, hp0]
      have hx1 : x2.val = a.val.drop 2 := by
        rw [hx2, ← getElem!_pos, himb, Slice.set_val_eq, getElem!_set' _ _ _ _ (by omega)]
        simp only [show (0#usize : Usize).val = 0 from rfl, show ¬((0 : Nat) = 1) by omega,
          ite_false, hp1]
      have hp' : (imb2 z2).val.length = 2 := by rw [himb2, himb]; simp [hp2]
      have hr : (back (cback (imb2 z2, rest))).val = z.val ++ z2.val := by
        obtain ⟨q0, q1, hq⟩ := List.length_eq_two.1 hp2
        rw [hflat _ hp', himb2, himb, Slice.set_val_eq, Slice.set_val_eq, hq]
        rfl
      have hzl : z.val.length = 2 := by simp
      apply take_eq_map_take _ _ _ _ (by simp) (by simp)
      intro i hi
      rw [states_getElem! _ i (by omega), states_getElem! a i (by omega), hr, getElem!_append_cond, hzl]
      by_cases hi2 : i < 2
      · rw [ite_eq_left hi2, pair_lanes hz i hi2, hx0, getElem!_take' _ _ _ hi2]
      · rw [ite_eq_right hi2, pair_lanes hz2 _ (by omega), hx1, getElem!_drop',
          show 2 + (i - 2) = i by omega]

/-- `keccak4_f1600_spec`: four states. -/
theorem keccak4_f1600_spec (h : RunsSha3) (a : Std.Array (Std.Array U64 25#usize) 4#usize) :
    low.aarch64.sha3_keccak4_f1600_mux.sha3_keccak4_f1600 a mid.sha3.RC ⦃ r =>
      states r = (states a).map (keccak 24) ⦄ := by
  unfold low.aarch64.sha3_keccak4_f1600_mux.sha3_keccak4_f1600
  apply WP.spec_mono (keccak_nof4_f1600_spec h 4#usize (by simp) a)
  intro r hr
  have hr4 : (states r).length = 4 := by simp
  have ha4 : (states a).length = 4 := by simp
  rwa [show (4#usize : Usize).val = 4 from rfl, List.take_of_length_le (by omega),
    List.take_of_length_le (by omega)] at hr

/-- `generic::keccak8`'s `nof4`: the first `n` of four states, one to four. -/
theorem generic_nof4_spec (h : RunsSha3) (n : Usize) (hn : 1 ≤ n.val ∧ n.val ≤ 4)
    (a : Std.Array (Std.Array U64 25#usize) 4#usize) :
    low.generic.keccak8.nof4 a n mid.sha3.RC ⦃ r =>
      (states r).take n.val = ((states a).take n.val).map (keccak 24) ⦄ := by
  unfold low.generic.keccak8.nof4
  have hl : (states a).length = 4 := by simp
  obtain h1 | h2 | h3 | h4 : n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 := by omega
  · simp only [h1]
    exact keccak_nof4_f1600_spec h 1#usize (by decide) a
  · simp only [h2]
    exact keccak_nof4_f1600_spec h 2#usize (by decide) a
  · simp only [h3]
    exact keccak_nof4_f1600_spec h 3#usize (by decide) a
  · simp only [h4]
    apply WP.spec_mono (keccak4_f1600_spec h a)
    intro r hr
    have hr4 : (states r).length = 4 := by simp
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    exact hr

/-- `generic::keccak8`: the first `n` of eight states, four at a time. -/
theorem generic_nof8_spec (h : RunsSha3) (n : Usize) (hn : 1 ≤ n.val ∧ n.val ≤ 8)
    (a : Std.Array (Std.Array U64 25#usize) 8#usize) :
    low.generic.keccak8.sha3_keccak_nof8_f1600 a n mid.sha3.RC ⦃ r =>
      (states8 r).take n.val = ((states8 a).take n.val).map (keccak 24) ⦄ := by
  unfold low.generic.keccak8.sha3_keccak_nof8_f1600
  step with Std.Array.to_slice_mut_spec a as ⟨s, back, hs, hback⟩
  step with as_chunks_mut_four_spec s (by simp [Slice.length, hs]) as
    ⟨quads, rest, cback, hq, hrest, hcback⟩
  have hq2 : quads.val.length = 2 := by
    have := congrArg List.length hq; simpa using this
  have hqe : ∀ i (hi : i < 2), (quads.val[i]!).val = [a.val.take 4, a.val.drop 4][i]! := by
    intro i hi
    have := congrArg (·[i]!) hq
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show i < quads.val.length by omega), Option.map_some,
      Option.getD_some, hs] at this ⊢
    exact this
  have hq0 : (quads.val[0]!).val = a.val.take 4 := hqe 0 (by omega)
  have hq1 : (quads.val[1]!).val = a.val.drop 4 := hqe 1 (by omega)
  -- The view writes two groups back in order.
  have hflat : ∀ p : Slice (Std.Array (Std.Array U64 25#usize) 4#usize), p.val.length = 2 →
      (back (cback (p, rest))).val = (p.val[0]!).val ++ (p.val[1]!).val := by
    intro p hp
    obtain ⟨p0, p1, hp'⟩ := List.length_eq_two.1 hp
    have hc := hcback p hp
    rw [hp'] at hc
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hc
    rw [hback, Std.Array.from_slice_val _ _ (by rw [hc]; simp), hc, hp']
    rfl
  have ha8 : (states8 a).length = 8 := by simp
  split
  · rename_i hgt
    step with Slice.index_mut_usize_spec as ⟨x, imb, hx, himb⟩
    step with keccak4_f1600_spec h x as ⟨z, hz⟩
    step with Slice.index_mut_usize_spec (imb z) 1#usize (by rw [himb]; simp [Slice.length, hq2])
      as ⟨x2, imb2, hx2, himb2⟩
    step as ⟨m, hm⟩
    step with generic_nof4_spec h m (by scalar_tac) x2 as ⟨z2, hz2⟩
    have hx0 : x.val = a.val.take 4 := by rw [hx, ← getElem!_pos, hq0]
    have hx1 : x2.val = a.val.drop 4 := by
      rw [hx2, ← getElem!_pos, himb, Slice.set_val_eq, getElem!_set' _ _ _ _ (by omega)]
      simp only [show (0#usize : Usize).val = 0 from rfl, show ¬((0 : Nat) = 1) by omega,
        ite_false, hq1]
    have hp' : (imb2 z2).val.length = 2 := by rw [himb2, himb]; simp [hq2]
    have hr : (back (cback (imb2 z2, rest))).val = z.val ++ z2.val := by
      obtain ⟨q0, q1, hq'⟩ := List.length_eq_two.1 hq2
      rw [hflat _ hp', himb2, himb, Slice.set_val_eq, Slice.set_val_eq, hq']
      rfl
    have hzl : z.val.length = 4 := by simp
    apply take_eq_map_take _ _ _ _ (by simp; omega) (by simp; omega)
    intro i hi
    rw [states8_getElem! _ i (by omega), states8_getElem! a i (by omega), hr,
      getElem!_append_cond, hzl]
    by_cases hi4 : i < 4
    · rw [ite_eq_left hi4, ← states_getElem! z i hi4, hz, getElem!_pos _ i (by simp; omega),
        List.getElem_map, ← getElem!_pos, states_getElem! x i hi4, hx0,
        getElem!_take' _ _ _ hi4]
    · rw [ite_eq_right hi4, ← states_getElem! z2 _ (by omega),
        getElem!_of_take_map _ _ _ m.val _ hz2 (by omega) (by simp; omega) (by simp; omega),
        states_getElem! x2 _ (by omega), hx1, getElem!_drop', show 4 + (i - 4) = i by omega]
  · rename_i hle
    step with Slice.index_mut_usize_spec as ⟨x, imb, hx, himb⟩
    step with generic_nof4_spec h n (by scalar_tac) x as ⟨z, hz⟩
    have hx0 : x.val = a.val.take 4 := by rw [hx, ← getElem!_pos, hq0]
    have hp' : (imb z).val.length = 2 := by rw [himb]; simp [hq2]
    have hr : (back (cback (imb z, rest))).val = z.val ++ a.val.drop 4 := by
      rw [hflat _ hp', himb, Slice.set_val_eq, getElem!_set' _ _ _ _ (by omega),
        getElem!_set' _ _ _ _ (by omega)]
      simp only [show (0#usize : Usize).val = 0 from rfl, ite_true,
        show ¬((0 : Nat) = 1) by omega, ite_false, hq1]
    have hzl : z.val.length = 4 := by simp
    apply take_eq_map_take _ _ _ _ (by simp; omega) (by simp; omega)
    intro i hi
    have hi4 : i < 4 := by scalar_tac
    rw [states8_getElem! _ i (by omega), states8_getElem! a i (by omega), hr,
      getElem!_append_cond, hzl, ite_eq_left hi4, ← states_getElem! z i hi4,
      getElem!_of_take_map _ _ _ n.val _ hz (by omega) (by simp; omega) (by simp; omega),
      states_getElem! x i hi4, hx0, getElem!_take' _ _ _ hi4]

/-- `keccak_nof8_f1600_spec`: the first `n` of eight states, which aarch64
runs four at a time. -/
theorem keccak_nof8_f1600_spec (h : RunsSha3) (n : Usize) (hn : 1 ≤ n.val ∧ n.val ≤ 8)
    (a : Std.Array (Std.Array U64 25#usize) 8#usize) :
    low.generic.keccak8.sha3_keccak_nof8_f1600 a n mid.sha3.RC ⦃ r =>
      (states8 r).take n.val = ((states8 a).take n.val).map (keccak 24) ⦄ :=
  generic_nof8_spec h n hn a

end rind.aarch64
