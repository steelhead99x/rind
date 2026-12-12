module
public import Rind.X86_64.SlhDsaGlue
public import Rind.X86_64.SlhDsaChains
import Rind.Bytes
@[expose] public section

/-! SLH-DSA's multilane tweakable hashes, `mid::slhdsa::Hasher::thash`,
against FIPS 205's section 11, from the multilane glue's models
(`SlhDsaGlue`): the first `lanes` of eight hashes at once, each under its own
address, which with `thash1` makes a keyed hasher meet `Hashes`. -/

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaLanes

open mid.slhdsa SlhDsaAddress SlhDsaHash SlhDsaShake SlhDsaGlue SlhDsaChains

/-! ## SHA-2 -/

/-- `sha2_lanes`' first loop: lane `j`'s buffer starts `ADRSc || M`. -/
private theorem fill_loop_spec {CAP S : Usize} (inputs : Std.Array (Std.Array U8 S) 8#usize)
    (len : Usize) (addrs : Std.Array Address 8#usize) (total : Usize) (htot : total.val = 22 + len.val)
    (hcap : total.val ≤ CAP.val) (hlenS : len.val ≤ S.val) (lanes : Nat) (hl8 : lanes ≤ 8)
    (iter : core.ops.range.Range Usize) (buffers : Std.Array (Std.Array U8 CAP) 8#usize)
    (he : iter.end.val = lanes) (hi : iter.start.val ≤ lanes)
    (hz : ∀ j < 8, iter.start.val ≤ j → (buffers.val[j]!).val = List.replicate CAP.val 0#u8)
    (hb : ∀ j < iter.start.val, bv ((buffers.val[j]!).val.slice 0 total.val) =
      compress (bytes addrs.val[j]!) ++ bv ((inputs.val[j]!).val.take len.val)) :
    mid.slhdsa.Hasher.sha2_lanes_loop0 iter inputs len addrs total buffers ⦃ r =>
      ∀ j < lanes, bv ((r.val[j]!).val.slice 0 total.val) =
        compress (bytes addrs.val[j]!) ++ bv ((inputs.val[j]!).val.take len.val) ⦄ := by
  unfold mid.slhdsa.Hasher.sha2_lanes_loop0
  apply loop.spec_decr_nat (fun x => lanes - x.1.start.val)
    (fun x => x.1.end.val = lanes ∧ x.1.start.val ≤ lanes ∧
      (∀ j < 8, x.1.start.val ≤ j → (x.2.val[j]!).val = List.replicate CAP.val 0#u8) ∧
      ∀ j < x.1.start.val, bv ((x.2.val[j]!).val.slice 0 total.val) =
        compress (bytes addrs.val[j]!) ++ bv ((inputs.val[j]!).val.take len.val))
  · rintro ⟨it, bu⟩ ⟨he', hi', hz', hb'⟩
    simp only at he' hi' hz' hb' ⊢
    unfold mid.slhdsa.Hasher.sha2_lanes_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj : it.start.val < lanes := by omega
      have hbl : it.start.val < bu.val.length := by rw [bu.property]; simp; omega
      step with Std.Array.index_mut_usize_spec bu it.start (by simp; omega) as ⟨a, back, ha, hback⟩
      have ha' : a.val = List.replicate CAP.val 0#u8 := by
        rw [ha, ← getElem!_pos bu.val it.start.val hbl]; exact hz' _ (by omega) le_rfl
      step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice a { «end» := 22#usize }
        (by show (22 : Nat) ≤ CAP.val; omega) as ⟨s, back1, hs, hsl, hback1⟩
      step as ⟨a1, ha1⟩
      step with compressed_spec a1 as ⟨a2, ha2⟩
      step as ⟨s1, hs1⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s s1
        (by rw [hsl, hs1]; simp [Slice.length]) as ⟨s2, hs2⟩
      subst s2
      have hbl1 : it.start.val < (back (back1 s1)).val.length := by
        rw [(back (back1 s1)).property]; simp; omega
      step with Std.Array.index_mut_usize_spec (back (back1 s1)) it.start (by simp; omega)
        as ⟨a4, back2, ha4, hback2⟩
      have ha4' : a4 = back1 s1 := by
        rw [ha4, ← getElem!_pos (back (back1 s1)).val it.start.val hbl1, hback, Std.Array.set_val_eq, get_set _ _ _ _ hbl, ite_eq_left rfl]
      subst ha4'
      step with Array.index_mut_SliceIndexRangeUsizeSlice.step (back1 s1)
        { start := 22#usize, «end» := total } (by show 22 ≤ total.val; omega) (by exact hcap)
        as ⟨s3, back3, hs3, hsl3, hback3⟩
      step as ⟨a5, ha5⟩
      step as ⟨s4, hs4, hsl4⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s3 s4
        (by rw [hsl3, hsl4]; show total.val - 22 = len.val; omega) as ⟨s5, hs5⟩
      subst s5
      have hset : ∀ j, (back2 (back3 s4)).val[j]! =
          if j = it.start.val then back3 s4 else bu.val[j]! := by
        intro j
        rw [hback2, Std.Array.set_val_eq, hback, Std.Array.set_val_eq,
          get_set _ _ _ _ (by simp; omega)]
        split_ifs with h
        · rfl
        · rw [get_set _ _ _ _ hbl, ite_eq_right (by omega)]
      refine ⟨by rw [hEnd, he'], by omega, ?_, ?_, by omega⟩
      · intro j hj8 hle
        rw [hset j, ite_eq_right (by omega)]
        exact hz' j hj8 (by omega)
      · intro j hj'
        rw [hset j]
        split_ifs with h
        · subst h
          have hs4v : s4.val = (inputs.val[it.start.val]!).val.take len.val := by
            rw [hs4, ha5, ← getElem!_pos inputs.val it.start.val (by simp; omega)]
            simp [List.slice, Array.val_to_slice]
          have hs4l : s4.val.length = len.val := hsl4
          rw [hback3 s4, hback1 s1, hs1, Array.val_to_slice, ha', htot]
          have hbe := buffer_eq CAP.val a2.val s4.val a2.property (by omega)
          rw [hs4l] at hbe
          rw [hbe]
          simp only [bv, List.map_append] at ha2 ⊢
          rw [ha2, ha1, ← getElem!_pos addrs.val it.start.val (by simp; omega), hs4v]
        · exact hb' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      intro j hj
      exact hb' j (by omega)
  · exact ⟨he, hi, hz, hb⟩

/-- `sha2_lanes`' SHA-512 loop, for `T_l` of the sets of categories 3 and 5:
lane by lane, the first `n` bytes of SHA-512 of `B ||` its buffer. -/
private theorem sha512_loop_spec (h512 : RunsSha512) {X PK SK : Type} {CAP : Usize}
    (hasher : mid.slhdsa.Hasher X PK SK) (B : List U8)
    (hs : Sha512Absorbed rind.spec.sha512Iv B hasher.sha512) (hB : B.length = 128)
    (n total : Usize) (hn : n.val ≤ 32) (htc : total.val ≤ CAP.val)
    (buffers : Std.Array (Std.Array U8 CAP) 8#usize) (lanes : Nat) (hl8 : lanes ≤ 8)
    (iter : core.ops.range.Range Usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize)
    (he : iter.end.val = lanes) (hi : iter.start.val ≤ lanes)
    (ho : ∀ j < iter.start.val, nodeBytes n.val out.val[j]! =
      (sha512 (bv (B ++ (buffers.val[j]!).val.slice 0 total.val))).take n.val) :
    mid.slhdsa.Hasher.sha2_lanes_loop1 iter hasher out n total buffers ⦃ r =>
      ∀ j < lanes, nodeBytes n.val r.val[j]! =
        (sha512 (bv (B ++ (buffers.val[j]!).val.slice 0 total.val))).take n.val ⦄ := by
  unfold mid.slhdsa.Hasher.sha2_lanes_loop1
  apply loop.spec_decr_nat (fun x => lanes - x.1.start.val)
    (fun x => x.1.end.val = lanes ∧ x.1.start.val ≤ lanes ∧
      ∀ j < x.1.start.val, nodeBytes n.val x.2.val[j]! =
        (sha512 (bv (B ++ (buffers.val[j]!).val.slice 0 total.val))).take n.val)
  · rintro ⟨it, ou⟩ ⟨he', hi', ho'⟩
    simp only at he' hi' ho' ⊢
    unfold mid.slhdsa.Hasher.sha2_lanes_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj : it.start.val < lanes := by omega
      have hol : it.start.val < ou.val.length := by rw [ou.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ou it.start (by simp; omega) as ⟨a, back, ha, hback⟩
      step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice a { «end» := n }
        (by show n.val ≤ 32; omega) as ⟨s, back1, hs1, hsl, hback1⟩
      step as ⟨a1, ha1⟩
      step as ⟨s1, hs1', hsl1⟩
      step with finish_with_spec h512 hasher.sha512 s1 as ⟨a2, ha2⟩
      step as ⟨s2, hs2, hsl2⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s s2 (by rw [hsl, hsl2]) as ⟨s3, hs3⟩
      subst s3
      refine ⟨by rw [hEnd, he'], by omega, ?_, by omega⟩
      intro j hj'
      rw [hback, Std.Array.set_val_eq, get_set _ _ _ _ hol]
      split_ifs with h
      · subst h
        have hs2l : s2.val.length = n.val := hsl2
        have ha8 : n.val ≤ a.val.length := by rw [a.property]; simpa using hn
        rw [nodeBytes_setSlice n.val _ a.val s2.val hs2l ha8 (hback1 s2), hs2, Array.val_to_slice]
        have ha2' : bv a2.val = sha512 (bv (B ++ (buffers.val[it.start.val]!).val.slice 0 total.val)) := by
          rw [ha2, sha512_after _ _ _ hs hB, hs1', Array.val_to_slice, ha1,
            ← getElem!_pos buffers.val it.start.val (by simp; omega), rind.spec.slhdsa.sha512, map_mk_bv]
          rfl
        rw [← ha2']
        simp [bv, List.slice, List.map_take]
      · exact ho' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      intro j hj
      exact ho' j (by omega)
  · exact ⟨he, hi, ho⟩

/-- `sha2_lanes`' copies of the SHA-256 digests: each lane's first `n`
bytes. -/
private theorem copy_loop_spec (n : Usize) (hn : n.val ≤ 32)
    (digests : Std.Array (Std.Array U8 32#usize) 8#usize) (lanes : Nat) (hl8 : lanes ≤ 8)
    (iter : core.ops.range.Range Usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize)
    (he : iter.end.val = lanes) (hi : iter.start.val ≤ lanes)
    (ho : ∀ j < iter.start.val, nodeBytes n.val out.val[j]! = nodeBytes n.val digests.val[j]!) :
    mid.slhdsa.Hasher.sha2_lanes_loop2 iter out n digests ⦃ r =>
      ∀ j < lanes, nodeBytes n.val r.val[j]! = nodeBytes n.val digests.val[j]! ⦄ := by
  unfold mid.slhdsa.Hasher.sha2_lanes_loop2
  apply loop.spec_decr_nat (fun x => lanes - x.1.start.val)
    (fun x => x.1.end.val = lanes ∧ x.1.start.val ≤ lanes ∧
      ∀ j < x.1.start.val, nodeBytes n.val x.2.val[j]! = nodeBytes n.val digests.val[j]!)
  · rintro ⟨it, ou⟩ ⟨he', hi', ho'⟩
    simp only at he' hi' ho' ⊢
    unfold mid.slhdsa.Hasher.sha2_lanes_loop2.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, next, ho, hk, hEnd⟩
      subst o
      have hj : it.start.val < lanes := by omega
      have hol : it.start.val < ou.val.length := by rw [ou.property]; simp; omega
      step with Std.Array.index_mut_usize_spec ou it.start (by simp; omega) as ⟨a, back, ha, hback⟩
      step with Std.Array.index_mut_SliceIndexRangeToUsizeSlice a { «end» := n }
        (by show n.val ≤ 32; omega) as ⟨s, back1, hs1, hsl, hback1⟩
      step as ⟨a1, ha1⟩
      step as ⟨s1, hs1', hsl1⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s s1 (by rw [hsl, hsl1]) as ⟨s2, hs2⟩
      subst s2
      refine ⟨by rw [hEnd, he'], by omega, ?_, by omega⟩
      intro j hj'
      rw [hback, Std.Array.set_val_eq, get_set _ _ _ _ hol]
      split_ifs with h
      · subst h
        have hs1l : s1.val.length = n.val := hsl1
        have ha8 : n.val ≤ a.val.length := by rw [a.property]; simpa using hn
        rw [nodeBytes_setSlice n.val _ a.val s1.val hs1l ha8 (hback1 s1), hs1', Array.val_to_slice, ha1,
          ← getElem!_pos digests.val it.start.val (by simp; omega)]
        simp [bv, nodeBytes, List.slice, List.map_take]
      · exact ho' j (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, next, ho, _⟩
      subst o
      simp only [WP.spec_ok]
      intro j hj
      exact ho' j (by omega)
  · exact ⟨he, hi, ho⟩

private theorem loop3_eq (iter : core.ops.range.Range Usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize)
    (n : Usize) (digests : Std.Array (Std.Array U8 32#usize) 8#usize) :
    mid.slhdsa.Hasher.sha2_lanes_loop3 iter out n digests =
      mid.slhdsa.Hasher.sha2_lanes_loop2 iter out n digests := by
  unfold mid.slhdsa.Hasher.sha2_lanes_loop3 mid.slhdsa.Hasher.sha2_lanes_loop2
  rfl

/-- `sha2_lanes`: the first `lanes` of eight hashes under SHA-2, each
lane's `ADRSc || M` laid out in a buffer of `CAP` bytes. -/
theorem sha2_lanes_spec (hg : Glue) (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (hk : Keyed P hasher) (hfam : P.family = .sha2)
    (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n) (hP : P.n = 16 ∨ P.n = 24 ∨ P.n = 32)
    (CAP : Usize) (hCAP : CAP.val ≤ 2166) {S : Usize} (inputs : Std.Array (Std.Array U8 S) 8#usize)
    (len lanes : Usize) (addrs : Std.Array Address 8#usize)
    (out : Std.Array (Std.Array U8 32#usize) 8#usize) (h0 : 0 < lanes.val) (h8 : lanes.val ≤ 8)
    (hlen : P.n ≤ len.val) (hS : len.val ≤ S.val) (hcap : 22 + len.val ≤ CAP.val) :
    mid.slhdsa.Hasher.sha2_lanes CAP inst hasher inputs len lanes addrs out ⦃ r => ∀ j < lanes.val,
      nodeBytes P.n r.val[j]! = Th P (nodeBytes P.n hasher.pk_seed) (bytes addrs.val[j]!)
        ((inputs.val[j]!.val.take len.val).map (·.bv)) ⦄ := by
  have hn32 : P.n ≤ 32 := by omega
  unfold mid.slhdsa.Hasher.sha2_lanes
  simp only [hN, bind_ok]
  step as ⟨total, htotal⟩
  have htc : total.val ≤ CAP.val := by omega
  step with fill_loop_spec inputs len addrs total htotal htc hS lanes.val h8
    { start := 0#usize, «end» := lanes } (Std.Array.repeat 8#usize (Std.Array.repeat CAP 0#u8)) rfl (by scalar_tac)
    (fun j hj _ => by rw [repeat_get _ _ _ hj, Std.Array.repeat_val]) (fun j hj => by scalar_tac)
    as ⟨buffers1, hbuf⟩
  -- Each lane's message: `PK.seed || toByte(0, b - n)`, its address, and its input.
  have hmsg : ∀ (B : List U8) (b : Nat), bv B = nodeBytes P.n hasher.pk_seed ++ toByte 0 (b - P.n) →
      ∀ j < lanes.val, bv (B ++ (buffers1.val[j]!).val.slice 0 total.val) =
        nodeBytes P.n hasher.pk_seed ++ toByte 0 (b - P.n) ++ compress (bytes addrs.val[j]!) ++
          (inputs.val[j]!.val.take len.val).map (·.bv) := by
    intro B b hB j hj
    have := hbuf j hj
    simp only [bv, List.map_append] at this hB ⊢
    rw [hB, this]
    simp only [List.append_assoc]
  simp only [loop3_eq]
  split
  split
  · rename_i h24 hlt
    have h24' : 24 ≤ P.n := by rw [← hn]; scalar_tac
    have hc : P.cat1 = false := by simp [Params.cat1]; omega
    have hlt' : P.n < len.val := by rw [← hn]; scalar_tac
    apply WP.spec_mono (sha512_loop_spec h512 hasher (seedBlock P.n 128 hasher.pk_seed)
      (hk.sha512 hfam h24') (by simp [seedBlock]; omega) n total (by omega) htc buffers1 lanes.val h8
      { start := 0#usize, «end» := lanes } out rfl (by scalar_tac) (fun j hj => by scalar_tac))
    intro r hr j hj
    rw [← hn, hr j hj, hn, hmsg _ 128 (bv_seedBlock P.n 128 hasher.pk_seed) j hj,
      Th_long P _ _ _ (by simp; omega)]
    simp only [T, hfam, hc]
  all_goals
    have hTh : ∀ (ADRS M : List Byte), M.length = len.val →
        Th P (nodeBytes P.n hasher.pk_seed) ADRS M =
          (rind.spec.sha256.hash (nodeBytes P.n hasher.pk_seed ++ toByte 0 (64 - P.n) ++ compress ADRS ++ M)).take P.n := by
      have hcase : P.n < 24 ∨ len.val = P.n := by rw [← hn]; scalar_tac
      intro ADRS M hM
      unfold Th
      split_ifs with h
      · simp [F, hfam]
      · have hc : P.cat1 = true := by simp [Params.cat1]; omega
        simp [T, hfam, hc]
    step*
    -- The messages: lane `j`'s buffer, to `total` bytes.
    have hm : ∀ j < 8, (s8.val[j]!).val = (buffers1.val[j]!).val.slice 0 total.val := by
      intro j hj
      interval_cases j <;>
        simp [s8_post, Array.make_val, Array.val_to_slice, s_post, s1_post, s2_post, s3_post, s4_post,
          s5_post, s6_post, s7_post, a1_post, a2_post, a3_post, a4_post, a5_post, a6_post, a7_post,
          a8_post]
    have hs9 : ∀ j < lanes.val, s9.val[j]! = s8.val[j]! := by
      intro j hj
      rw [s9_post2, getElem!_take_lt _ _ _ hj]
    have hml : ∀ j < lanes.val, (s9.val[j]!).length = total.val := by
      intro j hj
      show (s9.val[j]!).val.length = _
      rw [hs9 j hj, hm j (by omega)]
      simp [List.slice]
      omega
    step with finish_x8_spec hg hb h3 (seedBlock P.n 64 hasher.pk_seed) hasher.sha256 s9 (hk.sha256 hfam)
      ⟨by omega, by omega⟩ (fun j hj => by rw [hml j (by omega), hml 0 (by omega)])
      (by rw [hml 0 (by omega)]; simp [seedBlock]; scalar_tac) as ⟨digests, hd⟩
    apply WP.spec_mono (copy_loop_spec n (by omega) digests lanes.val h8
      { start := 0#usize, «end» := lanes } out rfl (by scalar_tac) (fun j hj => by scalar_tac))
    intro r hr j hj
    rw [← hn, hr j hj, hn, nodeBytes, ← List.map_take]
    have := hd j (by omega)
    simp only [bv] at this
    rw [List.map_take, this, hs9 j hj, hm j (by omega)]
    have := hmsg _ 64 (bv_seedBlock P.n 64 hasher.pk_seed) j hj
    simp only [bv] at this
    rw [this, hTh _ _ (by simp; omega)]

/-- `thash` of two to eight lanes under SHAKE: `shake256_xn` of each lane's
`PK.seed`, address, and input. -/
private theorem thash_shake_spec (hg : Glue) (h3 : RunsSha3) {X PK SK : Type}
    (inst : mid.slhdsa.Params X PK SK) (P : Params) (hasher : mid.slhdsa.Hasher X PK SK)
    (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n) (hn32 : P.n ≤ 32) (hfam : P.family = .shake)
    (hS : inst.SHAKE = ok (P.family == .shake))
    {S : Usize} (inputs : Std.Array (Std.Array U8 S) 8#usize) (len lanes : Usize)
    (addrs : Std.Array Address 8#usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize)
    (h0 : 0 < lanes.val) (h8 : lanes.val ≤ 8) (hS' : len.val ≤ S.val) (h1 : lanes ≠ 1#usize) :
    mid.slhdsa.Hasher.thash inst hasher inputs len lanes addrs out ⦃ r => ∀ j < lanes.val,
      nodeBytes P.n r.val[j]! = Th P (nodeBytes P.n hasher.pk_seed) (bytes addrs.val[j]!)
        ((inputs.val[j]!.val.take len.val).map (·.bv)) ⦄ := by
  unfold mid.slhdsa.Hasher.thash
  simp only [h1, ↓reduceIte, hS, hfam, beq_self_eq_true, hN, bind_ok]
  step*
  -- Lane `j`'s parts: `PK.seed`, its address, and its input.
  have hpart : ∀ j < 8, (part s17 j 0).val = (hasher.pk_seed.val.take n.val) ∧
      (part s17 j 1).val = (addrs.val[j]!).val ∧ (part s17 j 2).val = (inputs.val[j]!).val.take len.val := by
    intro j hj
    interval_cases j <;>
      simp [part, s17_post, Array.make_val, Array.val_to_slice, pk_seed_post2, s_post, s1_post, s2_post,
        s3_post, s4_post, s5_post, s6_post, s7_post, s8_post, s9_post, s10_post, s11_post, s12_post,
        s13_post, s14_post, s15_post, s16_post, a_post, a1_post, a2_post, a3_post, a4_post, a5_post,
        a6_post, a7_post, a8_post, a9_post, a10_post, a11_post, a12_post, a13_post, a14_post, a15_post,
        List.slice]
  have hs17l : s17.val.length = 8 := by simp [s17_post, Array.make_val, Array.val_to_slice]
  have hs18 : ∀ j < lanes.val, s18.val[j]! = s17.val[j]! := by
    intro j hj
    rw [s18_post2, getElem!_take_lt _ _ _ hj]
  have hpart18 : ∀ j < lanes.val, ∀ q, part s18 j q = part s17 j q := by
    intro j hj q
    simp only [part, hs18 j hj]
  have hSl : S.val = ((inputs.val[0]!).val).length := by simp
  have ha : PartsAgree s18 := by
    intro j hj q hq
    rw [s18_post] at hj
    rw [hpart18 j hj, hpart18 0 h0]
    obtain ⟨p0, p1, p2⟩ := hpart j (by omega)
    obtain ⟨q0, q1, q2⟩ := hpart 0 (by omega)
    have hq3 : q < 3 := hq
    interval_cases q
    · rw [p0, q0]
    · rw [p1, q1]; simp
    · rw [p2, q2]; simp
  step with shake256_xn_spec hg h3 s18 s19 (by decide) (by omega) (by
    rw [s18_post]; simp [Slice.length, s19_post]; omega) ha as ⟨s20, hl20, hs20⟩
  rw [to_slice_mut_back_post]
  intro j hj
  have hj' : j < s18.length := by rw [s18_post]; exact hj
  have hl20' : s20.val.length = (8#usize).val := by
    rw [show s20.val.length = s20.length from rfl, hl20]; simp [Slice.length, s19_post]
  rw [nodeBytes, Std.Array.from_slice_val _ _ hl20']
  have hm : laneMsg s18 j 3 = nodeBytes P.n hasher.pk_seed ++ bytes addrs.val[j]! ++
      (inputs.val[j]!.val.take len.val).map (·.bv) := by
    obtain ⟨p0, p1, p2⟩ := hpart j (by omega)
    show laneMsg s18 j (0 + 1 + 1 + 1) = _
    rw [laneMsg_succ _ _ _ (by decide),
      laneMsg_succ _ _ _ (by decide), laneMsg_succ _ _ _ (by decide), laneMsg_zero,
      hpart18 j hj, hpart18 j hj, hpart18 j hj, p0, p1, p2]
    simp [bv, nodeBytes, bytes, List.map_take, hn]
  have := hs20 j hj'
  simp only [bv] at this
  rw [List.map_take, this, hm, shake256_take _ _ _ (by omega)]
  unfold Th
  split_ifs <;> simp [F, T, hfam]

/-! ## The hasher -/

/-- `thash`: the first `lanes` of eight hashes at once, each under its own
address. -/
theorem thash_spec (hg : Glue) (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hasher : mid.slhdsa.Hasher X PK SK) (hk : Keyed P hasher) (n : Usize) (hN : inst.N = ok n)
    (hn : n.val = P.n) (hP : P.n = 16 ∨ P.n = 24 ∨ P.n = 32)
    (hS : inst.SHAKE = ok (P.family == .shake)) {S : Usize}
    (inputs : Std.Array (Std.Array U8 S) 8#usize) (len lanes : Usize)
    (addrs : Std.Array Address 8#usize) (out : Std.Array (Std.Array U8 32#usize) 8#usize)
    (h0 : 0 < lanes.val) (h8 : lanes.val ≤ 8) (hlen : P.n ≤ len.val) (hlS : len.val ≤ S.val)
    (hS2 : S.val ≤ 2144) :
    mid.slhdsa.Hasher.thash inst hasher inputs len lanes addrs out ⦃ r => ∀ j < lanes.val,
      nodeBytes P.n r.val[j]! = Th P (nodeBytes P.n hasher.pk_seed) (bytes addrs.val[j]!)
        ((inputs.val[j]!.val.take len.val).map (·.bv)) ⦄ := by
  have hn32 : P.n ≤ 32 := by omega
  by_cases h1 : lanes = 1#usize
  · unfold mid.slhdsa.Hasher.thash
    simp only [h1, ↓reduceIte]
    step as ⟨a, ha⟩
    step as ⟨s, hs, hsl⟩
    step as ⟨a1, ha1⟩
    step with thash1_spec hb h512 h3 inst P hasher hk n hN hn hP hS s a1 (by rw [hsl]; exact hlen)
      (by rw [hsl]; omega) as ⟨o, ho⟩
    step as ⟨r, hr⟩
    rename_i j hj
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    rw [hr, Std.Array.set_val_eq, get_set _ _ _ _ (by simp), ite_eq_left (by simp), ho, ha1,
      ← getElem!_pos addrs.val 0 (by simp), hs, ha, ← getElem!_pos inputs.val 0 (by simp)]
    simp [bv, List.slice, Array.val_to_slice]
  · cases hfam : P.family with
    | shake =>
      exact thash_shake_spec hg h3 inst P hasher n hN hn hn32 hfam hS inputs len lanes addrs out h0 h8
        hlS h1
    | sha2 =>
      unfold mid.slhdsa.Hasher.thash
      simp only [h1, ↓reduceIte, hS, hfam, bind_ok, mid.slhdsa.MAX_N]
      simp only [show ((Family.sha2 : Family) == .shake) = false by rfl, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i, hi⟩
      split
      · rename_i hSi
        exact sha2_lanes_spec hg hb h512 h3 inst P hasher hk hfam n hN hn hP _ (by simp) inputs len lanes
          addrs out h0 h8 hlen hlS (by scalar_tac)
      · exact sha2_lanes_spec hg hb h512 h3 inst P hasher hk hfam n hN hn hP _ (by simp) inputs len lanes
          addrs out h0 h8 hlen hlS (by simp; omega)

/-- A keyed hasher computes FIPS 205's hashes. -/
theorem hashes_of_keyed (hg : Glue) (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    {X PK SK : Type} (inst : mid.slhdsa.Params X PK SK) (P : Params)
    (hP : P.n = 16 ∨ P.n = 24 ∨ P.n = 32) (n : Usize) (hN : inst.N = ok n) (hn : n.val = P.n)
    (hS : inst.SHAKE = ok (P.family == .shake)) (hasher : mid.slhdsa.Hasher X PK SK)
    (hk : Keyed P hasher) :
    Hashes inst P hasher (nodeBytes P.n hasher.pk_seed) (nodeBytes P.n hasher.sk_seed) :=
  ⟨rfl, fun input addr h1 h2 => thash1_spec hb h512 h3 inst P hasher hk n hN hn hP hS input addr h1 h2,
    fun inputs len lanes addrs out h1 h2 h3' h4 h5 =>
      thash_spec hg hb h512 h3 inst P hasher hk n hN hn hP hS inputs len lanes addrs out h1 h2 h3' h4 h5⟩

end rind.x86_64.SlhDsaLanes
