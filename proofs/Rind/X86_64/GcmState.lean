module
public import Rind.X86_64.Aes.Funs
public import Rind.X86_64.AesGcmAead
public import Rind.GcmStreamProof
public import Rind.Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.gcm
open rind.vale hiding xorBytes

/-!
# Incremental AES-GCM's translated steps

Aeneas translates `GcmSealer`'s state and the three steps over it, which take
the key as an argument. Each step keeps `GcmStreamProof`'s invariant for any
key whose translated CTR and GHASH methods meet `Correct`.
-/

namespace rind.x86_64.aes.mid.gcm_sealer

private theorem setSlice!_eq {α : Type _} (l t : List α) (i : Nat) (h : i + t.length ≤ l.length) :
    l.setSlice! i t = l.take i ++ t ++ l.drop (i + t.length) := by
  simp only [List.setSlice!, show min t.length (l.length - i) = t.length by omega, List.take_length]

theorem padded_spec (bytes : Slice U8) (h : bytes.length ≤ 16) :
    mid.gcm_sealer.padded bytes ⦃ b => b.val = pad bytes.val ⦄ := by
  unfold mid.gcm_sealer.padded
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨s1, hs1⟩
  rw [hback, hs1]
  have hl : bytes.val.length ≤ 16 := h
  rw [setSlice!_eq _ _ _ (by simp; omega)]
  simp only [Array.repeat_val, List.take_zero, List.nil_append, Nat.zero_add, List.drop_replicate, pad]
  rfl

private theorem xorBytes_getElem! (a b : Bytes) (j : Nat) (h : j < a.length) (hb : a.length ≤ b.length) :
    (xorBytes a b)[j]! = ⟨a[j]!.bv ^^^ b[j]!.bv⟩ := by
  rw [getElem!_pos _ j (by simp [xorBytes]; omega), getElem!_pos a j h, getElem!_pos b j (by omega)]
  simp [xorBytes]

/-- The saved stream from `offset` on encrypts `input`, which also overwrites it. -/
theorem xor_saved_block_spec (input : Slice U8) (block : Block) (offset : Usize)
    (h : offset.val + input.length ≤ 16) :
    mid.gcm_sealer.xor_saved_block input block offset ⦃ r =>
      r.1.val = xorBytes input.val (block.val.drop offset.val) ∧
      r.2.val = block.val.take offset.val ++ xorBytes input.val (block.val.drop offset.val) ++
        block.val.drop (offset.val + input.length) ⦄ := by
  have hbl : block.val.length = 16 := block.property
  have hil : input.val.length = input.length := rfl
  unfold mid.gcm_sealer.xor_saved_block mid.gcm_sealer.xor_saved_block_loop
  apply loop.spec_decr_nat (fun p => input.length - p.2.2.val)
    (fun p => p.2.2.val ≤ input.length ∧ p.1.length = input.length ∧
      (∀ j < input.length, p.1.val[j]! = if j < p.2.2.val
        then ⟨input.val[j]!.bv ^^^ block.val[offset.val + j]!.bv⟩ else input.val[j]!) ∧
      (∀ j < 16, p.2.1.val[j]! = if offset.val ≤ j ∧ j < offset.val + p.2.2.val
        then ⟨input.val[j - offset.val]!.bv ^^^ block.val[j]!.bv⟩ else block.val[j]!))
  · rintro ⟨inp, blk, i⟩ ⟨hi, hil', hinp, hblk⟩
    simp only at hi hil' hinp hblk ⊢
    have hblkl : blk.val.length = 16 := blk.property
    unfold mid.gcm_sealer.xor_saved_block_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < input.length := by rw [← hil']; exact hlt
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5, hi5bv⟩
      step as ⟨inp1, hinp1⟩
      step as ⟨i6, hi6⟩
      step as ⟨a, ha⟩
      step as ⟨i7, hi7⟩
      have h3 : i3 = block.val[offset.val + i.val]! := by
        rw [hi3, ← getElem!_pos, hi2, hblk _ (by omega), ite_eq_right (by omega)]
      have h4 : i4 = input.val[i.val]! := by
        rw [hi4, ← getElem!_pos, hinp _ hlt', ite_eq_right (by omega)]
      have h5 : i5 = ⟨input.val[i.val]!.bv ^^^ block.val[offset.val + i.val]!.bv⟩ := by
        rw [UScalar.eq_equiv_bv_eq, hi5bv, h3, h4]
      have hinp1v : inp1.val = inp.val.set i.val i5 := by rw [hinp1, Slice.set_val_eq]
      have h6 : i6 = i5 := by
        rw [hi6, ← getElem!_pos, hinp1v, rind.Loop.getElem!_set_self _ _ _ (by simp [Slice.length] at hil'; omega)]
      refine ⟨by omega, by simp [Slice.length, hinp1v] at hil' ⊢; omega, fun j hj => ?_, fun j hj => ?_, by omega⟩
      · rw [hinp1v]
        by_cases hji : j = i.val
        · subst hji
          rw [rind.Loop.getElem!_set_self _ _ _ (by simp [Slice.length] at hil'; omega), ite_eq_left (by omega), h5]
        · rw [rind.Loop.getElem!_set_ne _ _ _ _ (Ne.symm hji), hinp j hj]
          split_ifs <;> first | rfl | (exfalso; omega)
      · rw [ha, Array.set_val_eq]
        by_cases hji : j = i2.val
        · rw [hji, rind.Loop.getElem!_set_self _ _ _ (by omega), ite_eq_left (by omega), h6, h5, hi2]
          simp
        · rw [rind.Loop.getElem!_set_ne _ _ _ _ (Ne.symm hji), hblk j hj]
          split_ifs <;> first | rfl | (exfalso; omega)
    · rename_i hge
      have hi' : i.val = input.length := by
        have : ¬ i.val < inp.length := by simpa using hge
        omega
      simp only [WP.spec_ok]
      rw [hi'] at hinp hblk
      have hxl : (xorBytes input.val (block.val.drop offset.val)).length = input.length := by
        simp [xorBytes]; omega
      refine ⟨List.ext_getElem (by simp [Slice.length] at hil' ⊢; omega) fun j h1 h2 => ?_,
        List.ext_getElem (by simp [List.length_append, hxl]; omega) fun j h1 h2 => ?_⟩
      · have hj : j < input.length := by simp [Slice.length] at hil'; omega
        rw [← getElem!_pos, ← getElem!_pos, hinp j hj, ite_eq_left hj,
          xorBytes_getElem! _ _ _ (by omega) (by simp; omega), List.getElem!_drop]
      · have hj : j < 16 := by simpa using h1
        rw [← getElem!_pos, ← getElem!_pos, hblk j hj]
        by_cases hlo : j < offset.val
        · rw [ite_eq_right (by omega), List.append_assoc, getElem!_append_of_lt _ _ (by simp; omega),
            List.getElem!_take_of_lt _ _ _ hlo]
        by_cases hhi : j < offset.val + input.length
        · rw [ite_eq_left (by omega), getElem!_append_of_lt _ _ (by simp [hxl]; omega),
            getElem!_append_of_ge _ _ (by simp; omega),
            xorBytes_getElem! _ _ _ (by simp; omega) (by simp; omega), List.getElem!_drop]
          simp only [List.length_take, show min offset.val block.val.length = offset.val by omega,
            show offset.val + (j - offset.val) = j by omega]
        · rw [ite_eq_right (by omega), getElem!_append_of_ge _ _ (by simp [hxl]; omega), List.getElem!_drop]
          simp only [List.length_append, List.length_take, hxl,
            show min offset.val block.val.length = offset.val by omega]
          congr 1
          omega
  · refine ⟨by simp, rfl, fun j hj => by simp, fun j hj => by simp⟩

theorem chunk_blocks_eq : mid.gcm_sealer.CHUNK_BLOCKS = 192#usize := by
  unfold mid.gcm_sealer.CHUNK_BLOCKS; rfl

variable {cap : Nat}

/-- Whole blocks at a boundary encrypt and hash a chunk at a time. -/
theorem crypt_blocks_spec {d : Spec} (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g))
    (counter : U32) (xi : Block) (blocks : Slice U8) (b : Bytes) {c : Bytes}
    (hs : Boundary d ⟨counter.val, xi, b⟩ c) (hb : blocks.length % 16 = 0) :
    mid.gcm_sealer.crypt_blocks g d.nonce counter xi blocks ⦃ r =>
      Output d (16 + c.length) blocks.val r.2.2.val ∧
      Boundary d ⟨r.1.val, r.2.1, b⟩ (c ++ r.2.2.val) ⦄ := by
  have hbl : blocks.val.length = blocks.length := rfl
  unfold mid.gcm_sealer.crypt_blocks mid.gcm_sealer.crypt_blocks_loop
  apply loop.spec_decr_nat (fun p => blocks.length - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ blocks.length ∧ p.2.2.2.val % 16 = 0 ∧ p.2.2.1.length = blocks.length ∧
      ∃ out : Bytes, out.length = p.2.2.2.val ∧ p.2.2.1.val = out ++ blocks.val.drop p.2.2.2.val ∧
        Output d (16 + c.length) (blocks.val.take p.2.2.2.val) out ∧
        Boundary d ⟨p.1.val, p.2.1, b⟩ (c ++ out))
  · rintro ⟨cu, x, blk, done⟩ ⟨hd, hdm, hblk, out, hol, hv, ho, hbd⟩
    simp only at hd hdm hblk hol hv ho hbd ⊢
    unfold mid.gcm_sealer.crypt_blocks_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : done.val < blocks.length := by rw [← hblk]; exact hlt
      simp only [chunk_blocks_eq]
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨n, hn⟩
      have hn' : n.val = min (blocks.length - done.val) 3072 := by
        rw [hn, core.cmp.impls.OrdUsize.min_val, hi3, hi2, Slice.len_val, hblk]
      step as ⟨s, back0, hsv, hsl, hback0⟩
      have hsv' : s.val = blocks.val.drop done.val := by rw [hsv, hv, List.drop_left' hol]
      step as ⟨chunk, back, hcv, hcl, hback⟩
      have hchunk : chunk.val = (blocks.val.drop done.val).take n.val := by
        rw [hcv, List.slice, hsv', List.drop_zero, Nat.sub_zero]
      apply WP.spec_bind (hbd.ctr h cu rfl chunk (by rw [hcl]; omega))
      intro chunk1 hc1
      have hc1l : chunk1.val.length = n.val := by rw [hc1.1, ← hcl]
      apply WP.spec_bind (as_blocks chunk1 (by rw [hc1l]; omega))
      rintro ⟨bs, rest⟩ ⟨hbs, -⟩
      simp only at hbs ⊢
      apply WP.spec_bind (h.ghash x bs (by rw [hbs]; exact chunk1.property) (by rw [hbs, hc1l]; have := h.chunk; omega))
      intro x1 hx1
      rw [hbs] at hx1
      step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨cu1, hcu1⟩
      step as ⟨done2, hd2⟩
      have hn6 : i6.val = n.val / 16 := by
        rw [hi6, UScalar.cast_val_eq, UScalarTy.U32_numBits_eq, hi5]
        exact Nat.mod_eq_of_lt (by omega)
      have hbl : blocks.val.length = blocks.length := rfl
      have hbv : (back0 (back chunk1)).val = (out ++ chunk1.val) ++ blocks.val.drop done2.val := by
        have hs1 : (back chunk1).val = chunk1.val ++ blocks.val.drop done2.val := by
          rw [hback, setSlice!_eq _ _ _ (by rw [hsv', List.length_drop, hc1l]; omega), hsv',
            List.drop_drop, hc1l, hd2]
          simp only [List.take_zero, List.nil_append, Nat.zero_add]
        have hs1l : (back chunk1).val.length = blocks.length - done.val := by
          rw [hs1, List.length_append, List.length_drop, hc1l, hd2]; omega
        have hblkl : blk.val.length = blocks.length := hblk
        have ht : blk.val.take done.val = out := by rw [hv, List.take_left' hol]
        have hd : blk.val.drop (done.val + (back chunk1).val.length) = [] :=
          List.drop_eq_nil_of_le (by rw [hs1l]; omega)
        rw [hback0, setSlice!_eq _ _ _ (by rw [hs1l]; omega), ht, hd, hs1, List.append_nil,
          List.append_assoc]
      refine ⟨by omega, by omega, by simp [Slice.length, hbv, hc1l]; omega,
        ⟨out ++ chunk1.val, by simp [hol, hc1l]; omega, hbv, ?_, ?_⟩, by omega⟩
      · have hsplit : blocks.val.take done2.val = blocks.val.take done.val ++ chunk.val := by
          rw [hchunk, ← List.take_add, hd2]
        rw [hsplit]
        apply ho.append
        simpa only [List.length_take, show min done.val blocks.val.length = done.val by omega,
          List.length_append, hol, Nat.add_assoc] using hc1
      · rw [hcu1, core.num.U32.wrapping_add_val_eq, hn6, ← List.append_assoc]
        simp only [UScalar.size, UScalarTy.numBits]
        exact hbd.extend chunk1.val (n.val / 16) (by omega) x1 hx1 b
    · rename_i hge
      have hd' : done.val = blocks.length := by
        have : ¬ done.val < blk.length := by simpa using hge
        omega
      simp only [WP.spec_ok]
      rw [hd', List.take_of_length_le (by omega)] at ho
      rw [hd', List.drop_eq_nil_of_le (by omega), List.append_nil] at hv
      rw [hv]
      exact ⟨ho, hbd⟩
  · exact ⟨by simp, by simp, rfl, [], rfl, by simp, Output.nil, by simpa using hs⟩

theorem crypt_blocks_nil (g : mid.aes_gcm.AesGcm) (nonce : Std.Array U8 12#usize) (counter : U32)
    (xi : Block) (blocks : Slice U8) (h : blocks.length = 0) :
    mid.gcm_sealer.crypt_blocks g nonce counter xi blocks = ok (counter, xi, blocks) := by
  unfold mid.gcm_sealer.crypt_blocks mid.gcm_sealer.crypt_blocks_loop
  unfold loop
  simp [mid.gcm_sealer.crypt_blocks_loop.body, h]

/-- Whole blocks continue a boundary, and none leave a part block as it is. -/
theorem crypt_blocks_open {d : Spec} (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g))
    (counter : U32) (xi : Block) (blocks : Slice U8) (b : Bytes) {c : Bytes} {Q : Prop}
    (hs : Boundary d ⟨counter.val, xi, b⟩ c ∨ (Q ∧ gcm.Ready d ⟨counter.val, xi, b⟩ c))
    (hq : Q → blocks.length = 0) (hb : blocks.length % 16 = 0) :
    mid.gcm_sealer.crypt_blocks g d.nonce counter xi blocks ⦃ r =>
      Output d (16 + c.length) blocks.val r.2.2.val ∧
      (Boundary d ⟨r.1.val, r.2.1, b⟩ (c ++ r.2.2.val) ∨
        (Q ∧ gcm.Ready d ⟨r.1.val, r.2.1, b⟩ (c ++ r.2.2.val))) ⦄ := by
  rcases hs with hs | ⟨hq', hs⟩
  · exact WP.spec_mono (crypt_blocks_spec g h counter xi blocks b hs hb) fun r hr => ⟨hr.1, .inl hr.2⟩
  · have hl := hq hq'
    have hv : blocks.val = [] := List.eq_nil_of_length_eq_zero hl
    rw [crypt_blocks_nil g d.nonce counter xi blocks hl, WP.spec_ok]
    simp only [hv, List.append_nil]
    exact ⟨Output.nil, .inr ⟨hq', hs⟩⟩

theorem max_len_spec : mid.gcm_sealer.MAX_LEN ⦃ m => m.val = limit ⦄ := by
  unfold mid.gcm_sealer.MAX_LEN
  step*
  simp_all [Nat.shiftLeft_eq, U64.size, U64.numBits, limit]

/-- What the invariant reads of the translated state. -/
def sealCursor (st : mid.gcm_sealer.State) : Cursor := ⟨st.counter.val, st.xi, st.block.val⟩

/-- A seal under `d` that has returned ciphertext `c`. -/
structure Sealing (d : Spec) (st : mid.gcm_sealer.State) (c : Bytes) : Prop where
  nonce : st.nonce = d.nonce
  aad : st.aad_len.val = d.aad.length
  len : st.len.val = c.length
  limit : c.length ≤ limit
  ready : gcm.Ready d (sealCursor st) c

theorem poly_zero : poly (Std.Array.repeat 16#usize 0#u8) = 0 := by
  rw [poly, show blockBE (Std.Array.repeat 16#usize 0#u8).val = 0 by decide, toPoly_zero]

private theorem one_block' (a : Block) (hp) :
    (Std.Array.to_slice (Std.Array.make 1#usize [a] hp)).val.flatMap (·.val) = a.val := by
  simp [Std.Array.to_slice, Std.Array.make]

private theorem one_block (a : Block) :
    (lift (Std.Array.to_slice (Std.Array.make 1#usize [a]))) ⦃ s => s.val.flatMap (·.val) = a.val ⦄ := by
  simp [lift, Std.Array.to_slice, Std.Array.make]

/-- Starting hashes the AAD: its whole blocks, then its padded tail. `hcap` is
the backend's limit on one GHASH call, where it is below AES-GCM's own. -/
theorem new_spec {d : Spec} (he : ∃ e, low.entry.Entry.new_secret = ok e) (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g))
    (aad : Slice U8) (ha : aad.val = d.aad) (hcap : aad.length < 2^61 → aad.length < cap) :
    mid.gcm_sealer.State.new g d.nonce aad ⦃ r =>
      if 2^61 ≤ aad.length then r = .Err .WrongLength else ∃ st, r = .Ok st ∧ Sealing d st [] ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.gcm_sealer.State.new
  apply WP.spec_bind (check_gcm_lengths_eq _ _)
  rintro r rfl
  rw [Slice.len_val]
  by_cases hl : 2 ^ 61 ≤ aad.length
  · simp only [hl, true_or, ite_true, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]
  simp only [hl, show ¬ (2^36 - 32 < (0#usize).val) by decide, or_self, ite_false,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, he]
  have hal : aad.val.length = d.aad.length := by rw [ha]
  apply WP.spec_bind (as_chunks_split aad)
  rintro ⟨blocks, tail⟩ ⟨hbs, ht⟩
  simp only at hbs ht ⊢
  apply WP.spec_bind (h.ghash _ blocks (by rw [hbs]; exact (List.length_take_le' _ _).trans aad.property)
    (by rw [hbs]; exact (List.length_take_le' _ _).trans_lt (hcap (not_le.mp hl))))
  intro xi1 hx1
  rw [hbs, poly_zero, ha, show aad.length = d.aad.length from hal] at hx1
  step as ⟨b, hb⟩
  have htl : tail.val.length < 16 := by rw [ht, List.length_drop]; simp [Slice.length]; omega
  apply WP.spec_bind (Pₘ := fun xi2 => if d.aad.drop (16 * (d.aad.length / 16)) = [] then xi2 = xi1
      else poly xi2 = hash d (poly xi1) (pad (d.aad.drop (16 * (d.aad.length / 16)))))
  · have ht' : tail.val = d.aad.drop (16 * (d.aad.length / 16)) := by
      rw [ht, ha, show aad.length = d.aad.length from hal]
    by_cases hz : tail.length = 0
    · have : tail.val = [] := List.eq_nil_of_length_eq_zero hz
      have hbt : b = true := by rw [hb]; exact hz
      simp only [hbt, ↓reduceIte, WP.spec_ok, ← ht', this]
    · have : tail.val ≠ [] := fun e => hz (by simp [Slice.length, e])
      have hbt : b = false := Bool.eq_false_iff.mpr fun h' => hz (cast hb h')
      simp only [hbt, Bool.false_eq_true, ↓reduceIte, ← ht', this]
      apply WP.spec_bind (padded_spec tail (by simp [Slice.length]; omega))
      intro a hav
      apply WP.spec_bind (one_block a)
      intro s1 hs1
      apply WP.spec_mono (h.ghash xi1 s1 (by rw [hs1, hav, length_pad (by omega)]; scalar_tac)
        (by rw [hs1, hav, length_pad (by omega)]; have := h.chunk; omega))
      intro xi2 hx2
      rwa [hs1, hav] at hx2
  intro xi2 hx2
  step as ⟨i2, hi2⟩
  refine ⟨_, rfl, ⟨rfl, ?_, rfl, by simp [limit], ?_⟩⟩
  · rw [hi2, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Slice.len_val,
      Nat.mod_eq_of_lt (show aad.length < 2 ^ 64 by omega), show aad.length = d.aad.length from hal]
  · exact start _ hx1 hx2

set_option maxHeartbeats 1000000 in
/-- A piece encrypts under the stream after the bytes already returned, and
keeps the invariant, unless the message would pass `limit`. -/
theorem update_spec {d : Spec} (he : ∃ e, low.entry.Entry.new_secret = ok e) (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g))
    {st : mid.gcm_sealer.State} {c : Bytes} (hs : Sealing d st c) (input : Slice U8) :
    mid.gcm_sealer.State.update st g input ⦃ r =>
      if limit < c.length + input.length then r = (.Err .WrongLength, st, input)
      else r.1 = .Ok () ∧ Output d (16 + c.length) input.val r.2.2.val ∧
        Sealing d r.2.1 (c ++ r.2.2.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  have hil : input.val.length = input.length := rfl
  have hlim : limit < 2 ^ 64 - 1 := by decide
  unfold mid.gcm_sealer.State.update
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = input.length := by
    rw [hi1, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (usize_lt _), Slice.len_val]
  have hc := U64.checked_add_bv_spec st.len i1
  simp only [lift, bind_ok]
  rcases ho : U64.checked_add st.len i1 with _ | len
  · rw [ho] at hc
    have : limit < c.length + input.length := by
      simp only [U64.max, U64.numBits, UScalarTy.numBits] at hc; rw [← hs.len, ← hi1v]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  rw [ho] at hc
  obtain ⟨-, hlen, -⟩ := hc
  rw [hs.len, hi1v] at hlen
  simp only
  apply WP.spec_bind max_len_spec
  intro m hm
  by_cases hle : len ≤ m
  swap
  · have : limit < c.length + input.length := by
      have : ¬ len.val ≤ m.val := hle
      omega
    simp only [hle, ↓reduceIte, WP.spec_ok, this]
  have hle' : c.length + input.length ≤ limit := by
    have : len.val ≤ m.val := hle
    omega
  simp only [hle, ↓reduceIte, he, bind_ok, show ¬ limit < c.length + input.length by omega]
  have hbl : st.block.val.length = 16 := st.block.property
  step as ⟨i3, hi3⟩
  set pos := UScalar.cast UScalarTy.Usize i3 with hpos
  have hposv : pos.val = c.length % 16 := by
    rw [hpos, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), hi3, hs.len]
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  set head := core.cmp.impls.OrdUsize.min i5 input.len with hhead
  have hheadv : head.val = min ((16 - c.length % 16) % 16) input.length := by
    rw [hhead, core.cmp.impls.OrdUsize.min_val, hi5, hi4, hposv, Slice.len_val]
  step as ⟨s, back, hsv, hsl, hback⟩
  have hsv' : s.val = input.val.take head.val := by simp [hsv, List.slice]
  apply WP.spec_bind (xor_saved_block_spec s st.block pos (by omega))
  rintro ⟨s1, a⟩ ⟨hs1, ha⟩
  simp only at hs1 ha ⊢
  rw [hs.nonce]
  have hsl' : s.val.length = head.val := hsl
  have hs1l : s1.val.length = head.val := by rw [hs1]; simp [xorBytes, hsl']; omega
  have hb1 : (back s1).val = s1.val ++ input.val.drop head.val := by
    rw [hback, setSlice!_eq _ _ _ (by rw [hs1l]; omega)]; simp [hs1l]
  rw [← hs1, show s.length = head.val from hsl] at ha
  apply WP.spec_bind (Pₘ := fun p : Block × Slice U8 =>
    Output d (16 + c.length) s.val s1.val ∧ p.2.val = s1.val ++ input.val.drop head.val ∧
    (Boundary d ⟨st.counter.val, p.1, a.val⟩ (c ++ s1.val) ∨
      (head.val = input.length ∧ gcm.Ready d ⟨st.counter.val, p.1, a.val⟩ (c ++ s1.val))))
  · by_cases hp : c.length % 16 = 0
    · have hp' : (pos != 0#usize) = false := by
        rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [hposv, hp]; rfl)
      have hh0 : head.val = 0 := by rw [hheadv, hp]; simp
      have hsn : s.val = [] := List.eq_nil_of_length_eq_zero (by rw [hsl', hh0])
      have hs1n : s1.val = [] := List.eq_nil_of_length_eq_zero (by rw [hs1l, hh0])
      have hav : a.val = st.block.val := by rw [ha, hposv, hp, hh0, hs1n]; simp
      simp only [hp', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      have hb := hs.ready.boundary hp
      refine ⟨by rw [hsn, hs1n]; exact Output.nil, hb1, .inl ?_⟩
      rw [hs1n, List.append_nil, hav]
      exact ⟨hb.aligned, hb.count, hb.hashed⟩
    · have hp' : (pos != 0#usize) = true := by
        rw [bne_iff_ne]; intro e; apply hp; rw [← hposv, e]; rfl
      have R := hs.ready.resume hp input.val
      dsimp only [sealCursor] at R
      rw [hil, ← hheadv] at R
      rw [← hposv] at R
      rw [← hsv', ← hs1, ← ha] at R
      obtain ⟨hle16, -, hO, -, hfull, hshort⟩ := R
      simp only [hp', ↓reduceIte]
      step as ⟨i7, hi7⟩
      split
      · rename_i h7
        have h16 : pos.val + head.val = 16 := by rw [← hi7, h7]; rfl
        have hal : a.val.length = 16 := a.property
        apply WP.spec_bind (h.ghash st.xi _ (by rw [one_block', hal]; scalar_tac) (by rw [one_block', hal]; have := h.chunk; omega))
        intro a2 ha2
        rw [one_block'] at ha2
        rw [WP.spec_ok]
        exact ⟨hO, hb1, .inl (hfull h16 a2 ha2)⟩
      · rename_i h7
        have h16 : pos.val + head.val ≠ 16 := fun e => h7 (UScalar.eq_of_val_eq (by rw [hi7, e]; rfl))
        obtain ⟨hn, hr⟩ := hshort h16
        simp only [WP.spec_ok]
        exact ⟨hO, hb1, .inr ⟨hn, hr⟩⟩
  rintro ⟨a1, inout1⟩ ⟨hO, hio, hP⟩
  dsimp only at hio hP ⊢
  have hn1 : inout1.length = input.length := by
    simp only [Slice.length, hio, List.length_append, hs1l, List.length_drop]; omega
  step as ⟨rest, hrest⟩
  step as ⟨i8, hi8⟩
  step as ⟨whole, hwhole⟩
  have hrv : rest.val = input.length - head.val := by rw [hrest, Slice.len_val, hn1]
  have hwv : whole.val = rest.val - rest.val % 16 := by rw [hwhole, hi8]
  step as ⟨s2, back1, hs2v, hs2l, hback1⟩
  have hs2v' : s2.val = input.val.drop head.val := by rw [hs2v, hio, List.drop_left' hs1l]
  step as ⟨s3, back2, hs3v, hs3l, hback2⟩
  have hs3v' : s3.val = (input.val.drop head.val).take whole.val := by
    rw [hs3v, List.slice, hs2v', List.drop_zero, Nat.sub_zero]
  have hs3l' : s3.val.length = whole.val := hs3l
  have hdd : (input.val.drop head.val).drop whole.val = input.val.drop (head.val + whole.val) := by
    simp [List.drop_drop, Nat.add_comm]
  have hsplit : input.val.drop head.val = s3.val ++ input.val.drop (head.val + whole.val) := by
    rw [hs3v', ← hdd, List.take_append_drop]
  apply WP.spec_bind (crypt_blocks_open g h st.counter a1 s3 a.val hP
    (fun hq => by rw [show s3.length = whole.val from hs3l, hwv, hrv, hq]; simp)
    (by rw [show s3.length = whole.val from hs3l, hwv]; omega))
  rintro ⟨i11, a2, s4⟩ ⟨hO2, hP2⟩
  dsimp only at hO2 hP2 ⊢
  have hs4l : s4.val.length = whole.val := by rw [hO2.1, hs3l']
  have hx : (back2 s4).val = s4.val ++ input.val.drop (head.val + whole.val) := by
    rw [hback2, setSlice!_eq _ _ _ (by rw [hs2v', List.length_drop, hs4l]; omega), hs4l, hs2v']
    simp only [List.take_zero, List.nil_append, Nat.zero_add, hdd]
  have hxl : (back2 s4).val.length = input.length - head.val := by
    rw [hx, List.length_append, List.length_drop, hs4l]; omega
  have hb2 : (back1 (back2 s4)).val = s1.val ++ s4.val ++ input.val.drop (head.val + whole.val) := by
    have ht : inout1.val.take head.val = s1.val := by rw [hio, List.take_left' hs1l]
    have hd : inout1.val.drop (head.val + (back2 s4).val.length) = [] :=
      List.drop_eq_nil_of_le (by rw [hxl]; have : inout1.val.length = input.length := hn1; omega)
    rw [hback1, setSlice!_eq _ _ _ (by rw [hxl]; have : inout1.val.length = input.length := hn1; omega),
      ht, hd, hx, List.append_nil, List.append_assoc]
  have hbl2 : (back1 (back2 s4)).val.length = input.length := by
    rw [hb2, List.length_append, List.length_append, hs1l, hs4l, List.length_drop]; omega
  have hin : input.val = s.val ++ s3.val ++ input.val.drop (head.val + whole.val) := by
    rw [List.append_assoc, ← hsplit, hsv', List.take_append_drop]
  have hO12 : Output d (16 + c.length) (s.val ++ s3.val) (s1.val ++ s4.val) := hO.append (by
    have : 16 + (c ++ s1.val).length = 16 + c.length + s.val.length := by
      simp only [List.length_append, hs1l, hsl']; omega
    rwa [this] at hO2)
  apply WP.spec_bind (Pₘ := fun r : U32 × Block × Slice U8 =>
    r.2.2.val.length = input.length ∧ Output d (16 + c.length) input.val r.2.2.val ∧
      gcm.Ready d ⟨r.1.val, a2, r.2.1.val⟩ (c ++ r.2.2.val))
  · split
    · rename_i hw
      have hw' : whole.val < rest.val := hw
      have hB : Boundary d ⟨i11.val, a2, a.val⟩ (c ++ s1.val ++ s4.val) :=
        hP2.resolve_right fun ⟨hq, _⟩ => by rw [hwv, hrv, hq] at hw'; simp at hw'
      have hz : (Std.Array.repeat 16#usize 0#u8).to_slice.val = gcm.zeros := by
        simp [Std.Array.to_slice, gcm.zeros]
      simp only [Std.Array.to_slice_mut]
      apply WP.spec_bind (hB.ctr h i11 rfl _ (by simp only [Slice.length, hz, gcm.zeros]; simp))
      intro s5 hs5
      rw [hz] at hs5
      have hs5l : s5.val.length = 16 := by rw [hs5.1]; simp [gcm.zeros]
      step as ⟨s8, back3, hs8v, hs8l, hback3⟩
      have hs8v' : s8.val = s4.val ++ input.val.drop (head.val + whole.val) := by
        rw [hs8v, hb2, List.append_assoc, List.drop_left' hs1l]
      step as ⟨s9, back4, hs9v, hs9l, hback4⟩
      have hs9v' : s9.val = input.val.drop (head.val + whole.val) := by
        rw [hs9v, hs8v', List.drop_left' hs4l]
      have hT : 0 < s9.val.length ∧ s9.val.length < 16 := by
        rw [hs9v', List.length_drop]; omega
      apply WP.spec_bind (xor_saved_block_spec s9 _ 0#usize (by simp [Slice.length]; omega))
      rintro ⟨s10, a6⟩ ⟨hs10, ha6⟩
      dsimp only at hs10 ha6
      rw [Std.Array.from_slice_val _ _ (show s5.val.length = (16#usize).val from hs5l)] at hs10 ha6
      obtain ⟨hOT, -, hR⟩ := hB.tail s9.val s5.val hT.1 hT.2 hs5
      have hs10l : s10.val.length = s9.val.length := by rw [hs10]; simp [xorBytes, hs5l]; omega
      have h10 : s10.val.length = input.length - (head.val + whole.val) := by
        rw [hs10l, hs9v', List.length_drop]
      have hb4 : (back4 s10).val = s4.val ++ s10.val := by
        have ht : s8.val.take whole.val = s4.val := by rw [hs8v', List.take_left' hs4l]
        have hd : s8.val.drop (whole.val + s10.val.length) = [] := List.drop_eq_nil_of_le (by
          rw [hs8v', List.length_append, hs4l, List.length_drop, h10])
        rw [hback4, setSlice!_eq _ _ _ (by
            rw [hs8v', List.length_append, hs4l, List.length_drop, h10]), ht, hd, List.append_nil]
      have hb3 : (back3 (back4 s10)).val = s1.val ++ s4.val ++ s10.val := by
        have hl4 : (back4 s10).val.length = input.length - head.val := by
          rw [hb4, List.length_append, hs4l, h10]; omega
        have ht : (back1 (back2 s4)).val.take head.val = s1.val := by
          rw [hb2, List.append_assoc, List.take_left' hs1l]
        have hd : (back1 (back2 s4)).val.drop (head.val + (back4 s10).val.length) = [] :=
          List.drop_eq_nil_of_le (by rw [hbl2, hl4]; omega)
        rw [hback3, setSlice!_eq _ _ _ (by rw [hbl2, hl4]; omega), ht, hd, hb4, List.append_nil,
          List.append_assoc]
      refine (WP.spec_ok _).2 ⟨by rw [hb3, List.length_append, List.length_append, hs1l, hs4l, h10]; omega, ?_, ?_⟩
      · rw [hb3, hin]
        refine hO12.append ?_
        have : 16 + c.length + (s.val ++ s3.val).length = 16 + (c ++ s1.val ++ s4.val).length := by
          simp only [List.length_append, hs1l, hs4l, hsl', hs3l']; omega
        rw [this, hs10, ← hs9v']
        exact hOT
      · rw [core.num.U32.wrapping_add_val_eq, ha6, hb3, hs10]
        simpa only [UScalar.size, UScalarTy.numBits, show (0#usize).val = 0 from rfl,
          show (1#u32).val = 1 from rfl, Slice.length, List.take_zero, List.drop_zero, List.nil_append,
          Nat.zero_add, List.append_assoc] using hR
    · rename_i hw
      have hw' : whole.val = rest.val := by
        have : ¬ whole.val < rest.val := hw
        omega
      have hTn : input.val.drop (head.val + whole.val) = [] := List.drop_eq_nil_of_le (by omega)
      rw [WP.spec_ok]
      refine ⟨hbl2, ?_, ?_⟩
      · rw [hb2, hTn, List.append_nil, hin, hTn, List.append_nil]
        exact hO12
      · rw [hb2, hTn, List.append_nil, ← List.append_assoc]
        rcases hP2 with hB | ⟨-, hR⟩
        · exact .whole hB
        · exact hR
  rintro ⟨i13, a3, inout3⟩ ⟨hol, hOut, hR⟩
  simp only [low.ct.public_slice, bind_ok]
  exact (WP.spec_ok _).2 ⟨rfl, hOut, ⟨rfl, hs.aad, by rw [hlen, List.length_append, hol],
    by rw [List.length_append, hol]; exact hle', hR⟩⟩

/-- The lengths block from the state's two counts. -/
theorem lengths_eq (x y : U64) (i2 i4 : U128)
    (h2 : i2.bv = (core.convert.num.FromU128U64.from x).bv <<< (67#i32).toNat)
    (h4 : i4.bv = (core.convert.num.FromU128U64.from y).bv <<< (3#i32).toNat) :
    core.num.U128.to_be_bytes (i2 ||| i4) = lengths x.val y.val := by
  have e : (i2 ||| i4) = ⟨i2.bv ||| i4.bv⟩ := rfl
  rw [e, h2, h4, core.convert.num.FromU128U64.from_bv_eq, core.convert.num.FromU128U64.from_bv_eq,
    ← BitVec.ofNat_toNat, ← BitVec.ofNat_toNat (x := y.bv)]
  rfl

/-- Finishing hashes the pending block and the lengths, then masks with
counter one: the one-shot tag. -/
theorem finish_spec {d : Spec} (he : ∃ e, low.entry.Entry.new_secret = ok e) (g : mid.aes_gcm.AesGcm)
    (h : Correct d cap (mid.aes_gcm.AesGcm.ctr g d.nonce) (mid.aes_gcm.AesGcm.ghash g))
    {st : mid.gcm_sealer.State} {c : Bytes} (hs : Sealing d st c) :
    mid.gcm_sealer.State.finish st g ⦃ r =>
      r.1.val.map (·.bv) =
        gctrEncrypt d.j (leQuad32ToBytes (gcmHash d.h (d.aad.map (·.bv)) (c.map (·.bv)))) d.alg d.kw ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.gcm_sealer.State.finish
  simp only [he, bind_ok, lift]
  step as ⟨i, hi⟩
  set pos := UScalar.cast UScalarTy.Usize i with hpos
  have hposv : pos.val = c.length % 16 := by
    rw [hpos, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), hi, hs.len]
  have hbl : st.block.val.length = 16 := st.block.property
  apply WP.spec_bind (Pₘ := fun xi : Block => poly xi = digest d c)
  · by_cases hp : c.length % 16 = 0
    · have hp' : (pos != 0#usize) = false := by
        rw [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [hposv, hp]; rfl)
      simp only [hp', Bool.false_eq_true, ↓reduceIte]
      exact (WP.spec_ok _).2 (hs.ready.flush st.xi (fun h' => absurd hp h') (fun _ => rfl)).1
    · have hp' : (pos != 0#usize) = true := by
        rw [bne_iff_ne]; intro e; apply hp; rw [← hposv, e]; rfl
      simp only [hp', ↓reduceIte]
      step as ⟨s, hsv, hsl⟩
      have hsv' : s.val = st.block.val.take (c.length % 16) := by
        simp [hsv, List.slice, Std.Array.to_slice, hposv]
      apply WP.spec_bind (padded_spec s (by rw [hsl, hposv]; omega))
      intro a hav
      have hal : a.val.length = 16 := a.property
      apply WP.spec_mono (h.ghash st.xi _ (by rw [one_block', hal]; scalar_tac) (by rw [one_block', hal]; have := h.chunk; omega))
      intro xi hx
      rw [one_block', hav, hsv'] at hx
      exact (hs.ready.flush xi (fun _ => hx) (fun h' => absurd h' hp)).1
  intro xi hx
  step as ⟨i2, _hi2, hi2⟩
  step as ⟨i4, _hi4, hi4⟩
  have hl : core.num.U128.to_be_bytes (i2 ||| i4) = lengths d.aad.length c.length := by
    rw [← hs.aad, ← hs.len]; exact lengths_eq _ _ _ _ hi2 hi4
  rw [hl]
  apply WP.spec_bind (h.ghash xi _ (by rw [one_block']; scalar_tac) (by rw [one_block']; have := h.chunk; simp [lengths]; omega))
  intro y hy
  rw [one_block'] at hy
  simp only [Std.Array.to_slice_mut, hs.nonce]
  apply WP.spec_bind (h.ctr 0 1#u32 _ rfl (by simp [Slice.length, Std.Array.to_slice]))
  intro s2 hs2
  simp only [low.ct.public_slice, bind_ok]
  refine (WP.spec_ok _).2 ?_
  have hs2l : s2.val.length = (16#usize).val := by rw [hs2.1]; simp [Std.Array.to_slice]
  have hf : (Std.Array.from_slice y s2).val = s2.val := Std.Array.from_slice_val _ _ hs2l
  dsimp only
  rw [Std.Array.from_slice_val _ _ (by simp [Std.Array.to_slice, hf, hs2l]), Std.Array.to_slice]
  simp only [Slice.from_val, hf]
  simp only [Std.Array.to_slice, Slice.from_val, Nat.mul_zero] at hs2
  exact tag hs.limit hx hy hs2

end rind.x86_64.aes.mid.gcm_sealer
