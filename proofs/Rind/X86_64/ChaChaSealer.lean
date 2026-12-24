module
public import Rind.X86_64.ChaCha20Poly1305Api
public import Rind.X86_64.Poly1305Unbounded
public import Rind.ChaChaCursor
public import Rind.Loop
-- BEGIN x86_64
public import Rind.X86_64.ChaCha20Cipher
-- END x86_64
-- aarch64: public import Rind.Aarch64.VgChaCha20
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.cursor

/-!
# ChaCha20-Poly1305 sealed in pieces

Aeneas translates `ChaCha20Poly1305Sealer`'s `State` and the steps over it,
which take the key as an argument. `Sealing` says what the state holds after
any pieces: `Rind.ChaChaCursor`'s cursor, whose unused keystream is the rest of
`block`, and Poly1305 over the ciphertext so far. Each translated step keeps it,
so any partition seals as RFC 8439 does in one call.
-/

namespace rind.x86_64
open rind.x86_64.chacha20 rind.x86_64.symmetric
open poly_simd (Unbounded)

/-! ## The cipher under way -/

/-- `cc` encrypts under `k` and `n` from block counter `c` on. -/
structure Keyed (k n : Bytes) (c : BitVec 32) (cc : low.x86_64.chacha20.ChaCha20) : Prop where
  key : vg.wordBytes cc.key.val = k
  counter : cc.counter_nonce.val[0]!.bv = c
  nonce : vg.wordBytes (cc.counter_nonce.val.drop 1) = n
  -- BEGIN x86_64
  linux : cc.vg = none → cc.ssse3.isSome → LinuxBuild
  -- END x86_64

/-- The blocks `len` bytes touch. -/
abbrev blocks (len : Nat) : BitVec 32 := BitVec.ofNat 32 ((len + 63) / 64)

theorem Keyed.cipher (streams : StreamRuns) (runs : RunsCipher) {k n : Bytes} {c : BitVec 32}
    {cc : low.x86_64.chacha20.ChaCha20} (h : Keyed k n c cc) (buffer : Slice U8)
    (hl : c.toNat + (buffer.length + 63) / 64 ≤ 2 ^ 32) :
    low.x86_64.chacha20.ChaCha20.cipher cc buffer ⦃ r =>
      bvs r.2.val = chacha20.encrypt k c n (bvs buffer.val) ∧ r.2.length = buffer.length ∧
      Keyed k n (c + blocks buffer.length) r.1 ⦄ := by
  have hl' : cc.counter_nonce.val[0]!.val + (buffer.length + 63) / 64 ≤ 2 ^ 32 := by
    have := congrArg BitVec.toNat h.counter
    rw [UScalar.bv_toNat] at this; omega
  have hk : k.length = 32 := by rw [← h.key]; simp [vg.length_wordBytes]
  have hn : n.length = 12 := by rw [← h.nonce]; simp [vg.length_wordBytes]
  have hcn : cc.counter_nonce.val.length = 4 := cc.counter_nonce.property
  -- BEGIN x86_64
  apply WP.spec_mono (cipher_all_spec streams cc h.linux buffer hl')
  rintro ⟨cc', r⟩ ⟨he, hkey, hvg, hss, hc⟩
  -- END x86_64
-- aarch64:   apply WP.spec_mono (cipher_spec streams cc buffer hl')
-- aarch64:   rintro ⟨cc', r⟩ ⟨he, hkey, -, hc⟩
  rw [h.key, h.counter, h.nonce] at he
  refine ⟨he, ?_, ?_⟩
  · have e := congrArg List.length he
    rw [vg.length_encrypt _ _ _ _ hk hn] at e
    exact (List.length_map _).symm.trans (e.trans (List.length_map _))
  · constructor
    · rw [hkey, h.key]
    · rw [hc, Array.set_val_eq, ← h.counter]
      exact congrArg _ (rind.Loop.getElem!_set_self _ 0 _ (by simp [hcn]))
    · rw [hc, Array.set_val_eq, ← h.nonce, List.drop_set_of_lt (by simp)]
    -- BEGIN x86_64
    · rw [hvg, hss]; exact h.linux
    -- END x86_64

theorem chacha20_spec (runs : RunsCipher) (g : mid.chacha20poly1305.ChaCha20Poly1305)
    (nonce : Std.Array U8 12#usize) (counter : U32) :
    mid.chacha20poly1305.chacha20 g nonce counter ⦃ cc =>
      Keyed (bvs g.key.val) (bvs nonce.val) counter.bv cc ⦄ := by
  -- BEGIN x86_64
  obtain ⟨-, a, b, s, ha, hb, hs, hlinux⟩ := runs
  -- END x86_64
-- aarch64:   obtain ⟨-, s, hs⟩ := runs
  have hT : counter.bv.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
  have hnl : nonce.val.length = 12 := nonce.property
  unfold mid.chacha20poly1305.chacha20
  step as ⟨s0, back, hs0, hs0l, hback⟩
  step as ⟨a0, ha0⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, back1, hs3, hs3l, hback1⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  -- BEGIN x86_64
  step with new_spec _ _ a b s ha hb hs as ⟨cc, hkey, hcn, hvg, hss⟩
  -- END x86_64
-- aarch64:   step with new_spec _ _ s hs as ⟨cc, hkey, hcn, _⟩
  have hB : vg.wordBytes cc.counter_nonce.val = counter.bv.toLEBytes ++ bvs nonce.val := by
    rw [hcn, hback1, hs5, hs4, hback, hs2, hs1]
    change List.map (fun x : U8 => x.bv) _ = _ ++ List.map (fun x : U8 => x.bv) _
    simp [List.setSlice!, ha0, hT, Function.comp_def]
    rw [List.take_of_length_le (by rw [hT]), List.take_of_length_le (by simp [hnl])]
  obtain ⟨h0, h1⟩ := vg.counter_nonce_words _ _ _ (by simp) hB
  constructor
  · exact hkey
  · exact h0
  · exact h1
  -- BEGIN x86_64
  · intro hv hs'
    refine hlinux (fun h => ?_) (hss ▸ hs')
    have := hvg.mpr h
    simp [hv] at this
  -- END x86_64

/-! ## The XORs and the padded last blocks -/

theorem xor_stream_spec (bytes stream : Slice U8) (h : bytes.length ≤ stream.length) :
    mid.chacha20poly1305.xor_stream bytes stream ⦃ r =>
      r.length = bytes.length ∧ bvs r.val = xorBytes (bvs bytes.val) (bvs stream.val) ⦄ := by
  have hbl : bytes.val.length = bytes.length := rfl
  have hsl : stream.val.length = stream.length := rfl
  unfold mid.chacha20poly1305.xor_stream
  step as ⟨ks, hks, hksl⟩
  have hkl : ks.val.length = bytes.length := by simpa [Slice.length] using hksl
  have hkv : ks.val = stream.val.take bytes.length := by simpa [List.slice] using hks
  unfold mid.chacha20poly1305.xor_stream_loop
  apply WP.spec_mono (rind.Loop.range_loop bytes.length
    (fun i (x : Slice U8) => x.length = bytes.length ∧ ∀ j < bytes.length, x.val[j]!.bv =
      if j < i then bytes.val[j]!.bv ^^^ ks.val[j]!.bv else bytes.val[j]!.bv) _ ?_ _ bytes
    (by simpa [Slice.length] using hkl) (by simp) ⟨rfl, fun j _ => by simp⟩)
  · rintro r ⟨hr, hx⟩
    refine ⟨hr, List.ext_getElem (by simp [xorBytes, bvs, hr, h]) fun j h1 h2 => ?_⟩
    have hrl : r.val.length = r.length := rfl
    have hj : j < bytes.length := by simpa [bvs, hr] using h1
    have := hx j hj
    rw [ite_eq_left hj, getElem!_pos r.val j (by omega), getElem!_pos bytes.val j (by omega),
      getElem!_pos ks.val j (by omega)] at this
    simp only [bvs, xorBytes, List.getElem_map, List.getElem_zipWith, this]
    congr 2
    simp [hkv]
  · rintro it x he hs ⟨hx, hv⟩
    have hxl : x.val.length = x.length := rfl
    unfold mid.chacha20poly1305.xor_stream_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3, hi3b⟩
      step as ⟨y, hy⟩
      refine ⟨by rw [hen, he], hst, by omega, by simp [hy, hx], fun j hj => ?_⟩
      simp only [hy, Slice.set_val_eq, hst]
      by_cases hji : j = it.start.val
      · subst hji
        rw [rind.Loop.getElem!_set_self _ _ _ (by omega), ite_eq_left (by omega)]
        refine hi3b.trans ?_
        have hxv := hv _ hj
        rw [ite_eq_right (by omega)] at hxv
        rw [hi1, hi2, ← getElem!_pos, ← getElem!_pos]
        exact congrArg (· ^^^ _) hxv
      · rw [rind.Loop.getElem!_set_ne _ _ _ _ (Ne.symm hji), hv j hj]
        split_ifs <;> first | rfl | (exfalso; omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      rw [show it.start.val = bytes.length by omega] at hv
      exact (WP.spec_ok _).2 ⟨hx, hv⟩

theorem next_unused (k n : Bytes) (c : BitVec 32) (x : Bytes) (h : x.length % 64 = 0) :
    (next k n c x).unused = [] := by
  have : x.drop (x.length / 64 * 64) = [] := List.drop_eq_nil_of_le (by omega)
  simp [next, this]

/-- One call over the last blocks, padded with zeros, encrypts them and leaves
the partial block's keystream after its ciphertext. -/
theorem cipher_last_spec (streams : StreamRuns) (runs : RunsCipher) {k n : Bytes} {c : BitVec 32}
    {cc : low.x86_64.chacha20.ChaCha20} (h : Keyed k n c cc) (last : Slice U8)
    (h0 : last.length % 64 ≠ 0) (h512 : last.length ≤ 512)
    (hl : c.toNat + (last.length + 63) / 64 ≤ 2 ^ 32) :
    mid.chacha20poly1305.cipher_last cc last ⦃ r =>
      r.2.2.length = last.length ∧ bvs r.2.2.val = chacha20.encrypt k c n (bvs last.val) ∧
      (bvs r.1.val).drop (last.length % 64) = (next k n c (bvs last.val)).unused ⦄ := by
  have hk : k.length = 32 := by rw [← h.key]; simp [vg.length_wordBytes]
  have hn : n.length = 12 := by rw [← h.nonce]; simp [vg.length_wordBytes]
  have hll : last.val.length = last.length := rfl
  have hel : (chacha20.encrypt k c n (bvs last.val)).length = last.length := by
    rw [vg.length_encrypt _ _ _ _ hk hn]; simp [bvs, Slice.length]
  have hmax : 512 ≤ Usize.max := by scalar_tac
  unfold mid.chacha20poly1305.cipher_last
  simp only [core.num.Usize.div_ceil, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte, lift, bind_ok]
  step as ⟨e, he⟩
  have hev : e.val = (last.length + 63) / 64 * 64 := by
    rw [he]; simp
  step as ⟨s0, back, hs0, hs0l, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, back1, hs2, hs2l, hback1⟩
  have hpad : bvs s2.val = bvs last.val ++
      List.replicate ((last.length + 63) / 64 * 64 - last.length) 0 := by
    have hz : (Std.Array.repeat 512#usize 0#u8).val = List.replicate 512 0#u8 := Std.Array.repeat_val _ _
    rw [hs2, hback, hs1, hz, vg.setSlice!_split _ _ _ (by rw [List.length_replicate]; omega)]
    simp only [List.slice, List.drop_zero, Nat.sub_zero, List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_replicate, hev, hll]
    rw [List.take_append, List.take_of_length_le (by omega), List.take_replicate, hll,
      Nat.min_eq_left (by omega)]
    simp only [bvs, List.map_append, List.map_replicate]
    rfl
  apply WP.spec_bind (h.cipher streams runs s2 (by rw [hs2l, hev]; omega))
  rintro ⟨cc1, s3⟩ ⟨h3, h3l, -⟩
  dsimp only at h3 h3l ⊢
  have hbl : (bvs last.val).length = last.length := by simp [bvs, Slice.length]
  have hp := padded k n c (bvs last.val) hk hn
  rw [hbl] at hp
  rw [hpad, hp] at h3
  have h3l' : s3.val.length = (last.length + 63) / 64 * 64 := by rw [← hev, ← hs2l, ← h3l]
  have hg : (back1 s3).val.take ((last.length + 63) / 64 * 64) = s3.val := by
    rw [hback1, vg.setSlice!_split _ _ _ (by
      rw [h3l', show (back s1).val.length = 512 from (back s1).property]; omega)]
    simp only [List.take_zero, List.nil_append]
    rw [List.take_left' h3l']
  step as ⟨s4, hs4, hs4l⟩
  step as ⟨last1, hlast1⟩
  simp only [Std.Array.to_slice_mut]
  step as ⟨i4, hi4⟩
  step as ⟨s6, hs6, hs6l⟩
  step as ⟨s7, hs7⟩
  have hs4v : s4.val = s3.val.take last.length := by
    rw [hs4, ← hg]
    simp [List.slice, Std.Array.to_slice, List.take_take, Nat.min_eq_left (show last.length ≤ (last.length + 63) / 64 * 64 by omega)]
  have hs6v : s6.val = s3.val.drop ((last.length + 63) / 64 * 64 - 64) := by
    rw [hs6, ← hg, List.drop_take]
    simp [List.slice, Std.Array.to_slice, hi4, hev]
  have hs6l' : s6.val.length = (64#usize).val := by rw [hs6v, List.length_drop, h3l']; simp; omega
  refine ⟨by rw [hlast1]; simpa [Slice.length] using hs4l, ?_, ?_⟩
  · rw [hlast1, hs4v, bvs, List.map_take]
    exact (congrArg (List.take _) h3).trans (List.take_left' hel)
  · rw [hs7, Std.Array.from_slice_val _ _ hs6l', hs6v, bvs, List.map_drop, List.drop_drop]
    refine (congrArg (List.drop _) h3).trans ?_
    rw [show (last.length + 63) / 64 * 64 - 64 + last.length % 64 = last.length by omega]
    exact List.drop_left' hel

/-- Whole blocks first change neither the counter nor the keystream left. -/
theorem next_drop (k n : Bytes) (c : BitVec 32) (x : Bytes) (g : Nat) (hg : g < x.length) (ha : g % 64 = 0) :
    next k n (c + blocks g) (x.drop g) = next k n c x := by
  have ht : (x.drop g).length = x.length - g := List.length_drop
  have hdrop : x.drop (x.length / 64 * 64) = (x.drop g).drop ((x.drop g).length / 64 * 64) := by
    rw [List.drop_drop, ht]
    exact congrArg (x.drop ·) (by omega)
  have h1 : (x.length + 63) / 64 = (g + 63) / 64 + ((x.drop g).length + 63) / 64 := by omega
  have h2 : x.length / 64 = (g + 63) / 64 + (x.drop g).length / 64 := by omega
  simp only [next]
  rw [hdrop, h1, h2]
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

/-- Encrypting whole blocks, then the rest from the next counter. -/
theorem encrypt_split (k n : Bytes) (c : BitVec 32) (x : Bytes) (g : Nat) (hg : g ≤ x.length)
    (ha : g % 64 = 0) :
    chacha20.encrypt k c n x =
      chacha20.encrypt k c n (x.take g) ++ chacha20.encrypt k (c + blocks g) n (x.drop g) := by
  have h := vg.encrypt_append k c n (x.take g) (x.drop g) ((g + 63) / 64) (by rw [List.length_take]; omega)
  rwa [List.take_append_drop] at h

/-- Overwriting a prefix, then the rest, through their borrows. -/
private theorem write_parts {α : Type} (xs a b : List α) (g : Nat) (hg : g ≤ xs.length) (ha : a.length = g)
    (hb : b.length = xs.length - g) :
    xs.setSlice! 0 a = a ++ xs.drop g ∧ (a ++ xs.drop g).setSlice! g b = a ++ b := by
  constructor
  · rw [vg.setSlice!_split _ _ _ (by omega)]; simp [ha]
  · rw [vg.setSlice!_split _ _ _ (by simp; omega), List.take_left' ha,
      List.drop_eq_nil_of_le (by simp; omega), List.append_nil]

/-- A piece from a block boundary encrypts, and leaves the counter and the
partial block's keystream for the next, by each of the three ways it is split. -/
theorem cipher_rest_spec (streams : StreamRuns) (runs : RunsCipher)
    (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : Std.Array U8 12#usize) (counter : U32)
    (block : Std.Array U8 64#usize) (rest : Slice U8) (h0 : 0 < rest.length)
    (hl : counter.val + (rest.length + 63) / 64 ≤ 2 ^ 32) :
    mid.chacha20poly1305.cipher_rest g nonce counter block rest ⦃ r =>
      r.2.2.length = rest.length ∧
      bvs r.2.2.val = chacha20.encrypt (bvs g.key.val) counter.bv (bvs nonce.val) (bvs rest.val) ∧
      r.1.bv = counter.bv + blocks rest.length ∧
      (rest.length % 64 ≠ 0 → (bvs r.2.1.val).drop (rest.length % 64) =
        (next (bvs g.key.val) (bvs nonce.val) counter.bv (bvs rest.val)).unused) ⦄ := by
  have hk : (bvs g.key.val).length = 32 := by rw [bvs, List.length_map]; exact g.key.property
  have hn : (bvs nonce.val).length = 12 := by rw [bvs, List.length_map]; exact nonce.property
  have hrl : rest.val.length = rest.length := rfl
  have hbr : (bvs rest.val).length = rest.length := by simp [bvs, Slice.length]
  have hcv : counter.bv.toNat = counter.val := UScalar.bv_toNat _
  have hG : mid.chacha20poly1305.GROUP = 512#usize := by unfold mid.chacha20poly1305.GROUP; rfl
  unfold mid.chacha20poly1305.cipher_rest
  step as ⟨b, hb⟩
  have hbf : b = false := by
    rw [Bool.eq_false_iff]; intro e
    have : rest.length = 0 := by simpa [e] using hb
    omega
  subst hbf
  simp only [Bool.false_eq_true, ↓reduceIte, hG]
  apply WP.spec_bind (chacha20_spec runs g nonce counter)
  intro cc hcc
  step as ⟨i1, hi1⟩
  step as ⟨whole, hw⟩
  step as ⟨i2, hi2⟩
  step as ⟨groups, hgr⟩
  have hwv : whole.val = rest.length / 64 * 64 := by rw [hw, hi1, Slice.len_val]
  have hgv : groups.val = rest.length / 64 * 64 / 512 * 512 := by rw [hgr, hi2, hwv]
  apply WP.spec_bind (Pₘ := fun p : Std.Array U8 64#usize × Slice U8 => p.2.length = rest.length ∧
    bvs p.2.val = chacha20.encrypt (bvs g.key.val) counter.bv (bvs nonce.val) (bvs rest.val) ∧
    (rest.length % 64 ≠ 0 → (bvs p.1.val).drop (rest.length % 64) =
      (next (bvs g.key.val) (bvs nonce.val) counter.bv (bvs rest.val)).unused))
  · split
    · rename_i he
      have he' : rest.length / 64 * 64 = rest.length := by
        rw [← hwv, he, Slice.len_val]
      apply WP.spec_bind (hcc.cipher streams runs rest (by omega))
      rintro ⟨cc1, out⟩ ⟨ho, hol, -⟩
      exact (WP.spec_ok _).2 ⟨hol, ho, fun h => by omega⟩
    rename_i hne
    have hpart : rest.length % 64 ≠ 0 := by
      intro h; apply hne; apply UScalar.eq_of_val_eq; rw [hwv, Slice.len_val]; omega
    split
    · -- One call for the whole blocks, and one for the partial block.
      have hsplit := encrypt_split (bvs g.key.val) (bvs nonce.val) counter.bv (bvs rest.val) whole.val
        (by omega) (by omega)
      step as ⟨a, back, ha, hal, hback⟩
      apply WP.spec_bind (hcc.cipher streams runs a (by omega))
      rintro ⟨cc1, a1⟩ ⟨ha1, ha1l, hcc1⟩
      dsimp only at ha1 ha1l hcc1 ⊢
      simp only [lift, Std.Array.to_slice_mut, bind_ok]
      have hz : (Std.Array.repeat 64#usize 0#u8).to_slice.length = 64 := by
        simp [Std.Array.to_slice, Slice.length]
      apply WP.spec_bind (hcc1.cipher streams runs _ (by
        rw [hz, hal]
        simp only [blocks, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega))
      rintro ⟨_, ks⟩ ⟨hks, hksl, -⟩
      dsimp only at hks hksl ⊢
      have hksv : ks.val.length = (64#usize).val := hksl.trans hz
      have hav : a.val = rest.val.take whole.val := by rw [ha]; simp [List.slice]
      have ha1v : a1.val.length = whole.val := ha1l.trans hal
      step as ⟨t, back1, ht, htl, hback1⟩
      have hw1 := (write_parts rest.val a1.val (rest.val.drop whole.val) whole.val (by omega) ha1v
        (by rw [List.length_drop])).1
      have htv : t.val = rest.val.drop whole.val := by
        rw [ht, hback, hw1, List.drop_left' ha1v]
      have htl' : t.val.length = rest.length % 64 := by rw [htv, List.length_drop]; omega
      apply WP.spec_bind (xor_stream_spec t _ (by
        simp only [Slice.length, Std.Array.to_slice, Slice.from_val]
        rw [Std.Array.from_slice_val _ _ hksv, hksv, htl']; simp; omega))
      intro t1 ⟨ht1l, ht1⟩
      have ht1l' : t1.val.length = rest.val.length - whole.val := by
        rw [show t1.val.length = t.val.length from ht1l, htv, List.length_drop]
      have hout : (back1 t1).val = a1.val ++ t1.val := by
        rw [hback1, hback, hw1, (write_parts rest.val a1.val t1.val whole.val (by omega) ha1v ht1l').2]
      have hst : bvs ks.val = chacha20.block (bvs g.key.val) (counter.bv + blocks whole.val) (bvs nonce.val) := by
        have b := s2n.length_block (bvs g.key.val) (counter.bv + blocks whole.val) (bvs nonce.val) hk hn
        have z : bvs (Std.Array.repeat 64#usize 0#u8).to_slice.val = List.replicate 64 0 := by
          simp only [Std.Array.to_slice, Slice.from_val, Std.Array.repeat_val, bvs, List.map_replicate]; rfl
        rw [hks, z, hal, short _ _ _ _ (by simp), zeros, List.take_of_length_le b.le]
      simp only [Std.Array.to_slice, Slice.from_val] at ht1
      have htb : bvs t.val = (bvs rest.val).drop whole.val := by rw [htv, bvs, List.map_drop, ← bvs]
      rw [Std.Array.from_slice_val _ _ hksv, hst, htb] at ht1
      refine (WP.spec_ok _).2 ⟨?_, ?_, fun _ => ?_⟩
      · simp only [Slice.length, hout, List.length_append, ha1v, ht1l']; omega
      · dsimp only
        rw [hout, hsplit, short _ _ ((bvs rest.val).drop _) _ (by rw [List.length_drop, hbr]; omega), ← ht1]
        rw [hav] at ha1
        simp only [bvs, List.map_append, List.map_take] at ha1 ⊢
        rw [ha1]
      · dsimp only
        have hne' : ¬ ((bvs rest.val).drop (rest.length / 64 * 64)).isEmpty = true := by
          rw [List.isEmpty_iff, List.drop_eq_nil_iff]; omega
        rw [Std.Array.from_slice_val _ _ hksv, hst]
        simp only [next, hbr, hne', List.length_drop, blocks, hwv,
          show (rest.length / 64 * 64 + 63) / 64 = rest.length / 64 by omega,
          show rest.length - rest.length / 64 * 64 = rest.length % 64 by omega]
        rfl
    · -- One call for the whole groups, and one for the rest, padded.
      rename_i hng
      have hlt : groups.val < whole.val := by
        have : groups.val ≠ whole.val := fun e => hng (UScalar.eq_of_val_eq e)
        omega
      have hsplit := encrypt_split (bvs g.key.val) (bvs nonce.val) counter.bv (bvs rest.val) groups.val
        (by omega) (by omega)
      step as ⟨a, back, ha, hal, hback⟩
      apply WP.spec_bind (hcc.cipher streams runs a (by omega))
      rintro ⟨cc1, a1⟩ ⟨ha1, ha1l, hcc1⟩
      dsimp only at ha1 ha1l hcc1 ⊢
      have hav : a.val = rest.val.take groups.val := by rw [ha]; simp [List.slice]
      have ha1v : a1.val.length = groups.val := ha1l.trans hal
      step as ⟨t, back1, ht, htl, hback1⟩
      have hw1 := (write_parts rest.val a1.val (rest.val.drop groups.val) groups.val (by omega) ha1v
        (by rw [List.length_drop])).1
      have htv : t.val = rest.val.drop groups.val := by
        rw [ht, hback, hw1, List.drop_left' ha1v]
      have htl' : t.length = rest.length - groups.val := by
        rw [Slice.length, htv, List.length_drop]
      have htb : bvs t.val = (bvs rest.val).drop groups.val := by rw [htv, bvs, List.map_drop, ← bvs]
      apply WP.spec_bind (cipher_last_spec streams runs hcc1 t (by omega) (by omega) (by
        rw [hal, htl']
        simp only [blocks, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega))
      rintro ⟨blk, _, t1⟩ ⟨ht1l, ht1, hblk⟩
      dsimp only at ht1l ht1 hblk ⊢
      rw [hal, htb] at ht1 hblk
      have ht1l' : t1.val.length = rest.val.length - groups.val := by
        rw [show t1.val.length = t.length from ht1l, htl']
      have hout : (back1 t1).val = a1.val ++ t1.val := by
        rw [hback1, hback, hw1, (write_parts rest.val a1.val t1.val groups.val (by omega) ha1v ht1l').2]
      refine (WP.spec_ok _).2 ⟨?_, ?_, fun _ => ?_⟩
      · simp only [Slice.length, hout, List.length_append, ha1v, ht1l']; omega
      · dsimp only
        rw [hout, hsplit, ← ht1]
        rw [hav] at ha1
        simp only [bvs, List.map_append, List.map_take] at ha1 ⊢
        rw [ha1]
      · dsimp only
        rw [next_drop _ _ _ _ _ (by omega) (by omega), htl',
          show (rest.length - groups.val) % 64 = rest.length % 64 by omega] at hblk
        exact hblk
  rintro ⟨blk, out⟩ ⟨hol, ho, hu⟩
  dsimp only at hol ho hu ⊢
  simp only [core.num.Usize.div_ceil, lift, show ¬ (64#usize : Usize).val = 0 by decide, ↓reduceDIte, bind_ok]
  refine (WP.spec_ok _).2 ⟨hol, ho, ?_, hu⟩
  simp only [core.num.U32.wrapping_add_bv_eq, UScalar.cast_bv_eq, blocks]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [hol]

/-! ## The state between pieces -/

/-- The cursor `st` holds: the keystream left of the block it is inside. -/
def sealCursor (st : mid.chacha20poly1305.State) : Cursor :=
  ⟨st.counter.bv, if st.len.val % 64 = 0 then [] else (bvs st.block.val).drop (st.len.val % 64)⟩

/-- A seal under `k`, `n` and `aad` that has encrypted `plain` to `ct`. -/
structure Sealing (k n aad plain ct : Bytes) (st : mid.chacha20poly1305.State) : Prop where
  nonce : bvs st.nonce.val = n
  aad_len : st.aad_len.val = aad.length
  len : st.len.val = plain.length
  limit : plain.length ≤ limit
  valid : Valid k n plain ct (sealCursor st)
  poly : Unbounded.Tracks (chacha20poly1305.otk k n) (aad ++ chacha20poly1305.pad16 aad ++ ct) st.poly

private theorem add_padding_spec (polys : poly_simd.RunsPoly) {key m : Bytes} {p : Unbounded}
    (hp : Unbounded.Tracks key m p) (len : U64) :
    mid.chacha20poly1305.add_padding p len ⦃ q =>
      Unbounded.Tracks key (m ++ List.replicate ((16 - len.val % 16) % 16) 0) q ⦄ := by
  unfold mid.chacha20poly1305.add_padding
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have h2 : i2.val = (16 - len.val % 16) % 16 := by rw [hi2, hi1, hi]
  simp only [lift, bind_ok]
  have h3 : (UScalar.cast .Usize i2).val = i2.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  step as ⟨s, hs, _⟩
  apply WP.spec_mono (Unbounded.update_spec polys hp s)
  intro q hq
  have hsv : bvs s.val = List.replicate ((16 - len.val % 16) % 16) 0 := by
    rw [hs]
    simp only [List.slice, Std.Array.to_slice, Slice.from_val, Std.Array.repeat_val, List.drop_zero,
      Nat.sub_zero, List.take_replicate, h3, h2, bvs, List.map_replicate]
    exact congrArg (List.replicate · _) (Nat.min_eq_left (by simp; omega))
  rw [← hsv]
  exact hq

private theorem usize_lt (x : Usize) : x.val < 2 ^ 64 := by
  have := x.hmax
  rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.Usize_numBits_eq]
  omega

private theorem cast_len (x : Slice U8) : (UScalar.cast .U64 (Slice.len x)).val = x.length := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (usize_lt _), Slice.len_val]

theorem state_new_spec (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher)
    (g : mid.chacha20poly1305.ChaCha20Poly1305) (nonce : Std.Array U8 12#usize) (aad : Slice U8) :
    mid.chacha20poly1305.State.new g nonce aad ⦃ st =>
      Sealing (bvs g.key.val) (bvs nonce.val) (bvs aad.val) [] [] st ⦄ := by
  have hk : (bvs g.key.val).length = 32 := by rw [bvs, List.length_map]; exact g.key.property
  have hn : (bvs nonce.val).length = 12 := by rw [bvs, List.length_map]; exact nonce.property
  obtain ⟨e, he⟩ := runs.1
  unfold mid.chacha20poly1305.State.new
  simp only [he, bind_ok]
  apply WP.spec_bind (chacha20_spec runs g nonce 0#u32)
  intro cc hcc
  simp only [lift, Std.Array.to_slice_mut, bind_ok]
  have hz : (Std.Array.repeat 32#usize 0#u8).to_slice.length = 32 := by simp [Std.Array.to_slice, Slice.length]
  apply WP.spec_bind (hcc.cipher streams runs _ (by rw [hz]; decide))
  rintro ⟨_, s1⟩ ⟨h1, h1l, -⟩
  dsimp only at h1 h1l ⊢
  have hv : (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) s1).val = s1.val :=
    Std.Array.from_slice_val _ _ (h1l.trans hz)
  have hkey : bvs s1.val = chacha20poly1305.otk (bvs g.key.val) (bvs nonce.val) := by
    have z : bvs (Std.Array.repeat 32#usize 0#u8).to_slice.val = List.replicate 32 0 := by
      simp only [Std.Array.to_slice, Slice.from_val, Std.Array.repeat_val, bvs, List.map_replicate]; rfl
    rw [h1, z, short _ _ _ _ (by simp), zeros]
    rfl
  apply WP.spec_bind (Unbounded.new_spec _)
  intro p hp
  rw [show spec.bvs _ = _ from (congrArg bvs hv).trans hkey] at hp
  apply WP.spec_bind (Unbounded.update_spec polys hp aad)
  intro q hq
  apply WP.spec_bind (add_padding_spec polys hq _)
  intro q1 hq1
  rw [cast_len] at hq1
  refine (WP.spec_ok _).2 ⟨rfl, ?_, rfl, by simp [limit], start _ _, ?_⟩
  · rw [cast_len]; simp [bvs, Slice.length]
  · have hq1 : Unbounded.Tracks _ (([] ++ bvs aad.val) ++ _) q1 := hq1
    simpa only [List.append_nil, List.nil_append, chacha20poly1305.pad16, bvs, List.length_map] using hq1

theorem max_len_spec : mid.chacha20poly1305.MAX_LEN ⦃ m => m.val = limit ⦄ := by
  unfold mid.chacha20poly1305.MAX_LEN
  step*
  simp_all [Nat.shiftLeft_eq, U64.size, U64.numBits, limit]

/-- A piece encrypts under the stream after the bytes already returned, unless
the message would pass `limit`, which changes nothing. -/
theorem state_update_spec (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher)
    (g : mid.chacha20poly1305.ChaCha20Poly1305) {n aad plain ct : Bytes} {st : mid.chacha20poly1305.State}
    (hs : Sealing (bvs g.key.val) n aad plain ct st) (input : Slice U8) :
    mid.chacha20poly1305.State.update st g input ⦃ r =>
      if limit < plain.length + input.length then r = (.Err .WrongLength, st, input)
      else r.1 = .Ok () ∧ r.2.2.length = input.length ∧
        Sealing (bvs g.key.val) n aad (plain ++ bvs input.val) (ct ++ bvs r.2.2.val) r.2.1 ⦄ := by
  have hk : (bvs g.key.val).length = 32 := by rw [bvs, List.length_map]; exact g.key.property
  have hn : n.length = 12 := by rw [← hs.nonce, bvs, List.length_map]; exact st.nonce.property
  have hil : input.val.length = input.length := rfl
  have hbi : (bvs input.val).length = input.length := by simp [bvs, Slice.length]
  have hbl : (bvs st.block.val).length = 64 := by rw [bvs, List.length_map]; exact st.block.property
  have hlim : limit < 2 ^ 64 - 1 := by decide
  obtain ⟨e, he⟩ := runs.1
  unfold mid.chacha20poly1305.State.update
  simp only [lift, bind_ok]
  have hc := U64.checked_add_bv_spec st.len (UScalar.cast .U64 (Slice.len input))
  rcases ho : U64.checked_add st.len (UScalar.cast .U64 (Slice.len input)) with _ | len
  · rw [ho] at hc
    have : limit < plain.length + input.length := by
      simp only [cast_len, U64.max, U64.numBits, UScalarTy.numBits] at hc; rw [← hs.len]; omega
    simp only [this, ↓reduceIte, WP.spec_ok]
  rw [ho] at hc
  obtain ⟨-, hlen, -⟩ := hc
  rw [hs.len, cast_len] at hlen
  simp only
  apply WP.spec_bind max_len_spec
  intro m hm
  by_cases hle : len ≤ m
  swap
  · have : limit < plain.length + input.length := by
      have : ¬ len.val ≤ m.val := hle
      omega
    simp only [hle, ↓reduceIte, WP.spec_ok, this]
  have hle' : plain.length + input.length ≤ limit := by
    have : len.val ≤ m.val := hle
    omega
  simp only [hle, ↓reduceIte, he, bind_ok, show ¬ limit < plain.length + input.length by omega]
  step as ⟨i3, hi3⟩
  set pos := UScalar.cast UScalarTy.Usize i3 with hpos
  have hposv : pos.val = plain.length % 64 := by
    rw [hpos, UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac), hi3, hs.len]
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  set head := core.cmp.impls.OrdUsize.min i5 input.len with hhead
  have hheadv : head.val = min ((64 - plain.length % 64) % 64) input.length := by
    rw [hhead, core.cmp.impls.OrdUsize.min_val, hi5, hi4, hposv, Slice.len_val]
  -- The keystream left covers the rest of the block the message is inside.
  set cur := sealCursor st with hcur
  have hun : cur.unused = if plain.length % 64 = 0 then [] else (bvs st.block.val).drop (plain.length % 64) := by
    rw [hcur, sealCursor, hs.len]
  have hul : cur.unused.length = (64 - plain.length % 64) % 64 := by
    rw [hun]; split
    · simp; omega
    · rw [List.length_drop, hbl]; omega
  step as ⟨s, back, hsv, hsl, hback⟩
  have hsv' : s.val = input.val.take head.val := by simp [hsv, List.slice]
  step as ⟨s1, hs1v, hs1l⟩
  have hs1v' : bvs s1.val = (bvs st.block.val).drop pos.val := by
    rw [hs1v]; simp [Std.Array.to_slice, bvs]
  apply WP.spec_bind (xor_stream_spec s s1 (by
    have : (bvs s1.val).length = 64 - pos.val := by rw [hs1v', List.length_drop, hbl]
    rw [bvs, List.length_map] at this
    rw [hsl, Slice.length, this]; omega))
  rintro s2 ⟨hs2l, hs2⟩
  have hs2l' : s2.val.length = head.val := hs2l.trans hsl
  have hsb : bvs s.val = (bvs input.val).take head.val := by rw [hsv', bvs, List.map_take, ← bvs]
  -- With no keystream left, no byte is XORed.
  have hx : bvs s2.val = xorBytes ((bvs input.val).take head.val) cur.unused := by
    rw [hs2, hs1v', hsb, hun]
    split
    · rw [show head.val = 0 by omega]; rfl
    · rw [hposv]
  step as ⟨rest, back1, hrv, hrl, hback1⟩
  have hw1 := (write_parts input.val s2.val (input.val.drop head.val) head.val (by omega) hs2l'
    (by rw [List.length_drop])).1
  have hrv' : rest.val = input.val.drop head.val := by rw [hrv, hback, hw1, List.drop_left' hs2l']
  have hrl' : rest.length = input.length - head.val := by rw [Slice.length, hrv', List.length_drop]
  have hrb : bvs rest.val = (bvs input.val).drop head.val := by rw [hrv', bvs, List.map_drop, ← bvs]
  have ready := hs.valid.1
  -- What the remaining blocks give is a valid cursor and the ciphertext.
  apply WP.spec_bind (Pₘ := fun r : U32 × Std.Array U8 64#usize × Slice U8 =>
    r.2.2.length = rest.length ∧
    Valid (bvs g.key.val) n (plain ++ bvs input.val) (ct ++ (bvs s2.val ++ bvs r.2.2.val))
      ⟨r.1.bv, if (plain.length + input.length) % 64 = 0 then []
        else (bvs r.2.1.val).drop ((plain.length + input.length) % 64)⟩)
  · by_cases h0 : 0 < rest.length
    · have hhu : head.val = cur.unused.length := by omega
      have hlt : cur.unused.length < (bvs input.val).length := by omega
      have hroom := room ready (bvs input.val) (by rw [hbi]; exact hle') hlt
      rw [← hhu, ← hrb] at hroom
      have hbr : (bvs rest.val).length = rest.length := by simp [bvs, Slice.length]
      rw [hbr] at hroom
      apply WP.spec_mono (cipher_rest_spec streams runs g st.nonce st.counter st.block rest h0 (by
        rw [← UScalar.bv_toNat]; exact hroom))
      rintro ⟨c1, blk, out⟩ ⟨hol, hout, hc1, hu⟩
      dsimp only at hol hout hc1 hu ⊢
      refine ⟨hol, ?_⟩
      have v := advanced hs.valid (bvs input.val) hlt hk hn
      dsimp only at v
      rw [← hcur, ← hhu, ← hrb, ← hx] at v
      rw [hs.nonce] at hout hu
      have hc : cur.counter = st.counter.bv := rfl
      rw [hc, ← hout] at v
      have hcu : (⟨c1.bv, if (plain.length + input.length) % 64 = 0 then []
          else (bvs blk.val).drop ((plain.length + input.length) % 64)⟩ : Cursor) =
          next (bvs g.key.val) n st.counter.bv (bvs rest.val) := by
        have hm : (plain.length + input.length) % 64 = rest.length % 64 := by omega
        rw [hc1, hm]
        by_cases hz : rest.length % 64 = 0
        · rw [ite_eq_left hz, ← next_unused (bvs g.key.val) n st.counter.bv (bvs rest.val) (by rw [hbr]; exact hz)]
          simp only [next, hbr]
        · rw [ite_eq_right hz, hu hz]
          simp only [next, hbr]
      rw [hcu]
      exact v
    · have hr0 : rest.length = 0 := by omega
      have hh : head.val = input.length := by omega
      unfold mid.chacha20poly1305.cipher_rest
      step as ⟨b, hb⟩
      have hbt : b = true := by rw [hb]; exact hr0
      subst hbt
      simp only [↓reduceIte]
      refine (WP.spec_ok _).2 ⟨rfl, ?_⟩
      have hrn : bvs rest.val = [] := List.eq_nil_of_length_eq_zero (by simpa [bvs, Slice.length] using hr0)
      have hin : (bvs input.val).take head.val = bvs input.val := List.take_of_length_le (by omega)
      have v := buffered hs.valid (bvs input.val) (by rw [← hcur, hul, hbi]; omega)
      rw [← hcur, ← hin, ← hx, hin] at v
      dsimp only
      rw [hrn, List.append_nil]
      have hcu : (⟨st.counter.bv, if (plain.length + input.length) % 64 = 0 then []
          else (bvs st.block.val).drop ((plain.length + input.length) % 64)⟩ : Cursor) =
          {cur with unused := cur.unused.drop (bvs input.val).length} := by
        have hc : cur.counter = st.counter.bv := rfl
        rw [← hc, hbi]
        congr 1
        by_cases hz : (plain.length + input.length) % 64 = 0
        · rw [ite_eq_left hz, List.drop_eq_nil_of_le (by omega)]
        · rw [ite_eq_right hz, hun]
          split
          · rw [show input.length = 0 by omega] at hz; omega
          · rw [List.drop_drop]; congr 1; omega
      rw [hcu]
      exact v
  rintro ⟨c1, blk, out⟩ ⟨hol, hv⟩
  dsimp only at hol hv ⊢
  have hol' : out.val.length = input.val.length - head.val := by
    rw [show out.val.length = rest.length from hol, hrl']
  have hout : (back1 out).val = s2.val ++ out.val := by
    rw [hback1, hback, hw1, (write_parts input.val s2.val out.val head.val (by omega) hs2l' hol').2]
  have hob : bvs (back1 out).val = bvs s2.val ++ bvs out.val := by rw [hout, bvs, List.map_append, ← bvs, ← bvs]
  rw [← hob] at hv
  apply WP.spec_bind (Unbounded.update_spec polys hs.poly (back1 out))
  intro q hq
  simp only [low.ct.public_slice, bind_ok]
  have hlen' : len.val = (plain ++ bvs input.val).length := by rw [hlen, List.length_append, hbi]
  refine (WP.spec_ok _).2 ⟨rfl, ?_, hs.nonce, hs.aad_len, hlen', ?_, ?_, ?_⟩
  · simp only [Slice.length, hout, List.length_append, hs2l', hol']; omega
  · rw [List.length_append, hbi]; exact hle'
  · simpa only [sealCursor, hlen] using hv
  · have hq : Unbounded.Tracks _ ((aad ++ chacha20poly1305.pad16 aad ++ ct) ++ bvs (back1 out).val) q := hq
    simpa only [List.append_assoc] using hq

/-- Finishing pads and hashes the lengths: the one-shot ciphertext and tag. -/
theorem state_finish_spec (polys : poly_simd.RunsPoly) (he : ∃ e, low.entry.Entry.new_secret = ok e)
    {k n aad plain ct : Bytes} {st : mid.chacha20poly1305.State} (hk : k.length = 32)
    (hs : Sealing k n aad plain ct st) :
    mid.chacha20poly1305.State.finish st ⦃ r =>
      (ct, bvs r.1.val) = chacha20poly1305.seal k n aad plain ⦄ := by
  have hn : n.length = 12 := by rw [← hs.nonce, bvs, List.length_map]; exact st.nonce.property
  have hl : ct.length = plain.length := by rw [← output hs.valid, vg.length_encrypt _ _ _ _ hk hn]
  have le (x : U64) : spec.bvs (core.num.U64.to_le_bytes x).to_slice.val = (BitVec.ofNat 64 x.val).toLEBytes := by
    rw [show BitVec.ofNat 64 x.val = x.bv by rw [← UScalar.bv_toNat]; simp]
    simp [Std.Array.to_slice, spec.bvs, core.num.U64.to_le_bytes, Function.comp_def]
  obtain ⟨e, he⟩ := he
  unfold mid.chacha20poly1305.State.finish
  simp only [he, bind_ok, lift]
  apply WP.spec_bind (add_padding_spec polys hs.poly _)
  intro p1 h1
  apply WP.spec_bind (Unbounded.update_spec polys h1 _)
  intro p2 h2
  apply WP.spec_bind (Unbounded.update_spec polys h2 _)
  intro p3 h3
  apply WP.spec_bind (Unbounded.new_spec _)
  intro p4 _
  simp only [core.mem.replace]
  apply WP.spec_bind (Unbounded.finish_spec h3)
  intro tag ht
  simp only [Std.Array.to_slice_mut, low.ct.public_slice, bind_ok]
  refine (WP.spec_ok _).2 ?_
  dsimp only
  rw [Std.Array.from_slice_val _ _ (by simp [Std.Array.to_slice])]
  simp only [Std.Array.to_slice, Slice.from_val]
  rw [show bvs tag.val = _ from ht, le, le, hs.len, hs.aad_len]
  simp only [chacha20poly1305.seal, output hs.valid, chacha20poly1305.macData, rind.exec.bytesLE_eq,
    chacha20poly1305.pad16, hl]

/-! ## The API -/

/-- Rejected updates preserve both arguments, and only accepted pieces
contribute to the one-shot ciphertext and tag. -/
def ChaChaSeals (k n aad : Bytes) (s : aead.Sealer) (plain ct : Bytes) : List (Slice U8) → Prop
  | [] => s.finish ⦃ tag => (ct, spec.bvs tag.bytes.val) = chacha20poly1305.seal k n aad plain ⦄
  | input :: rest => s.update input ⦃ r =>
      if limit < plain.length + input.length then
        r = (.Err .WrongLength, s, input) ∧ ChaChaSeals k n aad s plain ct rest
      else r.1 = .Ok () ∧ r.2.2.length = input.length ∧
        ChaChaSeals k n aad r.2.1 (plain ++ spec.bvs input.val) (ct ++ spec.bvs r.2.2.val) rest ⦄

private theorem updates (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher)
    (g : mid.chacha20poly1305.ChaCha20Poly1305) {n aad : Bytes} (pieces : List (Slice U8))
    (plain ct : Bytes) (st : mid.chacha20poly1305.State) (hs : Sealing (bvs g.key.val) n aad plain ct st) :
    ChaChaSeals (bvs g.key.val) n aad (.ChaCha20Poly1305 g st) plain ct pieces := by
  induction pieces generalizing plain ct st with
  | nil =>
    simp only [ChaChaSeals, aead.Sealer.finish]
    apply WP.spec_bind (state_finish_spec polys runs.1 (by rw [bvs, List.length_map]; exact g.key.property) hs)
    rintro ⟨tag, _⟩ htag
    exact (WP.spec_ok _).2 htag
  | cons input rest ih =>
    simp only [ChaChaSeals, aead.Sealer.update]
    apply WP.spec_bind (state_update_spec streams polys runs g hs input)
    rintro ⟨r, st', out⟩ hr
    refine (WP.spec_ok _).2 ?_
    dsimp only at hr ⊢
    split_ifs at hr ⊢
    · simp only [Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      exact ⟨rfl, ih _ _ _ hs⟩
    · exact ⟨hr.1, hr.2.1, ih _ _ _ hr.2.2⟩

/-- The public API, from key expansion through any partition and consuming
finish, computes RFC 8439's ciphertext and tag on the accepted pieces. -/
theorem chacha20_poly1305_sealer_of_runs (streams : StreamRuns) (polys : poly_simd.RunsPoly) (runs : RunsCipher) (key : Slice U8)
    (nonce : aead.Nonce) (aad : Slice U8) (pieces : List (Slice U8)) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r =>
      if key.length = 32 then ∃ k, r = .Ok k ∧ aead.Sealer.new k nonce aad ⦃ started =>
        ∃ s, started = .Ok s ∧ ChaChaSeals (spec.bvs key.val) (spec.bvs nonce.bytes.val)
          (spec.bvs aad.val) s [] [] pieces ⦄
      else r = .Err .WrongLength ⦄ := by
  apply WP.spec_mono (chacha20_poly1305_new key)
  intro r hr
  split_ifs at hr ⊢
  · obtain ⟨_, rfl, g, rfl, hg⟩ := hr
    refine ⟨_, rfl, ?_⟩
    rw [← show bvs g.key.val = spec.bvs key.val from hg]
    simp only [aead.Sealer.new]
    apply WP.spec_bind (state_new_spec streams polys runs g nonce.bytes aad)
    intro st hs
    exact (WP.spec_ok _).2 ⟨_, rfl, updates streams polys runs g pieces [] [] st hs⟩
  · exact hr

end rind.x86_64
