module
public import Rind.Mcu.Poly1305Blocks
public import Rind.Slice
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# The six updates of the AEAD MAC

`Streaming` splits the bytes seen so far at a block boundary. The working
accumulator represents the committed prefix and the live buffer holds the suffix.
Lengths of the individual slices fit in usize. Their sum need not.
-/

namespace rind.mcu

theorem wp_spec_eq_ok {α} (m : Result α) (p : α → Prop) (h : m ⦃ p ⦄) :
    ∃ a, m = ok a ∧ p a := by
  induction m using Result.cases with
  | ret a =>
    refine ⟨a, rfl, ?_⟩
    exact (WP.spec_ok a).mp h
  | vis i k => exact False.elim ((WP.spec_vis i k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

end rind.mcu

namespace rind.mcu.chacha20poly1305

noncomputable def macRun (key : Std.Array U8 32#usize) (aad padA ct padC lenA lenC : Slice U8) :
    Result (Std.Array U8 16#usize) := do
  let p ← low.generic.poly1305_32.Poly1305.new key
  let p ← low.generic.poly1305_32.Poly1305.add_bytes p aad
  let p ← low.generic.poly1305_32.Poly1305.add_bytes p padA
  let p ← low.generic.poly1305_32.Poly1305.add_bytes p ct
  let p ← low.generic.poly1305_32.Poly1305.add_bytes p padC
  let p ← low.generic.poly1305_32.Poly1305.add_bytes p lenA
  let p ← low.generic.poly1305_32.Poly1305.add_bytes p lenC
  low.generic.poly1305_32.Poly1305.finish p

/-- The 26-bit Poly1305 calls compute RFC 8439's MAC when fed the padding and
length blocks the glue builds. The glue never concatenates that buffer.
The theorem includes successful completion of the translated calls,
including the debug checks in `block`. -/
def Poly1305Mac : Prop :=
  ∀ (key : Std.Array U8 32#usize) (aad padA ct padC lenA lenC : Slice U8),
    bvs padA.val = chacha20poly1305.pad16 (bvs aad.val) →
    bvs padC.val = chacha20poly1305.pad16 (bvs ct.val) →
    bvs lenA.val = (BitVec.ofNat 64 (bvs aad.val).length).toLEBytes →
    bvs lenC.val = (BitVec.ofNat 64 (bvs ct.val).length).toLEBytes →
    macRun key aad padA ct padC lenA lenC ⦃ t =>
      bvs t.val = poly1305.mac (bvs key.val)
        (chacha20poly1305.macData (bvs aad.val) (bvs ct.val)) ⦄

end rind.mcu.chacha20poly1305

namespace rind.mcu.poly
open low.generic.poly1305_32
open rind.armv7.poly1305 (Limbs)
open rind.armv7.hacl (accumulate accumulate_append)
open rind.spec.vg (wordBytes length_wordBytes)
open low.generic.blockwise (Blockwise)

abbrev Buffer := Blockwise 16#usize

def pending (b : Buffer) : List U8 := b.buffer.val.take b.used.val

def Streaming (key msg : List (BitVec 8)) (p : Poly1305) : Prop :=
  ∃ (r : Limbs) (committed : List (BitVec 8)), r.value = poly1305.clamp (poly1305.leNum (key.take 16)) ∧
    wordBytes p.s.val = key.drop 16 ∧ committed.length % 16 = 0 ∧
    Hash p r (accumulate r.value 0 committed) ∧ p.bw.used.val < 16 ∧ msg = committed ++ bvs (pending p.bw)

theorem clamped_val (a b c d : U32) :
    let (i,j,k,l,m) := digits a.bv b.bv c.bv d.bv
    let r := nums (⟨i⟩ &&& 67108863#u32) (⟨j⟩ &&& 67108611#u32) (⟨k⟩ &&& 67092735#u32)
      (⟨l⟩ &&& 66076671#u32) (⟨m⟩ &&& 1048575#u32)
    Tight r ∧ r.value = poly1305.clamp (poly1305.leNum (wordBytes (four a b c d).val)) := by
  have h := clamp a.bv b.bv c.bv d.bv
  rw [wordBlock_val]
  generalize digits a.bv b.bv c.bv d.bv = ds at h ⊢
  obtain ⟨i,j,k,l,m⟩ := ds
  have ht (x mask : BitVec 32) (hm : mask.toNat < 2^26) : (x &&& mask).toNat < 2^26 :=
    by rw [BitVec.toNat_and]; exact lt_of_le_of_lt Nat.and_le_right hm
  have hi := ht i 0x3ffffff (by decide)
  have hj := ht j 0x3ffff03 (by decide)
  have hk := ht k 0x3ffc0ff (by decide)
  have hl := ht l 0x3f03fff (by decide)
  have hm : (m &&& (0x00fffff : BitVec 32)).toNat < 2^24 := by
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  refine ⟨⟨hi,hj,hk,hl,lt_trans hm (by decide)⟩,?_⟩
  have eq := congrArg BitVec.toNat h
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hi,
    Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hm] at eq
  change (i &&& (0x3ffffff : BitVec 32)).toNat + 2^26 * (j &&& (0x3ffff03 : BitVec 32)).toNat +
    2^52 * (k &&& (0x3ffc0ff : BitVec 32)).toNat + 2^78 * (l &&& (0x3f03fff : BitVec 32)).toNat +
    2^104 * (m &&& (0x00fffff : BitVec 32)).toNat = _
  conv_rhs at eq => rw [BitVec.toNat_and]
  unfold poly1305.clamp
  rw [← show (0x0ffffffc0ffffffc0ffffffc0fffffff : BitVec 128).toNat =
    0x0ffffffc0ffffffc0ffffffc0fffffff by decide, ← eq]
  ring

/-- Key loading splits the two 16-byte halves before clamping the multiplier. -/
theorem new_spec (key : Std.Array U8 32#usize) :
    Poly1305.new key ⦃ p => Streaming (bvs key.val) [] p ⦄ := by
  unfold Poly1305.new
  step*
  apply WP.spec_bind (load_spec _)
  intro data hr
  have hkey : wordBytes data.val = (bvs key.val).take 16 := by
    rw [hr, to_slice_mut_back_post, Std.Array.from_slice_val _ _ (by simp [s2_post,s1_post]),
      s2_post, s1_post]
    simp [bvs, List.slice, List.map_take]
  obtain ⟨a,b,c,d,rfl⟩ := wordBlock_eq data
  have ht := clamped_val a b c d
  rw [limbs_eq, bind_ok]
  unfold decoded
  generalize digits a.bv b.bv c.bv d.bv = ds at ht ⊢
  obtain ⟨i,j,k,l,m⟩ := ds
  simp only [five_0, five_1, five_2, five_3, five_4, lift, bind_ok]
  apply WP.spec_bind (load_spec _)
  intro s hs
  have hpad : wordBytes s.val = (bvs key.val).drop 16 := by
    rw [hs, to_slice_mut_back1_post, Std.Array.from_slice_val _ _ (by simp [s6_post,s5_post]),
      s6_post, s5_post]
    simp [bvs, List.map_drop]
  simp only [Blockwise.new, bind_ok, WP.spec_ok]
  refine ⟨_,[],ht.2.trans (by rw [hkey]),hpad,rfl,⟨⟨_,_,_,_,_,rfl,rfl⟩,ht.1,?_⟩,by simp,?_⟩
  · refine ⟨_,⟨0#u32,0#u32,0#u32,0#u32,0#u32,?_,rfl⟩,by simp [Acc,nums,radix],?_⟩
    · apply Std.Array.ext; simp [Std.Array.repeat_val, five, Std.Array.make, Std.Array.from_val]
    · rw [rind.armv7.hacl.accumulate_nil]; rfl
  · simp [pending,bvs]

/-- The short final block carries the one byte directly after its live suffix. -/
theorem padded (tail : List U8) (hp : 0 < tail.length) (hl : tail.length < 16) :
    Encoded 0#u32 (bvs (((List.replicate 16 0#u8).setSlice! 0 tail).set tail.length 1#u8))
      (bvs tail) := by
  refine Or.inr ⟨rfl,by simp [bvs],List.ne_nil_of_length_pos (by rw [length_bvs]; exact hp),
    by rw [length_bvs]; exact hl,?_⟩
  rw [setSlice!_zero _ _ (by simp; omega), List.drop_replicate,
    List.set_append_right _ _ (le_refl _), Nat.sub_self,
    show 16 - tail.length = (15 - tail.length) + 1 by omega, List.replicate_succ, List.set_cons_zero]
  have bytes : bvs (tail ++ 1#u8 :: List.replicate (15 - tail.length) 0#u8) =
      bvs tail ++ [1] ++ List.replicate (15 - tail.length) 0 := by
    simp [bvs]
  have hz (n : Nat) : poly1305.leNum (List.replicate n 0) = 0 := by
    simp [poly1305.leNum, Nat.ofDigits_replicate_zero]
  rw [bytes,poly1305.leNum_append,hz,Nat.mul_zero,Nat.add_zero,vg.leNum_append_one]

/-- A block with its own one byte runs through the same two load paths. -/
theorem short_spec (p : Poly1305) (b : ByteBlock) (r : Limbs) (a : Nat) (tail : List U8)
    (h : Hash p r a) (enc : Encoded 0#u32 (bvs b.val) (bvs tail)) :
    p.blocks (Std.Array.make 1#usize [b]).to_slice 0#u32 ⦃ out =>
      out.bw = p.bw ∧ out.s = p.s ∧ Hash out r (accumulate r.value a (bvs tail)) ⦄ := by
  apply encoded_spec _ _ _ _ _ _ h
  · simp [Std.Array.to_slice, Std.Array.make, Std.Array.from_val, Slice.from_val]; scalar_tac
  · simpa [Std.Array.to_slice, Std.Array.make, Std.Array.from_val, Slice.from_val] using enc

/-- Finalizing after any sequence of updates returns RFC 8439's tag. -/
theorem finish_spec (p : Poly1305) (key msg : List (BitVec 8)) (hs : Streaming key msg p) :
    p.finish ⦃ t => bvs t.val = poly1305.mac key msg ⦄ := by
  obtain ⟨r,committed,hr,hpad,hl,hh,hu,rfl⟩ := hs
  let a := accumulate r.value 0 committed
  let tail := pending p.bw
  have done' (q : Poly1305) (hs : q.s = p.s) (hq : Hash q r (accumulate r.value a (bvs tail))) :
      tag q.h q.s ⦃ t => bvs t.val = poly1305.mac key (committed ++ bvs tail) ⦄ := by
    obtain ⟨_,_,_,⟨u,v,i,j,k,he,rfl⟩,ha,hv⟩ := hq
    obtain ⟨w,x,y,z,hw⟩ := wordBlock_eq p.s
    rw [he,hs,hw]
    rw [hw] at hpad
    apply WP.spec_mono (tag_spec _ _ _ _ _ _ _ _ _ ha)
    intro t ht
    rw [rind.armv7.hacl.mac_after_blocks _ _ _ hl]
    have hlt := rind.armv7.hacl.accumulate_lt r.value (bvs tail)
      (rind.armv7.hacl.accumulate_lt r.value committed (by decide : 0 < poly1305.p))
    change t.val.map (·.bv) = (BitVec.ofNat 128 (accumulate _ (accumulate _ _ _) _ + _)).toLEBytes
    rw [ht, ← wordBlock_val, hpad, ← hr, show (nums u v i j k).value % poly1305.p = _ from hv]
    unfold a
    rw [Nat.mod_eq_of_lt hlt]
  unfold Poly1305.finish Blockwise.peek_remaining
  split
  · rename_i hp
    have hpos : 0 < p.bw.used.val := by scalar_tac
    have slice : core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice U8)) p.bw.buffer { «end» := p.bw.used }
        ⦃ s => s.val = tail ∧ s.length = p.bw.used.val ⦄ := by
      apply WP.spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := p.bw.used } p.bw.buffer.to_slice (by simpa [Std.Array.to_slice, Slice.length] using hu.le))
      rintro s ⟨hs,hlen⟩
      exact ⟨by simp [hs,tail,pending,List.slice,Std.Array.to_slice],hlen⟩
    obtain ⟨s,hs,heq,hlen⟩ := wp_spec_eq_ok _ _ slice
    have hlt : s.length < 16 := by omega
    have hgt : 0 < s.length := by omega
    obtain ⟨⟨dst,back⟩,hdst,_,hdl,hback⟩ := wp_spec_eq_ok _ _
      (Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat 16#usize 0#u8)
        { «end» := s.len } (by scalar_tac))
    obtain ⟨copied,hcopy,hcopied⟩ := wp_spec_eq_ok _ _
      (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 dst s (by rw [hdl]; simp))
    subst copied
    obtain ⟨block,hupdate,hblock⟩ := wp_spec_eq_ok _ _
      (Array.update_spec (back s) s.len 1#u8 (by scalar_tac))
    have enc : Encoded 0#u32 (bvs block.val) (bvs tail) := by
      rw [hblock, Std.Array.set_val_eq, hback, Std.Array.repeat_val, Slice.len_val, ← heq]
      exact padded s.val hgt hlt
    simp only [hs,bind_ok,hdst,uncurry_apply_pair,hcopy,hupdate,lift]
    apply WP.spec_bind (short_spec p block r a tail hh enc)
    rintro q ⟨_,hqs,hq⟩
    exact done' q hqs hq
  · have hz : p.bw.used.val = 0 := by scalar_tac
    simp only [bind_ok]
    apply done' p rfl
    simpa [tail,pending,hz,bvs,rind.armv7.hacl.accumulate_nil] using hh

/-- Only the first copy can extend an existing partial block. -/
theorem leading_spec (b : Buffer) (s : Slice U8) (hu : b.used.val < 16) :
    b.add_leading s ⦃ rest b' =>
      b'.used.val ≤ 16 ∧ (b'.used.val = 0 ∨ b'.used.val = 16 ∨ rest.length = 0) ∧
      pending b' ++ rest.val = pending b ++ s.val ⦄ := by
  unfold Blockwise.add_leading
  split
  · rename_i hz
    simp [hz]
  · step as ⟨space, hspace⟩
    have min_spec (a b : Usize) : core.cmp.min core.cmp.OrdUsize a b ⦃ t =>
        t.val = min a.val b.val ⦄ := by
      simp
    step with min_spec s.len space as ⟨n, hn⟩
    rw [Slice.len_val] at hn
    step with core.slice.Slice.split_at.spec s n (by scalar_tac) as ⟨t,r,ht,hr,h1,h2⟩
    step*
    all_goals try (simp only [s_post1, i1_post, ht]; omega)
    refine ⟨by scalar_tac,by scalar_tac,?_⟩
    have hlen : t.val.length = n.val := ht
    simp only [pending, s_post2, s1_post, i1_post]
    rw [← hlen, take_setSlice! _ _ _ (by simp; scalar_tac), h1, h2, List.append_assoc,
      List.take_append_drop]

theorem trailing_spec (b : Buffer) (tail : Slice U8) (hu : b.used.val < 16)
    (hs : tail.length < 16) (hz : b.used.val = 0 ∨ tail.length = 0) :
    b.add_trailing tail ⦃ b' => b'.used.val < 16 ∧ pending b' = pending b ++ tail.val ⦄ := by
  unfold Blockwise.add_trailing
  step*
  refine ⟨by scalar_tac,?_⟩
  simp only [pending,s_post2,s1_post,i2_post,Slice.len_val]
  rcases hz with hb | hb
  · simp only [hb,List.take_zero,List.nil_append]
    simpa [Slice.length] using take_setSlice! b.buffer.val tail.val 0 (by simp [Slice.length] at hs ⊢; omega)
  · have he : tail.val = [] := List.eq_nil_of_length_eq_zero hb
    simp [he,List.setSlice!]

theorem pending_len (b : Buffer) (hu : b.used.val < 16) : (pending b).length = b.used.val := by
  simp only [pending, List.length_take, Std.Array.property]
  exact min_eq_left hu.le

theorem hash_buffer (p : Poly1305) (r : Limbs) (a : Nat) (h : Hash p r a) (b : Buffer) :
    Hash {p with bw := b} r a := h

theorem one_block (p : Poly1305) (b : ByteBlock) (r : Limbs) (a : Nat) (h : Hash p r a) :
    p.blocks (Std.Array.make 1#usize [b]).to_slice 16777216#u32 ⦃ out =>
      out.bw = p.bw ∧ out.s = p.s ∧ Hash out r (accumulate r.value a (bvs b.val)) ⦄ := by
  simpa [Std.Array.to_slice, Std.Array.make, Std.Array.from_val, Slice.from_val] using
    blocks_spec p (Std.Array.make 1#usize [b]).to_slice r a h (by
      simp [Std.Array.to_slice, Std.Array.make, Std.Array.from_val, Slice.from_val]; scalar_tac)

theorem update_spec (p : Poly1305) (key msg : List (BitVec 8)) (s : Slice U8)
    (hs : Streaming key msg p) :
    p.add_bytes s ⦃ out => Streaming key (msg ++ bvs s.val) out ⦄ := by
  obtain ⟨r,pre,hr,hpad,hl,hh,hu,rfl⟩ := hs
  have shift : (1#u32 <<< 24#i32) = ok 16777216#u32 := rfl
  unfold Poly1305.add_bytes
  apply WP.spec_bind (leading_spec _ _ hu)
  rintro ⟨rest,b⟩ ⟨hb,hrest,hinput⟩
  simp only [uncurry_apply_pair, Blockwise.take]
  let msg := pre ++ bvs (pending p.bw) ++ bvs s.val
  have hmsg : msg = pre ++ bvs (pending b) ++ bvs rest.val := by
    simp only [msg, bvs, List.append_assoc, ← List.map_append, hinput]
  let flush : Result Poly1305 := do
    let (o,b') ← b.take
    match o with
    | none => ok {p with bw := b'}
    | some t =>
      let bytes ← lift (Std.Array.make 1#usize [t]).to_slice
      let flag ← 1#u32 <<< 24#i32
      Poly1305.blocks {p with bw := b'} bytes flag
  have hf : flush ⦃ q => ∃ head : List (BitVec 8), head.length % 16 = 0 ∧ Hash q r (accumulate r.value 0 head) ∧
      q.s = p.s ∧ q.bw.used.val < 16 ∧ (q.bw.used.val = 0 ∨ rest.length = 0) ∧
      msg = head ++ bvs (pending q.bw) ++ bvs rest.val ⦄ := by
    unfold flush Blockwise.take
    split
    · rename_i hfull
      simp only [bind_ok, uncurry_apply_pair, lift, shift]
      apply WP.spec_mono (one_block _ b.buffer _ _ (hash_buffer p _ _ hh _))
      intro q hq
      obtain ⟨hqb,hqs,hqh⟩ := hq
      refine ⟨pre ++ bvs b.buffer.val, ?_, ?_, hqs, ?_, Or.inl ?_, ?_⟩
      · simp only [List.length_append, length_bvs, Std.Array.property, show (16#usize).val = 16 from rfl]
        omega
      · rw [accumulate_append _ _ _ _ hl]
        exact hqh
      · rw [hqb]; exact show (0#usize).val < 16 by decide
      · rw [hqb]; rfl
      · rw [hqb,hmsg]
        simp [pending,hfull,bvs]
    · rename_i hpartial
      have hne : b.used.val ≠ 16 := fun he => hpartial (UScalar.eq_of_val_eq he)
      simp only [bind_ok, uncurry_apply_pair]
      apply (WP.spec_ok _).2
      have hlt : b.used.val < 16 := by omega
      have hz : b.used.val = 0 ∨ rest.length = 0 := by omega
      exact ⟨pre,hl,hash_buffer p _ _ hh b,rfl,hlt,hz,hmsg⟩
  let finishUpdate (q : Poly1305) : Result Poly1305 := do
    let (blocks, tail) ← core.slice.Slice.as_chunks 16#usize rest
    let flag ← 1#u32 <<< 24#i32
    let q' ← q.blocks blocks flag
    let bw ← q'.bw.add_trailing tail
    ok {q' with bw}
  suffices (Aeneas.Std.bind flush finishUpdate) ⦃ out => Streaming key msg out ⦄ by
    unfold flush Blockwise.take finishUpdate at this
    split <;> rename_i hcase <;>
      simp only [hcase, ↓reduceIte, bind_ok, uncurry_apply_pair] at this ⊢ <;> exact this
  apply WP.spec_bind hf
  rintro q ⟨head,h16,hq,hqs,hqu,hz,hm⟩
  unfold finishUpdate
  apply WP.spec_bind (as_chunks_spec 16#usize (by decide) rest)
  rintro ⟨blocks,tail⟩ ⟨heq,htail⟩
  have ht : tail.length = rest.length % 16 := htail
  have bound : (blocks.val.flatMap (·.val)).length ≤ Usize.max := by
    have := rest.property
    rw [← heq,List.length_append] at this
    omega
  simp only [uncurry_apply_pair, shift, bind_ok]
  apply WP.spec_bind (blocks_spec q blocks r _ hq bound)
  rintro q' ⟨hqb',hqs',hh'⟩
  apply WP.spec_bind (trailing_spec _ tail (by rw [hqb']; exact hqu) (by omega) (by rw [hqb']; omega))
  rintro bw ⟨hbw,hbwv⟩
  apply (WP.spec_ok _).2
  let chunk := bvs (blocks.val.flatMap (·.val))
  have hchunk : chunk.length % 16 = 0 := by
    have hlen := congrArg List.length heq
    simp only [List.length_append] at hlen
    rw [show chunk.length = (blocks.val.flatMap (·.val)).length from length_bvs _]
    unfold Slice.length at ht
    omega
  refine ⟨r,head ++ chunk,hr,by rw [hqs',hqs,hpad],?_,?_,hbw,?_⟩
  · rw [List.length_append]; omega
  · rw [accumulate_append _ _ _ _ h16]
    exact hash_buffer q' _ _ hh' bw
  · change msg = head ++ chunk ++ bvs (pending bw)
    rw [hm, hbwv,hqb',← heq]
    rcases hz with hz | hz
    · simp [chunk,bvs,pending,hz]
    · have hnil : rest.val = [] := List.eq_nil_of_length_eq_zero hz
      rw [hnil,List.append_eq_nil_iff] at heq
      simp [chunk,bvs,heq.1,heq.2]

/-- The six updates stream exactly the RFC MAC input including its padding and lengths. -/
theorem mac_spec : rind.mcu.chacha20poly1305.Poly1305Mac := by
  intro key aad padA ct padC lenA lenC ha hc hla hlc
  unfold rind.mcu.chacha20poly1305.macRun
  apply WP.spec_bind (new_spec key)
  intro p hp
  apply WP.spec_bind (update_spec _ _ _ aad hp)
  intro p₁ h₁
  apply WP.spec_bind (update_spec _ _ _ padA h₁)
  intro p₂ h₂
  apply WP.spec_bind (update_spec _ _ _ ct h₂)
  intro p₃ h₃
  apply WP.spec_bind (update_spec _ _ _ padC h₃)
  intro p₄ h₄
  apply WP.spec_bind (update_spec _ _ _ lenA h₄)
  intro p₅ h₅
  apply WP.spec_bind (update_spec _ _ _ lenC h₅)
  intro p₆ h₆
  rw [List.nil_append,ha,hc,hla,hlc] at h₆
  exact finish_spec p₆ _ _ h₆

end rind.mcu.poly
