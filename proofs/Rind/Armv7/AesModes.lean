module
public import Rind.Armv7.AesGcm
public import Rind.Armv7.Dispatch
public import Rind.AesKw
public import Rind.AesModesBytes
public import Rind.Slice
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# ARMv7 AES on the crypto extension and on NEON

The translated AES block and QUIC header-protection operations compute FIPS
197's cipher on a CPU with the crypto extension, whose routines
`Rind.Armv7.AesHw` restates, and on one with NEON but not the crypto
extension, whose vpaes and bsaes routines `Rind.Armv7.AesNeon` restates. The
backend's CTR dispatcher and CBC encryption compose either tier's routines
with the SP 800-38A byte specifications, NEON's CTR through the split
`Rind.Armv7.AesGcm`'s `neon_ctr32_vale` proves, and NEON's CBC encryption
through its translated loop over `vpaes_encrypt`. CBC decryption is the
crypto extension's: NEON's decryption key and routines have no proof yet.
-/

namespace rind.armv7

open low.arm.aes (AesKey AesDecKey)

/-- The expanded key is the crypto extension's schedule for these key bytes,
or NEON's schedules of them. -/
def ModeKeyIs (alg : Algorithm) (key : List (BitVec 8)) (k : AesKey) : Prop :=
  (∃ hw, k = .Hw hw ∧ hwRoundKeys hw = keyToRoundKeys alg (seqNat8ToSeqNat32LE key)) ∨
    ∃ nk, k = .Neon nk ∧ NeonKeyed alg (seqNat8ToSeqNat32LE key) nk

/-- The decryption key is the crypto extension's equivalent inverse schedule. -/
def ModeDecKeyIs (alg : Algorithm) (key : List (BitVec 8)) (k : AesDecKey) : Prop :=
  ∃ hw, k = .Hw hw ∧ (hwDecRoundKeys hw).reverse =
    eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE key))

/-- The CPU checks find the crypto extension, or else NEON: the tiers whose
AES runs aws-lc's assembly. -/
def CpuAsm : Prop :=
  (∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t)) ∨
    (low.arm.cpu.HaveCryptoExt.check = ok none ∧ ∃ t, low.arm.cpu.HaveNeon.check = ok (some t))

/-- The entry guard succeeds and the CPU checks pick an assembly tier. -/
def RunsAesAsm : Prop := (∃ e, low.entry.Entry.new_secret = ok e) ∧ CpuAsm

private theorem keyLen_of_length (alg : Algorithm) (n : Nat) (h : n = 4 * nk alg) : KeyLen alg n := by
  cases alg <;> simp_all [KeyLen, nk]

/-- A valid raw key expands to FIPS 197's encryption schedule. -/
theorem mode_key_new (alg : Algorithm) (key : Slice U8) (hk : KeyLen alg key.length) (hc : CpuAsm) :
    AesKey.new key ⦃ k => ModeKeyIs alg (bvs key.val) k ⦄ := by
  rcases hc with ⟨t, ht⟩ | ⟨hn, t, ht⟩
  · simp only [AesKey.new, ht, bind_ok]
    apply WP.spec_bind (aes_hw_key_new_vale alg key hk t)
    intro hw h
    exact (WP.spec_ok _).2 (.inl ⟨hw, rfl, h⟩)
  · simp only [AesKey.new, hn, ht, bind_ok]
    apply WP.spec_bind (neon_key_new_vale alg key hk t)
    intro nk h
    exact (WP.spec_ok _).2 (.inr ⟨nk, rfl, h⟩)

/-- A valid raw key expands to FIPS 197's equivalent inverse schedule. -/
theorem mode_dec_key_new (alg : Algorithm) (key : Slice U8) (hk : KeyLen alg key.length)
    (t : low.arm.cpu.HaveCryptoExt) (ht : low.arm.cpu.HaveCryptoExt.check = ok (some t)) :
    AesDecKey.new key ⦃ k => ModeDecKeyIs alg (bvs key.val) k ⦄ := by
  simp only [AesDecKey.new, ht, bind_ok]
  apply WP.spec_bind (aes_hw_dec_key_new_vale alg key hk t)
  intro hw h
  exact (WP.spec_ok _).2 ⟨hw, rfl, h⟩

private theorem expand_copy_eq (n : Usize) (key : Slice U8) (hn : n.val ≤ 32) (hk : key.length = n.val) :
    mid.aes.expand_copy n key = AesKey.new key := by
  have h1 : n.val ≤ (Std.Array.repeat 32#usize 0#u8).to_slice.length := by simpa using hn
  simp only [mid.aes.expand_copy, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, h1, ite_true, bind_ok,
    core.slice.Slice.copy_from_slice, low.ct.secret_slice]
  simp
  split
  · simp only [bind_ok]
  · rename_i hne
    exact absurd (by apply UScalar.eq_of_val_eq; simpa [List.slice, hn] using hk.symm) hne

private theorem expand_key_eq (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key = AesKey.new key := by
  have hlen : key.len.val = 4 * nk alg := hk
  cases alg
  · have h : key.len = 16#usize := by simp [nk] at hlen; scalar_tac
    unfold mid.aes.expand_key
    simp (config := { decide := true }) [h, expand_copy_eq 16#usize key (by decide) (by simpa [nk] using hk)]
  · have h : key.len = 24#usize := by simp [nk] at hlen; scalar_tac
    unfold mid.aes.expand_key
    simp (config := { decide := true }) [h, expand_copy_eq 24#usize key (by decide) (by simpa [nk] using hk)]
  · have h : key.len = 32#usize := by simp [nk] at hlen; scalar_tac
    unfold mid.aes.expand_key
    simp (config := { decide := true }) [h, expand_copy_eq 32#usize key (by decide) (by simpa [nk] using hk)]

/-- A block key has a valid length and holds the schedule for its bytes. -/
def AesIs (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) : Prop :=
  key.length = 4 * nk alg ∧ ModeKeyIs alg key k

/-- The constructor checks the algorithm's key length before expanding it. -/
theorem aes_new (h : RunsAesAsm) (alg : Algorithm) (algorithm : cipher.Algorithm)
    (hlen : algorithm.key_len.val = 4 * nk alg) (key : Slice U8) :
    mid.aes.Aes.new algorithm key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok k ∧ AesIs alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  obtain ⟨⟨e, he⟩, hc⟩ := h
  unfold mid.aes.Aes.new
  rw [he, bind_ok]
  by_cases hk : key.length = 4 * nk alg
  · have hne : ¬ (Slice.len key != algorithm.key_len) = true := by
      simp only [bne_iff_ne, ne_eq, not_not]; scalar_tac
    simp only [hne, ite_eq_left hk, expand_key_eq alg key hk]
    apply WP.spec_bind (mode_key_new alg key (keyLen_of_length alg _ hk) hc)
    intro k h
    exact (WP.spec_ok _).2 ⟨k, rfl, by simp [hk], h⟩
  · have hne : (Slice.len key != algorithm.key_len) = true := by
      simp only [bne_iff_ne, ne_eq]; intro he; apply hk; rw [← hlen, ← he]; simp
    simp only [hne, ite_true, ite_eq_right hk, WP.spec_ok]

private theorem bytes_of_load (b : Std.Array U8 16#usize) :
    leQuad32ToBytes (loadBytes b.val) = bvs b.val := by
  exact leQuad32ToBytes_leBytesToQuad32 _ (by simp)

private theorem mode_encrypt_block (alg : Algorithm) (key : List (BitVec 8)) (k : AesKey)
    (hk : ModeKeyIs alg key k) (b : Std.Array U8 16#usize) :
    AesKey.encrypt_block k b ⦃ r => bvs r.val = aesBlock alg key (bvs b.val) ⦄ := by
  have he : ∀ r : Std.Array U8 16#usize, loadBytes r.val = aesEncrypt alg (seqNat8ToSeqNat32LE key) (loadBytes b.val) →
      bvs r.val = aesBlock alg key (bvs b.val) := by
    intro r hr
    rw [← bytes_of_load r, hr, aesBlock]
    rfl
  rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩
  · exact WP.spec_mono (aes_hw_encrypt_block_vale alg _ hw h b) he
  · exact WP.spec_mono (neon_encrypt_block_vale alg _ nk h b) he

/-- Block encryption replaces the input block with FIPS 197's cipher. -/
theorem aes_encrypt_block (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k) (block : Std.Array U8 16#usize) :
    mid.aes.Aes.encrypt_block k block ⦃ out => bvs out.val = aesBlock alg key (bvs block.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold mid.aes.Aes.encrypt_block
  simp only [he, bind_ok, lift, low.ct.secret_slice, low.ct.public_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self]
  apply WP.spec_bind (mode_encrypt_block alg key k hk.2 block)
  intro out hout
  exact (WP.spec_ok _).2 hout

/-! ## The header-protection API, through the modelled dispatch -/

/-- An AES header-protection key is refused unless it is the algorithm's
length, and otherwise holds FIPS 197's round keys for its bytes. -/
theorem aes_header_new (h : RunsAesAsm) (alg : Algorithm) (algorithm : aead.quic.Algorithm)
    (halg : (algorithm = aead.quic.AES_128 ∧ alg = .AES_128) ∨
      (algorithm = aead.quic.AES_256 ∧ alg = .AES_256))
    (key : Slice U8) :
    aead.quic.HeaderProtectionKey.new algorithm key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok (.Aes k) ∧ AesIs alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
  have hnew : ∃ c : cipher.Algorithm, c.key_len.val = 4 * nk alg ∧ algorithm.new = (fun key => do
      let r ← mid.aes.Aes.new c key
      match r with
      | .Ok a =>
        let m ← aead.quic.Masker.new a
        ok (.Ok (.Aes m))
      | .Err e => ok (.Err e)) := by
    rcases halg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨cipher.AES_128, rfl, rfl⟩
    · exact ⟨cipher.AES_256, rfl, rfl⟩
  obtain ⟨c, hc, hn⟩ := hnew
  have hx : algorithm.new key ⦃ r =>
      if key.length = 4 * nk alg then ∃ k, r = .Ok (.Aes k) ∧ AesIs alg (bvs key.val) k
      else r = .Err .WrongLength ⦄ := by
    rw [hn]
    apply WP.spec_bind (aes_new h alg c hc key)
    intro r hr
    by_cases hk : key.length = 4 * nk alg
    · rw [ite_eq_left hk] at hr
      obtain ⟨k, rfl, hk'⟩ := hr
      simp [aead.quic.Masker.new, WP.spec_ok, hk, hk']
    · rw [ite_eq_right hk] at hr
      subst hr
      simp [WP.spec_ok, hk]
  unfold aead.quic.HeaderProtectionKey.new
  apply WP.spec_bind hx
  intro r hr
  rcases r with k | e <;> exact (WP.spec_ok _).2 hr

/-- The AES mask is the first five bytes of the FIPS 197 cipher of the sample. -/
theorem aes_header_mask (he : ∃ e, low.entry.Entry.new_secret = ok e) (alg : Algorithm)
    (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k) (sample : Std.Array U8 16#usize) :
    aead.quic.HeaderProtectionKey.mask (.Aes k) sample ⦃ mask =>
      bvs mask.val = aesHeaderMask alg key (bvs sample.val) ⦄ := by
  obtain ⟨e, he⟩ := he
  unfold aead.quic.HeaderProtectionKey.mask aead.quic.Masker.mask
  simp only [mid.aes.Aes.Insts.RindAeadQuicMask.mask]
  unfold mid.aes.Aes.header_protection_mask low.ct.public_slice
  simp only [he, Array.to_slice_mut, uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
  step with mode_encrypt_block alg key k hk.2 sample as ⟨encrypted, henc⟩
  step*
  rw [aesHeaderMask, ← henc]
  apply List.ext_getElem (by simp [Std.Array.make, bvs])
  intro j hj _
  have hj5 : j < 5 := by simpa [Std.Array.make, bvs] using hj
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals simp [Std.Array.make, bvs, i_post, i1_post, i2_post, i3_post, i4_post]

/-- Backend block decryption replaces the input with FIPS 197's inverse cipher. -/
theorem mode_decrypt_block (alg : Algorithm) (key : List (BitVec 8)) (k : AesDecKey)
    (hk : ModeDecKeyIs alg key k) (b : Std.Array U8 16#usize) :
    AesDecKey.decrypt_block k b ⦃ r => bvs r.val = aesBlockDecrypt alg key (bvs b.val) ⦄ := by
  obtain ⟨hw, rfl, h⟩ := hk
  simp only [AesDecKey.decrypt_block]
  apply WP.spec_mono (aes_hw_decrypt_block_vale alg _ hw h b)
  intro r hr
  rw [← bytes_of_load r, hr, aesBlockDecrypt]
  rfl

/-! ## NEON's CBC encryption -/

/-- `xor16` XORs two blocks. -/
theorem xor16_spec (a b : Std.Array U8 16#usize) :
    low.arm.vpaes_armv7.xor16 a b ⦃ r => loadBytes r.val = loadBytes a.val ^^^ loadBytes b.val ⦄ := by
  unfold low.arm.vpaes_armv7.xor16
  simp only [lift, bind_ok, WP.spec_ok]
  have hx : U128.bv (core.num.U128.from_be_bytes a ^^^ core.num.U128.from_be_bytes b) =
      U128.bv (core.num.U128.from_be_bytes a) ^^^ U128.bv (core.num.U128.from_be_bytes b) := rfl
  rw [← blockQ_load, blockQ_to_be, hx, from_be_blockBE, from_be_blockBE, blockBE_blockQ,
    blockBE_blockQ, ← rind.s2n.rev_xor, reverseBytesQuad32_involutive, blockQ_load, blockQ_load]

/-- CBC's ciphertext block `j` of the blocks `bs` under the block cipher `E`,
chained from `V`. -/
def cbcOut (E : Quad32 → Quad32) (V : Quad32) (bs : List (Std.Array U8 16#usize)) : Nat → Quad32
  | 0 => E (loadBytes bs[0]!.val ^^^ V)
  | j + 1 => E (loadBytes bs[j + 1]!.val ^^^ cbcOut E V bs j)

/-- The invariant of `cbc_encrypt`'s loop over `a`: the iterator ranges over
`a`, the chain is the IV or the last block written, and the back function
writes CBC's ciphertext to the blocks already visited and leaves the others
as they are. -/
def CbcEncInv (E : Quad32 → Quad32) (V : Quad32) (a : Slice (Std.Array U8 16#usize))
    (it : core.slice.iter.IterMut (Std.Array U8 16#usize))
    (back : core.slice.iter.IterMut (Std.Array U8 16#usize) → core.slice.iter.IterMut (Std.Array U8 16#usize))
    (chain : Std.Array U8 16#usize) : Prop :=
  it.slice = a ∧ it.i ≤ a.length ∧
  loadBytes chain.val = (if it.i = 0 then V else cbcOut E V a.val (it.i - 1)) ∧
  ∀ it' : core.slice.iter.IterMut (Std.Array U8 16#usize), it'.slice.length = a.length →
    (back it').slice.length = a.length ∧
    (∀ j < it.i, loadBytes (back it').slice.val[j]!.val = cbcOut E V a.val j) ∧
    (∀ j, it.i ≤ j → j < a.length → (back it').slice.val[j]! = it'.slice.val[j]!)

theorem neon_cbc_encrypt_loop_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonKey)
    (hk : NeonKeyed alg kw k) (V : Quad32) (a : Slice (Std.Array U8 16#usize))
    (it : core.slice.iter.IterMut (Std.Array U8 16#usize))
    (back : core.slice.iter.IterMut (Std.Array U8 16#usize) → core.slice.iter.IterMut (Std.Array U8 16#usize))
    (chain : Std.Array U8 16#usize) (hinv : CbcEncInv (aesEncrypt alg kw) V a it back chain) :
    low.arm.vpaes_armv7.NeonKey.cbc_encrypt_loop it back k chain ⦃ res =>
      res.slice.length = a.length ∧
        ∀ j < a.length, loadBytes res.slice.val[j]!.val = cbcOut (aesEncrypt alg kw) V a.val j ⦄ := by
  unfold low.arm.vpaes_armv7.NeonKey.cbc_encrypt_loop
  apply loop.spec_decr_nat (fun p => a.length - p.1.i)
    (fun p => CbcEncInv (aesEncrypt alg kw) V a p.1 p.2.1 p.2.2) _ _ _ ?_ hinv
  rintro ⟨it, back, chain⟩ ⟨hs, hi, hch, hb⟩
  dsimp only at hs hi hch hb
  unfold low.arm.vpaes_armv7.NeonKey.cbc_encrypt_loop.body
  apply WP.spec_bind (core.slice.iter.IteratorIterMut.next.spec it)
  rintro ⟨o, it1, next_back⟩ ⟨hsl, hnone, ho⟩
  simp only [uncurry]
  cases o with
  | none =>
    obtain ⟨hle, -⟩ := ho
    obtain ⟨h1, h2, -⟩ := hb it1 (by rw [hsl, hs])
    simp only [WP.spec_ok, hnone]
    exact ⟨h1, fun j hj => h2 j (by rw [hs] at hle; omega)⟩
  | some x =>
    obtain ⟨hlt, rfl, hi1, hback⟩ := ho
    subst hs
    apply WP.spec_bind (xor16_spec _ chain)
    intro y hy
    apply WP.spec_bind (neon_encrypt_block_vale alg kw k hk y)
    intro c hc
    simp only [WP.spec_ok, hback]
    have hcj : loadBytes c.val = cbcOut (aesEncrypt alg kw) V it.slice.val it.i := by
      rw [hc, hy, hch]
      rcases hi0 : it.i with _ | i
      · simp [cbcOut]
      · simp [cbcOut]
    refine ⟨⟨hsl, by omega, by rw [hi1]; simpa using hcj, fun it' hl => ?_⟩, by omega⟩
    obtain ⟨h1, h2, h3⟩ := hb { slice := it'.slice.setAtNat it.i c, i := it'.i } (by simp [hl])
    have hset := fun j => Slice.getElem!_Nat_setAtNat it'.slice it.i j c (by simpa [hl] using hlt)
    refine ⟨h1, fun j hj => ?_, fun j hj hj' => ?_⟩
    · by_cases hji : j = it.i
      · subst hji
        rw [h3 _ le_rfl hlt, hset, ite_eq_left rfl, hcj]
      · exact h2 j (by omega)
    · rw [h3 j (by omega) hj', hset, ite_eq_right (by omega)]

/-- `NeonKey::cbc_encrypt` under a key keyed with `kw` is SP 800-38A's CBC
encryption under Vale's AES, block by block. -/
theorem neon_cbc_encrypt_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonKey)
    (hk : NeonKeyed alg kw k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.arm.vpaes_armv7.NeonKey.cbc_encrypt k iv blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        aesEncrypt alg kw (loadBytes blocks.val[i]!.val ^^^
          if i = 0 then loadBytes iv.val else loadBytes r.val[i - 1]!.val) ⦄ := by
  unfold low.arm.vpaes_armv7.NeonKey.cbc_encrypt
  simp only [core.slice.Slice.iter_mut, bind_ok]
  apply WP.spec_bind (neon_cbc_encrypt_loop_spec alg kw k hk (loadBytes iv.val) blocks _ _ iv
    ⟨rfl, by simp, by simp, fun it' hl => ⟨hl, fun j hj => absurd hj (by simp), fun j _ _ => rfl⟩⟩)
  rintro res ⟨hl, hv⟩
  simp only [WP.spec_ok]
  refine ⟨hl, fun i hi => ?_⟩
  rw [hv i hi]
  rcases i with _ | i
  · simp [cbcOut]
  · simp only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false, hv i (by omega), cbcOut]

/-- Backend CBC encryption implements SP 800-38A on whole blocks, in place. -/
theorem aes_cbc_encrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : AesKey)
    (hk : ModeKeyIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hn : 16 * blocks.length < 2 ^ 32) :
    low.arm.aes_cbc.encrypt k iv blocks ⦃ r => bvs (r.val.flatMap (·.val)) =
      cbcEncrypt alg key (bvs iv.val) (bvs (blocks.val.flatMap (·.val))) ⦄ := by
  rw [← bytes_of_load iv]
  rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩
  · simp only [low.arm.aes_cbc.encrypt]
    apply WP.spec_mono (aes_hw_cbc_encrypt_spec hw iv blocks hn (hw_length alg _ hw h))
    rintro r ⟨hl, hr⟩
    have he : ∀ b, aesv8Encrypt (hwRoundKeys hw) b = aesEncrypt alg (seqNat8ToSeqNat32LE key) b := by
      intro b
      rw [aesv8Encrypt_eq alg _ (by rw [h, length_keyToRoundKeys]), h, aesEncrypt]
    exact cbc_encrypt_chain alg key _ he blocks.val r.val (loadBytes iv.val) hl hr
  · simp only [low.arm.aes_cbc.encrypt]
    apply WP.spec_mono (neon_cbc_encrypt_vale alg _ nk h iv blocks)
    rintro r ⟨hl, hr⟩
    exact cbc_encrypt_chain alg key _ (fun _ => rfl) blocks.val r.val (loadBytes iv.val) hl hr

/-- Backend CBC decryption implements SP 800-38A on whole blocks, in place. -/
theorem aes_cbc_decrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : AesDecKey)
    (hk : ModeDecKeyIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hn : 16 * blocks.length < 2 ^ 32) :
    low.arm.aes_cbc.decrypt k iv blocks ⦃ r => bvs (r.val.flatMap (·.val)) =
      cbcDecrypt alg key (bvs iv.val) (bvs (blocks.val.flatMap (·.val))) ⦄ := by
  obtain ⟨hw, rfl, h⟩ := hk
  simp only [low.arm.aes_cbc.decrypt]
  apply WP.spec_mono (aes_hw_cbc_decrypt_spec hw iv blocks hn (hw_dec_rounds alg _ hw h))
  rintro r ⟨hl, hr⟩
  have hd : ∀ b, aesv8Decrypt (hwDecRoundKeys hw) b = aesDecrypt alg (seqNat8ToSeqNat32LE key) b := by
    intro b
    rw [aesv8Decrypt_eq alg _ (hw_dec_length alg _ hw h), h, aesDecrypt]
  rw [← bytes_of_load iv]
  exact cbc_decrypt_chain alg key _ hd blocks.val r.val (loadBytes iv.val) hl hr

private theorem nonce_counter_rev (n : List (BitVec 8)) (hn : n.length = 12) (c : Nat) :
    reverseBytesQuad32 (leBytesToQuad32 (n ++ be32 c)) =
      rind.s2n.ctrBlock (BitVec.ofNat 96 (ofBe n)) c := by
  apply BitVec.eq_of_toNat_eq
  rw [reverseBytesQuad32, leQuad32ToBytes_leBytesToQuad32 _ (by simp [hn, length_be32]),
    leBytesToQuad32, BitVec.toNat_setWidth]
  have hbe : (BitVec.fromLEBytes (n ++ be32 c).reverse).toNat = ofBe (n ++ be32 c) := by
    simpa only [BitVec.fromBEBytes, BitVec.toNat_cast] using toNat_fromBEBytes (n ++ be32 c)
  have hnonce : ofBe n < 2 ^ 96 := calc
    ofBe n < 256 ^ n.length := ofBe_lt n
    _ = 2 ^ 96 := by norm_num [hn]
  rw [hbe, Nat.mod_eq_of_lt (by simpa [hn, length_be32] using ofBe_lt (n ++ be32 c)),
    rind.modes.ofBe_append, length_be32, ofBe_be32, rind.s2n.ctrBlock, BitVec.toNat_append_eq_mul_add,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnonce, show (256 : Nat) ^ 4 = 2 ^ 32 by decide]

private theorem inc32_nonce_counter (n : List (BitVec 8)) (hn : n.length = 12) (c i : Nat) :
    reverseBytesQuad32 (inc32 (reverseBytesQuad32 (leBytesToQuad32 (n ++ be32 c))) i) =
      leBytesToQuad32 (n ++ be32 ((c + i) % 2 ^ 32)) := by
  have h : inc32 (reverseBytesQuad32 (leBytesToQuad32 (n ++ be32 c))) i =
      reverseBytesQuad32 (leBytesToQuad32 (n ++ be32 ((c + i) % 2 ^ 32))) := by
    rw [nonce_counter_rev n hn, nonce_counter_rev n hn, rind.s2n.inc32_ctrBlock, Nat.add_comm i c]
    simp only [rind.s2n.ctrBlock]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [h, reverseBytesQuad32_involutive]

/-- A key whose `Ctr32` XORs in AES's keystream under `kw` from any counter
block, as the translated code constructs it at the start and again at the
tail. -/
def Ctr32Is {K : Type} (inst : low.generic.ctr.Ctr32 K) (alg : Algorithm) (kw : List (BitVec 32)) (k : K) : Prop :=
  ∀ (ivec : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)),
    inst.ctr32 k ivec blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesEncrypt alg kw (reverseBytesQuad32 (inc32 (reverseBytesQuad32 (loadBytes ivec.val)) i)) ⦄

theorem hw_ctr32Is (alg : Algorithm) (kw : List (BitVec 32)) (hw : low.arm.aesv8_armx.AesHwKey)
    (hk : hwRoundKeys hw = keyToRoundKeys alg kw) :
    Ctr32Is low.arm.aesv8_armx.AesHwKey.Insts.RindLowGenericCtrCtr32 alg kw hw := fun ivec blocks =>
  aes_hw_ctr32_vale alg _ hw hk _ ivec (reverseBytesQuad32_involutive _).symm blocks

theorem neon_ctr32Is (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonKey)
    (hk : NeonKeyed alg kw k) :
    Ctr32Is low.arm.vpaes_armv7.NeonKey.Insts.RindLowGenericCtrCtr32 alg kw k := fun ivec blocks =>
  neon_ctr32_vale alg _ k hk _ ivec (reverseBytesQuad32_involutive _).symm blocks

/-! ## Whole blocks and partial tails in CTR -/

/-- `ctr::blocks` on a key whose `Ctr32` is AES's XORs byte `j` with byte `j % 16` of the
cipher of counter block `j / 16`: the nonce, then the count from `counter`,
big-endian, modulo `2^32`. -/
theorem ctr_blocks_spec {K : Type} (inst : low.generic.ctr.Ctr32 K) (alg : Algorithm) (key : List (BitVec 8)) (k : K)
    (hk : Ctr32Is inst alg (seqNat8ToSeqNat32LE key) k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    low.generic.ctr.blocks inst k nonce counter inout ⦃ r =>
      r.length = inout.length ∧ ∀ j < inout.length, (r.val[j]!).bv = (inout.val[j]!).bv ^^^
        (leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key)
          (leBytesToQuad32 (bvs nonce.val ++ be32 ((counter.val + j / 16) % 2 ^ 32)))))[j % 16]! ⦄ := by
  have hin : inout.length ≤ Usize.max := Slice.length_ineq inout
  have hil : inout.val.length = inout.length := rfl
  have hnl : nonce.val.length = 12 := nonce.property
  simp only [Ctr32Is] at hk
  unfold low.generic.ctr.blocks
  step*
  all_goals try (
    have htl : tail.val.length ≤ 16 := by rw [blocks_post2, List.length_drop, hil]; omega
    simpa using htl)
  all_goals
    have hivl : (index_mut_back1 s5).val = nonce.val ++ a.val := by
      rw [s3_post2, s5_post, s4_post, s2_post, s1_post, s_post2, Std.Array.val_to_slice,
        Std.Array.val_to_slice, nonce_counter_write nonce a.val (by rw [a_post]; exact toBEBytes_length counter)]
    have hiv : loadBytes (index_mut_back1 s5).val = leBytesToQuad32 (bvs nonce.val ++ be32 counter.val) := by
      rw [hivl, load_nonce_counter nonce a.val counter a_post]
    have hnb : blocks.val.length = inout.length / 16 := blocks_post
    have hnb1 : blocks1.val.length = inout.length / 16 := by rw [← hnb]; exact blocks1_post
    have hblk : ∀ j < 16 * (inout.length / 16), ((blocks1.val.flatMap (fun b : Std.Array U8 16#usize => b.val))[j]!).bv = (inout.val[j]!).bv ^^^
        (leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key)
          (leBytesToQuad32 (bvs nonce.val ++ be32 ((counter.val + j / 16) % 2 ^ 32)))))[j % 16]! := by
      intro j hj
      rw [getElem!_flatMap16 _ (by rw [hnb1]; exact hj)]
      have hi : j / 16 < blocks.length := by simp only [Slice.length]; rw [hnb]; omega
      have hx := blocks1_post1 (j / 16) hi
      rw [hiv, inc32_nonce_counter _ (by simp [hnl])] at hx
      rw [getElem_of_load_xor hx (Nat.mod_lt _ (by norm_num)),
        getElem!_pos blocks.val (j / 16) (by rw [hnb]; omega), blocks_post1 (j / 16) (by rw [hnb]; omega)]
      congr 2
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
        show j % 16 < 16 from Nat.mod_lt _ (by norm_num), ite_true, show j / 16 * 16 + j % 16 = j by omega]
  case h1 =>
    have htl0 : tail.val.length = 0 := by
      have : tail.length = 0 := by rwa [← b_post]
      exact this
    have hres : (as_chunks_mut_back (blocks1, tail)).val = blocks1.val.flatMap (fun b : Std.Array U8 16#usize => b.val) ++ tail.val :=
      blocks_post3 _ _ (by rw [List.length_append, length_flatMap16, hnb1, htl0]; omega)
    have hlen : inout.length = 16 * (inout.length / 16) := by
      rw [blocks_post2, List.length_drop, hil] at htl0; omega
    refine ⟨?_, fun j hj => ?_⟩
    · show (as_chunks_mut_back (blocks1, tail)).val.length = _
      rw [hres, List.length_append, length_flatMap16, hnb1, htl0]; omega
    · rw [hres, getElem!_append_left' _ _ (by rw [length_flatMap16, hnb1]; omega)]
      exact hblk j (by omega)
  · have htl : tail.val.length = inout.length - inout.length / 16 * 16 := by
      rw [blocks_post2, List.length_drop]
    have ht1 : tail1.val.length = tail.val.length := by
      rw [tail1_post]; exact s13_post1
    have hres : (as_chunks_mut_back (blocks1, tail1)).val =
        blocks1.val.flatMap (fun b : Std.Array U8 16#usize => b.val) ++ tail1.val :=
      blocks_post3 _ _ (by rw [List.length_append, length_flatMap16, hnb1, ht1, htl]; omega)
    have hs11 : s11.val.length = 1 := by rw [s11_post]; rfl
    have hs12 : s12.val.length = 1 := by rw [← hs11]; exact s12_post
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hs12
    have hfm : from_mut_back s12 = x := by rw [s11_post1, hx]; rfl
    have hx0 := s12_post1 0 (by simp only [Slice.length]; omega)
    rw [hx, s11_post] at hx0
    simp only [List.getElem!_cons_zero, s10_post] at hx0
    have hbuf : (index_mut_back3 tail).val = (Std.Array.repeat 16#usize 0#u8).val.setSlice! 0 tail.val :=
      s9_post2 tail
    have hc1 : counter1.val = (counter.val + inout.length / 16) % 2 ^ 32 := by
      rw [counter1_post, core.num.U32.wrapping_add_val_eq, i1_post, UScalar.cast_val_eq, Slice.len_val,
        show blocks1.length = inout.length / 16 from hnb1]
      simp only [UScalar.size, UScalarTy.numBits]
      omega
    have hiv3 : loadBytes (index_mut_back2 s8).val =
        leBytesToQuad32 (bvs nonce.val ++ be32 counter1.val) := by
      rw [s6_post2, s8_post, s7_post, Std.Array.val_to_slice, hivl,
        counter_rewrite _ _ _ hnl (by rw [a1_post]; exact toBEBytes_length counter1)
          (by rw [a_post]; exact toBEBytes_length counter),
        load_nonce_counter nonce a1.val counter1 a1_post]
    rw [hiv3, inc32_nonce_counter _ (by simp [hnl])] at hx0
    refine ⟨?_, fun j hj => ?_⟩
    · show (as_chunks_mut_back (blocks1, tail1)).val.length = _
      rw [hres, List.length_append, length_flatMap16, hnb1, ht1, htl]; omega
    · rw [hres]
      by_cases hjb : j < 16 * (inout.length / 16)
      · rw [getElem!_append_left' _ _ (by rw [length_flatMap16, hnb1]; omega)]
        exact hblk j hjb
      · have hm : j - 16 * (inout.length / 16) < tail.val.length := by omega
        have hjm : j % 16 = j - 16 * (inout.length / 16) := by omega
        have hjd : j / 16 = inout.length / 16 := by omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [length_flatMap16, hnb1]; omega),
          ← List.getElem!_eq_getElem?_getD, length_flatMap16, hnb1, tail1_post, s13_post, hfm,
          List.getElem!_slice _ _ _ _ ⟨by simp; omega, by simp only [Slice.len_val, Slice.length]; omega⟩, Nat.zero_add, Std.Array.val_to_slice,
          getElem_of_load_xor hx0 (by omega), hbuf, tail_buf_byte _ (by omega) hm, blocks_post2, hjm, hjd,
          show (counter1.val + 0) % 2 ^ 32 = (counter.val + inout.length / 16) % 2 ^ 32 by
            rw [hc1]; omega]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop,
          show inout.length / 16 * 16 + (j - 16 * (inout.length / 16)) = j by omega]

/-- `aes_ctr::apply` is SP 800-38A's CTR mode under the key, from the counter
block of the nonce and the big-endian `counter`, counting in its last 32 bits. -/
theorem aes_ctr_apply_spec (alg : Algorithm) (key : List (BitVec 8)) (k : AesKey)
    (hk : ModeKeyIs alg key k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    low.arm.aes_ctr.apply k nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ := by
  have hnl : (bvs nonce.val).length = 12 := by simp
  refine WP.spec_mono (P₀ := fun r => r.length = inout.length ∧ ∀ j < inout.length, (r.val[j]!).bv = (inout.val[j]!).bv ^^^
      (leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key)
        (leBytesToQuad32 (bvs nonce.val ++ be32 ((counter.val + j / 16) % 2 ^ 32)))))[j % 16]!) ?_ ?_
  · rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩
    · simp only [low.arm.aes_ctr.apply]
      exact ctr_blocks_spec _ alg key hw (hw_ctr32Is alg _ hw h) nonce counter inout
    · simp only [low.arm.aes_ctr.apply]
      exact ctr_blocks_spec _ alg key nk (neon_ctr32Is alg _ nk h) nonce counter inout
  rintro r ⟨hl, hj⟩
  have hrl : r.val.length = inout.val.length := hl
  apply List.ext_getElem (by simp [aesCtr, bvs, hrl])
  intro j h1 h2
  have hj' : j < inout.length := by simpa [bvs, hrl] using h1
  simp only [aesCtr, List.getElem_map, List.getElem_range]
  rw [be128_ctrBlock _ hnl, aesBlock, getElem!_bvs _ hj', ← hj j hj',
    getElem!_pos r.val j (by rw [hrl]; exact hj')]

end rind.armv7
