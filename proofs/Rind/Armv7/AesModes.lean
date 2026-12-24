module
public import Rind.Armv7.AesGcm
public import Rind.Armv7.CtrBlocks
public import Rind.Armv7.AesQuicDispatch
public import Rind.AesKw
public import Rind.AesModesBytes
public import Rind.Slice
@[expose] public section
open rind.armv7.symmetric rind.armv7.aes
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.modes

/-!
# ARMv7 AES on every tier

The translated AES block and QUIC header-protection operations compute FIPS
197's cipher on a CPU with the crypto extension, whose routines
`Rind.Armv7.AesHw` restates, on one with NEON but not the crypto extension,
whose vpaes and bsaes routines `Rind.Armv7.AesNeon` restates, and on one with
neither, whose bitsliced Rust `Rind.Armv7.AesSchedule` proves. The backend's CTR
dispatcher and both CBC directions compose the assembly tiers' routines with
the SP 800-38A byte specifications, NEON's CTR through the split
`Rind.Armv7.AesGcm`'s `neon_ctr32_vale` proves, and NEON's CBC encryption
through its translated loop over `vpaes_encrypt`. NEON decryption chains the
bitsliced prefix and the single-block tail through the updated IV.
`Rind.Armv7.AesModesApi` proves the public CTR and CBC APIs over these theorems.
-/

namespace rind.armv7

open low.arm.aes (AesKey AesDecKey)
open low.portable.aes_nohw (ScheduleIs)

/-- The expanded key is the crypto extension's schedule for these key bytes,
NEON's schedules of them, or the bitsliced one. -/
def ModeKeyIs (alg : Algorithm) (key : List (BitVec 8)) (k : AesKey) : Prop :=
  (∃ hw, k = .Hw hw ∧ hwRoundKeys hw = keyToRoundKeys alg (seqNat8ToSeqNat32LE key)) ∨
    (∃ nk, k = .Neon nk ∧ NeonKeyed alg (seqNat8ToSeqNat32LE key) nk) ∨
    ∃ s, k = .Portable s ∧ ScheduleIs alg (seqNat8ToSeqNat32LE key) s

/-- The key holds the equivalent inverse schedule in the selected backend’s
representation, or the bitsliced schedule, which decryption runs backwards. -/
def ModeDecKeyIs (alg : Algorithm) (key : List (BitVec 8)) (k : AesDecKey) : Prop :=
  (∃ hw, k = .Hw hw ∧ (hwDecRoundKeys hw).reverse =
    eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE key))) ∨
    (∃ nk, k = .Neon nk ∧ NeonDecKeyed alg (seqNat8ToSeqNat32LE key) nk) ∨
    ∃ s, k = .Portable s ∧ ScheduleIs alg (seqNat8ToSeqNat32LE key) s

/-- The CPU checks return, finding the crypto extension, or not and then
checking for NEON. Every tier they pick is proven. -/
def CpuChecked : Prop :=
  (∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t)) ∨
    (low.arm.cpu.HaveCryptoExt.check = ok none ∧ ∃ o, low.arm.cpu.HaveNeon.check = ok o)

/-- The entry guard succeeds and the CPU checks return. -/
def RunsAes : Prop := (∃ e, low.entry.Entry.new_secret = ok e) ∧ CpuChecked

private theorem keyLen_of_length (alg : Algorithm) (n : Nat) (h : n = 4 * nk alg) : KeyLen alg n := by
  cases alg <;> simp_all [KeyLen, nk]

/-- A valid raw key expands to FIPS 197's encryption schedule. -/
theorem mode_key_new (alg : Algorithm) (key : Slice U8) (hk : KeyLen alg key.length) (hc : CpuChecked) :
    AesKey.new key ⦃ k => ModeKeyIs alg (bvs key.val) k ⦄ := by
  rcases hc with ⟨t, ht⟩ | ⟨hn, _ | t, ht⟩
  · simp only [AesKey.new, ht, bind_ok]
    apply WP.spec_bind (aes_hw_key_new_vale alg key hk t)
    intro hw h
    exact (WP.spec_ok _).2 (.inl ⟨hw, rfl, h⟩)
  · simp only [AesKey.new, hn, ht, bind_ok]
    apply WP.spec_bind (aes_key_new_spec alg key hk)
    intro s h
    exact (WP.spec_ok _).2 (.inr (.inr ⟨s, rfl, h⟩))
  · simp only [AesKey.new, hn, ht, bind_ok]
    apply WP.spec_bind (neon_key_new_vale alg key hk t)
    intro nk h
    exact (WP.spec_ok _).2 (.inr (.inl ⟨nk, rfl, h⟩))

/-- A valid raw key expands to FIPS 197's equivalent inverse schedule. -/
theorem mode_dec_key_new (alg : Algorithm) (key : Slice U8) (hk : KeyLen alg key.length)
    (hc : CpuChecked) :
    AesDecKey.new key ⦃ k => ModeDecKeyIs alg (bvs key.val) k ⦄ := by
  rcases hc with ⟨t, ht⟩ | ⟨he, _ | t, ht⟩
  · simp only [AesDecKey.new, ht, bind_ok]
    apply WP.spec_bind (aes_hw_dec_key_new_vale alg key hk t)
    intro hw h
    exact (WP.spec_ok _).2 (.inl ⟨hw, rfl, h⟩)
  · simp only [AesDecKey.new, he, ht, bind_ok]
    apply WP.spec_bind (aes_dec_key_new_spec alg key hk)
    intro s h
    exact (WP.spec_ok _).2 (.inr (.inr ⟨s, rfl, h⟩))
  · simp only [AesDecKey.new, he, ht, bind_ok]
    apply WP.spec_bind (neon_dec_key_new_vale alg key hk t)
    intro nk h
    exact (WP.spec_ok _).2 (.inr (.inl ⟨nk, rfl, h⟩))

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

private theorem expand_dec_key_eq (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_dec_key key = AesDecKey.new key := by
  cases alg <;> simp [nk] at hk <;>
    simp (config := { decide := true }) [mid.aes.expand_dec_key, mid.aes.copy_dec_key,
      core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      core.slice.Slice.copy_from_slice, low.ct.secret_slice, hk]
  all_goals
    split
    · simp only [bind_ok]
    · rename_i hne
      exact absurd (by apply UScalar.eq_of_val_eq; simp [hk]) hne

/-- `expand_key` expands the original key bytes on every tier. -/
theorem expand_key_mode_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => ModeKeyIs alg (bvs key.val) k ⦄ := by
  rw [expand_key_eq alg key hk]
  exact mode_key_new alg key (keyLen_of_length alg _ hk) h.2

/-- The mid-level constructor expands the original key bytes on every tier. -/
theorem expand_dec_key_spec (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg)
    (hc : CpuChecked) :
    mid.aes.expand_dec_key key ⦃ k => ModeDecKeyIs alg (bvs key.val) k ⦄ := by
  rw [expand_dec_key_eq alg key hk]
  exact mode_dec_key_new alg key (keyLen_of_length alg _ hk) hc

/-- A block key has a valid length and holds the schedule for its bytes. -/
def AesIs (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) : Prop :=
  key.length = 4 * nk alg ∧ ModeKeyIs alg key k

/-- The constructor checks the algorithm's key length before expanding it. -/
theorem aes_new (h : RunsAes) (alg : Algorithm) (algorithm : cipher.Algorithm)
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
  rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩ | ⟨s, rfl, h⟩
  · exact WP.spec_mono (aes_hw_encrypt_block_vale alg _ hw h b) he
  · exact WP.spec_mono (neon_encrypt_block_vale alg _ nk h b) he
  · exact WP.spec_mono (aes_key_encrypt_block_spec h b) fun r hr => he r (by rw [hr, load_store])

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
theorem aes_header_new (h : RunsAes) (alg : Algorithm) (algorithm : aead.quic.Algorithm)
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
  suffices h : AesDecKey.decrypt_block k b ⦃ r =>
      loadBytes r.val = aesDecrypt alg (seqNat8ToSeqNat32LE key) (loadBytes b.val) ⦄ by
    apply WP.spec_mono h
    intro r hr
    rw [← bytes_of_load r, hr, aesBlockDecrypt]
    rfl
  rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩ | ⟨s, rfl, h⟩
  · exact aes_hw_decrypt_block_vale alg _ hw h b
  · exact neon_decrypt_block_vale alg _ nk h b
  · exact WP.spec_mono (aes_dec_key_decrypt_block_spec h b) fun r hr => by rw [hr, load_store]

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

/-- Both CBC loops return an iterator whose back function writes the
processed prefix and preserves the untouched suffix. The chain is the
previous output on encryption and the previous input on decryption. -/
def CbcInv (out prev : Nat → Quad32) (a : Slice (Std.Array U8 16#usize))
    (it : core.slice.iter.IterMut (Std.Array U8 16#usize))
    (back : core.slice.iter.IterMut (Std.Array U8 16#usize) → core.slice.iter.IterMut (Std.Array U8 16#usize))
    (chain : Std.Array U8 16#usize) : Prop :=
  it.slice = a ∧ it.i ≤ a.length ∧
  loadBytes chain.val = prev it.i ∧
  ∀ it' : core.slice.iter.IterMut (Std.Array U8 16#usize), it'.slice.length = a.length →
    (back it').slice.length = a.length ∧
    (∀ j < it.i, loadBytes (back it').slice.val[j]!.val = out j) ∧
    (∀ j, it.i ≤ j → j < a.length → (back it').slice.val[j]! = it'.slice.val[j]!)

theorem neon_cbc_encrypt_loop_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonKey)
    (hk : NeonKeyed alg kw k) (V : Quad32) (a : Slice (Std.Array U8 16#usize))
    (it : core.slice.iter.IterMut (Std.Array U8 16#usize))
    (back : core.slice.iter.IterMut (Std.Array U8 16#usize) → core.slice.iter.IterMut (Std.Array U8 16#usize))
    (chain : Std.Array U8 16#usize) (hinv : CbcInv (cbcOut (aesEncrypt alg kw) V a.val)
      (fun i => if i = 0 then V else cbcOut (aesEncrypt alg kw) V a.val (i - 1)) a it back chain) :
    low.arm.vpaes_armv7.NeonKey.cbc_encrypt_loop it back k chain ⦃ res =>
      res.slice.length = a.length ∧
        ∀ j < a.length, loadBytes res.slice.val[j]!.val = cbcOut (aesEncrypt alg kw) V a.val j ⦄ := by
  unfold low.arm.vpaes_armv7.NeonKey.cbc_encrypt_loop
  apply loop.spec_decr_nat (fun p => a.length - p.1.i)
    (fun p => CbcInv (cbcOut (aesEncrypt alg kw) V a.val)
      (fun i => if i = 0 then V else cbcOut (aesEncrypt alg kw) V a.val (i - 1)) a p.1 p.2.1 p.2.2) _ _ _ ?_ hinv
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
    (hlen : 16 * blocks.length < 2 ^ 32) :
    low.arm.aes_cbc.encrypt k iv blocks ⦃ r => r.val.flatMap (fun b => bvs b.val) =
      cbcEncrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  obtain hk | ⟨s, rfl, h⟩ := or_assoc.mpr hk
  swap
  · exact WP.spec_mono (aes_key_cbc_encrypt_spec h iv blocks) fun _ hr => hr.2
  simp only [show ∀ l : List (Std.Array U8 16#usize), l.flatMap (fun b => bvs b.val) = bvs (l.flatMap (·.val)) from
    fun l => by simp [bvs, List.map_flatMap]]
  rw [← bytes_of_load iv]
  rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩
  · simp only [low.arm.aes_cbc.encrypt]
    apply WP.spec_mono (aes_hw_cbc_encrypt_spec hw iv blocks (hw_length alg _ hw h) hlen)
    rintro r ⟨hl, hr⟩
    have he : ∀ b, aesv8Encrypt (hwRoundKeys hw) b = aesEncrypt alg (seqNat8ToSeqNat32LE key) b := by
      intro b
      rw [aesv8Encrypt_eq alg _ (by rw [h, length_keyToRoundKeys]), h, aesEncrypt]
    exact cbc_encrypt_chain alg key _ he blocks.val r.val (loadBytes iv.val) hl hr
  · simp only [low.arm.aes_cbc.encrypt]
    apply WP.spec_mono (neon_cbc_encrypt_vale alg _ nk h iv blocks)
    rintro r ⟨hl, hr⟩
    exact cbc_encrypt_chain alg key _ (fun _ => rfl) blocks.val r.val (loadBytes iv.val) hl hr

/-! ## NEON's CBC decryption -/

/-- One plaintext block, chained from the original ciphertext. -/
def cbcPlain (D : Quad32 → Quad32) (V : Quad32) (bs : List (Std.Array U8 16#usize)) (i : Nat) : Quad32 :=
  D (loadBytes bs[i]!.val) ^^^ cbcPrev V bs i

theorem neon_cbc_decrypt_loop_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonDecKey)
    (hk : NeonDecKeyed alg kw k) (V : Quad32) (a : Slice (Std.Array U8 16#usize))
    (it : core.slice.iter.IterMut (Std.Array U8 16#usize))
    (back : core.slice.iter.IterMut (Std.Array U8 16#usize) → core.slice.iter.IterMut (Std.Array U8 16#usize))
    (chain : Std.Array U8 16#usize) (hinv : CbcInv (cbcPlain (aesDecrypt alg kw) V a.val) (cbcPrev V a.val) a it back chain) :
    low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt_loop it back k chain ⦃ res =>
      res.slice.length = a.length ∧
        ∀ j < a.length, loadBytes res.slice.val[j]!.val = cbcPlain (aesDecrypt alg kw) V a.val j ⦄ := by
  unfold low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt_loop
  apply loop.spec_decr_nat (fun p => a.length - p.1.i)
    (fun p => CbcInv (cbcPlain (aesDecrypt alg kw) V a.val) (cbcPrev V a.val) a p.1 p.2.1 p.2.2) _ _ _ ?_ hinv
  rintro ⟨it, back, chain⟩ ⟨hs, hi, hch, hb⟩
  dsimp only at hs hi hch hb
  unfold low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt_loop.body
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
    apply WP.spec_bind (neon_decrypt_block_vale alg kw k hk _)
    intro y hy
    apply WP.spec_bind (xor16_spec y chain)
    intro c hc
    simp only [WP.spec_ok, hback]
    have hcj : loadBytes c.val = cbcPlain (aesDecrypt alg kw) V it.slice.val it.i := by
      rw [hc, hy, hch, cbcPlain]
    refine ⟨⟨hsl, by omega, by rw [hi1]; simp [cbcPrev], fun it' hl => ?_⟩, by omega⟩
    obtain ⟨h1, h2, h3⟩ := hb { slice := it'.slice.setAtNat it.i c, i := it'.i } (by simp [hl])
    have hset := fun j => Slice.getElem!_Nat_setAtNat it'.slice it.i j c (by simpa [hl] using hlt)
    refine ⟨h1, fun j hj => ?_, fun j hj hj' => ?_⟩
    · by_cases hji : j = it.i
      · subst hji
        rw [h3 _ le_rfl hlt, hset, ite_eq_left rfl, hcj]
      · exact h2 j (by omega)
    · rw [h3 j (by omega) hj', hset, ite_eq_right (by omega)]

/-- The returned IV joins the bitsliced prefix to the single-block tail.
When the prefix is empty the loop starts from the caller's IV. -/
theorem neon_cbc_decrypt_vale (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonDecKey)
    (hk : NeonDecKeyed alg kw k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hlen : 16 * blocks.length < 2 ^ 32) :
    k.cbc_decrypt iv blocks ⦃ r => r.length = blocks.length ∧
      ∀ i < blocks.length, loadBytes r.val[i]!.val =
        cbcPlain (aesDecrypt alg kw) (loadBytes iv.val) blocks.val i ⦄ := by
  unfold low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt
  dsimp only
  apply WP.spec_bind (bsaes_blocks_spec _)
  rintro m ⟨hmn, hm8, ht⟩
  rw [Slice.len_val] at hmn
  apply WP.spec_bind (core.slice.Slice.split_at_mut.spec blocks m hmn)
  rintro ⟨⟨bulk, rest⟩, back⟩ ⟨hbl, hrl, hbv, hrv, hback⟩
  dsimp only at hbl hrl hbv hrv hback ⊢
  apply WP.spec_bind (core.slice.Slice.is_empty_spec bulk)
  rintro b hb
  refine WP.spec_bind (Pₘ := fun r => r.1.length = bulk.length ∧
    loadBytes r.2.val = cbcPrev (loadBytes iv.val) bulk.val bulk.length ∧
    ∀ i < bulk.length, loadBytes r.1.val[i]!.val =
      cbcPlain (aesDecrypt alg kw) (loadBytes iv.val) bulk.val i) ?_ ?_
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnz : bulk.length ≠ 0 := by rw [Ne, ← hb]; simp
      apply WP.spec_bind (neon_cbc_decrypt_bsaes_vale alg kw k hk iv bulk (by omega) (by rw [hbl]; exact ht) (by omega))
      rintro ⟨chain, bulk1⟩ ⟨hl, hc, hp⟩
      simp only [uncurry, WP.spec_ok]
      exact ⟨hl, by simpa only [cbcPrev, ite_eq_right hnz] using hc, hp⟩
    · simp only [↓reduceIte, WP.spec_ok]
      have he : bulk.length = 0 := by rw [← hb]
      exact ⟨trivial, by simp [cbcPrev, he], fun i hi => by omega⟩
  rintro ⟨bulk1, chain⟩ ⟨hb1, hch, hp⟩
  dsimp only at hb1 hch hp
  simp only [core.slice.Slice.iter_mut, bind_ok]
  apply WP.spec_bind (neon_cbc_decrypt_loop_spec alg kw k hk (loadBytes chain.val) rest _ _ chain
    ⟨rfl, by simp, by simp [cbcPrev], fun it' hl => ⟨hl, fun j hj => absurd hj (by simp), fun j _ _ => rfl⟩⟩)
  rintro res ⟨hl, hv⟩
  obtain ⟨hout, hlen⟩ := hback bulk1 res.slice (by rw [hb1, hbl]) (by rw [hl, hrl])
  simp only [WP.spec_ok]
  refine ⟨hlen, fun i hi => ?_⟩
  have hlen1 : bulk1.val.length = m.val := hb1.trans hbl
  rw [hout]
  by_cases him : i < m.val
  · rw [getElem!_append_of_lt _ _ (by omega), hp i (by omega), hbv, cbcPlain, cbcPlain,
      getElem!_take_lt _ him]
    by_cases h0 : i = 0
    · simp [cbcPrev, h0]
    · simp only [cbcPrev, ite_eq_right h0, getElem!_take_lt _ (show i - 1 < m.val by omega)]
  · rw [getElem!_append_of_ge _ _ (by omega), hlen1, hv (i - m.val) (by omega), hrv,
      cbcPlain, cbcPlain, List.getElem!_drop, show m.val + (i - m.val) = i by omega]
    by_cases he : i = m.val
    · subst i
      rw [Nat.sub_self, cbcPrev, ite_eq_left rfl, hch, hbl, hbv]
      by_cases hm : m.val = 0
      · simp [cbcPrev, hm]
      · simp only [cbcPrev, ite_eq_right hm, getElem!_take_lt _ (show m.val - 1 < m.val by omega)]
    · simp only [cbcPrev, ite_eq_right (show i - m.val ≠ 0 by omega), ite_eq_right (show i ≠ 0 by omega),
        List.getElem!_drop, show m.val + (i - m.val - 1) = i - 1 by omega]

/-- Backend CBC decryption implements SP 800-38A on whole blocks, in place. -/
theorem aes_cbc_decrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : AesDecKey)
    (hk : ModeDecKeyIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize))
    (hlen : 16 * blocks.length < 2 ^ 32) :
    low.arm.aes_cbc.decrypt k iv blocks ⦃ r => r.val.flatMap (fun b => bvs b.val) =
      cbcDecrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  obtain hk | ⟨s, rfl, h⟩ := or_assoc.mpr hk
  swap
  · exact WP.spec_mono (aes_dec_key_cbc_decrypt_spec h iv blocks) fun _ hr => hr.2
  simp only [show ∀ l : List (Std.Array U8 16#usize), l.flatMap (fun b => bvs b.val) = bvs (l.flatMap (·.val)) from
    fun l => by simp [bvs, List.map_flatMap]]
  rw [← bytes_of_load iv]
  rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩
  · simp only [low.arm.aes_cbc.decrypt]
    apply WP.spec_mono (aes_hw_cbc_decrypt_spec hw iv blocks (hw_dec_rounds alg _ hw h) hlen)
    rintro r ⟨hl, hr⟩
    have hd : ∀ b, aesv8Decrypt (hwDecRoundKeys hw) b = aesDecrypt alg (seqNat8ToSeqNat32LE key) b := by
      intro b
      rw [aesv8Decrypt_eq alg _ (hw_dec_length alg _ hw h), h, aesDecrypt]
    exact cbc_decrypt_chain alg key _ hd blocks.val r.val (loadBytes iv.val) hl hr
  · simp only [low.arm.aes_cbc.decrypt]
    apply WP.spec_mono (neon_cbc_decrypt_vale alg _ nk h iv blocks hlen)
    rintro r ⟨hl, hr⟩
    exact cbc_decrypt_chain alg key _ (fun _ => rfl) blocks.val r.val (loadBytes iv.val) hl hr

theorem hw_ctr32Is (alg : Algorithm) (kw : List (BitVec 32)) (hw : low.arm.aesv8_armx.AesHwKey)
    (hk : hwRoundKeys hw = keyToRoundKeys alg kw) :
    Ctr32Is low.arm.aesv8_armx.AesHwKey.Insts.RindLowGenericCtrCtr32 alg kw hw := fun ivec blocks hlen =>
  aes_hw_ctr32_vale alg _ hw hk _ ivec (reverseBytesQuad32_involutive _).symm blocks hlen

theorem neon_ctr32Is (alg : Algorithm) (kw : List (BitVec 32)) (k : low.arm.vpaes_armv7.NeonKey)
    (hk : NeonKeyed alg kw k) :
    Ctr32Is low.arm.vpaes_armv7.NeonKey.Insts.RindLowGenericCtrCtr32 alg kw k := fun ivec blocks hlen =>
  neon_ctr32_vale alg _ k hk _ ivec (reverseBytesQuad32_involutive _).symm blocks hlen

/-- `aes_ctr::apply` is SP 800-38A's CTR mode under the key, from the counter
block of the nonce and the big-endian `counter`, counting in its last 32 bits. -/
theorem aes_ctr_apply_spec (alg : Algorithm) (key : List (BitVec 8)) (k : AesKey)
    (hk : ModeKeyIs alg key k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8)
    (hobj : inout.length < 2 ^ 32) :
    low.arm.aes_ctr.apply k nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ := by
  obtain hk | ⟨s, rfl, h⟩ := or_assoc.mpr hk
  swap
  · exact portable_ctr_apply_spec h nonce counter inout
  have hnl : (bvs nonce.val).length = 12 := by simp
  refine WP.spec_mono (P₀ := fun r => r.length = inout.length ∧ ∀ j < inout.length, (r.val[j]!).bv = (inout.val[j]!).bv ^^^
      (leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key)
        (leBytesToQuad32 (bvs nonce.val ++ be32 ((counter.val + j / 16) % 2 ^ 32)))))[j % 16]!) ?_ ?_
  · rcases hk with ⟨hw, rfl, h⟩ | ⟨nk, rfl, h⟩
    · simp only [low.arm.aes_ctr.apply]
      exact ctr_blocks_spec _ alg key hw (hw_ctr32Is alg _ hw h) nonce counter inout hobj
    · simp only [low.arm.aes_ctr.apply]
      exact ctr_blocks_spec _ alg key nk (neon_ctr32Is alg _ nk h) nonce counter inout hobj
  rintro r ⟨hl, hj⟩
  have hrl : r.val.length = inout.val.length := hl
  apply List.ext_getElem (by simp [aesCtr, bvs, hrl])
  intro j h1 h2
  have hj' : j < inout.length := by simpa [bvs, hrl] using h1
  simp only [aesCtr, List.getElem_map, List.getElem_range]
  rw [be128_ctrBlock _ hnl, aesBlock, getElem!_bvs _ hj', ← hj j hj',
    getElem!_pos r.val j (by rw [hrl]; exact hj')]

end rind.armv7
