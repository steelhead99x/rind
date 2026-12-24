module
public import Rind.Aarch64.CipherBytes
public import Rind.Aarch64.Aes.Funs
public import Rind.Aarch64.AesFfi
public import Rind.Aarch64.VpaesFfi
public import Rind.Aes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AArch64 AES key expansion and block cipher

`Rind.Aarch64.AesBlock` proves AES-128, AES-192 and AES-256 expansion, single blocks and inverse schedules
on RindIsa. The key expansions compute FIPS 197's round keys as Vale's AES spec lays them out, and the block
ciphers Vale's `eval_cipher`, as `Rind.X86_64.AesKey` proves of AES-NI's:
`AESE` XORs the round key before its `SubBytes` and `ShiftRows`, where
`AESENC` XORs it after `MixColumns`, so the two run the same rounds grouped
differently. The same holds of AES-128's, AES-192's, and AES-256's, and of the
decryption schedule, which `AESD` and `AESIMC` run as FIPS 197's equivalent
inverse cipher, `Rind.AesInverse`, groups `AESDEC`'s rounds.
-/

namespace rind.aarch64
open rind.aarch64.aes

/-! ## The key schedules -/

@[step] theorem aes128_expand_spec (key : Std.Array Std.U8 16#usize) :
    low.aarch64.aes.aes128_expand key ⦃ rk =>
      rk.val = (keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE (key.val.map (·.bv)))).map bytesOf ⦄ :=
  aesFfi.expand_spec .AES_128 rfl rfl (aapcs64_call.aes (.aes128Expand key)) (by shape) (by shape)

@[step] theorem aes256_expand_spec (key : Std.Array Std.U8 32#usize) :
    low.aarch64.aes.aes256_expand key ⦃ rk =>
      rk.val = (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE (key.val.map (·.bv)))).map bytesOf ⦄ :=
  aesFfi.expand_spec .AES_256 rfl rfl (aapcs64_call.aes (.aes256Expand key)) (by shape) (by shape)

@[step] theorem aes192_expand_spec (key : Std.Array Std.U8 24#usize) :
    low.aarch64.aes.aes192_expand key ⦃ rk =>
      rk.val = (keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (key.val.map (·.bv)))).map bytesOf ⦄ :=
  aesFfi.expand_spec .AES_192 rfl rfl (aapcs64_call.aes (.aes192Expand key)) (by shape) (by shape)

@[step] theorem aes128_invert_spec (rk : Keys 11#usize) :
    low.aarch64.aes.aes128_invert_asm rk ⦃ r =>
      r.val = (eqInvRoundKeys .AES_128 (aesFfi.keyList rk)).reverse.map bytesOf ⦄ :=
  aesFfi.invert_spec .AES_128 rfl (aapcs64_call.aes (.aes128Invert rk)) (by shape) (by shape)

@[step] theorem aes192_invert_spec (rk : Keys 13#usize) :
    low.aarch64.aes.aes192_invert_asm rk ⦃ r =>
      r.val = (eqInvRoundKeys .AES_192 (aesFfi.keyList rk)).reverse.map bytesOf ⦄ :=
  aesFfi.invert_spec .AES_192 rfl (aapcs64_call.aes (.aes192Invert rk)) (by shape) (by shape)

@[step] theorem aes256_invert_spec (rk : Keys 15#usize) :
    low.aarch64.aes.aes256_invert_asm rk ⦃ r =>
      r.val = (eqInvRoundKeys .AES_256 (aesFfi.keyList rk)).reverse.map bytesOf ⦄ :=
  aesFfi.invert_spec .AES_256 rfl (aapcs64_call.aes (.aes256Invert rk)) (by shape) (by shape)

/-! ## The block cipher -/

/-- `AESE` then `AESMC`: a round with its key XORed first. -/
def aeseMc (s k : BitVec 128) : BitVec 128 := mixColumns (shiftRows (subBytes (s ^^^ k)))

/-- Rounds that XOR each key first, then the next key, are Vale's rounds from
the first key XORed: each state is Vale's with its next key not yet added. -/
theorem foldl_aeseMc (rk : List (BitVec 128)) (s : BitVec 128) {n : Nat} (h : n + 1 ≤ rk.length) :
    (rk.take n).foldl aeseMc s ^^^ rk[n]! = ((rk.drop 1).take n).foldl evalRound (s ^^^ rk[0]!) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.take_add_one, List.foldl_append, List.foldl_append, ← ih (by omega),
      List.getElem?_drop, List.getElem?_eq_getElem (show n < rk.length by omega),
      List.getElem?_eq_getElem (show 1 + n < rk.length by omega)]
    simp [aeseMc, evalRound, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show n + 1 < rk.length by omega),
      List.getElem?_eq_getElem (show n < rk.length by omega), Nat.add_comm 1 n]

/-! ## The equivalent inverse cipher -/

/-- `AESIMC` then `AESD`: an `EqInvCipher` round regrouped, its key XORed
before `InvShiftRows` and `InvSubBytes` rather than after. -/
def aesdImc (s k : BitVec 128) : BitVec 128 := invSubBytes (invShiftRows (invMixColumns s ^^^ k))

/-- Each `AESIMC` and `AESD` keeps the state `InvShiftRows` and `InvSubBytes`
ahead of `EqInvCipher`'s. -/
theorem foldl_aesdImc (l : List (BitVec 128)) (t : BitVec 128) :
    l.foldl aesdImc (invSubBytes (invShiftRows t)) = invSubBytes (invShiftRows (l.foldl eqInvRound t)) := by
  induction l generalizing t with
  | nil => rfl
  | cons k l ih =>
    have e : aesdImc (invSubBytes (invShiftRows t)) k = invSubBytes (invShiftRows (eqInvRound t k)) := by
      simp only [aesdImc, eqInvRound, invSubBytes_invShiftRows]
    rw [List.foldl_cons, List.foldl_cons, e, ih]

/-! ## The cipher's rounds as the instructions group them -/

/-- The cipher's rounds as `AESE` and `AESMC` run them: Vale's `eval_cipher`. -/
theorem evalCipher_fold (alg : Algorithm) (rk : List (BitVec 128)) (hl : rk.length = nr alg + 1)
    (x : BitVec 128) :
    evalCipher alg x rk =
      shiftRows (subBytes ((rk.take (nr alg - 1)).foldl aeseMc x ^^^ rk[nr alg - 1]!)) ^^^ rk[nr alg]! := by
  have hnr : 1 ≤ nr alg := by cases alg <;> decide
  have hn : nr alg - 1 + 1 ≤ rk.length := by omega
  rw [foldl_aeseMc _ _ hn, evalCipher, evalRounds_foldl _ _ hn]

/-- `AESD` then `AESIMC`. -/
def aesdImc' (s k : BitVec 128) : BitVec 128 := invMixColumns (invSubBytes (invShiftRows (s ^^^ k)))

theorem foldl_aesdImc'_imc (l : List (BitVec 128)) (y : BitVec 128) :
    l.foldl aesdImc' (invMixColumns y) = invMixColumns (l.foldl aesdImc y) := by
  induction l generalizing y with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    rfl

/-- The inverse cipher's rounds as `AESD` and `AESIMC` run them, under its
round keys in the order `KeyExpansionEIC` expands them: FIPS 197's
`EqInvCipher` under them reversed. -/
theorem eqInvCipher_fold (alg : Algorithm) (rk : List (BitVec 128)) (hl : rk.length = nr alg + 1)
    (x : BitVec 128) :
    eqInvCipher alg x rk.reverse =
      invSubBytes (invShiftRows ((rk.take (nr alg - 1)).foldl aesdImc' x ^^^ rk[nr alg - 1]!)) ^^^
        rk[nr alg]! := by
  have hnr : 2 ≤ nr alg := by cases alg <;> decide
  have hrl : rk.reverse.length = nr alg + 1 := by simp [hl]
  -- `EqInvCipher`'s rounds, from the reversed keys' 1 to `nr - 1`.
  have hmid : ((rk.reverse.take (nr alg)).drop 1).reverse = (rk.drop 1).take (nr alg - 1) := by
    rw [← reverse_slice rk.reverse hrl, List.reverse_reverse]
  have e0 : rk.reverse[nr alg]! = rk[0]! := by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_reverse (show nr alg < rk.length by omega), hl]
    rw [show nr alg + 1 - 1 - nr alg = 0 by omega]
  have en : rk.reverse[0]! = rk[nr alg]! := by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_reverse (show 0 < rk.length by omega), hl]
    rfl
  -- The instructions' fold, from its first key's `AESD`.
  have htake : rk.take (nr alg - 1) = rk[0]! :: (rk.drop 1).take (nr alg - 2) := by
    cases rk with
    | nil => simp at hl
    | cons a t => rw [show nr alg - 1 = nr alg - 2 + 1 by omega]; simp
  have hL : (rk.drop 1).take (nr alg - 1) = (rk.drop 1).take (nr alg - 2) ++ [rk[nr alg - 1]!] := by
    rw [show nr alg - 1 = nr alg - 2 + 1 by omega, List.take_add_one, List.getElem?_drop,
      List.getElem?_eq_getElem (show 1 + (nr alg - 2) < rk.length by omega),
      getElem!_pos rk _ (show nr alg - 2 + 1 < rk.length by omega)]
    simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true]
    congr 1; omega
  have hnr1 : nr alg - 1 + 1 ≤ rk.reverse.length := by omega
  simp only [eqInvCipher]
  rw [eqInvRounds_foldl _ _ _ hnr1, show nr alg - 1 + 1 = nr alg by omega, hmid, e0, en, htake,
    List.foldl_cons, show aesdImc' x rk[0]! = invMixColumns (invSubBytes (invShiftRows (x ^^^ rk[0]!))) from rfl,
    foldl_aesdImc'_imc, ← invSubBytes_invShiftRows, ← foldl_aesdImc, hL, List.foldl_append]
  rfl

open aesFfi (keyList)

/-- What a block routine stores is the cipher's result, in either direction. -/
theorem cipher_eq (alg : Algorithm) {N : Usize} (hN : N.val = nr alg + 1) (x : BitVec 128) (rk : Keys N) :
    aesBlock.result false (nr alg) x (keyList rk) = evalCipher alg x (keyList rk) := by
  rw [evalCipher_fold _ _ (by simp [keyList, hN])]
  rfl

theorem inverse_eq (alg : Algorithm) {N : Usize} (hN : N.val = nr alg + 1) (x : BitVec 128) (rk : Keys N) :
    aesBlock.result true (nr alg) x (keyList rk) = eqInvCipher alg x (keyList rk).reverse := by
  rw [eqInvCipher_fold _ _ (by simp [keyList, hN])]
  rfl

private theorem stored {rust : Result (Std.Array U8 16#usize)} {v w : BitVec 128}
    (h : rust ⦃ r => loadBytes r.val = v ⦄) (e : v = w) : rust = ok (storeBytes w) := by
  obtain ⟨r, eq, h⟩ := vpaes.ok_of_spec h
  rw [eq, vpaes.eq_store (h.trans e)]

section
variable (b out : Std.Array U8 16#usize)

theorem aes128_block_eq (rk : Keys 11#usize) : low.aarch64.aes.aes128_block_asm b rk out =
    ok (storeBytes (evalCipher .AES_128 (loadBytes b.val) (keyList rk))) :=
  stored (aesFfi.block_spec false rfl (by simp) (aapcs64_call.aes (.aes128Block b rk out)) (by shape) (by shape)
    (by shape)) (cipher_eq .AES_128 rfl _ rk)

theorem aes192_block_eq (rk : Keys 13#usize) : low.aarch64.aes.aes192_block_asm b rk out =
    ok (storeBytes (evalCipher .AES_192 (loadBytes b.val) (keyList rk))) :=
  stored (aesFfi.block_spec false rfl (by simp) (aapcs64_call.aes (.aes192Block b rk out)) (by shape) (by shape)
    (by shape)) (cipher_eq .AES_192 rfl _ rk)

theorem aes256_block_eq (rk : Keys 15#usize) : low.aarch64.aes.aes256_block_asm b rk out =
    ok (storeBytes (evalCipher .AES_256 (loadBytes b.val) (keyList rk))) :=
  stored (aesFfi.block_spec false rfl (by simp) (aapcs64_call.aes (.aes256Block b rk out)) (by shape) (by shape)
    (by shape)) (cipher_eq .AES_256 rfl _ rk)

theorem aes128_block_dec_eq (rk : Keys 11#usize) : low.aarch64.aes.aes128_block_dec_asm b rk =
    ok (storeBytes (eqInvCipher .AES_128 (loadBytes b.val) (keyList rk).reverse)) :=
  stored (aesFfi.block_spec true rfl (by simp) (aapcs64_call.aes (.aes128BlockDec b rk)) (by shape) (by shape)
    (by shape)) (inverse_eq .AES_128 rfl _ rk)

theorem aes192_block_dec_eq (rk : Keys 13#usize) : low.aarch64.aes.aes192_block_dec_asm b rk =
    ok (storeBytes (eqInvCipher .AES_192 (loadBytes b.val) (keyList rk).reverse)) :=
  stored (aesFfi.block_spec true rfl (by simp) (aapcs64_call.aes (.aes192BlockDec b rk)) (by shape) (by shape)
    (by shape)) (inverse_eq .AES_192 rfl _ rk)

theorem aes256_block_dec_eq (rk : Keys 15#usize) : low.aarch64.aes.aes256_block_dec_asm b rk =
    ok (storeBytes (eqInvCipher .AES_256 (loadBytes b.val) (keyList rk).reverse)) :=
  stored (aesFfi.block_spec true rfl (by simp) (aapcs64_call.aes (.aes256BlockDec b rk)) (by shape) (by shape)
    (by shape)) (inverse_eq .AES_256 rfl _ rk)
end

/-! ## `AesKey`: its CPU check, key expansion, and block cipher -/

/-- rind runs its key expansion and block cipher on the crypto extension's AES
instructions on this CPU: its entry guard passes, and its CPU-feature check
finds the crypto extension. Neither reads an input. -/
def RunsAesHw : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  (∃ hw, low.aarch64.cpu.HaveCryptoExt.check = ok (some hw))

/-- `expand_key` of a key of 16 bytes expands a copy of it that `expand_copy` makes. -/
theorem expand_key_16_eq (key : Slice U8) (hk : key.length = 16) :
    mid.aes.expand_key key = mid.aes.expand_copy 16#usize key := by
  have hv : key.len.val = 16 := by rw [Slice.len_val]; exact hk
  have hl : key.len = 16#usize := by scalar_tac
  unfold mid.aes.expand_key
  simp (config := { decide := true }) [hl]

/-- `expand_key` of a key of 24 bytes expands a copy of it that `expand_copy` makes. -/
theorem expand_key_24_eq (key : Slice U8) (hk : key.length = 24) :
    mid.aes.expand_key key = mid.aes.expand_copy 24#usize key := by
  have hv : key.len.val = 24 := by rw [Slice.len_val]; exact hk
  have hl : key.len = 24#usize := by scalar_tac
  unfold mid.aes.expand_key
  simp (config := { decide := true }) [hl]

/-- `expand_key` of a key of 32 bytes expands a copy of it that `expand_copy` makes. -/
theorem expand_key_32_eq (key : Slice U8) (hk : key.length = 32) :
    mid.aes.expand_key key = mid.aes.expand_copy 32#usize key := by
  have hv : key.len.val = 32 := by rw [Slice.len_val]; exact hk
  have hl : key.len = 32#usize := by scalar_tac
  unfold mid.aes.expand_key
  simp (config := { decide := true }) [hl]

/-- `mid::aes::expand_dec_key` passes `AesDecKey::new` its key unchanged. -/
theorem expand_dec_key_eq (key : Slice U8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    mid.aes.expand_dec_key key = low.aarch64.aes.AesDecKey.new key := by
  rcases hk with hk | hk | hk <;>
    simp (config := { decide := true }) [mid.aes.expand_dec_key, mid.aes.copy_dec_key,
      core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      core.slice.Slice.copy_from_slice, low.ct.secret_slice, hk]
  all_goals
    split
    · simp only [bind_ok]
    · rename_i hne
      exact absurd (by apply UScalar.eq_of_val_eq; simp [hk]) hne

theorem expand_key128_spec (h : RunsAesHw) (key : Slice U8) (hk : key.length = 16) :
    mid.aes.expand_key key ⦃ k => ∃ k128, k = .Hw (.Aes128 k128) ∧
      k128.round_keys.val = (keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE (bvs key.val))).map bytesOf ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩⟩ := h
  rw [expand_key_16_eq key hk]
  unfold mid.aes.expand_copy low.aarch64.aes.AesKey.new low.aarch64.aes.AesKey128.new
  step*
  have hl : copy_key1.len.val = 16 := by rw [Slice.len_val, copy_key1_post]; exact hk
  have hl' : copy_key1.len = 16#usize := by scalar_tac
  simp only [low.ct.secret_slice, hhw, bind_ok, core.array.TryFromSharedArraySlice.try_from,
    hl', ↓reduceDIte, core.result.Result.unwrap]
  apply WP.spec_bind (aes128_expand_spec _)
  intro rk hrk
  rw [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [hrk, Std.Array.from_val, copy_key1_post]

theorem expand_key256_spec (h : RunsAesHw) (key : Slice U8) (hk : key.length = 32) :
    mid.aes.expand_key key ⦃ k => ∃ k256, k = .Hw (.Aes256 k256) ∧
      k256.round_keys.val = (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE (bvs key.val))).map bytesOf ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩⟩ := h
  rw [expand_key_32_eq key hk]
  unfold mid.aes.expand_copy low.aarch64.aes.AesKey.new low.aarch64.aes.AesKey256.new
  step*
  have hl : copy_key1.len.val = 32 := by rw [Slice.len_val, copy_key1_post]; exact hk
  have hl' : copy_key1.len = 32#usize := by scalar_tac
  simp only [low.ct.secret_slice, hhw, bind_ok, core.array.TryFromSharedArraySlice.try_from,
    hl', ↓reduceDIte, core.result.Result.unwrap]
  apply WP.spec_bind (aes256_expand_spec _)
  intro rk hrk
  rw [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [hrk, Std.Array.from_val, copy_key1_post]

theorem expand_key192_spec (h : RunsAesHw) (key : Slice U8) (hk : key.length = 24) :
    mid.aes.expand_key key ⦃ k => ∃ k192, k = .Hw (.Aes192 k192) ∧
      k192.round_keys.val = (keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (bvs key.val))).map bytesOf ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩⟩ := h
  rw [expand_key_24_eq key hk]
  unfold mid.aes.expand_copy low.aarch64.aes.AesKey.new low.aarch64.aes.AesKey192.new
  step*
  have hl : copy_key1.len.val = 24 := by rw [Slice.len_val, copy_key1_post]; exact hk
  have hl' : copy_key1.len = 24#usize := by scalar_tac
  simp only [low.ct.secret_slice, hhw, bind_ok, core.array.TryFromSharedArraySlice.try_from,
    hl', ↓reduceDIte, core.result.Result.unwrap]
  apply WP.spec_bind (aes192_expand_spec _)
  intro rk hrk
  rw [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [hrk, Std.Array.from_val, copy_key1_post]

/-- The crypto extension's key holds Vale's round keys of the AES key `kw` for `alg`. -/
def HwKeyIs (alg : Algorithm) (kw : List (BitVec 32)) : low.aarch64.aes.HwKey → Prop
  | .Aes128 k => alg = .AES_128 ∧ k.round_keys.val = (keyToRoundKeys .AES_128 kw).map bytesOf
  | .Aes192 k => alg = .AES_192 ∧ k.round_keys.val = (keyToRoundKeys .AES_192 kw).map bytesOf
  | .Aes256 k => alg = .AES_256 ∧ k.round_keys.val = (keyToRoundKeys .AES_256 kw).map bytesOf

theorem hw_encrypt_block (hk : low.aarch64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (h : HwKeyIs alg kw hk) (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesKey.encrypt_block (.Hw hk) b =
      ok (storeBytes (aesEncrypt alg kw (loadBytes b.val))) := by
  have keys {N : Usize} {rk : Keys N} {l : List (BitVec 128)} (h : rk.val = l.map bytesOf) : keyList rk = l := by
    simp [keyList, h, Function.comp_def]
  cases hk with
  | Aes128 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [low.aarch64.aes.AesKey.encrypt_block, low.aarch64.aes.AesKey128.encrypt_block, aes128_block_eq, keys hrk,
      aesEncrypt]
  | Aes192 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [low.aarch64.aes.AesKey.encrypt_block, low.aarch64.aes.AesKey192.encrypt_block, aes192_block_eq, keys hrk,
      aesEncrypt]
  | Aes256 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [low.aarch64.aes.AesKey.encrypt_block, low.aarch64.aes.AesKey256.encrypt_block, aes256_block_eq, keys hrk,
      aesEncrypt]

/-- The crypto extension's decryption key holds `KeyExpansionEIC`'s round keys
for the AES key `kw` and `alg`, in reverse. -/
def HwDecKeyIs (alg : Algorithm) (kw : List (BitVec 32)) : low.aarch64.aes.HwDecKey → Prop
  | .Aes128 k => alg = .AES_128 ∧ k.val.reverse = (eqInvRoundKeys alg (keyToRoundKeys alg kw)).map bytesOf
  | .Aes192 k => alg = .AES_192 ∧ k.val.reverse = (eqInvRoundKeys alg (keyToRoundKeys alg kw)).map bytesOf
  | .Aes256 k => alg = .AES_256 ∧ k.val.reverse = (eqInvRoundKeys alg (keyToRoundKeys alg kw)).map bytesOf

/-- `AesDecKey::new` expands `KeyExpansionEIC`'s round keys for the key bytes,
which `alg` sizes. -/
theorem dec_key_new_spec (h : RunsAesHw) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    low.aarch64.aes.AesDecKey.new key ⦃ k => ∃ hk, k = .Hw hk ∧
      HwDecKeyIs alg (seqNat8ToSeqNat32LE (bvs key.val)) hk ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩⟩ := h
  have hl : key.len.val = 4 * nk alg := by simpa using hk
  have inverted {alg : Algorithm} {N : Usize} {rk inv : Keys N}
      (hrk : rk.val = (keyToRoundKeys alg (seqNat8ToSeqNat32LE (bvs key.val))).map bytesOf)
      (h : inv.val = (eqInvRoundKeys alg (keyList rk)).reverse.map bytesOf) :
      inv.val.reverse = (eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE (bvs key.val)))).map bytesOf := by
    simp [h, keyList, hrk, Function.comp_def]
  unfold low.aarch64.aes.AesDecKey.new
  cases alg
  · have hl' : key.len = 16#usize := by simp [nk] at hl; scalar_tac
    simp only [hhw, bind_ok, hl', show ((16#usize : Usize) : Nat) = 16 from rfl,
      core.array.TryFromSharedArraySlice.try_from, ↓reduceDIte, core.result.Result.unwrap,
      low.aarch64.aes.AesKey128.new]
    step*
    exact ⟨_, rfl, rfl, inverted (by simpa [Std.Array.from_val] using x_post) (by assumption)⟩
  · have hl' : key.len = 24#usize := by simp [nk] at hl; scalar_tac
    simp only [hhw, bind_ok, hl', show ((24#usize : Usize) : Nat) = 24 from rfl,
      core.array.TryFromSharedArraySlice.try_from, ↓reduceDIte, core.result.Result.unwrap,
      low.aarch64.aes.AesKey192.new]
    step*
    exact ⟨_, rfl, rfl, inverted (by simpa [Std.Array.from_val] using x_post) (by assumption)⟩
  · have hl' : key.len = 32#usize := by simp [nk] at hl; scalar_tac
    simp only [hhw, bind_ok, hl', show ((32#usize : Usize) : Nat) = 32 from rfl,
      core.array.TryFromSharedArraySlice.try_from, ↓reduceDIte, core.result.Result.unwrap,
      low.aarch64.aes.AesKey256.new]
    step*
    exact ⟨_, rfl, rfl, inverted (by simpa [Std.Array.from_val] using x_post) (by assumption)⟩

/-- Loading the aligned decryption schedule recovers the inverse cipher's keys. -/
theorem load_dec_keys {N : Usize} {k : low.aarch64.aes.AlignedRoundKeys N} {keys : List (BitVec 128)}
    (h : k.val.reverse = keys.map bytesOf) : (keyList k).reverse = keys := by
  simp [keyList, ← List.map_reverse, h, Function.comp_def]

/-- `AesDecKey::decrypt_block` replaces the block with FIPS 197's decryption of it. -/
theorem hw_decrypt_block_spec (hk : low.aarch64.aes.HwDecKey) (alg : Algorithm) (kw : List (BitVec 32))
    (h : HwDecKeyIs alg kw hk) (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesDecKey.decrypt_block (.Hw hk) b = ok (storeBytes (aesDecrypt alg kw (loadBytes b.val))) := by
  cases hk with
  | Aes128 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [low.aarch64.aes.AesDecKey.decrypt_block, aes128_block_dec_eq, load_dec_keys hrk, aesDecrypt]
  | Aes192 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [low.aarch64.aes.AesDecKey.decrypt_block, aes192_block_dec_eq, load_dec_keys hrk, aesDecrypt]
  | Aes256 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [low.aarch64.aes.AesDecKey.decrypt_block, aes256_block_dec_eq, load_dec_keys hrk, aesDecrypt]

/-! ## Dispatch on the public crypto-extension check -/

/-- Either result of the public CPU test selects a verified path. -/
def RunsAes : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  (∃ opt, low.aarch64.cpu.HaveCryptoExt.check = ok opt)

def EncKeyIs (alg : Algorithm) (kw : List (BitVec 32)) (k : mid.aes.Aes) : Prop :=
  (∃ hk, k = .Hw hk ∧ HwKeyIs alg kw hk) ∨ ∃ vk, k = .Vpaes vk ∧ vpaes.KeyIs alg kw vk

def AesIs (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) : Prop :=
  key.length = 4 * nk alg ∧ EncKeyIs alg (seqNat8ToSeqNat32LE key) k

def AesDecIs (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesDecKey) : Prop :=
  key.length = 4 * nk alg ∧
    ((∃ hk, k = .Hw hk ∧ HwDecKeyIs alg (seqNat8ToSeqNat32LE key) hk) ∨
     ∃ vk, k = .Vpaes vk ∧ vpaes.DecKeyIs alg (seqNat8ToSeqNat32LE key) vk)

theorem encrypt_dispatch (alg : Algorithm) (kw : List (BitVec 32)) (k : mid.aes.Aes)
    (hk : EncKeyIs alg kw k) (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesKey.encrypt_block k b = ok (storeBytes (aesEncrypt alg kw (loadBytes b.val))) := by
  rcases hk with ⟨hwk, rfl, hwk_is⟩ | ⟨vk, rfl, hvk⟩
  · exact hw_encrypt_block hwk alg _ hwk_is b
  · obtain ⟨_, he, rfl⟩ := vpaes.ok_of_spec (hvk.encrypt b)
    exact he

theorem aes_encrypt (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k)
    (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesKey.encrypt_block k b =
      ok (storeBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 (bvs b.val)))) :=
  encrypt_dispatch alg _ k hk.2 b

theorem aes_decrypt (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesDecKey)
    (hk : AesDecIs alg key k) (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesDecKey.decrypt_block k b =
      ok (storeBytes (aesDecrypt alg (seqNat8ToSeqNat32LE key) (loadBytes b.val))) := by
  rcases hk.2 with ⟨hwk, rfl, hwk_is⟩ | ⟨vk, rfl, hvk⟩
  · exact hw_decrypt_block_spec hwk alg _ hwk_is b
  · obtain ⟨_, he, rfl⟩ := vpaes.ok_of_spec (hvk.decrypt b)
    exact he

theorem dec_key_new_mode_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    low.aarch64.aes.AesDecKey.new key ⦃ k => AesDecIs alg (bvs key.val) k ⦄ := by
  obtain ⟨he, _ | tok, hc⟩ := h
  · have hv := WP.spec_mono (vpaes.dec_new_spec alg key hk) fun vk h =>
      (⟨by simpa [bvs] using hk, .inr ⟨vk, rfl, h⟩⟩ : AesDecIs alg (bvs key.val) (.Vpaes vk))
    cases alg <;> simp [nk] at hk <;>
      simp only [low.aarch64.aes.AesDecKey.new, hc, hk, Slice.len_val, bind_ok] <;>
      exact WP.spec_bind hv fun _ h => (WP.spec_ok _).mpr h
  · exact WP.spec_mono (dec_key_new_spec ⟨he, tok, hc⟩ alg key hk) fun _ h => ⟨by simpa using hk, .inl h⟩

theorem vpaes_expand (hc : low.aarch64.cpu.HaveCryptoExt.check = ok none)
    (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => ∃ vk, k = .Vpaes vk ∧
      vpaes.KeyIs alg (seqNat8ToSeqNat32LE (bvs key.val)) vk ⦄ := by
  have hcopy : mid.aes.expand_key key = mid.aes.expand_copy key.len key := by
    cases alg <;> simp [nk] at hk <;>
      simp only [mid.aes.expand_key, Slice.len_val, hk] <;> congr 1 <;> scalar_tac
  have hn : key.length ≤ 32 := by rw [hk]; cases alg <;> decide
  rw [hcopy]
  have he : mid.aes.expand_copy key.len key = low.aarch64.aes.AesKey.new key := by
    simp only [mid.aes.expand_copy, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.Slice.copy_from_slice,
      low.ct.secret_slice]
    simp [hn]
    split
    · simp only [bind_ok]
    · rename_i hne
      exact absurd (by apply UScalar.eq_of_val_eq; simp [hn]) hne
  rw [he]
  have hv := vpaes.new_spec alg key hk
  cases alg <;> simp [nk] at hk <;>
    simp only [low.aarch64.aes.AesKey.new, hc, hk, Slice.len_val, bind_ok] <;>
    exact WP.spec_bind hv fun vk h => (WP.spec_ok _).mpr ⟨vk, rfl, h⟩

theorem expand_key_mode_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => AesIs alg (bvs key.val) k ⦄ := by
  have hl : (bvs key.val).length = 4 * nk alg := by simp [bvs, hk]
  obtain ⟨he, _ | tok, hc⟩ := h
  · exact WP.spec_mono (vpaes_expand hc alg key hk) fun _ h => ⟨hl, .inr h⟩
  have h : RunsAesHw := ⟨he, tok, hc⟩
  cases alg
  · exact WP.spec_mono (expand_key128_spec h key (by simpa [nk] using hk))
      fun k ⟨k128, hk1, hk2⟩ => ⟨hl, .inl ⟨_, hk1, rfl, hk2⟩⟩
  · exact WP.spec_mono (expand_key192_spec h key (by simpa [nk] using hk))
      fun k ⟨k192, hk1, hk2⟩ => ⟨hl, .inl ⟨_, hk1, rfl, hk2⟩⟩
  · exact WP.spec_mono (expand_key256_spec h key (by simpa [nk] using hk))
      fun k ⟨k256, hk1, hk2⟩ => ⟨hl, .inl ⟨_, hk1, rfl, hk2⟩⟩

end rind.aarch64
