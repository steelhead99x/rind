module
public import Rind.Aarch64.Generated.S2nAesGcm
public import Rind.Aarch64.Aes.Funs
public import Rind.S2nGcm
@[expose] public section
set_option maxRecDepth 100000
open Aeneas Aeneas.Std Result rind.spec

/-!
# s2n-bignum's AES-GCM stitched kernel contracts on aarch64
-/

namespace rind.aarch64
open rind.aarch64.aes
open rind.s2n rind.simd rind.vale

/-! ### AES-GCM's stitched kernels

`low::aarch64::aes_gcm::stitched` runs one of these eight kernels, for an
AES-128 or AES-256 key (an AES-192 key runs aws-lc's kernels, which no theorem
here covers), on its whole blocks in place, `in_p = out_p`, with `len_bits` the blocks times 128, which
`hn` keeps from wrapping. Each theorem's `bytes128` reads are a block's 16
bytes little endian, `loadBytes`, as the vectors of round keys and table
entries hold them. The `_alt` kernels, which the cores with SHA3 run, also
require `val in_p + 16 * gcm_wb_blocks len_bits < 2 EXP 63`, which their
restatements take as `KernelBuffersLow blocks`, the compare `stitched` makes
before it runs one. -/

open rind.s2n rind.simd in
/-- What s2n-bignum's AES-GCM kernels require of their buffers: the tag
`tag0` and the counter block `ctr_block nonce c`, each in SP 800-38D's byte
order, reversed into lane order, the round keys `rk` reversed, and input block
`i` `inblock i`. -/
structure GcmKernelIn (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : List (BitVec 128)) (tag0 : BitVec 128) (nonce : BitVec 96) (c : Nat) (rk : List (BitVec 128))
    (inblock : Nat → BitVec 128) : Prop where
  tag : loadBytes tag.val = wordReversefields 8 tag0
  ivec : loadBytes ivec.val = wordReversefields 8 (ctrBlock nonce c)
  key : keys = rk.map (wordReversefields 8)
  input : ∀ i < blocks.length, loadBytes blocks.val[i]!.val = inblock i

theorem key_bytes_eq (keys : List (Std.Array U8 16#usize)) (rk : List (BitVec 128))
    (h : keys.map (fun k => loadBytes k.val) = rk.map (wordReversefields 8)) :
    keys = (rk.map (wordReversefields 8)).map bytesOf := by
  apply List.ext_getElem
  · simpa using congrArg List.length h
  · intro i hi1 hi2
    have hi : i < keys.length := by simpa using hi1
    have hj : i < rk.length := by simpa using hi2
    have h' := congrArg (fun l => l[i]!) h
    have hload : loadBytes keys[i]!.val = (rk.map (wordReversefields 8))[i]! := by
      simpa [List.getElem!_eq_getElem?_getD, List.getElem?_map, hi, hj] using h'
    apply Std.Array.ext
    have hidx : keys[i]!.val = (bytesOf ((rk.map (wordReversefields 8))[i]!)).val := by
      rw [← bytesOf_loadBytes (keys[i]!), hload]
    simpa [getElem!_pos keys i hi, List.getElem!_eq_getElem?_getD, List.getElem?_map, hi, hj] using hidx

open rind.s2n rind.simd in
/-- What the kernels ensure, for the cipher `enc` and the `n` blocks they
hash, `hashed`: each output block, the tag, and the counter block. -/
def GcmKernelOut (enc : BitVec 128 → List (BitVec 128) → BitVec 128) (hashed : Nat → BitVec 128) (n : Nat)
    (tag0 : BitVec 128) (nonce : BitVec 96) (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128)
    (r : low.aarch64.aes_gcm.KernelOut) : Prop :=
  r.1.length = n ∧
  (∀ i < n, loadBytes r.1.val[i]!.val = aesCtrBlock enc c nonce rk i ^^^ inblock i) ∧
  loadBytes r.2.1.val = wordReversefields 8 (nistGhash (enc 0#128 rk) tag0 (listOfSeq hashed n)) ∧
  loadBytes r.2.2.val = wordReversefields 8 (ctrBlock nonce (n + c))

open rind.s2n rind.simd in
/-- `AES128_GCM_ENC_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/aes128_gcm_enc.ml#L3098 -/
theorem aes128_gcm_enc_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 11#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map (fun k => loadBytes k.val)) tag0 nonce c rk inblock)
    (hh : htable.val.take 6 = (htable4 (ghashTwist (aes128Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes128_gcm_enc.aes128_gcm_enc blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes128Cipher (nistCipherBlock aes128Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄ :=
  aes128_gcm_enc_spec_generated blocks tag ivec keys htable tag0 nonce c rk inblock hn
    hin.tag hin.ivec (key_bytes_eq keys.val rk hin.key) hin.input hh

open rind.s2n rind.simd in
/-- `AES128_GCM_DEC_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/aes128_gcm_dec.ml#L3393 -/
theorem aes128_gcm_dec_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 11#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map (fun k => loadBytes k.val)) tag0 nonce c rk inblock)
    (hh : htable.val.take 6 = (htable4 (ghashTwist (aes128Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes128_gcm_dec.aes128_gcm_dec blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes128Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄ :=
  aes128_gcm_dec_spec_generated blocks tag ivec keys htable tag0 nonce c rk inblock hn
    hin.tag hin.ivec (key_bytes_eq keys.val rk hin.key) hin.input hh

open rind.s2n rind.simd in
/-- `AES128_GCM_ENC_ALT_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/aes128_gcm_enc_alt.ml#L1512 -/
theorem aes128_gcm_enc_alt_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 11#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (haddr : low.aarch64.aes_gcm.KernelBuffersLow blocks)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map (fun k => loadBytes k.val)) tag0 nonce c rk inblock)
    (hh : htable.val = (htable8 (ghashTwist (aes128Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes128_gcm_enc_alt.aes128_gcm_enc_alt blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes128Cipher (nistCipherBlock aes128Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄ :=
  aes128_gcm_enc_alt_spec_generated blocks tag ivec keys htable tag0 nonce c rk inblock hn haddr
    hin.tag hin.ivec (key_bytes_eq keys.val rk hin.key) hin.input hh

open rind.s2n rind.simd in
/-- `AES128_GCM_DEC_ALT_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/aes128_gcm_dec_alt.ml#L6844 -/
theorem aes128_gcm_dec_alt_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 11#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (haddr : low.aarch64.aes_gcm.KernelBuffersLow blocks)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map (fun k => loadBytes k.val)) tag0 nonce c rk inblock)
    (hh : htable.val = (htable8 (ghashTwist (aes128Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes128_gcm_dec_alt.aes128_gcm_dec_alt blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes128Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄ :=
  aes128_gcm_dec_alt_spec_generated blocks tag ivec keys htable tag0 nonce c rk inblock hn haddr
    hin.tag hin.ivec (key_bytes_eq keys.val rk hin.key) hin.input hh

open rind.s2n rind.simd in
/-- `AES256_GCM_ENC_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/aes256_gcm_enc.ml#L4070 -/
theorem aes256_gcm_enc_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 15#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map (fun k => loadBytes k.val)) tag0 nonce c rk inblock)
    (hh : htable.val.take 6 = (htable4 (ghashTwist (aes256Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes256_gcm_enc.aes256_gcm_enc blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes256Cipher (nistCipherBlock aes256Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄ :=
  aes256_gcm_enc_spec_generated blocks tag ivec keys htable tag0 nonce c rk inblock hn
    hin.tag hin.ivec (key_bytes_eq keys.val rk hin.key) hin.input hh

open rind.s2n rind.simd in
/-- `AES256_GCM_DEC_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/aes256_gcm_dec.ml#L3933 -/
theorem aes256_gcm_dec_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 15#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map (fun k => loadBytes k.val)) tag0 nonce c rk inblock)
    (hh : htable.val.take 6 = (htable4 (ghashTwist (aes256Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes256_gcm_dec.aes256_gcm_dec blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes256Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄ :=
  aes256_gcm_dec_spec_generated blocks tag ivec keys htable tag0 nonce c rk inblock hn
    hin.tag hin.ivec (key_bytes_eq keys.val rk hin.key) hin.input hh

open rind.s2n rind.simd in
/-- `AES256_GCM_ENC_ALT_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/aes256_gcm_enc_alt.ml#L1705 -/
theorem aes256_gcm_enc_alt_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 15#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (haddr : low.aarch64.aes_gcm.KernelBuffersLow blocks)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map (fun k => loadBytes k.val)) tag0 nonce c rk inblock)
    (hh : htable.val = (htable8 (ghashTwist (aes256Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes256_gcm_enc_alt.aes256_gcm_enc_alt blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes256Cipher (nistCipherBlock aes256Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄ :=
  aes256_gcm_enc_alt_spec_generated blocks tag ivec keys htable tag0 nonce c rk inblock hn haddr
    hin.tag hin.ivec (key_bytes_eq keys.val rk hin.key) hin.input hh

open rind.s2n rind.simd in
/-- `AES256_GCM_DEC_ALT_NOIBT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/aes256_gcm_dec_alt.ml#L9119 -/
theorem aes256_gcm_dec_alt_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 15#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (hn : blocks.length < 2 ^ 57)
    (haddr : low.aarch64.aes_gcm.KernelBuffersLow blocks)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map (fun k => loadBytes k.val)) tag0 nonce c rk inblock)
    (hh : htable.val = (htable8 (ghashTwist (aes256Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes256_gcm_dec_alt.aes256_gcm_dec_alt blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes256Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄ :=
  aes256_gcm_dec_alt_spec_generated blocks tag ivec keys htable tag0 nonce c rk inblock hn haddr
    hin.tag hin.ivec (key_bytes_eq keys.val rk hin.key) hin.input hh

end rind.aarch64
