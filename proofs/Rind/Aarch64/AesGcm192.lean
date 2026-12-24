module
public import Rind.Aarch64.AesGcm8x192Sail
public import Rind.Aarch64.S2nAesGcm
public import Rind.Aarch64.Abi
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# rind's copies of aws-lc's eight-way AES-192-GCM kernels on aarch64

`low::aarch64::aes_gcm::stitched` runs rind's structured copies of aws-lc's
`aesv8_gcm_8x_enc_192` and `aesv8_gcm_8x_dec_192` for an AES-192 key on a
table with `eight_way`, which cores with SHA3 build, on its whole blocks in
place.

The two wrapper theorems use the shared AAPCS64 rule with `sail`
in `Rind/Aarch64/AesGcm8x192Sail.lean`. Lean establishes the table,
round keys, counter, tag and input blocks from the Rust arguments.
The programs are definitionally equal to `encProg` and `decProg`,
which `admin/prove lean` checks are the machine code of rind's naked
functions `aesv8_gcm_8x_enc_192` and `aesv8_gcm_8x_dec_192` as rind's Linux
release build emits them, run word by word on Arm's Sail model. Apple's build assembles its own copies, each in a Mach-O section of its
own, and `admin/apple-bytes` (run by `admin/prove bytes`) checks they hold the
Linux build's bytes.

The theorems' precondition, `KernelPre`, holds for every call `stitched`
makes, which is on `0 < n` blocks, `n < 2^57`: it passes the blocks as both
input and output, `128 n` as their length in bits, the tag, the counter
block, the 13 round keys and the 12-entry table; the routine may read the
keys and table and write the blocks, the tag, the counter block, and the 80
bytes below the stack pointer it saves `d8` to `d15` and the reduction
constant to; the blocks overlap none of the others, nor the counter block
the tag or the table, as distinct Rust objects do not, and none of them
overlaps those 80 bytes, as the free stack below the stack pointer does not;
a Rust slice does not wrap the address space; and the ABI keeps the stack
pointer 16-byte aligned. `KernelPost` gives each block, the tag, and the
counter block in lane order, the 16 bytes little endian as `loadBytes` reads
them: `keystream_eq` shows its keystream is `aesCtrBlock aes192Cipher` under
the round keys `GcmKernelIn` names, and its hash key `H` is
`aes192Cipher 0 rk`, whose twisted powers' `htable8` the table holds.
-/

namespace rind.aarch64
open rind.aarch64.aes

open rind.s2n rind.simd rind.aarch64.gcm8x192 rind.vale

private theorem kernel_spec (enc : Bool) (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 13#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (h0 : 0 < blocks.length)
    (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map fun k => loadBytes k.val) tag0 nonce c rk inblock)
    (hh : htable.val = (htable8 (ghashTwist (aes192Cipher 0#128 rk))).map wordsOf) :
    (invocation enc blocks tag ivec keys htable).rust ⦃ r =>
      GcmKernelOut aes192Cipher (if enc then nistCipherBlock aes192Cipher c nonce rk inblock
        else nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄ := by
  refine aapcs64_call.aesgcm (.gcm192 enc blocks tag ivec keys htable h0 hn) _ ?_
  intro s h
  have hrk : rk.length = 13 := by
    have hlen := congrArg List.length hin.key
    simpa using hlen.symm
  let k := fun j : Nat => reverseBytesQuad32 rk[j]!
  have pre : KernelPre s blocks.length nonce c k (aes192Cipher 0 rk) tag0 := by
    refine ⟨h0, hn, h.bits, h.fit, h.inPlace, h.sp, h.rd, h.wr, ?_, ?_, ?_, ?_, h.frame, h.buf, h.ivec⟩
    · intro i hi
      refine (h.keys i hi).trans ?_
      have hi' : i < rk.length := hrk.symm ▸ hi
      have hkey := congrArg (fun l => l[i]!) hin.key
      have hkey' : loadBytes keys.val[i]!.val = (rk.map (wordReversefields 8))[i]! := by
        simpa [List.getElem!_eq_getElem?_getD, List.getElem?_map, hi, hi'] using hkey
      rw [hkey']
      simp [k, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi', wordReversefields8]
    · intro i hi
      refine (h.table i hi).trans ?_
      let ts := htable8 (ghashTwist (aes192Cipher 0 rk))
      have ht : i < ts.length := hi
      rw [hh, tab]
      change ghashNeon.pair (ts.map wordsOf)[i]! = ts[i]!
      rw [getElem!_pos (ts.map wordsOf) i (by rw [List.length_map]; exact ht),
        List.getElem_map, getElem!_pos ts i ht]
      exact BitVec.extractLsb'_append_extractLsb' (w := 64) (len := 64) (x := ts[i])
    · rw [h.ctr, hin.ivec, wordReversefields8, ctrLane]
    · rw [h.xi, hin.tag, wordReversefields8]
  obtain ⟨t, u, run, post⟩ := (sail enc).1 ⟨blocks.length, nonce, c, k, aes192Cipher 0 rk, tag0⟩ s pre
  refine ⟨t, u, run, ⟨post.abi, post.x29, post.mem⟩, ?_⟩
  rintro r ⟨len, output, tagOut, ctrOut⟩
  have input (i) (hi : i < blocks.length) := (h.input i hi).trans (hin.input i hi)
  have stream (i) : keystream nonce c k i = aesCtrBlock aes192Cipher c nonce rk i :=
    keystream_eq nonce c rk hrk i
  refine ⟨len, ?_, ?_, ?_⟩
  · intro i hi
    exact (output i hi).trans ((post.out i hi).trans (by rw [input i hi, stream, BitVec.xor_comm]))
  · rw [tagOut, post.tag, wordReversefields8]
    congr 2
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    cases enc <;> simp only [hashBlock, Bool.false_eq_true, ↓reduceIte, nistCipherBlock,
      nistInputBlock, cipherBlock, input i hi', stream, wordReversefields8, BitVec.xor_comm]
  · rw [ctrOut, post.ctr, ctrLane, wordReversefields8, Nat.add_comm c]

/-- `enc_correct`: from a state `KernelPre` holds of, `encProg` ends in one
`KernelPost` relates it to, where the blocks in place become their AES-192
CTR encryption, the tag the GHASH of the ciphertext from `tag0`, and the
counter block advances by the blocks. -/
theorem aes192_gcm_enc_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 13#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (h0 : 0 < blocks.length)
    (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map fun k => loadBytes k.val) tag0 nonce c rk inblock)
    (hh : htable.val = (htable8 (ghashTwist (aes192Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes_gcm.aes192_gcm_enc blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes192Cipher (nistCipherBlock aes192Cipher c nonce rk inblock) blocks.length tag0 nonce c rk
        inblock r ⦄ :=
  kernel_spec true blocks tag ivec keys htable tag0 nonce c rk inblock h0 hn hin hh

/-- `dec_correct`: from a state `KernelPre` holds of, `decProg` ends in one
`KernelPost` relates it to, where the blocks in place become their AES-192
CTR decryption, the tag the GHASH of the ciphertext it was given from
`tag0`, and the counter block advances by the blocks. -/
theorem aes192_gcm_dec_spec (blocks : Slice (Std.Array U8 16#usize)) (tag ivec : Std.Array U8 16#usize)
    (keys : Std.Array (Std.Array U8 16#usize) 13#usize)
    (htable : Std.Array (Std.Array U64 2#usize) 12#usize) (tag0 : BitVec 128) (nonce : BitVec 96)
    (c : Nat) (rk : List (BitVec 128)) (inblock : Nat → BitVec 128) (h0 : 0 < blocks.length)
    (hn : blocks.length < 2 ^ 57)
    (hin : GcmKernelIn blocks tag ivec (keys.val.map fun k => loadBytes k.val) tag0 nonce c rk inblock)
    (hh : htable.val = (htable8 (ghashTwist (aes192Cipher 0#128 rk))).map wordsOf) :
    low.aarch64.aes_gcm.aes192_gcm_dec blocks tag ivec keys htable ⦃ r =>
      GcmKernelOut aes192Cipher (nistInputBlock inblock) blocks.length tag0 nonce c rk inblock r ⦄ :=
  kernel_spec false blocks tag ivec keys htable tag0 nonce c rk inblock h0 hn hin hh

end rind.aarch64
