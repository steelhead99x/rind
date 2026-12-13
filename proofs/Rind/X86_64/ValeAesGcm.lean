-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.X86_64.Funs
public import Rind.Vale
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale

/-!
# Vale's AES-GCM contracts on x86_64

Each axiom restates the Vale procedure that one of HACL*'s AES-GCM routines
is printed from, at the HACL* revision `admin/import-hacl` imports
(f557259007db9933442dde10aa995c1b00bd3446), about the opaque Rust wrapper
around it in `low::x86_64::aes_gcm_avx`: `counter_block` around
`compute_iv_stdcall`, and `aead` around `gcm{128,256}_{encrypt,decrypt}_opt`,
which it picks by `ENC` and the key's size, one axiom for each. Vale's `requires` become the
axiom's hypotheses, and its `ensures` the result; the routines are Vale's
System V flavor, `win` false.

Vale's other preconditions hold for every call the wrappers' safe callers
make: each buffer is its own allocation, or the same buffer where Vale allows
it (the counter block and `compute_iv`'s output, the message read and
written in place), none wraps the address space, and the token proves the CPU
has AES-NI, PCLMULQDQ, AVX, SSE, and MOVBE. `len128x6 + 18 < 2^32` follows
from the message's length. The round keys are `HwKey`'s, at the start of
BoringSSL's `AES_KEY` layout `as_aes_key` passes; the GHASH key powers are
the wrapper's `hkeys`, each 16 bytes in order.

The restatement, and that rind's naked functions are Vale's printed text with
the wrappers passing the pointers and counts the procedures name, are trusted.
-/

namespace rind.x86_64

/-- A byte array's bytes. -/
abbrev bvs (l : List U8) : List (BitVec 8) := l.map (·.bv)

/-- Vale's `Compute_iv_stdcall`, with a 12-byte nonce and no whole blocks.
The counter block it writes is the `quad32` in the postcondition.

[Vale procedure](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/vale/code/crypto/aes/x64/Vale.AES.X64.GCMencryptOpt.vaf#L1850). The printer binding below selects the procedure and its algorithm.

```vale
procedure Compute_iv_stdcall(
        inline win:bool,
        ghost iv:supported_iv_LE,

        ghost iv_b:buffer128,
        ghost num_bytes:nat64,
        ghost len:nat64,
        ghost j0_b:buffer128,
        ghost iv_extra_b:buffer128,
        ghost hkeys_b:buffer128
        )
    {:quick}
    {:public}
    {:exportSpecs}
    {:options z3rlimit(1600)}
    lets
        iv_ptr    :=    if win then rcx else rdi;
        bytes_reg :=    if win then rdx else rsi;
        len_reg   :=    if win then r8 else rdx;
        j0_ptr    :=    if win then r9 else rcx;
        extra_ptr :=    if win then load_stack64(rsp + 32 + 8 + 0, stack) else r8;
        h_ptr :=    if win then load_stack64(rsp + 32 + 8 + 8, stack) else r9;
        h_LE := reverse_bytes_quad32(old(buffer128_read(hkeys_b, 2, mem)));
    reads
        heap0; heap1;
    modifies
        rax; rbx; rcx; rdx; rdi; rsi; rsp; rbp; r8; r9; r10; r11; r12; r13; r14; r15;
        xmm0; xmm1; xmm2; xmm3; xmm4; xmm5; xmm6; xmm7; xmm8; xmm9; xmm10; xmm11; xmm12; xmm13; xmm14; xmm15;
        memLayout; heap7; efl; stack; stackTaint;

    requires
        rsp == init_rsp(stack);
        is_initial_heap(memLayout, mem);

        win ==> valid_stack_slot64(rsp + 40 + 0, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 8, stack, Public, stackTaint);

        bytes_reg == num_bytes;
        len_reg == len;

        validSrcAddrs128(mem, iv_ptr,    iv_b,       len, memLayout, Secret);
        validSrcAddrs128(mem, extra_ptr, iv_extra_b, 1,   memLayout, Secret);
        validDstAddrs128(mem, j0_ptr,    j0_b,       1,   memLayout, Secret);
        validSrcAddrs128(mem, h_ptr,     hkeys_b,    8,   memLayout, Secret);
        buffers_disjoint128(iv_b, iv_extra_b);
        buffers_disjoint128(iv_b, hkeys_b);
        buffers_disjoint128(iv_extra_b, hkeys_b);
        buffers_disjoint128(j0_b, iv_b);
        buffers_disjoint128(j0_b, hkeys_b);
        buffers_disjoint128(j0_b, iv_extra_b) || j0_b == iv_extra_b;

        buffer_length(iv_b) == len;
        buffer_length(iv_extra_b) == 1;

        iv_ptr + 16 * len < pow2_64;
        h_ptr  + 32       < pow2_64;

        len * (128/8) <= num_bytes < len * (128/8) + 128/8;

        0 < 8*num_bytes < pow2_64;

        // GCM
        pclmulqdq_enabled && avx_enabled && sse_enabled;
        hkeys_reqs_pub(s128(mem, hkeys_b), reverse_bytes_quad32(h_LE));

        let iv_raw_quads := append(s128(mem, iv_b), s128(mem, iv_extra_b));
        let iv_bytes_LE:supported_iv_LE := #supported_iv_LE(slice(le_seq_quad32_to_bytes(iv_raw_quads), 0, num_bytes));
        iv_bytes_LE == iv;

    ensures
        buffer128_read(j0_b, 0, mem) == compute_iv_BE(h_LE, iv);

        // Framing
        modifies_buffer128(j0_b, old(mem), mem);

        // Calling convention for caller/callee saved registers
        rsp == old(rsp);

        // Windows:
        win ==> rbx == old(rbx);
        win ==> rbp == old(rbp);
        win ==> rdi == old(rdi);
        win ==> rsi == old(rsi);
        win ==> r12 == old(r12);
        win ==> r13 == old(r13);
        win ==> r14 == old(r14);
        win ==> r15 == old(r15);

        win ==> xmm6  == old(xmm6);
        win ==> xmm7  == old(xmm7);
        win ==> xmm8  == old(xmm8);
        win ==> xmm9  == old(xmm9);
        win ==> xmm10 == old(xmm10);
        win ==> xmm11 == old(xmm11);
        win ==> xmm12 == old(xmm12);
        win ==> xmm13 == old(xmm13);
        win ==> xmm14 == old(xmm14);
        win ==> xmm15 == old(xmm15);

        // Linux:
        !win ==> rbx == old(rbx);
        !win ==> rbp == old(rbp);
        !win ==> r12 == old(r12);
        !win ==> r13 == old(r13);
        !win ==> r14 == old(r14);
        !win ==> r15 == old(r15);
```

```ocaml
    ("compute_iv_stdcall",       (fun win -> Vale_AES_X64_GCMencryptOpt.va_code_Compute_iv_stdcall win, Vale_AES_X64_GCMencryptOpt.va_codegen_success_Compute_iv_stdcall win), 6, false);
```
-/
@[step]
axiom counter_block_spec (nonce : Std.Array U8 12#usize) (iv : Std.Array U8 16#usize)
    (hkeys : Std.Array core.core_arch.x86.__m128i 8#usize) (t : low.x86_64.cpu.HaveAvxMovbeForAesGcm)
    (hh : hkeysReqsPub hkeys.val (reverseBytesQuad32 (reverseBytesQuad32 hkeys.val[2]!))) :
    low.x86_64.aes_gcm_avx.counter_block nonce iv hkeys t ⦃ j0 =>
      leBytesToQuad32 (bvs j0.val) =
        computeIvBE (reverseBytesQuad32 hkeys.val[2]!) ((bvs iv.val).take 12) ⦄

/-- What Vale's AEAD procedures require of the buffers rind passes, for an
algorithm with `nk` key words: the AAD's whole blocks, the message's whole
blocks, of which the six-block loop's share is `six`, at least `minSix` when
not zero, and lengths under 2^32. Each partial block is a vector, so its 16
bytes. -/
structure AeadBuffers (b : low.x86_64.aes_gcm_avx.Buffers) (minSix : Nat) : Prop where
  aad : b.aad.length < 2 ^ 32
  aad_whole : b.aad_whole.val = b.aad.length / 16 * 16
  blocks : b.blocks.length % 16 = 0
  six : b.six.val % 6 = 0 ∧ 16 * b.six.val ≤ b.blocks.length ∧ (0 < b.six.val → minSix ≤ b.six.val)
  len : b.blocks.length ≤ b.len.val ∧ b.len.val < b.blocks.length + 16
  len32 : b.len.val < 2 ^ 32
  scratch : b.scratch.length = 144

/-- The AAD Vale hashes: the whole blocks, then the partial block, cut to the AAD's length. -/
def authBytes (b : low.x86_64.aes_gcm_avx.Buffers) : List (BitVec 8) :=
  (bvs (b.aad.val.take b.aad_whole.val) ++ leQuad32ToBytes b.aad_partial).take b.aad.length

/-- The message Vale reads, or the one it writes: the whole blocks, then the
partial block, cut to the message's length. -/
def messageBytes (b : low.x86_64.aes_gcm_avx.Buffers) (len : Nat) : List (BitVec 8) :=
  (bvs b.blocks.val ++ leQuad32ToBytes b.partial).take len

/-- Vale's `Gcm_blocks_stdcall` for `AES_128`.
The postcondition gives the ciphertext and tag.

[Vale procedure](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/vale/code/crypto/aes/x64/Vale.AES.X64.GCMencryptOpt.vaf#L1562). The printer binding below selects the procedure and its algorithm.

```vale
procedure Gcm_blocks_stdcall(
        inline win:bool,
        inline alg:algorithm,

        ghost auth_b:buffer128,
        ghost auth_bytes:nat64,
        ghost auth_num:nat64,
        ghost keys_b:buffer128,
        ghost iv_b:buffer128,
        ghost iv:supported_iv_LE,
        ghost hkeys_b:buffer128,

        ghost abytes_b:buffer128,
        ghost in128x6_b:buffer128,
        ghost out128x6_b:buffer128,
        ghost len128x6_num:nat64,
        ghost in128_b:buffer128,
        ghost out128_b:buffer128,
        ghost len128_num:nat64,
        ghost inout_b:buffer128,
        ghost plain_num:nat64,

        ghost scratch_b:buffer128,
        ghost tag_b:buffer128,

        ghost key:seq(nat32))
    {:public}
    {:quick}
    {:exportSpecs}
    {:options z3rlimit(1600)}
    lets
        auth_ptr :=         if win then rcx else rdi;
        auth_num_bytes :=   if win then rdx else rsi;
        auth_len :=         if win then r8 else rdx;
        keys_ptr :=         if win then r9 else rcx;

        iv_ptr :=           if win then load_stack64(rsp + 32 + 8 + 0, stack) else r8;
        xip    :=           if win then load_stack64(rsp + 32 + 8 + 8, stack) else r9;

        abytes_ptr      := if win then load_stack64(rsp + 40 + 16, stack) else load_stack64(rsp + 8 + 0, stack);
        in128x6_ptr     := if win then load_stack64(rsp + 40 + 24, stack) else load_stack64(rsp + 8 + 8, stack);
        out128x6_ptr    := if win then load_stack64(rsp + 40 + 32, stack) else load_stack64(rsp + 8 + 16, stack);
        len128x6        := if win then load_stack64(rsp + 40 + 40, stack) else load_stack64(rsp + 8 + 24, stack);
        in128_ptr       := if win then load_stack64(rsp + 40 + 48, stack) else load_stack64(rsp + 8 + 32, stack);
        out128_ptr      := if win then load_stack64(rsp + 40 + 56, stack) else load_stack64(rsp + 8 + 40, stack);
        len128          := if win then load_stack64(rsp + 40 + 64, stack) else load_stack64(rsp + 8 + 48, stack);
        inout_ptr       := if win then load_stack64(rsp + 40 + 72, stack) else load_stack64(rsp + 8 + 56, stack);
        plain_num_bytes := if win then load_stack64(rsp + 40 + 80, stack) else load_stack64(rsp + 8 + 64, stack);
        scratch_ptr     := if win then load_stack64(rsp + 40 + 88, stack) else load_stack64(rsp + 8 + 72, stack);
        tag_ptr         := if win then load_stack64(rsp + 40 + 96, stack) else load_stack64(rsp + 8 + 80, stack);

        hash @= xmm8;
    reads
        heap0; heap7;
    modifies
        rax; rbx; rcx; rdx; rdi; rsi; rsp; rbp; r8; r9; r10; r11; r12; r13; r14; r15;
        xmm0; xmm1; xmm2; xmm3; xmm4; xmm5; xmm6; xmm7; xmm8; xmm9; xmm10; xmm11; xmm12; xmm13; xmm14; xmm15;
        memLayout; heap1; heap2; heap3; heap4; heap5; heap6; efl; stack; stackTaint;
    requires
        aesni_enabled && pclmulqdq_enabled && avx_enabled && sse_enabled && movbe_enabled;

        rsp == init_rsp(stack);
        is_initial_heap(memLayout, mem);

        // Valid buffers and pointers
        !win ==> valid_stack_slot64(rsp + 8 + 0, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 8, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 16, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 24, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 32, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 40, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 48, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 56, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 64, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 72, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 80, stack, Public, stackTaint);

        win ==> valid_stack_slot64(rsp + 40 + 0, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 8, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 16, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 24, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 32, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 40, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 48, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 56, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 64, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 72, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 80, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 88, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 96, stack, Public, stackTaint);

        auth_len == auth_num;
        auth_num_bytes == auth_bytes;
        len128x6 == len128x6_num;
        len128 == len128_num;
        plain_num_bytes == plain_num;

        validSrcAddrs128(mem,     auth_ptr,     auth_b, auth_len, memLayout, Secret);
        validSrcAddrs128(mem,   abytes_ptr,   abytes_b,        1, memLayout, Secret);
        validDstAddrs128(mem,       iv_ptr,       iv_b,        1, memLayout, Public);
        validSrcAddrs128(mem,  in128x6_ptr,  in128x6_b, len128x6, memLayout, Secret);
        validDstAddrs128(mem, out128x6_ptr, out128x6_b, len128x6, memLayout, Secret);
        validSrcAddrs128(mem,    in128_ptr,    in128_b,   len128, memLayout, Secret);
        validDstAddrs128(mem,   out128_ptr,   out128_b,   len128, memLayout, Secret);
        validDstAddrs128(mem,    inout_ptr,    inout_b,        1, memLayout, Secret);
        validDstAddrs128(mem,  scratch_ptr,  scratch_b,        9, memLayout, Secret);
        validSrcAddrs128(mem,          xip,    hkeys_b,        8, memLayout, Secret);
        validDstAddrs128(mem,      tag_ptr,      tag_b,        1, memLayout, Secret);

        buffer_disjoints128(tag_b, list(keys_b, auth_b, abytes_b, iv_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, scratch_b, hkeys_b));
        buffer_disjoints128(iv_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, scratch_b, hkeys_b));
        buffer_disjoints128(scratch_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, hkeys_b));
        buffer_disjoints128(inout_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, hkeys_b));
        buffer_disjoints128(auth_b, list(keys_b, abytes_b, hkeys_b));
        buffer_disjoints128(abytes_b, list(keys_b, hkeys_b));
        buffer_disjoints128(out128x6_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128_b, inout_b));
        buffer_disjoints128(in128x6_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128_b, inout_b));
        buffer_disjoints128(out128_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128x6_b, out128x6_b, inout_b));
        buffer_disjoints128(in128_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128x6_b, out128x6_b, inout_b));
        buffers_disjoint128(in128x6_b, out128x6_b) || in128x6_b == out128x6_b;
        buffers_disjoint128(in128_b, out128_b) || in128_b == out128_b;

            auth_ptr + 0x10*auth_len < pow2_64;
         in128x6_ptr + 0x10*len128x6 < pow2_64;
        out128x6_ptr + 0x10*len128x6 < pow2_64;
           in128_ptr + 0x10*len128   < pow2_64;
          out128_ptr + 0x10*len128   < pow2_64;
           inout_ptr + 0x10          < pow2_64;

        buffer_length(auth_b) == auth_len;
        buffer_length(abytes_b) == 1;
        buffer_length(in128x6_b) == buffer_length(out128x6_b);
        buffer_length(in128_b) == buffer_length(out128_b);
        buffer_length(in128x6_b) == len128x6;
        buffer_length(in128_b) == len128;
        buffer_length(inout_b) == 1;

        plain_num_bytes < pow2_32;
        auth_num_bytes < pow2_32;
        xip + 0x20 < pow2_64;

        buffer_addr(keys_b, mem) + 0x80 < pow2_64;

        // len128x6 is # of 128-bit blocks that come in 6-block chunks
        len128x6 % 6 == 0;
        len128x6 > 0 ==> len128x6 >= 18;
        12 + len128x6 + 6 < pow2_32;

        len128x6 * (128/8) + len128 * (128/8) <= plain_num_bytes < len128x6 * (128/8) + len128 * (128/8) + 128/8;
        auth_len * (128/8) <= auth_num_bytes < auth_len * (128/8) + 128/8;

        // GCTR reqs
        alg = AES_128 || alg = AES_256;
        is_aes_key_LE(alg, key);
        buffer128_as_seq(mem, keys_b) == key_to_round_keys_LE(alg, key);
        validSrcAddrs128(mem, keys_ptr, keys_b, nr(alg) + 1, memLayout, Secret);

        // GCM reqs
        hkeys_reqs_pub(s128(mem, hkeys_b), reverse_bytes_quad32(aes_encrypt_LE(alg, key, Mkfour(0,0,0,0))));
        let h_LE  := aes_encrypt_LE(alg, key, Mkfour(0, 0, 0, 0));
        let iv_BE := old(buffer128_read(iv_b, 0, mem));
        iv_BE == compute_iv_BE(h_LE, iv);

    ensures
        modifies_mem(loc_union(loc_buffer(tag_b),
                     loc_union(loc_buffer(iv_b),
                     loc_union(loc_buffer(scratch_b),
                     loc_union(loc_buffer(out128x6_b),
                     loc_union(loc_buffer(out128_b),
                               loc_buffer(inout_b)))))), old(mem), mem);

        // Semantics
        old(plain_num_bytes) < pow2_32;
        old(auth_num_bytes) < pow2_32;

        let iv_BE := old(buffer128_read(iv_b, 0, mem));

        let auth_raw_quads := old(append(s128(mem, auth_b), s128(mem, abytes_b)));
        let auth_bytes := slice(le_seq_quad32_to_bytes(auth_raw_quads), 0, old(auth_num_bytes));
        let plain_raw_quads := old(append(append(s128(mem, in128x6_b), s128(mem, in128_b)), s128(mem, inout_b)));
        let plain_bytes := slice(le_seq_quad32_to_bytes(plain_raw_quads), 0, old(plain_num_bytes));
        let cipher_raw_quads := append(append(s128(mem, out128x6_b), s128(mem, out128_b)), s128(mem, inout_b));
        let cipher_bytes := slice(le_seq_quad32_to_bytes(cipher_raw_quads), 0, old(plain_num_bytes));

        length(auth_bytes)  < pow2_32 /\
        length(plain_bytes) < pow2_32 /\
        is_aes_key(alg, seq_nat32_to_seq_nat8_LE(key)) /\
        cipher_bytes ==
            gcm_encrypt_LE(alg, seq_nat32_to_seq_nat8_LE(key), iv,
                           plain_bytes, auth_bytes)._1 /\
        le_quad32_to_bytes(buffer128_read(tag_b, 0, mem)) ==
            gcm_encrypt_LE(alg, seq_nat32_to_seq_nat8_LE(key), iv,
                           plain_bytes, auth_bytes)._2;

        // Calling convention for caller/callee saved registers
        rsp == old(rsp);

        // Windows:
        win ==> rbx == old(rbx);
        win ==> rbp == old(rbp);
        win ==> rdi == old(rdi);
        win ==> rsi == old(rsi);
        win ==> r12 == old(r12);
        win ==> r13 == old(r13);
        win ==> r14 == old(r14);
        win ==> r15 == old(r15);

        win ==> xmm6  == old(xmm6);
        win ==> xmm7  == old(xmm7);
        win ==> xmm8  == old(xmm8);
        win ==> xmm9  == old(xmm9);
        win ==> xmm10 == old(xmm10);
        win ==> xmm11 == old(xmm11);
        win ==> xmm12 == old(xmm12);
        win ==> xmm13 == old(xmm13);
        win ==> xmm14 == old(xmm14);
        win ==> xmm15 == old(xmm15);

        // Linux:
        !win ==> rbx == old(rbx);
        !win ==> rbp == old(rbp);
        !win ==> r12 == old(r12);
        !win ==> r13 == old(r13);
        !win ==> r14 == old(r14);
        !win ==> r15 == old(r15);
```

```ocaml
    ("gcm128_encrypt_opt",       (fun win -> Vale_AES_X64_GCMencryptOpt.va_code_Gcm_blocks_stdcall win Vale_AES_AES_common_s.AES_128, Vale_AES_X64_GCMencryptOpt.va_codegen_success_Gcm_blocks_stdcall win Vale_AES_AES_common_s.AES_128), 17, false);
```
-/
@[step]
axiom gcm128_encrypt_opt_spec (k : low.x86_64.aes.AesKey128) (kw : List (BitVec 32))
    (hkw : kw.length = nk .AES_128) (hrk : k.round_keys.val = keyToRoundKeys .AES_128 kw)
    (hkeys : Std.Array core.core_arch.x86.__m128i 8#usize)
    (hh : hkeysReqsPub hkeys.val (reverseBytesQuad32 (aesEncrypt .AES_128 kw (mkfour 0 0 0 0))))
    (iv : List (BitVec 8)) (hiv : 1 ≤ iv.length ∧ 8 * iv.length < 2 ^ 64)
    (b : low.x86_64.aes_gcm_avx.Buffers) (hb : AeadBuffers b 18)
    (hj0 : leBytesToQuad32 (bvs b.iv.val) = computeIvBE (aesEncrypt .AES_128 kw (mkfour 0 0 0 0)) iv)
    (t : low.x86_64.cpu.HaveAvxMovbeForAesGcm) :
    low.x86_64.aes_gcm_avx.aead true (.Aes128 k) hkeys b t ⦃ r =>
      let out := gcmEncrypt .AES_128 (seqNat32ToSeqNat8LE kw) iv (messageBytes b b.len.val) (authBytes b)
      r.2.blocks.length = b.blocks.length ∧
        messageBytes r.2 b.len.val = out.1 ∧ bvs r.2.tag.val = out.2 ⦄

/-- Vale's `Gcm_blocks_stdcall` for `AES_256`.
The postcondition gives the ciphertext and tag.

[Vale procedure](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/vale/code/crypto/aes/x64/Vale.AES.X64.GCMencryptOpt.vaf#L1562). The printer binding below selects the procedure and its algorithm.

```vale
procedure Gcm_blocks_stdcall(
        inline win:bool,
        inline alg:algorithm,

        ghost auth_b:buffer128,
        ghost auth_bytes:nat64,
        ghost auth_num:nat64,
        ghost keys_b:buffer128,
        ghost iv_b:buffer128,
        ghost iv:supported_iv_LE,
        ghost hkeys_b:buffer128,

        ghost abytes_b:buffer128,
        ghost in128x6_b:buffer128,
        ghost out128x6_b:buffer128,
        ghost len128x6_num:nat64,
        ghost in128_b:buffer128,
        ghost out128_b:buffer128,
        ghost len128_num:nat64,
        ghost inout_b:buffer128,
        ghost plain_num:nat64,

        ghost scratch_b:buffer128,
        ghost tag_b:buffer128,

        ghost key:seq(nat32))
    {:public}
    {:quick}
    {:exportSpecs}
    {:options z3rlimit(1600)}
    lets
        auth_ptr :=         if win then rcx else rdi;
        auth_num_bytes :=   if win then rdx else rsi;
        auth_len :=         if win then r8 else rdx;
        keys_ptr :=         if win then r9 else rcx;

        iv_ptr :=           if win then load_stack64(rsp + 32 + 8 + 0, stack) else r8;
        xip    :=           if win then load_stack64(rsp + 32 + 8 + 8, stack) else r9;

        abytes_ptr      := if win then load_stack64(rsp + 40 + 16, stack) else load_stack64(rsp + 8 + 0, stack);
        in128x6_ptr     := if win then load_stack64(rsp + 40 + 24, stack) else load_stack64(rsp + 8 + 8, stack);
        out128x6_ptr    := if win then load_stack64(rsp + 40 + 32, stack) else load_stack64(rsp + 8 + 16, stack);
        len128x6        := if win then load_stack64(rsp + 40 + 40, stack) else load_stack64(rsp + 8 + 24, stack);
        in128_ptr       := if win then load_stack64(rsp + 40 + 48, stack) else load_stack64(rsp + 8 + 32, stack);
        out128_ptr      := if win then load_stack64(rsp + 40 + 56, stack) else load_stack64(rsp + 8 + 40, stack);
        len128          := if win then load_stack64(rsp + 40 + 64, stack) else load_stack64(rsp + 8 + 48, stack);
        inout_ptr       := if win then load_stack64(rsp + 40 + 72, stack) else load_stack64(rsp + 8 + 56, stack);
        plain_num_bytes := if win then load_stack64(rsp + 40 + 80, stack) else load_stack64(rsp + 8 + 64, stack);
        scratch_ptr     := if win then load_stack64(rsp + 40 + 88, stack) else load_stack64(rsp + 8 + 72, stack);
        tag_ptr         := if win then load_stack64(rsp + 40 + 96, stack) else load_stack64(rsp + 8 + 80, stack);

        hash @= xmm8;
    reads
        heap0; heap7;
    modifies
        rax; rbx; rcx; rdx; rdi; rsi; rsp; rbp; r8; r9; r10; r11; r12; r13; r14; r15;
        xmm0; xmm1; xmm2; xmm3; xmm4; xmm5; xmm6; xmm7; xmm8; xmm9; xmm10; xmm11; xmm12; xmm13; xmm14; xmm15;
        memLayout; heap1; heap2; heap3; heap4; heap5; heap6; efl; stack; stackTaint;
    requires
        aesni_enabled && pclmulqdq_enabled && avx_enabled && sse_enabled && movbe_enabled;

        rsp == init_rsp(stack);
        is_initial_heap(memLayout, mem);

        // Valid buffers and pointers
        !win ==> valid_stack_slot64(rsp + 8 + 0, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 8, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 16, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 24, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 32, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 40, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 48, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 56, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 64, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 72, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 80, stack, Public, stackTaint);

        win ==> valid_stack_slot64(rsp + 40 + 0, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 8, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 16, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 24, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 32, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 40, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 48, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 56, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 64, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 72, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 80, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 88, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 96, stack, Public, stackTaint);

        auth_len == auth_num;
        auth_num_bytes == auth_bytes;
        len128x6 == len128x6_num;
        len128 == len128_num;
        plain_num_bytes == plain_num;

        validSrcAddrs128(mem,     auth_ptr,     auth_b, auth_len, memLayout, Secret);
        validSrcAddrs128(mem,   abytes_ptr,   abytes_b,        1, memLayout, Secret);
        validDstAddrs128(mem,       iv_ptr,       iv_b,        1, memLayout, Public);
        validSrcAddrs128(mem,  in128x6_ptr,  in128x6_b, len128x6, memLayout, Secret);
        validDstAddrs128(mem, out128x6_ptr, out128x6_b, len128x6, memLayout, Secret);
        validSrcAddrs128(mem,    in128_ptr,    in128_b,   len128, memLayout, Secret);
        validDstAddrs128(mem,   out128_ptr,   out128_b,   len128, memLayout, Secret);
        validDstAddrs128(mem,    inout_ptr,    inout_b,        1, memLayout, Secret);
        validDstAddrs128(mem,  scratch_ptr,  scratch_b,        9, memLayout, Secret);
        validSrcAddrs128(mem,          xip,    hkeys_b,        8, memLayout, Secret);
        validDstAddrs128(mem,      tag_ptr,      tag_b,        1, memLayout, Secret);

        buffer_disjoints128(tag_b, list(keys_b, auth_b, abytes_b, iv_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, scratch_b, hkeys_b));
        buffer_disjoints128(iv_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, scratch_b, hkeys_b));
        buffer_disjoints128(scratch_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, hkeys_b));
        buffer_disjoints128(inout_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, hkeys_b));
        buffer_disjoints128(auth_b, list(keys_b, abytes_b, hkeys_b));
        buffer_disjoints128(abytes_b, list(keys_b, hkeys_b));
        buffer_disjoints128(out128x6_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128_b, inout_b));
        buffer_disjoints128(in128x6_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128_b, inout_b));
        buffer_disjoints128(out128_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128x6_b, out128x6_b, inout_b));
        buffer_disjoints128(in128_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128x6_b, out128x6_b, inout_b));
        buffers_disjoint128(in128x6_b, out128x6_b) || in128x6_b == out128x6_b;
        buffers_disjoint128(in128_b, out128_b) || in128_b == out128_b;

            auth_ptr + 0x10*auth_len < pow2_64;
         in128x6_ptr + 0x10*len128x6 < pow2_64;
        out128x6_ptr + 0x10*len128x6 < pow2_64;
           in128_ptr + 0x10*len128   < pow2_64;
          out128_ptr + 0x10*len128   < pow2_64;
           inout_ptr + 0x10          < pow2_64;

        buffer_length(auth_b) == auth_len;
        buffer_length(abytes_b) == 1;
        buffer_length(in128x6_b) == buffer_length(out128x6_b);
        buffer_length(in128_b) == buffer_length(out128_b);
        buffer_length(in128x6_b) == len128x6;
        buffer_length(in128_b) == len128;
        buffer_length(inout_b) == 1;

        plain_num_bytes < pow2_32;
        auth_num_bytes < pow2_32;
        xip + 0x20 < pow2_64;

        buffer_addr(keys_b, mem) + 0x80 < pow2_64;

        // len128x6 is # of 128-bit blocks that come in 6-block chunks
        len128x6 % 6 == 0;
        len128x6 > 0 ==> len128x6 >= 18;
        12 + len128x6 + 6 < pow2_32;

        len128x6 * (128/8) + len128 * (128/8) <= plain_num_bytes < len128x6 * (128/8) + len128 * (128/8) + 128/8;
        auth_len * (128/8) <= auth_num_bytes < auth_len * (128/8) + 128/8;

        // GCTR reqs
        alg = AES_128 || alg = AES_256;
        is_aes_key_LE(alg, key);
        buffer128_as_seq(mem, keys_b) == key_to_round_keys_LE(alg, key);
        validSrcAddrs128(mem, keys_ptr, keys_b, nr(alg) + 1, memLayout, Secret);

        // GCM reqs
        hkeys_reqs_pub(s128(mem, hkeys_b), reverse_bytes_quad32(aes_encrypt_LE(alg, key, Mkfour(0,0,0,0))));
        let h_LE  := aes_encrypt_LE(alg, key, Mkfour(0, 0, 0, 0));
        let iv_BE := old(buffer128_read(iv_b, 0, mem));
        iv_BE == compute_iv_BE(h_LE, iv);

    ensures
        modifies_mem(loc_union(loc_buffer(tag_b),
                     loc_union(loc_buffer(iv_b),
                     loc_union(loc_buffer(scratch_b),
                     loc_union(loc_buffer(out128x6_b),
                     loc_union(loc_buffer(out128_b),
                               loc_buffer(inout_b)))))), old(mem), mem);

        // Semantics
        old(plain_num_bytes) < pow2_32;
        old(auth_num_bytes) < pow2_32;

        let iv_BE := old(buffer128_read(iv_b, 0, mem));

        let auth_raw_quads := old(append(s128(mem, auth_b), s128(mem, abytes_b)));
        let auth_bytes := slice(le_seq_quad32_to_bytes(auth_raw_quads), 0, old(auth_num_bytes));
        let plain_raw_quads := old(append(append(s128(mem, in128x6_b), s128(mem, in128_b)), s128(mem, inout_b)));
        let plain_bytes := slice(le_seq_quad32_to_bytes(plain_raw_quads), 0, old(plain_num_bytes));
        let cipher_raw_quads := append(append(s128(mem, out128x6_b), s128(mem, out128_b)), s128(mem, inout_b));
        let cipher_bytes := slice(le_seq_quad32_to_bytes(cipher_raw_quads), 0, old(plain_num_bytes));

        length(auth_bytes)  < pow2_32 /\
        length(plain_bytes) < pow2_32 /\
        is_aes_key(alg, seq_nat32_to_seq_nat8_LE(key)) /\
        cipher_bytes ==
            gcm_encrypt_LE(alg, seq_nat32_to_seq_nat8_LE(key), iv,
                           plain_bytes, auth_bytes)._1 /\
        le_quad32_to_bytes(buffer128_read(tag_b, 0, mem)) ==
            gcm_encrypt_LE(alg, seq_nat32_to_seq_nat8_LE(key), iv,
                           plain_bytes, auth_bytes)._2;

        // Calling convention for caller/callee saved registers
        rsp == old(rsp);

        // Windows:
        win ==> rbx == old(rbx);
        win ==> rbp == old(rbp);
        win ==> rdi == old(rdi);
        win ==> rsi == old(rsi);
        win ==> r12 == old(r12);
        win ==> r13 == old(r13);
        win ==> r14 == old(r14);
        win ==> r15 == old(r15);

        win ==> xmm6  == old(xmm6);
        win ==> xmm7  == old(xmm7);
        win ==> xmm8  == old(xmm8);
        win ==> xmm9  == old(xmm9);
        win ==> xmm10 == old(xmm10);
        win ==> xmm11 == old(xmm11);
        win ==> xmm12 == old(xmm12);
        win ==> xmm13 == old(xmm13);
        win ==> xmm14 == old(xmm14);
        win ==> xmm15 == old(xmm15);

        // Linux:
        !win ==> rbx == old(rbx);
        !win ==> rbp == old(rbp);
        !win ==> r12 == old(r12);
        !win ==> r13 == old(r13);
        !win ==> r14 == old(r14);
        !win ==> r15 == old(r15);
```

```ocaml
    ("gcm256_encrypt_opt",       (fun win -> Vale_AES_X64_GCMencryptOpt.va_code_Gcm_blocks_stdcall win Vale_AES_AES_common_s.AES_256, Vale_AES_X64_GCMencryptOpt.va_codegen_success_Gcm_blocks_stdcall win Vale_AES_AES_common_s.AES_256), 17, false);
```
-/
@[step]
axiom gcm256_encrypt_opt_spec (k : low.x86_64.aes.AesKey256) (kw : List (BitVec 32))
    (hkw : kw.length = nk .AES_256) (hrk : k.round_keys.val = keyToRoundKeys .AES_256 kw)
    (hkeys : Std.Array core.core_arch.x86.__m128i 8#usize)
    (hh : hkeysReqsPub hkeys.val (reverseBytesQuad32 (aesEncrypt .AES_256 kw (mkfour 0 0 0 0))))
    (iv : List (BitVec 8)) (hiv : 1 ≤ iv.length ∧ 8 * iv.length < 2 ^ 64)
    (b : low.x86_64.aes_gcm_avx.Buffers) (hb : AeadBuffers b 18)
    (hj0 : leBytesToQuad32 (bvs b.iv.val) = computeIvBE (aesEncrypt .AES_256 kw (mkfour 0 0 0 0)) iv)
    (t : low.x86_64.cpu.HaveAvxMovbeForAesGcm) :
    low.x86_64.aes_gcm_avx.aead true (.Aes256 k) hkeys b t ⦃ r =>
      let out := gcmEncrypt .AES_256 (seqNat32ToSeqNat8LE kw) iv (messageBytes b b.len.val) (authBytes b)
      r.2.blocks.length = b.blocks.length ∧
        messageBytes r.2 b.len.val = out.1 ∧ bvs r.2.tag.val = out.2 ⦄

/-- Vale's `Gcm_blocks_decrypt_stdcall` for `AES_128`.
The postcondition gives the plaintext and a zero result exactly when the tag matches.

[Vale procedure](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/vale/code/crypto/aes/x64/Vale.AES.X64.GCMdecryptOpt.vaf#L764). The printer binding below selects the procedure and its algorithm.

```vale
procedure Gcm_blocks_decrypt_stdcall(
        inline win:bool,
        inline alg:algorithm,

        ghost auth_b:buffer128,
        ghost auth_bytes:nat64,
        ghost auth_num:nat64,
        ghost keys_b:buffer128,
        ghost iv_b:buffer128,
        ghost iv:supported_iv_LE,
        ghost hkeys_b:buffer128,

        ghost abytes_b:buffer128,
        ghost in128x6_b:buffer128,
        ghost out128x6_b:buffer128,
        ghost len128x6_num:nat64,
        ghost in128_b:buffer128,
        ghost out128_b:buffer128,
        ghost len128_num:nat64,
        ghost inout_b:buffer128,
        ghost cipher_num:nat64,

        ghost scratch_b:buffer128,
        ghost tag_b:buffer128,

        ghost key:seq(nat32))
    {:public}
    {:quick}
    {:exportSpecs}
    {:options z3rlimit(1600)}
    lets
        auth_ptr :=         if win then rcx else rdi;
        auth_num_bytes :=   if win then rdx else rsi;
        auth_len :=         if win then r8 else rdx;
        keys_ptr :=         if win then r9 else rcx;

        iv_ptr :=           if win then load_stack64(rsp + 32 + 8 + 0, stack) else r8;
        xip    :=           if win then load_stack64(rsp + 32 + 8 + 8, stack) else r9;

        abytes_ptr      := if win then load_stack64(rsp + 40 + 16, stack) else load_stack64(rsp + 8 + 0, stack);
        in128x6_ptr     := if win then load_stack64(rsp + 40 + 24, stack) else load_stack64(rsp + 8 + 8, stack);
        out128x6_ptr    := if win then load_stack64(rsp + 40 + 32, stack) else load_stack64(rsp + 8 + 16, stack);
        len128x6        := if win then load_stack64(rsp + 40 + 40, stack) else load_stack64(rsp + 8 + 24, stack);
        in128_ptr       := if win then load_stack64(rsp + 40 + 48, stack) else load_stack64(rsp + 8 + 32, stack);
        out128_ptr      := if win then load_stack64(rsp + 40 + 56, stack) else load_stack64(rsp + 8 + 40, stack);
        len128          := if win then load_stack64(rsp + 40 + 64, stack) else load_stack64(rsp + 8 + 48, stack);
        inout_ptr       := if win then load_stack64(rsp + 40 + 72, stack) else load_stack64(rsp + 8 + 56, stack);
        cipher_num_bytes := if win then load_stack64(rsp + 40 + 80, stack) else load_stack64(rsp + 8 + 64, stack);
        scratch_ptr     := if win then load_stack64(rsp + 40 + 88, stack) else load_stack64(rsp + 8 + 72, stack);
        tag_ptr         := if win then load_stack64(rsp + 40 + 96, stack) else load_stack64(rsp + 8 + 80, stack);

        hash @= xmm8;

    reads
        heap0; heap7;
    modifies
        rax; rbx; rcx; rdx; rdi; rsi; rsp; rbp; r8; r9; r10; r11; r12; r13; r14; r15;
        xmm0; xmm1; xmm2; xmm3; xmm4; xmm5; xmm6; xmm7; xmm8; xmm9; xmm10; xmm11; xmm12; xmm13; xmm14; xmm15;
        heap1; heap2; heap3; heap5; heap6; memLayout; efl; stack; stackTaint;
    requires
        sse_enabled && movbe_enabled;

        rsp == init_rsp(stack);
        is_initial_heap(memLayout, mem);

        // Valid buffers and pointers
        !win ==> valid_stack_slot64(rsp + 8 + 0, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 8, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 16, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 24, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 32, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 40, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 48, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 56, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 64, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 72, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 80, stack, Public, stackTaint);

        win ==> valid_stack_slot64(rsp + 40 + 0, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 8, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 16, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 24, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 32, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 40, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 48, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 56, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 64, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 72, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 80, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 88, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 96, stack, Public, stackTaint);

        auth_len == auth_num;
        auth_num_bytes == auth_bytes;
        len128x6 == len128x6_num;
        len128 == len128_num;
        cipher_num_bytes == cipher_num;

        validSrcAddrs128(mem,     auth_ptr,     auth_b, auth_len, memLayout, Secret);
        validSrcAddrs128(mem,   abytes_ptr,   abytes_b,        1, memLayout, Secret);
        validDstAddrs128(mem,       iv_ptr,       iv_b,        1, memLayout, Public);
        validSrcAddrs128(mem,  in128x6_ptr,  in128x6_b, len128x6, memLayout, Secret);
        validDstAddrs128(mem, out128x6_ptr, out128x6_b, len128x6, memLayout, Secret);
        validSrcAddrs128(mem,    in128_ptr,    in128_b,   len128, memLayout, Secret);
        validDstAddrs128(mem,   out128_ptr,   out128_b,   len128, memLayout, Secret);
        validDstAddrs128(mem,    inout_ptr,    inout_b,        1, memLayout, Secret);
        validDstAddrs128(mem,  scratch_ptr,  scratch_b,        9, memLayout, Secret);
        validSrcAddrs128(mem,          xip,    hkeys_b,        8, memLayout, Secret);
        validDstAddrs128(mem,      tag_ptr,      tag_b,        1, memLayout, Secret);

        buffer_disjoints128(tag_b, list(auth_b, abytes_b, iv_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, scratch_b));
        buffer_disjoints128(iv_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, scratch_b, hkeys_b));
        buffer_disjoints128(scratch_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, hkeys_b));
        buffer_disjoints128(inout_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, hkeys_b));
        buffer_disjoints128(auth_b, list(keys_b, abytes_b, hkeys_b));
        buffer_disjoints128(abytes_b, list(keys_b, hkeys_b));
        buffer_disjoints128(out128x6_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128_b, inout_b));
        buffer_disjoints128(in128x6_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128_b, inout_b));
        buffer_disjoints128(out128_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128x6_b, out128x6_b, inout_b));
        buffer_disjoints128(in128_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128x6_b, out128x6_b, inout_b));
        buffers_disjoint128(in128x6_b, out128x6_b) || in128x6_b == out128x6_b;
        buffers_disjoint128(in128_b, out128_b) || in128_b == out128_b;

        auth_ptr     + 0x10*auth_len < pow2_64;
        in128x6_ptr  + 0x10*len128x6 < pow2_64;
        out128x6_ptr + 0x10*len128x6 < pow2_64;
        in128_ptr    + 0x10*len128   < pow2_64;
        out128_ptr   + 0x10*len128   < pow2_64;
        inout_ptr    + 0x10          < pow2_64;

        buffer_length(auth_b) == auth_len;
        buffer_length(abytes_b) == 1;
        buffer_length(in128x6_b) == buffer_length(out128x6_b);
        buffer_length(in128_b) == buffer_length(out128_b);
        buffer_length(in128x6_b) == len128x6;
        buffer_length(in128_b) == len128;
        buffer_length(inout_b) == 1;

        cipher_num_bytes < pow2_32;
        auth_num_bytes < pow2_32;
        xip + 0x20 < pow2_64;

        buffer_addr(keys_b, mem) + 0x80 < pow2_64;

        // len128x6 is # of 128-bit blocks that come in 6-block chunks
        len128x6 % 6 == 0;
        len128x6 > 0 ==> len128x6 >= 6;
        12 + len128x6 + 6 < pow2_32;

        len128x6 * (128/8) + len128 * (128/8) <= cipher_num_bytes < len128x6 * (128/8) + len128 * (128/8) + 128/8;
        auth_len * (128/8) <= auth_num_bytes < auth_len * (128/8) + 128/8;

        // GCTR reqs
        aes_reqs(alg, key, buffer128_as_seq(mem, keys_b), keys_b, keys_ptr, mem, memLayout);

        // GCM reqs
        pclmulqdq_enabled;
        hkeys_reqs_pub(s128(mem, hkeys_b), reverse_bytes_quad32(aes_encrypt_LE(alg, key, Mkfour(0,0,0,0))));
        let h_LE  := aes_encrypt_LE(alg, key, Mkfour(0, 0, 0, 0));
        let iv_BE := old(buffer128_read(iv_b, 0, mem));
        iv_BE == compute_iv_BE(h_LE, iv);

    ensures
        modifies_mem(loc_union(loc_buffer(iv_b),
                     loc_union(loc_buffer(scratch_b),
                     loc_union(loc_buffer(out128x6_b),
                     loc_union(loc_buffer(out128_b),
                               loc_buffer(inout_b))))), old(mem), mem);

        // Semantics
        old(cipher_num_bytes) < pow2_32;
        old(auth_num_bytes) < pow2_32;

        let iv_BE := old(buffer128_read(iv_b, 0, mem));

        let auth_raw_quads := old(append(s128(mem, auth_b), s128(mem, abytes_b)));
        let auth_bytes := slice(le_seq_quad32_to_bytes(auth_raw_quads), 0, old(auth_num_bytes));
        let cipher_raw_quads := old(append(append(s128(mem, in128x6_b), s128(mem, in128_b)), s128(mem, inout_b)));
        let cipher_bytes := slice(le_seq_quad32_to_bytes(cipher_raw_quads), 0, old(cipher_num_bytes));
        let plain_raw_quads := append(append(s128(mem, out128x6_b), s128(mem, out128_b)), s128(mem, inout_b));
        let plain_bytes := slice(le_seq_quad32_to_bytes(plain_raw_quads), 0, old(cipher_num_bytes));
        let expected_tag := old(le_quad32_to_bytes(buffer128_read(tag_b, 0, mem)));

        length(auth_bytes)  < pow2_32 /\
        length(cipher_bytes) < pow2_32 /\
        is_aes_key(alg, seq_nat32_to_seq_nat8_LE(key)) /\
        plain_bytes ==
            gcm_decrypt_LE(alg, seq_nat32_to_seq_nat8_LE(key), iv,
                           cipher_bytes, auth_bytes, expected_tag)._1 /\
        (rax = 0) ==
            gcm_decrypt_LE(alg, seq_nat32_to_seq_nat8_LE(key), iv,
                            cipher_bytes, auth_bytes, expected_tag)._2;

        // Calling convention for caller/callee saved registers
        rsp == old(rsp);

        // Windows:
        win ==> rbx == old(rbx);
        win ==> rbp == old(rbp);
        win ==> rdi == old(rdi);
        win ==> rsi == old(rsi);
        win ==> r12 == old(r12);
        win ==> r13 == old(r13);
        win ==> r14 == old(r14);
        win ==> r15 == old(r15);

        win ==> xmm6  == old(xmm6);
        win ==> xmm7  == old(xmm7);
        win ==> xmm8  == old(xmm8);
        win ==> xmm9  == old(xmm9);
        win ==> xmm10 == old(xmm10);
        win ==> xmm11 == old(xmm11);
        win ==> xmm12 == old(xmm12);
        win ==> xmm13 == old(xmm13);
        win ==> xmm14 == old(xmm14);
        win ==> xmm15 == old(xmm15);

        // Linux:
        !win ==> rbx == old(rbx);
        !win ==> rbp == old(rbp);
        !win ==> r12 == old(r12);
        !win ==> r13 == old(r13);
        !win ==> r14 == old(r14);
        !win ==> r15 == old(r15);
```

```ocaml
    ("gcm128_decrypt_opt",       (fun win -> Vale_AES_X64_GCMdecryptOpt.va_code_Gcm_blocks_decrypt_stdcall win Vale_AES_AES_common_s.AES_128, Vale_AES_X64_GCMdecryptOpt.va_codegen_success_Gcm_blocks_decrypt_stdcall win Vale_AES_AES_common_s.AES_128), 17, false);
```
-/
@[step]
axiom gcm128_decrypt_opt_spec (k : low.x86_64.aes.AesKey128) (kw : List (BitVec 32))
    (hkw : kw.length = nk .AES_128) (hrk : k.round_keys.val = keyToRoundKeys .AES_128 kw)
    (hkeys : Std.Array core.core_arch.x86.__m128i 8#usize)
    (hh : hkeysReqsPub hkeys.val (reverseBytesQuad32 (aesEncrypt .AES_128 kw (mkfour 0 0 0 0))))
    (iv : List (BitVec 8)) (hiv : 1 ≤ iv.length ∧ 8 * iv.length < 2 ^ 64)
    (b : low.x86_64.aes_gcm_avx.Buffers) (hb : AeadBuffers b 6)
    (hj0 : leBytesToQuad32 (bvs b.iv.val) = computeIvBE (aesEncrypt .AES_128 kw (mkfour 0 0 0 0)) iv)
    (t : low.x86_64.cpu.HaveAvxMovbeForAesGcm) :
    low.x86_64.aes_gcm_avx.aead false (.Aes128 k) hkeys b t ⦃ r =>
      let out := gcmDecrypt .AES_128 (seqNat32ToSeqNat8LE kw) iv (messageBytes b b.len.val) (authBytes b)
        (bvs b.tag.val)
      r.2.blocks.length = b.blocks.length ∧
        messageBytes r.2 b.len.val = out.1 ∧ (r.1.val = 0 ↔ out.2 = true) ⦄

/-- Vale's `Gcm_blocks_decrypt_stdcall` for `AES_256`.
The postcondition gives the plaintext and a zero result exactly when the tag matches.

[Vale procedure](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/vale/code/crypto/aes/x64/Vale.AES.X64.GCMdecryptOpt.vaf#L764). The printer binding below selects the procedure and its algorithm.

```vale
procedure Gcm_blocks_decrypt_stdcall(
        inline win:bool,
        inline alg:algorithm,

        ghost auth_b:buffer128,
        ghost auth_bytes:nat64,
        ghost auth_num:nat64,
        ghost keys_b:buffer128,
        ghost iv_b:buffer128,
        ghost iv:supported_iv_LE,
        ghost hkeys_b:buffer128,

        ghost abytes_b:buffer128,
        ghost in128x6_b:buffer128,
        ghost out128x6_b:buffer128,
        ghost len128x6_num:nat64,
        ghost in128_b:buffer128,
        ghost out128_b:buffer128,
        ghost len128_num:nat64,
        ghost inout_b:buffer128,
        ghost cipher_num:nat64,

        ghost scratch_b:buffer128,
        ghost tag_b:buffer128,

        ghost key:seq(nat32))
    {:public}
    {:quick}
    {:exportSpecs}
    {:options z3rlimit(1600)}
    lets
        auth_ptr :=         if win then rcx else rdi;
        auth_num_bytes :=   if win then rdx else rsi;
        auth_len :=         if win then r8 else rdx;
        keys_ptr :=         if win then r9 else rcx;

        iv_ptr :=           if win then load_stack64(rsp + 32 + 8 + 0, stack) else r8;
        xip    :=           if win then load_stack64(rsp + 32 + 8 + 8, stack) else r9;

        abytes_ptr      := if win then load_stack64(rsp + 40 + 16, stack) else load_stack64(rsp + 8 + 0, stack);
        in128x6_ptr     := if win then load_stack64(rsp + 40 + 24, stack) else load_stack64(rsp + 8 + 8, stack);
        out128x6_ptr    := if win then load_stack64(rsp + 40 + 32, stack) else load_stack64(rsp + 8 + 16, stack);
        len128x6        := if win then load_stack64(rsp + 40 + 40, stack) else load_stack64(rsp + 8 + 24, stack);
        in128_ptr       := if win then load_stack64(rsp + 40 + 48, stack) else load_stack64(rsp + 8 + 32, stack);
        out128_ptr      := if win then load_stack64(rsp + 40 + 56, stack) else load_stack64(rsp + 8 + 40, stack);
        len128          := if win then load_stack64(rsp + 40 + 64, stack) else load_stack64(rsp + 8 + 48, stack);
        inout_ptr       := if win then load_stack64(rsp + 40 + 72, stack) else load_stack64(rsp + 8 + 56, stack);
        cipher_num_bytes := if win then load_stack64(rsp + 40 + 80, stack) else load_stack64(rsp + 8 + 64, stack);
        scratch_ptr     := if win then load_stack64(rsp + 40 + 88, stack) else load_stack64(rsp + 8 + 72, stack);
        tag_ptr         := if win then load_stack64(rsp + 40 + 96, stack) else load_stack64(rsp + 8 + 80, stack);

        hash @= xmm8;

    reads
        heap0; heap7;
    modifies
        rax; rbx; rcx; rdx; rdi; rsi; rsp; rbp; r8; r9; r10; r11; r12; r13; r14; r15;
        xmm0; xmm1; xmm2; xmm3; xmm4; xmm5; xmm6; xmm7; xmm8; xmm9; xmm10; xmm11; xmm12; xmm13; xmm14; xmm15;
        heap1; heap2; heap3; heap5; heap6; memLayout; efl; stack; stackTaint;
    requires
        sse_enabled && movbe_enabled;

        rsp == init_rsp(stack);
        is_initial_heap(memLayout, mem);

        // Valid buffers and pointers
        !win ==> valid_stack_slot64(rsp + 8 + 0, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 8, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 16, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 24, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 32, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 40, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 48, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 56, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 64, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 72, stack, Public, stackTaint);
        !win ==> valid_stack_slot64(rsp + 8 + 80, stack, Public, stackTaint);

        win ==> valid_stack_slot64(rsp + 40 + 0, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 8, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 16, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 24, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 32, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 40, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 48, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 56, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 64, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 72, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 80, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 88, stack, Public, stackTaint);
        win ==> valid_stack_slot64(rsp + 40 + 96, stack, Public, stackTaint);

        auth_len == auth_num;
        auth_num_bytes == auth_bytes;
        len128x6 == len128x6_num;
        len128 == len128_num;
        cipher_num_bytes == cipher_num;

        validSrcAddrs128(mem,     auth_ptr,     auth_b, auth_len, memLayout, Secret);
        validSrcAddrs128(mem,   abytes_ptr,   abytes_b,        1, memLayout, Secret);
        validDstAddrs128(mem,       iv_ptr,       iv_b,        1, memLayout, Public);
        validSrcAddrs128(mem,  in128x6_ptr,  in128x6_b, len128x6, memLayout, Secret);
        validDstAddrs128(mem, out128x6_ptr, out128x6_b, len128x6, memLayout, Secret);
        validSrcAddrs128(mem,    in128_ptr,    in128_b,   len128, memLayout, Secret);
        validDstAddrs128(mem,   out128_ptr,   out128_b,   len128, memLayout, Secret);
        validDstAddrs128(mem,    inout_ptr,    inout_b,        1, memLayout, Secret);
        validDstAddrs128(mem,  scratch_ptr,  scratch_b,        9, memLayout, Secret);
        validSrcAddrs128(mem,          xip,    hkeys_b,        8, memLayout, Secret);
        validDstAddrs128(mem,      tag_ptr,      tag_b,        1, memLayout, Secret);

        buffer_disjoints128(tag_b, list(auth_b, abytes_b, iv_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, scratch_b));
        buffer_disjoints128(iv_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, scratch_b, hkeys_b));
        buffer_disjoints128(scratch_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, inout_b, hkeys_b));
        buffer_disjoints128(inout_b, list(keys_b, auth_b, abytes_b, in128x6_b, out128x6_b, in128_b, out128_b, hkeys_b));
        buffer_disjoints128(auth_b, list(keys_b, abytes_b, hkeys_b));
        buffer_disjoints128(abytes_b, list(keys_b, hkeys_b));
        buffer_disjoints128(out128x6_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128_b, inout_b));
        buffer_disjoints128(in128x6_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128_b, inout_b));
        buffer_disjoints128(out128_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128x6_b, out128x6_b, inout_b));
        buffer_disjoints128(in128_b, list(keys_b, auth_b, abytes_b, hkeys_b, in128x6_b, out128x6_b, inout_b));
        buffers_disjoint128(in128x6_b, out128x6_b) || in128x6_b == out128x6_b;
        buffers_disjoint128(in128_b, out128_b) || in128_b == out128_b;

        auth_ptr     + 0x10*auth_len < pow2_64;
        in128x6_ptr  + 0x10*len128x6 < pow2_64;
        out128x6_ptr + 0x10*len128x6 < pow2_64;
        in128_ptr    + 0x10*len128   < pow2_64;
        out128_ptr   + 0x10*len128   < pow2_64;
        inout_ptr    + 0x10          < pow2_64;

        buffer_length(auth_b) == auth_len;
        buffer_length(abytes_b) == 1;
        buffer_length(in128x6_b) == buffer_length(out128x6_b);
        buffer_length(in128_b) == buffer_length(out128_b);
        buffer_length(in128x6_b) == len128x6;
        buffer_length(in128_b) == len128;
        buffer_length(inout_b) == 1;

        cipher_num_bytes < pow2_32;
        auth_num_bytes < pow2_32;
        xip + 0x20 < pow2_64;

        buffer_addr(keys_b, mem) + 0x80 < pow2_64;

        // len128x6 is # of 128-bit blocks that come in 6-block chunks
        len128x6 % 6 == 0;
        len128x6 > 0 ==> len128x6 >= 6;
        12 + len128x6 + 6 < pow2_32;

        len128x6 * (128/8) + len128 * (128/8) <= cipher_num_bytes < len128x6 * (128/8) + len128 * (128/8) + 128/8;
        auth_len * (128/8) <= auth_num_bytes < auth_len * (128/8) + 128/8;

        // GCTR reqs
        aes_reqs(alg, key, buffer128_as_seq(mem, keys_b), keys_b, keys_ptr, mem, memLayout);

        // GCM reqs
        pclmulqdq_enabled;
        hkeys_reqs_pub(s128(mem, hkeys_b), reverse_bytes_quad32(aes_encrypt_LE(alg, key, Mkfour(0,0,0,0))));
        let h_LE  := aes_encrypt_LE(alg, key, Mkfour(0, 0, 0, 0));
        let iv_BE := old(buffer128_read(iv_b, 0, mem));
        iv_BE == compute_iv_BE(h_LE, iv);

    ensures
        modifies_mem(loc_union(loc_buffer(iv_b),
                     loc_union(loc_buffer(scratch_b),
                     loc_union(loc_buffer(out128x6_b),
                     loc_union(loc_buffer(out128_b),
                               loc_buffer(inout_b))))), old(mem), mem);

        // Semantics
        old(cipher_num_bytes) < pow2_32;
        old(auth_num_bytes) < pow2_32;

        let iv_BE := old(buffer128_read(iv_b, 0, mem));

        let auth_raw_quads := old(append(s128(mem, auth_b), s128(mem, abytes_b)));
        let auth_bytes := slice(le_seq_quad32_to_bytes(auth_raw_quads), 0, old(auth_num_bytes));
        let cipher_raw_quads := old(append(append(s128(mem, in128x6_b), s128(mem, in128_b)), s128(mem, inout_b)));
        let cipher_bytes := slice(le_seq_quad32_to_bytes(cipher_raw_quads), 0, old(cipher_num_bytes));
        let plain_raw_quads := append(append(s128(mem, out128x6_b), s128(mem, out128_b)), s128(mem, inout_b));
        let plain_bytes := slice(le_seq_quad32_to_bytes(plain_raw_quads), 0, old(cipher_num_bytes));
        let expected_tag := old(le_quad32_to_bytes(buffer128_read(tag_b, 0, mem)));

        length(auth_bytes)  < pow2_32 /\
        length(cipher_bytes) < pow2_32 /\
        is_aes_key(alg, seq_nat32_to_seq_nat8_LE(key)) /\
        plain_bytes ==
            gcm_decrypt_LE(alg, seq_nat32_to_seq_nat8_LE(key), iv,
                           cipher_bytes, auth_bytes, expected_tag)._1 /\
        (rax = 0) ==
            gcm_decrypt_LE(alg, seq_nat32_to_seq_nat8_LE(key), iv,
                            cipher_bytes, auth_bytes, expected_tag)._2;

        // Calling convention for caller/callee saved registers
        rsp == old(rsp);

        // Windows:
        win ==> rbx == old(rbx);
        win ==> rbp == old(rbp);
        win ==> rdi == old(rdi);
        win ==> rsi == old(rsi);
        win ==> r12 == old(r12);
        win ==> r13 == old(r13);
        win ==> r14 == old(r14);
        win ==> r15 == old(r15);

        win ==> xmm6  == old(xmm6);
        win ==> xmm7  == old(xmm7);
        win ==> xmm8  == old(xmm8);
        win ==> xmm9  == old(xmm9);
        win ==> xmm10 == old(xmm10);
        win ==> xmm11 == old(xmm11);
        win ==> xmm12 == old(xmm12);
        win ==> xmm13 == old(xmm13);
        win ==> xmm14 == old(xmm14);
        win ==> xmm15 == old(xmm15);

        // Linux:
        !win ==> rbx == old(rbx);
        !win ==> rbp == old(rbp);
        !win ==> r12 == old(r12);
        !win ==> r13 == old(r13);
        !win ==> r14 == old(r14);
        !win ==> r15 == old(r15);
```

```ocaml
    ("gcm256_decrypt_opt",       (fun win -> Vale_AES_X64_GCMdecryptOpt.va_code_Gcm_blocks_decrypt_stdcall win Vale_AES_AES_common_s.AES_256, Vale_AES_X64_GCMdecryptOpt.va_codegen_success_Gcm_blocks_decrypt_stdcall win Vale_AES_AES_common_s.AES_256), 17, false);
```
-/
@[step]
axiom gcm256_decrypt_opt_spec (k : low.x86_64.aes.AesKey256) (kw : List (BitVec 32))
    (hkw : kw.length = nk .AES_256) (hrk : k.round_keys.val = keyToRoundKeys .AES_256 kw)
    (hkeys : Std.Array core.core_arch.x86.__m128i 8#usize)
    (hh : hkeysReqsPub hkeys.val (reverseBytesQuad32 (aesEncrypt .AES_256 kw (mkfour 0 0 0 0))))
    (iv : List (BitVec 8)) (hiv : 1 ≤ iv.length ∧ 8 * iv.length < 2 ^ 64)
    (b : low.x86_64.aes_gcm_avx.Buffers) (hb : AeadBuffers b 6)
    (hj0 : leBytesToQuad32 (bvs b.iv.val) = computeIvBE (aesEncrypt .AES_256 kw (mkfour 0 0 0 0)) iv)
    (t : low.x86_64.cpu.HaveAvxMovbeForAesGcm) :
    low.x86_64.aes_gcm_avx.aead false (.Aes256 k) hkeys b t ⦃ r =>
      let out := gcmDecrypt .AES_256 (seqNat32ToSeqNat8LE kw) iv (messageBytes b b.len.val) (authBytes b)
        (bvs b.tag.val)
      r.2.blocks.length = b.blocks.length ∧
        messageBytes r.2 b.len.val = out.1 ∧ (r.1.val = 0 ↔ out.2 = true) ⦄

end rind.x86_64
