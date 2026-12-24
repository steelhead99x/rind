// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES-GCM of a short message in one pass, on the AES and PMULL
//! instructions.
//!
//! Written for rind over the table layout of aws-lc's `gcm_init_v8`, as
//! `ghash_pmull` is. One reduction folds the products of up to eight blocks:
//! of a group of `k` blocks, the first, plus the hash of the groups before
//! it, is multiplied by H^k, the next by H^(k-1), and so on. The first group
//! takes what is left over from eights. `Rind/Aarch64/AesGcmShortAsm.lean`
//! proves that the routines compute SP 800-38D's GCM, and that their branch
//! and address traces depend only on lengths and machine addresses.
//!
//! Sealing runs four blocks through AES together, as one block's rounds alone
//! fill an out-of-order core's queue with work that waits on itself: against
//! a block at a time, that sealed 64 to 128 bytes 10 to 14% faster on
//! Neoverse V3. Opening waits on the hash alone, so it takes a block at a
//! time and spreads the block's products through its first rounds, which are
//! fastest there on Apple's M5 too. The M5 fuses AESE with AESMC, and PMULL
//! with an EOR of its product, only at an even instruction of an aligned
//! routine, which cost opening 256 bytes up to 20% where it missed: each NOP
//! after the round keys is for that.
//!
//! The first counter block arrives, and the tag returns, in general
//! registers, as a vector load of two words just stored stalls.
//!
//! x0 and x1 hold the first counter block, and then the keystream of a
//! partial block. v4 holds the first counter block, w8 the counter, and v5,
//! v6, and v7 the sums of the low, middle, and high halves' products. x12
//! counts the powers of H left before a reduction, x10 points to the next,
//! and x11 is the distance down to the one after it, 32 or 16 in turn, as
//! the table keeps a middle term for each pair.

use super::aes::RoundKey;

/// The steps every routine shares, as assembler macros over vector register
/// numbers. [`purge!`] ends their scope.
macro_rules! steps {
    () => {
        r"
        // Reduces the sums into v7, its 64-bit halves swapped, as REV64 leaves
        // a block's.
        .macro gcm_reduce
        movz x9, #0xc200, lsl #48
        dup v31.2d, x9
        ext v3.16b, v5.16b, v5.16b, #8
        pmull v5.1q, v5.1d, v31.1d
        eor v6.16b, v6.16b, v3.16b
        eor v6.16b, v6.16b, v5.16b
        pmull v5.1q, v6.1d, v31.1d
        eor v7.16b, v7.16b, v5.16b
        ext v7.16b, v7.16b, v7.16b, #8
        eor v7.16b, v7.16b, v6.16b
        .endm

        // Adds x times v3 to the sums.
        .macro gcm_accumulate x
        pmull v31.1q, v\x\().1d, v3.1d
        eor v7.16b, v7.16b, v31.16b
        pmull2 v31.1q, v\x\().2d, v3.2d
        eor v5.16b, v5.16b, v31.16b
        ext v\x\().16b, v\x\().16b, v\x\().16b, #8
        pmull v31.1q, v\x\().1d, v3.1d
        eor v31.16b, v31.16b, v6.16b
        pmull2 v6.1q, v\x\().2d, v3.2d
        eor v6.16b, v6.16b, v31.16b
        .endm

        // Puts the block x in d as the products want it, plus the hash of the
        // groups before it if it starts a group, and the power of H it takes
        // in v3.
        .macro gcm_power d, x
        rev64 v\d\().16b, v\x\().16b
        cbnz x12, 9f
        gcm_reduce
        eor v\d\().16b, v\d\().16b, v7.16b
        movi v5.2d, #0
        movi v6.2d, #0
        movi v7.2d, #0
        add x10, x3, #176
        movz x11, #32
        movz x12, #8
        9:
        ldr q3, [x10]
        sub x10, x10, x11
        eor x11, x11, #48
        sub x12, x12, #1
        .endm

        // Hashes the block x.
        .macro gcm_hash x
        gcm_power \x, \x
        gcm_accumulate \x
        .endm

        // Puts the next counter block in r.
        .macro gcm_counter r
        add w8, w8, #1
        rev w9, w8
        mov v\r\().16b, v4.16b
        ins v\r\().s[3], w9
        .endm

        .macro gcm_round r, k
        aese v\r\().16b, v\k\().16b
        aesmc v\r\().16b, v\r\().16b
        .endm

        // Encrypts r. The late rounds, those past the fifth, and the last key
        // depend on the key's size.
        .macro gcm_encrypt r
        gcm_round \r, 16
        gcm_round \r, 17
        gcm_round \r, 18
        gcm_round \r, 19
        gcm_round \r, 20
        gcm_late_rounds \r
        gcm_last_key 3
        eor v\r\().16b, v\r\().16b, v3.16b
        .endm

        // XORs the keystream r into the message's next block.
        .macro gcm_crypt r
        ldr q31, [x6]
        eor v\r\().16b, v\r\().16b, v31.16b
        str q\r, [x6], #16
        .endm

        // Loads the x13 < 8 bytes at p into x15, zero-extended: four to seven
        // as two words that may overlap, and one to three as the first, the
        // middle, and the last.
        .macro gcm_load_bytes p
        mov x15, xzr
        cbz x13, 9f
        cmp x13, #4
        b.hs 8f
        ldrb w15, [\p]
        lsr x16, x13, #1
        ldrb w17, [\p, x16]
        lsl x16, x16, #3
        lsl x17, x17, x16
        orr x15, x15, x17
        sub x16, x13, #1
        ldrb w17, [\p, x16]
        lsl x16, x16, #3
        lsl x17, x17, x16
        orr x15, x15, x17
        b 9f
        8:
        ldr w15, [\p]
        sub x16, x13, #4
        add x17, \p, x16
        ldr w17, [x17]
        lsl x16, x16, #3
        lsl x17, x17, x16
        orr x15, x15, x17
        9:
        .endm

        // Stores the low x13 < 8 bytes of x15 at x6, as gcm_load_bytes loads
        // them.
        .macro gcm_store_bytes
        cbz x13, 9f
        cmp x13, #4
        b.hs 8f
        strb w15, [x6]
        lsr x16, x13, #1
        lsl x17, x16, #3
        lsr x17, x15, x17
        add x16, x6, x16
        strb w17, [x16]
        sub x16, x13, #1
        lsl x17, x16, #3
        lsr x17, x15, x17
        add x16, x6, x16
        strb w17, [x16]
        b 9f
        8:
        str w15, [x6]
        sub x16, x13, #4
        lsl x17, x16, #3
        lsr x17, x15, x17
        add x16, x6, x16
        str w17, [x16]
        9:
        .endm
        "
    };
}

/// The steps that differ between sealing, which hashes what it writes, and
/// opening, which hashes what it reads.
macro_rules! direction {
    (seal) => {
        r"
        // XORs the keystream word x0 into the word at x6, and leaves its
        // ciphertext in x14.
        .macro gcm_crypt_word
        ldr x15, [x6]
        eor x15, x15, x0
        str x15, [x6]
        mov x14, x15
        .endm

        // XORs the keystream word ks into the x13 < 8 bytes at x6, and leaves
        // their ciphertext, zero-extended, in x14.
        .macro gcm_crypt_bytes ks
        gcm_load_bytes x6
        eor x15, x15, \ks
        lsl x16, x13, #3
        mvn x17, xzr
        lsl x17, x17, x16
        mvn x17, x17
        and x14, x15, x17
        gcm_store_bytes
        .endm

        .macro gcm_round_four k
        gcm_round 0, \k
        gcm_round 1, \k
        gcm_round 2, \k
        gcm_round 28, \k
        .endm

        // The message's whole blocks, by fours and then by ones.
        .macro gcm_blocks
        lsr x14, x7, #6
        cbz x14, 2f
        1:
        gcm_counter 0
        gcm_counter 1
        gcm_counter 2
        gcm_counter 28
        gcm_round_four 16
        gcm_round_four 17
        gcm_round_four 18
        gcm_round_four 19
        gcm_round_four 20
        gcm_late_rounds_four
        gcm_last_key 3
        eor v0.16b, v0.16b, v3.16b
        eor v1.16b, v1.16b, v3.16b
        eor v2.16b, v2.16b, v3.16b
        eor v28.16b, v28.16b, v3.16b
        gcm_crypt 0
        gcm_crypt 1
        gcm_crypt 2
        gcm_crypt 28
        gcm_hash 0
        gcm_hash 1
        gcm_hash 2
        gcm_hash 28
        subs x14, x14, #1
        b.ne 1b
        2:
        lsr x14, x7, #4
        and x14, x14, #3
        cbz x14, 2f
        1:
        gcm_counter 0
        gcm_encrypt 0
        gcm_crypt 0
        gcm_hash 0
        subs x14, x14, #1
        b.ne 1b
        2:
        .endm
        "
    };
    (open) => {
        r"
        .macro gcm_crypt_word
        ldr x15, [x6]
        mov x14, x15
        eor x15, x15, x0
        str x15, [x6]
        .endm

        .macro gcm_crypt_bytes ks
        gcm_load_bytes x6
        mov x14, x15
        eor x15, x15, \ks
        gcm_store_bytes
        .endm

        // Unused, but gcm_late_rounds_four names it.
        .macro gcm_round_four k
        .endm

        // The message's whole blocks, each one's products among its rounds.
        .macro gcm_blocks
        lsr x14, x7, #4
        cbz x14, 2f
        1:
        ldr q1, [x6]
        gcm_counter 0
        gcm_power 2, 1
        pmull v31.1q, v2.1d, v3.1d
        eor v7.16b, v7.16b, v31.16b
        gcm_round 0, 16
        pmull2 v31.1q, v2.2d, v3.2d
        eor v5.16b, v5.16b, v31.16b
        gcm_round 0, 17
        ext v2.16b, v2.16b, v2.16b, #8
        gcm_last_key 28
        gcm_round 0, 18
        pmull v31.1q, v2.1d, v3.1d
        eor v31.16b, v31.16b, v6.16b
        gcm_round 0, 19
        pmull2 v6.1q, v2.2d, v3.2d
        eor v6.16b, v6.16b, v31.16b
        gcm_round 0, 20
        gcm_late_rounds 0
        eor v0.16b, v0.16b, v28.16b
        eor v0.16b, v0.16b, v1.16b
        str q0, [x6], #16
        subs x14, x14, #1
        b.ne 1b
        2:
        .endm
        "
    };
}

macro_rules! purge {
    () => {
        ".irp name,reduce,accumulate,power,hash,counter,round,encrypt,crypt,load_bytes,store_bytes
        .purgem gcm_\\name
        .endr
        .irp name,crypt_word,crypt_bytes,round_four,blocks,late_rounds,late_rounds_four,last_key
        .purgem gcm_\\name
        .endr"
    };
}

/// Defines a naked function that encrypts or decrypts the `len` bytes at
/// `inout` in place under the first counter block `y0`, hashes the `aad_len`
/// bytes at `aad` and the ciphertext, and returns the tag, and its adapter.
/// Both blocks are little-endian words, `y0` as two and the tag as one.
///
/// Every round key but the last stays in a register: v16 to v27, v29, and
/// v30. `$load` loads those past v25. After `gcm_encrypt`'s five rounds come
/// `$round`'s, and then `$penult`'s, which has no AESMC; `$last` is the last
/// key's offset.
macro_rules! gcm_short {
    ($asm:ident, $name:ident, $dir:tt, $section:literal, $keys:literal,
     $load:literal, [$($round:literal)*], $penult:literal, $last:literal) => {
        #[unsafe(naked)]
        #[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))]
        unsafe extern "C" fn $asm(
            y0_lo: u64,
            y0_hi: u64,
            round_keys: &[RoundKey; $keys],
            htable: &[[u64; 2]; 12],
            aad: *const u8,
            aad_len: usize,
            inout: *mut u8,
            len: usize,
        ) -> u128 {
            core::arch::naked_asm!(
                ".p2align 6",
                ".arch_extension aes",
                steps!(),
                direction!($dir),
                concat!(
                    ".macro gcm_late_rounds r\n",
                    $("gcm_round \\r, ", $round, "\n",)*
                    "aese v\\r\\().16b, v", $penult, ".16b\n",
                    ".endm\n",
                    ".macro gcm_late_rounds_four\n",
                    $("gcm_round_four ", $round, "\n",)*
                    "aese v0.16b, v", $penult, ".16b\n",
                    "aese v1.16b, v", $penult, ".16b\n",
                    "aese v2.16b, v", $penult, ".16b\n",
                    "aese v28.16b, v", $penult, ".16b\n",
                    ".endm\n",
                    ".macro gcm_last_key r\n",
                    "ldr q\\r, [x2, #", $last, "]\n",
                    ".endm",
                ),
                r"
                ldp q16, q17, [x2]
                ldp q18, q19, [x2, #32]
                ldp q20, q21, [x2, #64]
                ldp q22, q23, [x2, #96]
                ldp q24, q25, [x2, #128]
                ",
                $load,
                r"
                dup v4.2d, x0
                ins v4.d[1], x1
                lsr x8, x1, #32
                rev w8, w8
                movi v5.2d, #0
                movi v6.2d, #0
                movi v7.2d, #0

                // The first group's power of H is one more than the AAD and
                // message blocks, modulo eight: the last block, the lengths',
                // takes H itself.
                add x9, x5, #15
                lsr x9, x9, #4
                add x10, x7, #15
                lsr x10, x10, #4
                add x9, x9, x10
                and x9, x9, #7
                add x12, x9, #1
                and x11, x9, #1
                add x11, x11, #1
                lsl x11, x11, #4
                add x10, x9, x9, lsl #1
                add x10, x10, #1
                lsr x10, x10, #1
                add x10, x3, x10, lsl #4

                // The AAD's whole blocks, and then its partial one.
                lsr x14, x5, #4
                cbz x14, 2f
                1:
                ldr q0, [x4], #16
                gcm_hash 0
                subs x14, x14, #1
                b.ne 1b
                2:
                and x13, x5, #15
                cbz x13, 4f
                movi v0.2d, #0
                cmp x13, #8
                b.hs 2f
                gcm_load_bytes x4
                ins v0.d[0], x15
                b 3f
                2:
                ldr x9, [x4]
                ins v0.d[0], x9
                add x4, x4, #8
                sub x13, x13, #8
                gcm_load_bytes x4
                ins v0.d[1], x15
                3:
                gcm_hash 0
                4:

                // The message's whole blocks, and then its partial one.
                gcm_blocks
                and x13, x7, #15
                cbz x13, 4f
                gcm_counter 0
                gcm_encrypt 0
                umov x0, v0.d[0]
                umov x1, v0.d[1]
                movi v0.2d, #0
                cmp x13, #8
                b.hs 2f
                gcm_crypt_bytes x0
                ins v0.d[0], x14
                b 3f
                2:
                gcm_crypt_word
                ins v0.d[0], x14
                add x6, x6, #8
                sub x13, x13, #8
                gcm_crypt_bytes x1
                ins v0.d[1], x14
                3:
                gcm_hash 0
                4:

                // The lengths in bits, and the tag.
                lsl x9, x5, #3
                lsl x13, x7, #3
                dup v0.2d, x9
                ins v0.d[1], x13
                ldr q3, [x3]
                gcm_accumulate 0
                gcm_encrypt 4
                gcm_reduce
                rev64 v0.16b, v7.16b
                eor v0.16b, v0.16b, v4.16b
                umov x0, v0.d[0]
                umov x1, v0.d[1]
                ret
                ",
                purge!(),
            )
        }

        /// Encrypts or decrypts `inout` in place under the first counter
        /// block `y0`, and returns its tag. Both are little-endian words, `y0`
        /// as two and the tag as one.
        ///
        /// # Safety
        ///
        /// The CPU must have the AES instructions and PMULL.
        #[inline(always)]
        pub(super) unsafe fn $name(
            y0_lo: u64,
            y0_hi: u64,
            round_keys: &[RoundKey; $keys],
            htable: &[[u64; 2]; 12],
            aad: &[u8],
            inout: &mut [u8],
        ) -> u128 {
            // SAFETY: each pointer is a borrow of the bytes the routine reads
            // or writes there.
            unsafe {
                asm_call!(unsafe extern "C" $asm(
                    y0_lo,
                    y0_hi,
                    round_keys,
                    htable,
                    aad.as_ptr(),
                    aad.len(),
                    inout.as_mut_ptr(),
                    inout.len()
                ))
            }
        }
    };
}

gcm_short!(aes128_gcm_short_seal, aes128_seal, seal, "__TEXT,__text_gcms_128", 11,
    "nop", [21 22 23 24], 25, 160);
gcm_short!(aes128_gcm_short_open, aes128_open, open, "__TEXT,__text_gcmo_128", 11,
    "nop", [21 22 23 24], 25, 160);
gcm_short!(aes192_gcm_short_seal, aes192_seal, seal, "__TEXT,__text_gcms_192", 13,
    "ldp q26, q27, [x2, #160]", [21 22 23 24 25 26], 27, 192);
gcm_short!(aes192_gcm_short_open, aes192_open, open, "__TEXT,__text_gcmo_192", 13,
    "ldp q26, q27, [x2, #160]", [21 22 23 24 25 26], 27, 192);
gcm_short!(aes256_gcm_short_seal, aes256_seal, seal, "__TEXT,__text_gcms_256", 15,
    "ldp q26, q27, [x2, #160]\nldp q29, q30, [x2, #192]\nnop", [21 22 23 24 25 26 27 29], 30, 224);
gcm_short!(aes256_gcm_short_open, aes256_open, open, "__TEXT,__text_gcmo_256", 15,
    "ldp q26, q27, [x2, #160]\nldp q29, q30, [x2, #192]\nnop", [21 22 23 24 25 26 27 29], 30, 224);
