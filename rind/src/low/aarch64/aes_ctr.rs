// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::aes::{HwKey, RoundKey};
use super::vpaes_armv8::VpaesKey;
use crate::low::AesKey;
use crate::low::generic::ctr::{self, Ctr8, Ctr32};

/// XORs AES-CTR keystream into `inout`.
///
/// The counter blocks are `nonce` followed by the big-endian `counter`,
/// `counter + 1`, and so on, wrapping within 32 bits.
pub(crate) fn apply(key: &AesKey, nonce: &[u8; 12], counter: u32, inout: &mut [u8]) {
    match key {
        AesKey::Hw(key) => ctr::by8(key, nonce, counter, inout),
        AesKey::Vpaes(key) => ctr::blocks(key, nonce, counter, inout),
    }
}

// Each kernel XORs keystream into `count` 128-byte chunks from `chunks`,
// eight counter blocks at a time, and requires at least one. Round key i stays in v(17 + i) across
// chunks, except keys 0 and 1: they reload each chunk into v17 and v18,
// which then carry its input, since AES-256's fifteen keys, eight states
// and the nonce in v16 fill every caller-saved register. The `.p2align 6`
// before the loop pads with NOPs to the 64-byte boundary Apple cores fetch
// the loop fastest from, and the one before the entry keeps that padding
// the same in every build: the kernel starts its own section, as each
// function does on Linux and `$section` makes it on Apple targets. Keep
// AESE next to AESMC for cores that fuse the pair, and an even number of
// instructions before the first so no pair straddles a fetch block: Apple
// cores lose about 1% of AES-128 throughput when one does.
macro_rules! aes_ctr8_kernel {
    ($asm:ident, $name:ident, $section:literal, $keys:literal, [$($a:literal $b:literal),*]) => {
        #[unsafe(naked)]
        #[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))]
        unsafe extern "C" fn $asm(
            nonce: &[u8; 12],
            round_keys: &[RoundKey; $keys],
            chunks: *mut [u8; 128],
            count: usize,
            counter: u64,
        ) {
            core::arch::naked_asm!(
                ".p2align 6",
                ".arch_extension aes",
                "ldr x5, [x0]",
                "ldr w6, [x0, #8]",
                "ins v16.d[0], x5",
                "ins v16.s[2], w6",
                $(concat!("ldp q", $a, ", q", $b, ", [x1, #(16 * (", $a, " - 17))]"),)*
                "ldr q{last}, [x1, #(16 * ({last} - 17))]",
                ".p2align 6",
                "1:",
                "sub x3, x3, #1",
                "ldp q17, q18, [x1]",
                ".irp r,0,1,2,3,4,5,6,7",
                "add w5, w4, #\\r",
                "mov v\\r\\().16b, v16.16b",
                "rev w5, w5",
                "ins v\\r\\().s[3], w5",
                ".endr",
                concat!(".irp k,17,18" $(, ",", $a, ",", $b)*),
                "aese v0.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v0.16b, v0.16b",
                ".endif",
                "aese v1.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v1.16b, v1.16b",
                ".endif",
                "aese v2.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v2.16b, v2.16b",
                ".endif",
                "aese v3.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v3.16b, v3.16b",
                ".endif",
                "aese v4.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v4.16b, v4.16b",
                ".endif",
                "aese v5.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v5.16b, v5.16b",
                ".endif",
                "aese v6.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v6.16b, v6.16b",
                ".endif",
                "aese v7.16b, v\\k\\().16b",
                ".if \\k - {penult}",
                "aesmc v7.16b, v7.16b",
                ".endif",
                ".endr",
                ".irp r,0,1,2,3,4,5,6,7",
                "eor v\\r\\().16b, v\\r\\().16b, v{last}.16b",
                ".endr",
                "ldp q17, q18, [x2]",
                "eor v0.16b, v0.16b, v17.16b",
                "eor v1.16b, v1.16b, v18.16b",
                "stp q0, q1, [x2]",
                "ldp q17, q18, [x2, #32]",
                "eor v2.16b, v2.16b, v17.16b",
                "eor v3.16b, v3.16b, v18.16b",
                "stp q2, q3, [x2, #32]",
                "ldp q17, q18, [x2, #64]",
                "eor v4.16b, v4.16b, v17.16b",
                "eor v5.16b, v5.16b, v18.16b",
                "stp q4, q5, [x2, #64]",
                "ldp q17, q18, [x2, #96]",
                "eor v6.16b, v6.16b, v17.16b",
                "eor v7.16b, v7.16b, v18.16b",
                "stp q6, q7, [x2, #96]",
                "add x2, x2, #128",
                "add w4, w4, #8",
                "cbnz x3, 1b",
                "ret",
                penult = const $keys + 15,
                last = const $keys + 16,
            );
        }

        /// XORs keystream into every block of `chunks` from the counter
        /// blocks `nonce` followed by the big-endian `counter`, `counter +
        /// 1`, and so on, wrapping within 32 bits.
        ///
        /// # Safety
        ///
        /// The CPU must have the AES instructions, and `chunks` must not be
        /// empty, as the kernel's loop tests the count only after a chunk.
        unsafe fn $name(nonce: &[u8; 12], round_keys: &[RoundKey; $keys], chunks: &mut [[u8; 128]], counter: u32) {
            // SAFETY: the kernel reads the nonce and schedule and XORs in
            // place the `chunks.len()` chunks at `chunks`, at least one.
            unsafe {
                asm_call!(unsafe extern "C" $asm(
                    nonce,
                    round_keys,
                    chunks.as_mut_ptr(),
                    chunks.len(),
                    u64::from(counter)
                ))
            }
        }
    };
}

aes_ctr8_kernel!(aes128_ctr8_asm, aes128_ctr8, "__TEXT,__text_ctr128", 11,
    [19 20, 21 22, 23 24, 25 26]);
aes_ctr8_kernel!(aes192_ctr8_asm, aes192_ctr8, "__TEXT,__text_ctr192", 13,
    [19 20, 21 22, 23 24, 25 26, 27 28]);
aes_ctr8_kernel!(aes256_ctr8_asm, aes256_ctr8, "__TEXT,__text_ctr256", 15,
    [19 20, 21 22, 23 24, 25 26, 27 28, 29 30]);

impl Ctr8 for HwKey {
    fn ctr8(&self, nonce: &[u8; 12], counter: u32, chunks: &mut [[u8; 128]]) {
        if chunks.is_empty() {
            return;
        }
        // SAFETY: only a HaveCryptoExt token builds a `HwKey`, and there is
        // at least one chunk.
        unsafe {
            match self {
                Self::Aes128(key) => aes128_ctr8(nonce, key.round_keys(), chunks, counter),
                Self::Aes192(key) => aes192_ctr8(nonce, key.round_keys(), chunks, counter),
                Self::Aes256(key) => aes256_ctr8(nonce, key.round_keys(), chunks, counter),
            }
        }
    }
}

impl Ctr32 for VpaesKey {
    fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        Self::ctr32(self, ivec, blocks)
    }
}
