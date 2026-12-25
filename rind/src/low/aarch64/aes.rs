// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//
// refs:
// - https://documentation-service.arm.com/static/5f202270bb903e39c84d7ede
// - https://documentation-service.arm.com/static/65fdad3c1bc22b03bca90781
//   (sections C7.2.8, C7.2.10)
//
// cf. the x86_64 version, on which this one is based.

/// An AES round key in the representation shared with verified assembly.
pub(super) type RoundKey = [u8; 16];

use super::cpu::HaveCryptoExt;
use super::vpaes_armv8::{VpaesDecKey, VpaesKey};
use crate::low;

// Keep all-zero valid when drop wipes the whole enum.
#[repr(u8)]
#[derive(Clone)]
pub(crate) enum AesKey {
    /// The AES instructions', which the key picks when the CPU has the crypto
    /// extension.
    Hw(HwKey),
    /// NEON's, otherwise.
    Vpaes(VpaesKey),
}

impl AesKey {
    /// Expands `key`, which must be 16, 24, or 32 bytes.
    #[expect(
        clippy::unwrap_used,
        reason = "each arm's match fixes key.len() to its array's length"
    )]
    pub(crate) fn new(key: &[u8]) -> Self {
        match (key.len(), HaveCryptoExt::check()) {
            (16, Some(token)) => Self::Hw(HwKey::Aes128(AesKey128::new(
                key.try_into().unwrap(),
                token,
            ))),
            (24, Some(token)) => Self::Hw(HwKey::Aes192(AesKey192::new(
                key.try_into().unwrap(),
                token,
            ))),
            (32, Some(token)) => Self::Hw(HwKey::Aes256(AesKey256::new(
                key.try_into().unwrap(),
                token,
            ))),
            (16 | 24 | 32, None) => Self::Vpaes(VpaesKey::new(key)),
            _ => unreachable!("callers check the AES key length"),
        }
    }

    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        match self {
            Self::Hw(HwKey::Aes128(a128)) => a128.encrypt_block(block),
            Self::Hw(HwKey::Aes192(a192)) => a192.encrypt_block(block),
            Self::Hw(HwKey::Aes256(a256)) => a256.encrypt_block(block),
            Self::Vpaes(key) => key.encrypt_block(block),
        }
    }

    /// The key's length in bytes, 16, 24, or 32.
    pub(crate) fn key_len(&self) -> usize {
        match self {
            Self::Hw(HwKey::Aes128(_)) => 16,
            Self::Hw(HwKey::Aes192(_)) => 24,
            Self::Hw(HwKey::Aes256(_)) => 32,
            Self::Vpaes(key) => key.key_len(),
        }
    }
}

/// A key for the AES instructions.
#[derive(Clone)]
pub(crate) enum HwKey {
    Aes128(AesKey128),
    Aes192(AesKey192),
    Aes256(AesKey256),
}

impl Drop for AesKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: all-zero is the `Hw` variant, at tag zero, of an all-zero key.
unsafe impl low::generic::zeroise::Zeroable for AesKey {}

/// An AES key that decrypts, on the path [`AesKey`] picks for the CPU.
#[repr(u8)]
pub(crate) enum AesDecKey {
    Hw(HwDecKey),
    Vpaes(VpaesDecKey),
}

impl AesDecKey {
    /// Expands `key`, which must be 16, 24, or 32 bytes.
    #[expect(
        clippy::unwrap_used,
        reason = "each arm's match fixes key.len() to its array's length"
    )]
    // Out of line, LLVM copies the 272-byte key before its first use.
    #[inline(always)]
    pub(crate) fn new(key: &[u8]) -> Self {
        // SAFETY: each hardware arm's token proves the CPU has the AES instructions.
        unsafe {
            match (key.len(), HaveCryptoExt::check()) {
                (16, Some(_)) => Self::Hw(HwDecKey::Aes128(AlignedRoundKeys(
                    aes128_expand_inverse(key.try_into().unwrap()),
                ))),
                (24, Some(_)) => Self::Hw(HwDecKey::Aes192(AlignedRoundKeys(
                    aes192_expand_inverse(key.try_into().unwrap()),
                ))),
                (32, Some(_)) => Self::Hw(HwDecKey::Aes256(AlignedRoundKeys(
                    aes256_expand_inverse(key.try_into().unwrap()),
                ))),
                (16 | 24 | 32, None) => Self::Vpaes(VpaesDecKey::new(key)),
                _ => unreachable!("callers check the AES key length"),
            }
        }
    }

    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        match self {
            // SAFETY: only a `HaveCryptoExt` token builds the round keys.
            Self::Hw(HwDecKey::Aes128(round_keys)) => unsafe {
                asm_call!(unsafe extern "C" aes128_block_dec_asm(inout, &round_keys.0))
            },
            // SAFETY: as above.
            Self::Hw(HwDecKey::Aes192(round_keys)) => unsafe {
                asm_call!(unsafe extern "C" aes192_block_dec_asm(inout, &round_keys.0))
            },
            // SAFETY: as above.
            Self::Hw(HwDecKey::Aes256(round_keys)) => unsafe {
                asm_call!(unsafe extern "C" aes256_block_dec_asm(inout, &round_keys.0))
            },
            Self::Vpaes(key) => key.decrypt_block(inout),
        }
    }
}

impl Drop for AesDecKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: all-zero is the `Hw` variant, at tag zero, of an all-zero key.
unsafe impl low::generic::zeroise::Zeroable for AesDecKey {}

/// Align the payload itself so the enum tag cannot leave the first key at offset four.
#[repr(C, align(16))]
pub(crate) struct AlignedRoundKeys<const N: usize>(pub(super) [RoundKey; N]);

/// Round keys for `aesd` in the equivalent inverse cipher, FIPS 197 section
/// 5.3.5, which only a `HaveCryptoExt` token builds: the encryption round
/// keys reversed, all but the outer two through InvMixColumns.
pub(crate) enum HwDecKey {
    Aes128(AlignedRoundKeys<11>),
    Aes192(AlignedRoundKeys<13>),
    Aes256(AlignedRoundKeys<15>),
}

/// An AES-128 key for the AES instructions, which only a `HaveCryptoExt`
/// token builds.
#[derive(Clone)]
#[repr(C, align(16))]
pub(crate) struct AesKey128 {
    round_keys: [RoundKey; 10 + 1],
}

impl AesKey128 {
    pub(crate) fn new(key: &[u8; 16], _: HaveCryptoExt) -> Self {
        // SAFETY: the token proves the CPU has the AES instructions.
        let round_keys = unsafe { aes128_expand(key) };
        Self { round_keys }
    }

    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0; 16];
        // SAFETY: only a `HaveCryptoExt` token builds `self`.
        unsafe { asm_call!(unsafe extern "C" aes128_block_asm(block, &self.round_keys, &mut out)) };
        out
    }

    pub(crate) fn round_keys(&self) -> &[RoundKey; 11] {
        &self.round_keys
    }
}

/// An AES-192 key for the AES instructions, which only a `HaveCryptoExt`
/// token builds.
#[derive(Clone)]
#[repr(C, align(16))]
pub(crate) struct AesKey192 {
    round_keys: [RoundKey; 12 + 1],
}

impl AesKey192 {
    pub(crate) fn new(key: &[u8; 24], _: HaveCryptoExt) -> Self {
        // SAFETY: the token proves the CPU has the AES instructions.
        let round_keys = unsafe { aes192_expand(key) };
        Self { round_keys }
    }

    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0; 16];
        // SAFETY: only a `HaveCryptoExt` token builds `self`.
        unsafe { asm_call!(unsafe extern "C" aes192_block_asm(block, &self.round_keys, &mut out)) };
        out
    }

    pub(crate) fn round_keys(&self) -> &[RoundKey; 13] {
        &self.round_keys
    }
}

/// An AES-256 key for the AES instructions, which only a `HaveCryptoExt`
/// token builds.
#[derive(Clone)]
#[repr(C, align(16))]
pub(crate) struct AesKey256 {
    round_keys: [RoundKey; 14 + 1],
}

impl AesKey256 {
    pub(crate) fn new(key: &[u8; 32], _: HaveCryptoExt) -> Self {
        // SAFETY: the token proves the CPU has the AES instructions.
        let round_keys = unsafe { aes256_expand(key) };
        Self { round_keys }
    }

    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0; 16];
        // SAFETY: only a `HaveCryptoExt` token builds `self`.
        unsafe { asm_call!(unsafe extern "C" aes256_block_asm(block, &self.round_keys, &mut out)) };
        out
    }

    pub(crate) fn round_keys(&self) -> &[RoundKey; 15] {
        &self.round_keys
    }
}

/// Assembly that loads the 11, 13 or 15 round keys at x1 into v16 up to
/// `v{last}`. The NOP keeps its instruction count odd for every key length,
/// so its callers can place [`aes_rounds`].
macro_rules! aes_load_keys {
    () => {
        "ldp q16, q17, [x1]
        ldp q18, q19, [x1, #32]
        ldp q20, q21, [x1, #64]
        ldp q22, q23, [x1, #96]
        ldp q24, q25, [x1, #128]
        .if {last} > 26
        ldp q26, q27, [x1, #160]
        .endif
        .if {last} > 28
        ldp q28, q29, [x1, #192]
        .endif
        ldr q{last}, [x1, #(16 * ({last} - 16))]
        .if {last} != 28
        nop
        .endif"
    };
}
pub(super) use aes_load_keys;

/// Assembly that runs the block in `$block` through every round under
/// [`aes_load_keys`]' keys, an even number of instructions. The equivalent
/// inverse schedule uses the same order, including the final XOR (FIPS 197).
///
/// The M5 fuses each round with its MixColumns only at an even instruction of
/// an aligned routine, so each caller is aligned and starts this at one.
macro_rules! aes_rounds {
    ($round:literal, $mix:literal, $block:literal) => {
        concat!(
            ".irp k,16,17,18,19,20,21,22,23,24,25,26,27,28,29\n",
            ".if \\k < {last}\n",
            $round,
            " ",
            $block,
            ".16b, v\\k\\().16b\n",
            ".if \\k + 1 < {last}\n",
            $mix,
            " ",
            $block,
            ".16b, ",
            $block,
            ".16b\n",
            ".endif\n",
            ".endif\n",
            ".endr\n",
            "eor ",
            $block,
            ".16b, ",
            $block,
            ".16b, v{last}.16b",
        )
    };
}
pub(super) use aes_rounds;

// Load every key first: the block's own load waits on the caller's store, and
// a key load behind it would wait too.
macro_rules! aes_block {
    ($round:literal, $mix:literal, $dest:literal) => {
        concat!(
            ".p2align 6\n",
            ".arch_extension aes\n",
            aes_load_keys!(),
            "\nldr q0, [x0]\n",
            aes_rounds!($round, $mix, "v0"),
            "\nstr q0, [",
            $dest,
            "]\n",
            "ret",
        )
    };
}

macro_rules! aes_encrypt_kernel {
    ($name:ident, $keys:literal, $section:literal) => {
        #[unsafe(naked)]
        #[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))]
        unsafe extern "C" fn $name(
            block: &[u8; 16],
            round_keys: &[RoundKey; $keys],
            out: &mut [u8; 16],
        ) {
            core::arch::naked_asm!(aes_block!("aese", "aesmc", "x2"), last = const $keys + 15)
        }
    };
}

macro_rules! aes_decrypt_kernel {
    ($name:ident, $keys:literal, $section:literal) => {
        #[unsafe(naked)]
        #[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))]
        unsafe extern "C" fn $name(block: &mut [u8; 16], round_keys: &[RoundKey; $keys]) {
            core::arch::naked_asm!(aes_block!("aesd", "aesimc", "x0"), last = const $keys + 15)
        }
    };
}

aes_encrypt_kernel!(aes128_block_asm, 11, "__TEXT,__text_aes_e128");
aes_encrypt_kernel!(aes192_block_asm, 13, "__TEXT,__text_aes_e192");
aes_encrypt_kernel!(aes256_block_asm, 15, "__TEXT,__text_aes_e256");
aes_decrypt_kernel!(aes128_block_dec_asm, 11, "__TEXT,__text_aes_d128");
aes_decrypt_kernel!(aes192_block_dec_asm, 13, "__TEXT,__text_aes_d192");
aes_decrypt_kernel!(aes256_block_dec_asm, 15, "__TEXT,__text_aes_d256");

// Return directly into the caller's schedule. Inlining an output array makes
// LLVM materialize the entire schedule and copy it, and on the M5 the first
// block then stalls on loading that copy.
macro_rules! aes_expand {
    ($asm:ident, $name:ident, $len:literal, $keys:literal) => {
        #[inline(never)]
        unsafe fn $name(key: &[u8; $len]) -> [RoundKey; $keys] {
            let mut out = core::mem::MaybeUninit::uninit();
            // SAFETY: the caller checked AES and the kernel writes every round
            // key before returning. Every byte pattern is valid.
            unsafe {
                asm_call!(unsafe extern "C" $asm(key, &mut out));
                out.assume_init()
            }
        }
    };
}

aes_expand!(aes128_expand_asm, aes128_expand, 16, 11);
aes_expand!(aes192_expand_asm, aes192_expand, 24, 13);
aes_expand!(aes256_expand_asm, aes256_expand, 32, 15);
aes_expand!(aes128_expand_inverse_asm, aes128_expand_inverse, 16, 11);
aes_expand!(aes192_expand_inverse_asm, aes192_expand_inverse, 24, 13);
aes_expand!(aes256_expand_inverse_asm, aes256_expand_inverse, 32, 15);

/// Assembly that stores v`$reg`, the round key at byte `$at` of FIPS 197's
/// schedule. With `{inverse}` it instead writes KeyExpansionEIC's schedule
/// back to front, as `aesd` reads it, all but the outer two keys through
/// InvMixColumns. Inverting each key as it is made reads none of them back.
macro_rules! aes_store_key {
    ($reg:literal, $at:literal) => {
        concat!(
            ".if {inverse} == 0\n",
            "str q",
            $reg,
            ", [x1, #(",
            $at,
            ")]\n",
            ".elseif (",
            $at,
            " == 0) || (",
            $at,
            " == 16 * {last})\n",
            "str q",
            $reg,
            ", [x1, #(16 * {last} - ",
            $at,
            ")]\n",
            ".else\n",
            "aesimc v7.16b, v",
            $reg,
            ".16b\n",
            "str q7, [x1, #(16 * {last} - ",
            $at,
            ")]\n",
            ".endif",
        )
    };
}

/// [`aes_store_key`] for the two round keys at bytes `$at` and `$next`.
macro_rules! aes_store_pair {
    ($lo:literal, $hi:literal, $at:literal, $next:literal) => {
        concat!(
            ".if {inverse} == 0\n",
            "stp q",
            $lo,
            ", q",
            $hi,
            ", [x1, #(",
            $at,
            ")]\n",
            ".else\n",
            aes_store_key!($lo, $at),
            "\n",
            aes_store_key!($hi, $next),
            "\n.endif",
        )
    };
}

// FIPS 197 KeyExpansion, one round key per iteration. TBL selects
// RotWord of the last column four times, so AESE with zero applies
// SubWord without moving any rows. In parallel EXT and EOR compute
// the four prefix XORs, as in aws-lc's aes_hw_set_encrypt_key.
// SAFETY: requires AES. Only x2 and v0-v7 are clobbered. The offsets
// cover exactly the eleven output blocks, including the input key.
macro_rules! aes128_expand_kernel {
    ($name:ident, $inverse:literal) => {
        #[unsafe(naked)]
        unsafe extern "C" fn $name(
            key: &[u8; 16],
            out: &mut core::mem::MaybeUninit<[RoundKey; 11]>,
        ) {
            core::arch::naked_asm!(
                ".arch_extension aes",
                "ldr q0, [x0]",
                "movz w2, #0x0e0d",
                "movk w2, #0x0c0f, lsl #16",
                "dup v1.4s, w2",
                "movi v2.2d, #0",
                aes_store_key!("0", "0"),
                ".set .Lrk, 16",
                ".irp rc,1,2,4,8,16,32,64,128,27,54",
                "tbl v3.16b, {{v0.16b}}, v1.16b",
                "movz w2, #\\rc",
                "ext v4.16b, v2.16b, v0.16b, #12",
                "dup v5.4s, w2",
                "aese v3.16b, v2.16b",
                "eor v0.16b, v0.16b, v4.16b",
                "ext v4.16b, v2.16b, v0.16b, #8",
                "eor v0.16b, v0.16b, v5.16b",
                "eor v0.16b, v0.16b, v4.16b",
                "eor v0.16b, v0.16b, v3.16b",
                aes_store_key!("0", ".Lrk"),
                ".set .Lrk, .Lrk + 16",
                ".endr",
                "ret",
                last = const 10,
                inverse = const $inverse,
            );
        }
    };
}

aes128_expand_kernel!(aes128_expand_asm, 0);
aes128_expand_kernel!(aes128_expand_inverse_asm, 1);

// Expand AES-256's key directly into its fifteen FIPS 197 round keys.
// SAFETY: requires the AES and NEON extensions. Only x2 and v0-v7 are clobbered.
macro_rules! aes256_expand_kernel {
    ($name:ident, $inverse:literal) => {
        #[unsafe(naked)]
        unsafe extern "C" fn $name(
            key: &[u8; 32],
            out: &mut core::mem::MaybeUninit<[RoundKey; 15]>,
        ) {
            core::arch::naked_asm!(
                ".arch_extension aes",
                "ldr q0, [x0]",
                "ldr q6, [x0, #16]",
                "movz w2, #0x0e0d",
                "movk w2, #0x0c0f, lsl #16",
                "dup v1.4s, w2",
                "movi v2.2d, #0",
                aes_store_pair!("0", "6", "0", "16"),
                ".set .Lrk, 32",
                ".irp rc,1,2,4,8,16,32",
                "tbl v3.16b, {{v6.16b}}, v1.16b",
                "movz w2, #\\rc",
                "ext v4.16b, v2.16b, v0.16b, #12",
                "dup v5.4s, w2",
                "aese v3.16b, v2.16b",
                "eor v0.16b, v0.16b, v4.16b",
                "ext v4.16b, v2.16b, v0.16b, #8",
                "eor v0.16b, v0.16b, v5.16b",
                "eor v0.16b, v0.16b, v4.16b",
                "eor v0.16b, v0.16b, v3.16b",
                "dup v5.4s, v0.s[3]",
                "aese v5.16b, v2.16b",
                "ext v4.16b, v2.16b, v6.16b, #12",
                "eor v6.16b, v6.16b, v4.16b",
                "ext v4.16b, v2.16b, v6.16b, #8",
                "eor v6.16b, v6.16b, v4.16b",
                "eor v6.16b, v6.16b, v5.16b",
                aes_store_pair!("0", "6", ".Lrk", "(.Lrk + 16)"),
                ".set .Lrk, .Lrk + 32",
                ".endr",
                "tbl v3.16b, {{v6.16b}}, v1.16b",
                "movz w2, #64",
                "ext v4.16b, v2.16b, v0.16b, #12",
                "dup v5.4s, w2",
                "aese v3.16b, v2.16b",
                "eor v0.16b, v0.16b, v4.16b",
                "ext v4.16b, v2.16b, v0.16b, #8",
                "eor v0.16b, v0.16b, v5.16b",
                "eor v0.16b, v0.16b, v4.16b",
                "eor v0.16b, v0.16b, v3.16b",
                aes_store_key!("0", ".Lrk"),
                "ret",
                last = const 14,
                inverse = const $inverse,
            );
        }
    };
}

aes256_expand_kernel!(aes256_expand_asm, 0);
aes256_expand_kernel!(aes256_expand_inverse_asm, 1);

// Expand six words per step. v0 holds four words and the low half of v6
// holds two. ZIP1 and EXT pack each pair of steps into three round keys.
// SAFETY: requires the AES and NEON extensions. Only x2 and v0-v7 are clobbered.
macro_rules! aes192_expand_kernel {
    ($name:ident, $inverse:literal) => {
        #[unsafe(naked)]
        unsafe extern "C" fn $name(
            key: &[u8; 24],
            out: &mut core::mem::MaybeUninit<[RoundKey; 13]>,
        ) {
            core::arch::naked_asm!(
                ".arch_extension aes",
                "ldr q0, [x0]",
                "movi v6.2d, #0",
                "ldr x2, [x0, #16]",
                "ins v6.d[0], x2",
                "movz w2, #0x0605",
                "movk w2, #0x0407, lsl #16",
                "dup v1.4s, w2",
                "movi v2.2d, #0",
                aes_store_key!("0", "0"),
                ".macro aes192_step rc, first, second=0",
                "tbl v3.16b, {{v6.16b}}, v1.16b",
                "movz w2, #\\rc",
                "ext v4.16b, v2.16b, v0.16b, #12",
                "dup v5.4s, w2",
                "aese v3.16b, v2.16b",
                "eor v0.16b, v0.16b, v4.16b",
                "ext v4.16b, v2.16b, v0.16b, #8",
                "eor v0.16b, v0.16b, v5.16b",
                "eor v0.16b, v0.16b, v4.16b",
                "eor v0.16b, v0.16b, v3.16b",
                ".if \\second",
                "zip1 v7.2d, v6.2d, v0.2d",
                aes_store_key!("7", "\\first"),
                ".else",
                aes_store_key!("0", "\\first"),
                ".endif",
                ".if \\rc != 128",
                "dup v5.4s, v0.s[3]",
                "ext v4.16b, v2.16b, v6.16b, #12",
                "eor v6.16b, v6.16b, v4.16b",
                "eor v6.16b, v6.16b, v5.16b",
                ".if \\second",
                "ext v7.16b, v0.16b, v6.16b, #8",
                aes_store_key!("7", "\\second"),
                ".endif",
                ".endif",
                ".endm",
                "aes192_step 1, 16, 32",
                "aes192_step 2, 48",
                "aes192_step 4, 64, 80",
                "aes192_step 8, 96",
                "aes192_step 16, 112, 128",
                "aes192_step 32, 144",
                "aes192_step 64, 160, 176",
                "aes192_step 128, 192",
                ".purgem aes192_step",
                "ret",
                last = const 12,
                inverse = const $inverse,
            );
        }
    };
}

aes192_expand_kernel!(aes192_expand_asm, 0);
aes192_expand_kernel!(aes192_expand_inverse_asm, 1);

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::aes_ctr;

    #[test]
    fn key_len() {
        for key in [&[0u8; 16][..], &[0u8; 24], &[0u8; 32]] {
            assert_eq!(AesKey::new(key).key_len(), key.len());
            assert_eq!(AesKey::Vpaes(VpaesKey::new(key)).key_len(), key.len());
        }
    }

    // these test vectors from FIPS-197 appendices A.1 - A.3.

    #[test]
    fn test_key_expansion_128() {
        let Some(token) = HaveCryptoExt::check() else {
            return;
        };
        let context = AesKey128::new(
            &[
                0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6, 0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf,
                0x4f, 0x3c,
            ],
            token,
        );

        let expected = [
            0x2b7e1516_28aed2a6_abf71588_09cf4f3c,
            0xa0fafe17_88542cb1_23a33939_2a6c7605,
            0xf2c295f2_7a96b943_5935807a_7359f67f,
            0x3d80477d_4716fe3e_1e237e44_6d7a883b,
            0xef44a541_a8525b7f_b671253b_db0bad00,
            0xd4d1c6f8_7c839d87_caf2b8bc_11f915bc,
            0x6d88a37a_110b3efd_dbf98641_ca0093fd,
            0x4e54f70e_5f5fc9f3_84a64fb2_4ea6dc4f,
            0xead27321_b58dbad2_312bf560_7f8d292f,
            0xac7766f3_19fadc21_28d12941_575c006e,
            0xd014f9a8_c9ee2589_e13f0cc8_b6630ca6,
        ];

        for (i, expect) in expected.into_iter().enumerate() {
            assert_eq!(u128::from_be_bytes(context.round_keys[i]), expect);
        }
    }

    #[test]
    fn test_key_expansion_256() {
        let Some(token) = HaveCryptoExt::check() else {
            return;
        };
        let context = AesKey256::new(
            &[
                0x60, 0x3d, 0xeb, 0x10, 0x15, 0xca, 0x71, 0xbe, 0x2b, 0x73, 0xae, 0xf0, 0x85, 0x7d,
                0x77, 0x81, 0x1f, 0x35, 0x2c, 0x07, 0x3b, 0x61, 0x08, 0xd7, 0x2d, 0x98, 0x10, 0xa3,
                0x09, 0x14, 0xdf, 0xf4,
            ],
            token,
        );

        let expected = [
            0x603deb10_15ca71be_2b73aef0_857d7781,
            0x1f352c07_3b6108d7_2d9810a3_0914dff4,
            0x9ba35411_8e6925af_a51a8b5f_2067fcde,
            0xa8b09c1a_93d194cd_be49846e_b75d5b9a,
            0xd59aecb8_5bf3c917_fee94248_de8ebe96,
            0xb5a9328a_2678a647_98312229_2f6c79b3,
            0x812c81ad_dadf48ba_24360af2_fab8b464,
            0x98c5bfc9_bebd198e_268c3ba7_09e04214,
            0x68007bac_b2df3316_96e939e4_6c518d80,
            0xc814e204_76a9fb8a_5025c02d_59c58239,
            0xde136967_6ccc5a71_fa256395_9674ee15,
            0x5886ca5d_2e2f31d7_7e0af1fa_27cf73c3,
            0x749c47ab_18501dda_e2757e4f_7401905a,
            0xcafaaae3_e4d59b34_9adf6ace_bd10190d,
            0xfe4890d1_e6188d0b_046df344_706c631e,
        ];

        for (i, expect) in expected.into_iter().enumerate() {
            assert_eq!(u128::from_be_bytes(context.round_keys[i]), expect);
        }
    }

    // FIPS-197 appendix A.2.
    #[test]
    fn test_key_expansion_192() {
        let Some(token) = HaveCryptoExt::check() else {
            return;
        };
        let context = AesKey192::new(
            &[
                0x8e, 0x73, 0xb0, 0xf7, 0xda, 0x0e, 0x64, 0x52, 0xc8, 0x10, 0xf3, 0x2b, 0x80, 0x90,
                0x79, 0xe5, 0x62, 0xf8, 0xea, 0xd2, 0x52, 0x2c, 0x6b, 0x7b,
            ],
            token,
        );

        let expected = [
            0x8e73b0f7_da0e6452_c810f32b_809079e5,
            0x62f8ead2_522c6b7b_fe0c91f7_2402f5a5,
            0xec12068e_6c827f6b_0e7a95b9_5c56fec2,
            0x4db7b4bd_69b54118_85a74796_e92538fd,
            0xe75fad44_bb095386_485af057_21efb14f,
            0xa448f6d9_4d6dce24_aa326360_113b30e6,
            0xa25e7ed5_83b1cf9a_27f93943_6a94f767,
            0xc0a69407_d19da4e1_ec1786eb_6fa64971,
            0x485f7032_22cb8755_e26d1352_33f0b7b3,
            0x40beeb28_2f18a259_6747d26b_458c553e,
            0xa7e1466c_9411f1df_821f750a_ad07d753,
            0xca400538_8fcc5006_282d166a_bc3ce7b5,
            0xe98ba06f_448c773c_8ecc7204_01002202,
        ];

        for (i, expect) in expected.into_iter().enumerate() {
            assert_eq!(u128::from_be_bytes(context.round_keys[i]), expect);
        }
    }

    #[test]
    fn test_block_128() {
        let context = AesKey::new(&[
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
            0x0e, 0x0f,
        ]);
        let block = [
            0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd,
            0xee, 0xff,
        ];
        assert_eq!(
            context.encrypt_block(&block),
            [
                0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4,
                0xc5, 0x5a
            ]
        );
    }

    #[test]
    fn test_block_256() {
        let context = AesKey::new(&[
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
            0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b,
            0x1c, 0x1d, 0x1e, 0x1f,
        ]);
        let block = [
            0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd,
            0xee, 0xff,
        ];
        assert_eq!(
            context.encrypt_block(&block),
            [
                0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf, 0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49,
                0x60, 0x89
            ]
        );
    }

    // Every other test sees only the path the CPU picks, so the AES
    // instructions are checked against vpaes here: each key size, single
    // blocks, and counter mode across the 32-bit counter's wrap.
    #[test]
    fn hw_matches_vpaes() {
        if HaveCryptoExt::check().is_none() {
            return;
        }
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let hw = AesKey::new(&key);
            assert!(matches!(hw, AesKey::Hw(_)));
            let vpaes = AesKey::Vpaes(VpaesKey::new(&key));

            let block: [u8; 16] = bytes(16, seed).try_into().unwrap();
            assert_eq!(
                vpaes.encrypt_block(&block),
                hw.encrypt_block(&block),
                "{key_len}-byte key block"
            );

            let nonce = bytes(12, seed).try_into().unwrap();
            for counter in [0, 1, u32::MAX - 3, u32::MAX] {
                for len in [1, 15, 16, 17, 127, 128, 129, 300] {
                    let mut want = bytes(len, counter);
                    let mut got = want.clone();
                    aes_ctr::apply(&hw, &nonce, counter, &mut want);
                    aes_ctr::apply(&vpaes, &nonce, counter, &mut got);
                    assert_eq!(
                        got, want,
                        "{key_len}-byte key, counter {counter}, {len} bytes"
                    );
                }
            }
        }
    }

    // Each decryption path the CPU offers must invert encryption, which the
    // tests above hold to AES on every path.
    #[test]
    fn every_path_decrypts() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let enc = AesKey::new(&key);
            let mut paths = vec![AesDecKey::Vpaes(VpaesDecKey::new(&key))];
            if HaveCryptoExt::check().is_some() {
                let hw = AesDecKey::new(&key);
                assert!(matches!(hw, AesDecKey::Hw(_)));
                paths.push(hw);
            }
            for block_seed in 0..4 {
                let block: [u8; 16] = bytes(16, block_seed).try_into().unwrap();
                let ct = enc.encrypt_block(&block);
                for (i, dec) in paths.iter().enumerate() {
                    let mut pt = ct;
                    dec.decrypt_block(&mut pt);
                    assert_eq!(
                        pt, block,
                        "{key_len}-byte key, path {i}, block {block_seed}"
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod test;
