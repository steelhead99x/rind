// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//
//! Refs.
//! - <https://www.intel.com/content/dam/www/public/us/en/documents/software-support/enabling-high-performance-gcm.pdf>
//! - <https://www.intel.com/content/dam/develop/external/us/en/documents/clmul-wp-rev-2-02-2014-04-20.pdf>
//! - <https://patchwork.kernel.org/project/linux-crypto/patch/20240527075626.142576-3-ebiggers@kernel.org/>
//! - <https://github.com/google/boringssl/blob/d5440dd2c2c500ac2d3bba4afec47a054b4d99ae/crypto/fipsmodule/aes/asm/aes-gcm-avx512-x86_64.pl>
//!
//! The latter two especially, as we're using the arithmetic from those.

use core::arch::x86_64::*;
use core::mem;

use super::aes::{load_stored, store};
use super::aes_gcm_avx::AvxKernel;
use super::aes_gcm_vaes::VaesKernel;
use super::cpu::{
    HaveAesHardware, HaveAvx512ForAesGcm, HaveAvxMovbeForAesGcm, HaveSsse3, HaveVaesAvx2ForAesGcm,
};
use super::ghash_nohw::NohwTable;
use super::ghash_ssse3_x86_64::Ssse3Table;
use crate::low;

// Keep all-zero valid when drop wipes the whole enum.
#[repr(u8)]
#[derive(Clone)]
pub(crate) enum GhashTable {
    Clmul(ClmulTable),
    /// VAES without AVX-512: Vale's AES-GCM or the PCLMULQDQ path for short
    /// messages, and BoringSSL's 256-bit kernel for long ones, whose table
    /// the PCLMULQDQ path reads as it is.
    VaesAvx2(VaesKernel, AvxKernel),
    /// AVX and MOVBE without VAES: Vale's AES-GCM, and the PCLMULQDQ path
    /// for an AAD or message of 2^32 bytes or more, beyond Vale's proof.
    Avx(ClmulTable, AvxKernel),
    Avx512(GhashTableAvx512),
    /// SSSE3's, which the table picks when the CPU lacks AES-NI or
    /// PCLMULQDQ.
    Ssse3(Ssse3Table),
    /// Integer code's, which the table picks when the CPU also lacks SSSE3.
    Nohw(NohwTable),
}

impl GhashTable {
    pub(crate) fn new(h: u128) -> Self {
        let Some(hw) = HaveAesHardware::check() else {
            return match HaveSsse3::check() {
                Some(token) => Self::Ssse3(Ssse3Table::new(&h.to_be_bytes(), token)),
                None => Self::Nohw(NohwTable::new(&h.to_be_bytes())),
            };
        };
        if let Some(token) = HaveAvx512ForAesGcm::check() {
            return Self::Avx512(GhashTableAvx512::new(h, token));
        }
        if let Some(token) = HaveVaesAvx2ForAesGcm::check() {
            let vaes = VaesKernel::avx2(h, token);
            let vale = AvxKernel::new(vaes.low_powers(), h, token.avx_movbe());
            return Self::VaesAvx2(vaes, vale);
        }
        if let Some(token) = HaveAvxMovbeForAesGcm::check() {
            let table = ClmulTable::new(h, hw);
            let kernel = AvxKernel::new(table.clmul(), h, token);
            return Self::Avx(table, kernel);
        }

        Self::Clmul(ClmulTable::new(h, hw))
    }

    /// The powers the PCLMULQDQ path multiplies by, on every CPU with
    /// PCLMULQDQ.
    pub(crate) fn clmul(&self) -> Option<Clmul<'_>> {
        match self {
            Self::Clmul(table) | Self::Avx(table, _) => Some(table.clmul()),
            Self::VaesAvx2(vaes, _) | Self::Avx512(GhashTableAvx512 { vaes, .. }) => {
                Some(vaes.low_powers())
            }
            Self::Ssse3(_) | Self::Nohw(_) => None,
        }
    }
}

impl Drop for GhashTable {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: all-zero is the `Clmul` variant, at tag zero, of all-zero powers.
unsafe impl low::generic::zeroise::Zeroable for GhashTable {}

/// Powers of a GHASH key for PCLMULQDQ, on a CPU without VAES. Only a
/// `HaveAesHardware` token builds one.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct ClmulTable {
    /// H^8 down to H^1, as [`Clmul`] views them.
    powers: [[u8; 16]; 8],
}

impl ClmulTable {
    pub(crate) fn new(h: u128, _: HaveAesHardware) -> Self {
        let mut powers = [[0; 16]; 8];
        powers[7] = shift_key(h).to_le_bytes();
        // SAFETY: the token proves the CPU has PCLMULQDQ.
        unsafe { key_powers(&mut powers) };
        Self { powers }
    }

    pub(crate) fn clmul(&self) -> Clmul<'_> {
        Clmul(&self.powers)
    }
}

/// `h` over x, its bits in GHASH's order, as the multiplies take the key's
/// powers: they give the product of their operands times x.
fn shift_key(h: u128) -> u128 {
    // All ones if `h` holds x^0, else zero.
    let carry = low::ct::opaque(0u64.wrapping_sub((h >> 127) as u64));
    let carry = (u128::from(carry) << 64) | u128::from(carry);
    (h << 1) ^ (carry & GF128_X_INVERSE)
}

/// Powers of a GHASH key, H^8 down to H^1, which the PCLMULQDQ path
/// multiplies by: a view of a [`ClmulTable`], or of the table a VAES kernel
/// already holds, so it is not copied. Both tables require CPU tokens,
/// so a `Clmul` proves the CPU has PCLMULQDQ and SSSE3.
#[derive(Clone, Copy)]
pub(crate) struct Clmul<'a>(&'a [[u8; 16]; 8]);

impl<'a> Clmul<'a> {
    /// Both VAES widths require PCLMULQDQ and SSSE3.
    pub(crate) fn new(powers: &'a [[u8; 16]; 8], _: &VaesKernel) -> Self {
        Self(powers)
    }

    /// The GHASH key powers in the layout Vale's AES-GCM reads, for the
    /// GHASH key `h` these are powers of.
    pub(crate) fn vale_hkeys(self, h: u128) -> [[u8; 16]; 8] {
        let [.., h6, h5, h4, h3, h2, h1] = *self.0;
        [h1, h2, h.to_le_bytes(), h3, h4, [0; 16], h5, h6]
    }

    /// Folds `blocks` into the state `xi`, in GCM's byte order.
    #[inline]
    pub(super) fn ghash(self, xi: &mut [u8; 16], blocks: &[[u8; 16]]) {
        if !blocks.is_empty() {
            // SAFETY: a `Clmul` proves the CPU has PCLMULQDQ and SSSE3,
            // and the check above excludes empty inputs.
            unsafe { hash_blocks(xi, self.0, blocks) };
        }
    }
}

/// Fills a key's table, H^8 down to H, from the H in its last row.
///
/// It multiplies as a tree, so the longest chain of dependent multiplies is
/// three rather than seven, and keeps the powers it reuses in registers.
#[target_feature(enable = "pclmulqdq")]
#[inline(never)]
fn key_powers(powers: &mut [[u8; 16]; 8]) {
    // SAFETY: the target feature is enabled. The block reads and writes only
    // the 128 bytes of `powers`. It leaves xmm10 to xmm15 alone, but its
    // proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            // xmm1 is the reduction's constant, and xmm0 is H. Rust may have just
            // stored H as two words, which one 16-byte load would wait for.
            "movabs rax, 0xc200000000000000",
            "movq xmm1, rax",
            "mov rax, [rdi + 112]",
            "movq xmm0, rax",
            "mov rax, [rdi + 120]",
            "movq xmm2, rax",
            "punpcklqdq xmm0, xmm2",
            // H^2
            "movdqa xmm3, xmm0",
            "pclmulqdq xmm3, xmm0, 0x00",
            "movdqa xmm5, xmm0",
            "pclmulqdq xmm5, xmm0, 0x11",
            "pshufd xmm4, xmm0, 0x4e",
            "pxor xmm4, xmm0",
            "pshufd xmm6, xmm0, 0x4e",
            "pxor xmm6, xmm0",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 96], xmm2",
            "movdqa xmm7, xmm2",
            // H^3
            "movdqa xmm3, xmm7",
            "pclmulqdq xmm3, xmm0, 0x00",
            "movdqa xmm5, xmm7",
            "pclmulqdq xmm5, xmm0, 0x11",
            "pshufd xmm4, xmm7, 0x4e",
            "pxor xmm4, xmm7",
            "pshufd xmm6, xmm0, 0x4e",
            "pxor xmm6, xmm0",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 80], xmm2",
            "movdqa xmm8, xmm2",
            // H^4
            "movdqa xmm3, xmm7",
            "pclmulqdq xmm3, xmm7, 0x00",
            "movdqa xmm5, xmm7",
            "pclmulqdq xmm5, xmm7, 0x11",
            "pshufd xmm4, xmm7, 0x4e",
            "pxor xmm4, xmm7",
            "pshufd xmm6, xmm7, 0x4e",
            "pxor xmm6, xmm7",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 64], xmm2",
            "movdqa xmm9, xmm2",
            // H^5
            "movdqa xmm3, xmm9",
            "pclmulqdq xmm3, xmm0, 0x00",
            "movdqa xmm5, xmm9",
            "pclmulqdq xmm5, xmm0, 0x11",
            "pshufd xmm4, xmm9, 0x4e",
            "pxor xmm4, xmm9",
            "pshufd xmm6, xmm0, 0x4e",
            "pxor xmm6, xmm0",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 48], xmm2",
            // H^6
            "movdqa xmm3, xmm9",
            "pclmulqdq xmm3, xmm7, 0x00",
            "movdqa xmm5, xmm9",
            "pclmulqdq xmm5, xmm7, 0x11",
            "pshufd xmm4, xmm9, 0x4e",
            "pxor xmm4, xmm9",
            "pshufd xmm6, xmm7, 0x4e",
            "pxor xmm6, xmm7",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 32], xmm2",
            // H^7
            "movdqa xmm3, xmm9",
            "pclmulqdq xmm3, xmm8, 0x00",
            "movdqa xmm5, xmm9",
            "pclmulqdq xmm5, xmm8, 0x11",
            "pshufd xmm4, xmm9, 0x4e",
            "pxor xmm4, xmm9",
            "pshufd xmm6, xmm8, 0x4e",
            "pxor xmm6, xmm8",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi + 16], xmm2",
            // H^8
            "movdqa xmm3, xmm9",
            "pclmulqdq xmm3, xmm9, 0x00",
            "movdqa xmm5, xmm9",
            "pclmulqdq xmm5, xmm9, 0x11",
            "pshufd xmm4, xmm9, 0x4e",
            "pxor xmm4, xmm9",
            "pshufd xmm6, xmm9, 0x4e",
            "pxor xmm6, xmm9",
            "pclmulqdq xmm4, xmm6, 0x00",
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "movdqu [rdi], xmm2",
            in("rdi") powers.as_mut_ptr(),
            out("rax") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// Folds one or more `blocks` into the state `xi`, for a table of the key's
/// powers.
///
/// It takes up to eight blocks at a time: block `i` of `n` is multiplied by
/// H^(n-i), so their sum needs one reduction rather than one per block.
///
/// # Safety
///
/// The CPU must support PCLMULQDQ and SSSE3, and `blocks` must be nonempty.
/// The assembly loads the first block before testing the count.
#[target_feature(enable = "pclmulqdq,ssse3")]
#[inline(never)]
unsafe fn hash_blocks(xi: &mut [u8; 16], powers: &[[u8; 16]; 8], blocks: &[[u8; 16]]) {
    // SAFETY: the target features are enabled. The block reads and writes the
    // 16 bytes of `xi`, and reads the 128 of `powers` and the
    // `16 * blocks.len()` of `blocks`, which is not empty. It leaves xmm9 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            // xmm0 reverses bytes, xmm1 is the reduction's constant, and xmm2
            // the state.
            "movabs rax, 0x08090a0b0c0d0e0f",
            "movq xmm0, rax",
            "movabs rax, 0x0001020304050607",
            "movq xmm1, rax",
            "punpcklqdq xmm0, xmm1",
            "movabs rax, 0xc200000000000000",
            "movq xmm1, rax",
            "movdqu xmm2, [rdi]",
            "pshufb xmm2, xmm0",
            "2:",
            // The next rax blocks, at most eight, and the power for the first.
            "mov eax, 8",
            "cmp rcx, 8",
            "cmovb rax, rcx",
            "sub rcx, rax",
            "mov r9, rax",
            "shl r9, 4",
            "lea r8, [rsi + 128]",
            "sub r8, r9",
            // The low, middle and high thirds of the sum.
            "pxor xmm3, xmm3",
            "pxor xmm4, xmm4",
            "pxor xmm5, xmm5",
            "movdqu xmm6, [rdx]",
            "pshufb xmm6, xmm0",
            "pxor xmm6, xmm2",
            "movdqu xmm7, [r8]",
            "movdqa xmm8, xmm6",
            "pclmulqdq xmm8, xmm7, 0x00",
            "pxor xmm3, xmm8",
            "movdqa xmm8, xmm6",
            "pclmulqdq xmm8, xmm7, 0x11",
            "pxor xmm5, xmm8",
            "pshufd xmm8, xmm6, 0x4e",
            "pxor xmm8, xmm6",
            "pshufd xmm6, xmm7, 0x4e",
            "pxor xmm6, xmm7",
            "pclmulqdq xmm8, xmm6, 0x00",
            "pxor xmm4, xmm8",
            "add rdx, 16",
            "add r8, 16",
            "sub rax, 1",
            "jz 4f",
            "3:",
            "movdqu xmm6, [rdx]",
            "pshufb xmm6, xmm0",
            "movdqu xmm7, [r8]",
            "movdqa xmm8, xmm6",
            "pclmulqdq xmm8, xmm7, 0x00",
            "pxor xmm3, xmm8",
            "movdqa xmm8, xmm6",
            "pclmulqdq xmm8, xmm7, 0x11",
            "pxor xmm5, xmm8",
            "pshufd xmm8, xmm6, 0x4e",
            "pxor xmm8, xmm6",
            "pshufd xmm6, xmm7, 0x4e",
            "pxor xmm6, xmm7",
            "pclmulqdq xmm8, xmm6, 0x00",
            "pxor xmm4, xmm8",
            "add rdx, 16",
            "add r8, 16",
            "sub rax, 1",
            "jnz 3b",
            "4:",
            // Reduce the sum to the state.
            "pxor xmm4, xmm3",
            "pxor xmm4, xmm5",
            "pshufd xmm2, xmm3, 0x4e",
            "pclmulqdq xmm3, xmm1, 0x00",
            "pxor xmm4, xmm2",
            "pxor xmm4, xmm3",
            "pshufd xmm2, xmm4, 0x4e",
            "pclmulqdq xmm4, xmm1, 0x00",
            "pxor xmm2, xmm5",
            "pxor xmm2, xmm4",
            "test rcx, rcx",
            "jnz 2b",
            "pshufb xmm2, xmm0",
            "movdqu [rdi], xmm2",
            in("rdi") xi.as_mut_ptr(),
            in("rsi") powers.as_ptr(),
            inout("rdx") blocks.as_ptr() => _,
            inout("rcx") blocks.len() => _,
            out("rax") _,
            out("r8") _,
            out("r9") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

#[derive(Clone)]
pub(crate) struct GhashTableAvx512 {
    /// rind's copies of BoringSSL's 512-bit kernels, for long messages, whose
    /// table also holds the powers the 512-bit multiplies here take, and the
    /// PCLMULQDQ path's, for inputs too short to fill the 512-bit vectors.
    pub(crate) vaes: VaesKernel,
    /// Runs the VAES kernels from 256 bytes rather than 2 KB.
    pub(super) zen5: bool,
    pub(crate) token: HaveAvx512ForAesGcm,
}

impl GhashTableAvx512 {
    pub(crate) fn new(h: u128, token: HaveAvx512ForAesGcm) -> Self {
        Self {
            vaes: VaesKernel::avx512(h, token),
            zen5: token.is_zen5(),
            token,
        }
    }

    /// H^16, H^15, ... H^1: descending, so a tail of `n` blocks multiplies
    /// by the last `n`.
    fn powers(&self) -> &[__m512i; 4] {
        // SAFETY: 16 `__m128i` are four `__m512i`, the table is 64-byte
        // aligned as `__m512i` needs, and any bits are a valid `__m512i`.
        unsafe { &*core::ptr::from_ref(self.vaes.powers()).cast() }
    }

    /// Folds groups of 16 blocks into the state `xi`, in GCM's byte order.
    #[target_feature(enable = "vpclmulqdq,avx512bw,avx512f,avx512vl")]
    fn by16(&self, xi: &mut [u8; 16], groups: &[[[u8; 16]; 16]]) {
        let bswap_mask = _mm512_broadcast_i32x4(BYTESWAP);
        let mut current = _mm_shuffle_epi8(load_stored(xi), BYTESWAP);

        for group in groups {
            let group = group.as_flattened();
            // SAFETY: `group` is 256 readable bytes
            let (m0123, m4567, m89ab, mcdef) = unsafe {
                (
                    _mm512_loadu_epi8(group.as_ptr().add(0).cast()),
                    _mm512_loadu_epi8(group.as_ptr().add(64).cast()),
                    _mm512_loadu_epi8(group.as_ptr().add(128).cast()),
                    _mm512_loadu_epi8(group.as_ptr().add(192).cast()),
                )
            };

            let m0123 = _mm512_shuffle_epi8(m0123, bswap_mask);
            let m4567 = _mm512_shuffle_epi8(m4567, bswap_mask);
            let m89ab = _mm512_shuffle_epi8(m89ab, bswap_mask);
            let mcdef = _mm512_shuffle_epi8(mcdef, bswap_mask);

            let c0___ = _mm512_inserti32x4::<0>(_mm512_setzero_si512(), current);
            let m0123 = _mm512_xor_epi64(m0123, c0___);

            current = _mul16(self, m0123, m4567, m89ab, mcdef);
        }

        *xi = store(_mm_shuffle_epi8(current, BYTESWAP));
    }
}

pub(crate) struct Ghash<'a> {
    pub(crate) table: &'a GhashTable,
    /// The state, in GCM's byte order.
    pub(crate) current: [u8; 16],
}

impl<'a> Ghash<'a> {
    pub(crate) fn new(table: &'a GhashTable) -> Self {
        Self {
            table,
            current: [0; 16],
        }
    }

    /// Input `bytes` to the computation.
    ///
    /// `bytes` is zero-padded, if required.
    pub(crate) fn add(&mut self, bytes: &[u8]) {
        let (blocks, tail) = bytes.as_chunks::<16>();
        self.add_blocks(blocks);
        if !tail.is_empty() {
            self.add_blocks(&[load_partial(tail)]);
        }
    }

    /// Inputs GCM's last block: the bit lengths of the AAD and the message.
    pub(crate) fn add_lengths(&mut self, aad_len: usize, msg_len: usize) {
        let block = ((aad_len as u128 * 8) << 64) | (msg_len as u128 * 8);
        self.add_blocks(&[block.to_be_bytes()]);
    }

    /// The tag: the hash XORed with `mask`.
    pub(crate) fn tag(self, mask: &[u8; 16]) -> [u8; 16] {
        (u128::from_le_bytes(self.current) ^ u128::from_le_bytes(*mask)).to_le_bytes()
    }

    fn add_blocks(&mut self, blocks: &[[u8; 16]]) {
        let clmul = match self.table {
            GhashTable::Clmul(table) | GhashTable::Avx(table, _) => table.clmul(),
            GhashTable::VaesAvx2(vaes, _) => vaes.low_powers(),
            GhashTable::Avx512(avx512) => {
                let (groups, rest) = blocks.as_chunks::<16>();
                if !groups.is_empty() {
                    // SAFETY: `avx512.token` proves the features were
                    // dynamically checked.
                    unsafe { avx512.by16(&mut self.current, groups) };
                }
                return avx512.vaes.low_powers().ghash(&mut self.current, rest);
            }
            GhashTable::Ssse3(table) => return table.ghash(&mut self.current, blocks),
            GhashTable::Nohw(table) => return table.ghash(&mut self.current, blocks),
        };
        clmul.ghash(&mut self.current, blocks);
    }
}

#[inline]
#[target_feature(enable = "vpclmulqdq,avx512f,avx512vl")]
pub(crate) fn _mul16(
    table: &GhashTableAvx512,
    x0123: __m512i,
    x4567: __m512i,
    x89ab: __m512i,
    xcdef: __m512i,
) -> __m128i {
    let powers = table.powers();
    let gfpoly = _mm512_broadcast_i32x4(GF128_POLY_LO);

    let lo0 = _mm512_clmulepi64_epi128(x0123, powers[0], 0x00);
    let lo1 = _mm512_clmulepi64_epi128(x4567, powers[1], 0x00);
    let lo2 = _mm512_clmulepi64_epi128(x89ab, powers[2], 0x00);

    let lo01 = _mm512_xor_epi32(lo0, lo1);
    let lo3 = _mm512_clmulepi64_epi128(xcdef, powers[3], 0x00);
    let lo = _mm512_ternarylogic_epi64(lo2, lo3, lo01, TERNARY_XOR);
    let mi0 = _mm512_clmulepi64_epi128(x0123, powers[0], 0x01);

    let mi1 = _mm512_clmulepi64_epi128(x4567, powers[1], 0x01);
    let mi2 = _mm512_clmulepi64_epi128(x89ab, powers[2], 0x01);
    let mi012 = _mm512_ternarylogic_epi32(mi0, mi1, mi2, TERNARY_XOR);
    let mi3 = _mm512_clmulepi64_epi128(xcdef, powers[3], 0x01);

    let mi4 = _mm512_clmulepi64_epi128(x0123, powers[0], 0x10);
    let mi01234 = _mm512_ternarylogic_epi32(mi012, mi3, mi4, TERNARY_XOR);
    let mi5 = _mm512_clmulepi64_epi128(x4567, powers[1], 0x10);
    let mi6 = _mm512_clmulepi64_epi128(x89ab, powers[2], 0x10);

    let mi = _mm512_ternarylogic_epi64(mi01234, mi5, mi6, TERNARY_XOR);
    let lo_r = _mm512_clmulepi64_epi128(gfpoly, lo, 0x01);
    let mi7 = _mm512_clmulepi64_epi128(xcdef, powers[3], 0x10);
    let mi = _mm512_xor_epi32(mi7, mi);

    let lo_s = _mm512_shuffle_epi32(lo, 0b01_00_11_10);
    let hi0 = _mm512_clmulepi64_epi128(x0123, powers[0], 0x11);
    let hi1 = _mm512_clmulepi64_epi128(x4567, powers[1], 0x11);
    let hi2 = _mm512_clmulepi64_epi128(x89ab, powers[2], 0x11);

    let mi = _mm512_ternarylogic_epi32(lo_r, lo_s, mi, TERNARY_XOR);
    let hi3 = _mm512_clmulepi64_epi128(xcdef, powers[3], 0x11);
    let hi012 = _mm512_ternarylogic_epi32(hi0, hi1, hi2, TERNARY_XOR);
    let mi_r = _mm512_clmulepi64_epi128(gfpoly, mi, 0x01);

    let hi = _mm512_xor_epi32(hi012, hi3);
    let mi_s = _mm512_shuffle_epi32(mi, 0b01_00_11_10);
    let r = _mm512_ternarylogic_epi32(mi_r, mi_s, hi, TERNARY_XOR);

    // xor together all terms of `r`
    let a = _mm512_extracti32x4_epi32::<0>(r);
    let b = _mm512_extracti32x4_epi32::<1>(r);
    let c = _mm512_extracti32x4_epi32::<2>(r);
    let d = _mm512_extracti32x4_epi32::<3>(r);
    let ab = _mm_xor_si128(a, b);
    _mm_ternarylogic_epi32(ab, c, d, TERNARY_XOR)
}

/// Hashes a tail of `len` bytes, under 256, into `current`.
///
/// `x` holds the tail's blocks byte-reversed and zero-padded, so the vectors
/// past it are zero. Block `i` of `n` is multiplied by H^(n-i), so the sum
/// needs one reduction rather than one per block.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "len <= 256, so n <= 16 = powers.len(), 4 * j < n, and 1 <= h.len() <= 4"
)]
#[inline]
#[target_feature(enable = "vpclmulqdq,avx512f,avx512vl")]
pub(crate) fn _mul_tail(
    table: &GhashTableAvx512,
    current: __m128i,
    x: [__m512i; 4],
    len: usize,
) -> __m128i {
    // `x` holds at most 16 blocks, and the table 16 powers.
    assert!(len <= 256);
    let n = len.div_ceil(16);
    if n == 0 {
        return current;
    }

    // The powers descend to H^1, so H^n is `n` blocks before their end.
    let powers = table.vaes.powers();
    let (mut lo, mut mi, mut hi) = (
        _mm512_setzero_si512(),
        _mm512_setzero_si512(),
        _mm512_setzero_si512(),
    );
    for (j, x) in x.into_iter().enumerate().take(n.div_ceil(4)) {
        let x = match j {
            0 => _mm512_xor_epi64(x, _mm512_inserti32x4::<0>(_mm512_setzero_si512(), current)),
            _ => x,
        };
        // Up to four blocks left from here on, from H^(n-4j); slicing them
        // bounds the load by the table, whatever the arithmetic.
        let h = &powers[16 - n + 4 * j..][..(n - 4 * j).min(4)];
        // Two quadwords per block.
        let mask = u8::MAX >> (8 - 2 * h.len());
        // SAFETY: the mask covers `h`; masked-off lanes are not read.
        let h = unsafe { _mm512_maskz_loadu_epi64(mask, h.as_ptr().cast()) };
        lo = _mm512_xor_epi32(lo, _mm512_clmulepi64_epi128(x, h, 0x00));
        mi = _mm512_ternarylogic_epi32(
            mi,
            _mm512_clmulepi64_epi128(x, h, 0x01),
            _mm512_clmulepi64_epi128(x, h, 0x10),
            TERNARY_XOR,
        );
        hi = _mm512_xor_epi32(hi, _mm512_clmulepi64_epi128(x, h, 0x11));
    }

    let gfpoly = _mm512_broadcast_i32x4(GF128_POLY_LO);
    let lo_r = _mm512_clmulepi64_epi128(gfpoly, lo, 0x01);
    let lo_s = _mm512_shuffle_epi32(lo, 0b01_00_11_10);
    let mi = _mm512_ternarylogic_epi32(lo_r, lo_s, mi, TERNARY_XOR);
    let mi_r = _mm512_clmulepi64_epi128(gfpoly, mi, 0x01);
    let mi_s = _mm512_shuffle_epi32(mi, 0b01_00_11_10);
    let r = _mm512_ternarylogic_epi32(mi_r, mi_s, hi, TERNARY_XOR);

    // xor together all terms of `r`
    let a = _mm512_extracti32x4_epi32::<0>(r);
    let b = _mm512_extracti32x4_epi32::<1>(r);
    let c = _mm512_extracti32x4_epi32::<2>(r);
    let d = _mm512_extracti32x4_epi32::<3>(r);
    let ab = _mm_xor_si128(a, b);
    _mm_ternarylogic_epi32(ab, c, d, TERNARY_XOR)
}

/// Loads `bytes`, fewer than 16, zero-padded to a block.
///
/// It builds the block in registers from overlapping loads, branching on the
/// length alone. Copying to a zeroed block instead calls `memcpy`, whose
/// narrow stores then stall the block's 16-byte load, which nearly doubled a
/// short seal's time on Xeons under a partial-block AAD, such as QUIC's.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "n < 16, and each arm reads only within its n bytes and shifts by under 64"
)]
#[inline]
pub(crate) fn load_partial(bytes: &[u8]) -> [u8; 16] {
    let n = bytes.len();
    assert!(n < 16);
    let le64 = |i: usize| u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
    let le32 = |i: usize| u64::from(u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap()));
    let (lo, hi) = match n {
        // The second load ends at the last byte, overlapping the first, and
        // the shift drops what the first already holds.
        9.. => (le64(0), le64(n - 8) >> (8 * (16 - n))),
        4..=8 => (le32(0) | le32(n - 4) << (8 * (n - 4)), 0),
        1..=3 => {
            let byte = |i: usize| u64::from(bytes[i]) << (8 * i);
            (byte(0) | byte(n / 2) | byte(n - 1), 0)
        }
        0 => (0, 0),
    };
    // SAFETY: every x86_64 CPU has SSE2
    store_vector(unsafe { _mm_set_epi64x(hi as i64, lo as i64) })
}

/// `block`, written by one full-width store where the compiler would write its
/// two words apart, so the 16-byte load that reads it does not stall.
#[inline]
pub(super) fn one_store(block: [u8; 16]) -> [u8; 16] {
    let block = u128::from_le_bytes(block);
    // SAFETY: every x86_64 CPU has SSE2
    store_vector(unsafe { _mm_set_epi64x((block >> 64) as i64, block as i64) })
}

/// One full-width store, so the 16-byte loads that read it are forwarded.
#[inline]
fn store_vector(block: __m128i) -> [u8; 16] {
    let mut out = [0; 16];
    // SAFETY: SSE2 is baseline and the array contains 16 writable bytes.
    unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), block) };
    out
}

/// Stores the first `out.len()` bytes, fewer than 16, of `block`, without
/// `load_partial`'s `memcpy` either.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "n < 16, and each arm writes only within its n bytes and shifts by under 64"
)]
#[inline]
pub(crate) fn store_partial(out: &mut [u8], block: [u8; 16]) {
    let n = out.len();
    assert!(n < 16);
    let block = u128::from_le_bytes(block);
    let (lo, hi) = (block as u64, (block >> 64) as u64);
    match n {
        // Overlapping stores, as `load_partial`'s loads: the second ends at
        // the last byte and repeats what the first wrote.
        9.. => {
            out[..8].copy_from_slice(&lo.to_le_bytes());
            let last = lo >> (8 * (n - 8)) | hi << (8 * (16 - n));
            out[n - 8..].copy_from_slice(&last.to_le_bytes());
        }
        4..=8 => {
            out[..4].copy_from_slice(&(lo as u32).to_le_bytes());
            out[n - 4..].copy_from_slice(&((lo >> (8 * (n - 4))) as u32).to_le_bytes());
        }
        1..=3 => {
            out[0] = lo as u8;
            out[n / 2] = (lo >> (8 * (n / 2))) as u8;
            out[n - 1] = (lo >> (8 * (n - 1))) as u8;
        }
        0 => {}
    }
}

/// Constant for vpternlogd which is three-operand XOR.
///
/// Find `xorABC` in Table 5.2, Intel Volume 2C: Instruction Set Reference, V
/// <https://cdrdv2-public.intel.com/825761/326018-sdm-vol-2c.pdf>
const TERNARY_XOR: i32 = 0x96;

// SAFETY: sizeof(u128) == sizeof(__m128i), all bits have same meaning
const BYTESWAP: __m128i = unsafe { mem::transmute(0x00010203_04050607_08090a0b_0c0d0e0fu128) };

/// The high half of the ghash polynomial R, rotated left by one, in the top
/// qword.
///
/// R is 0xe100..00u128
// SAFETY: sizeof(u128) == sizeof(__m128i), all bits have same meaning
const GF128_POLY_LO: __m128i =
    unsafe { mem::transmute([0xc2000000_00000000_00000000_00000000u128]) };

/// 1/x in the multiplies' bit order: R rotated left by one.
const GF128_X_INVERSE: u128 = 0xc2000000_00000000_00000000_00000001;

#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {
    if HaveAesHardware::check().is_some() {
        // SAFETY: PCLMULQDQ and SSSE3 were checked above, and hash_blocks
        // receives nine blocks.
        unsafe {
            crate::low::abi::call!(unsafe key_powers, &mut [[0; 16]; 8]);
            crate::low::abi::call!(unsafe hash_blocks, &mut [0; 16], &[[0; 16]; 8], [[0; 16]; 9].as_slice());
        }
    }
}

#[cfg(test)]
#[path = "ghash_test.rs"]
mod test;
