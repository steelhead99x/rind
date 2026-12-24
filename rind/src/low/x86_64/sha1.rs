// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::arch::x86_64::*;

pub(in crate::low) fn sha1_compress_blocks_shaext(
    state: &mut [u32; 5],
    blocks: &[u8],
    _token: super::cpu::HaveSha1,
) {
    assert!(blocks.len().is_multiple_of(64));
    // SAFETY: `_token` proves the caller checked the `sha`, `ssse3`, and
    // `sse4.1` features
    unsafe { sha1(state, blocks) }
}

/// Compresses `message`, padded and closed by `length`.
///
/// The last block is padded in registers, so no load of it waits on a store
/// that cannot forward.
pub(in crate::low) fn sha1_compress_padded_shaext(
    state: &mut [u32; 5],
    message: &[u8],
    length: [u8; 8],
    _token: super::cpu::HaveSha1,
) {
    // SAFETY: `_token` proves the caller checked the `sha`, `ssse3`, and
    // `sse4.1` features
    unsafe { sha1_finish(state, message, length) }
}

/// Four rounds: `$e` gains the next message words, `$e_next` saves `$abcd`
/// to seed the following four.
macro_rules! rounds4 {
    ($abcd:ident, $e:ident, $e_next:ident, $msg:ident, $func:literal) => {
        $e = _mm_sha1nexte_epu32($e, $msg);
        $e_next = $abcd;
        $abcd = _mm_sha1rnds4_epu32::<$func>($abcd, $e);
    };
}

#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
fn sha1(state: &mut [u32; 5], blocks: &[u8]) {
    let mut abcde = load_state(state);
    let (blocks, _) = blocks.as_chunks::<64>();
    for block in blocks {
        compress_block(&mut abcde, load_block(block));
    }
    store_state(state, abcde);
}

#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
fn sha1_finish(state: &mut [u32; 5], message: &[u8], length: [u8; 8]) {
    let mut abcde = load_state(state);
    let (blocks, tail) = message.as_chunks::<64>();
    for block in blocks {
        compress_block(&mut abcde, load_block(block));
    }
    // SHA-1 and SHA-256 have identical padding. Load whole lanes directly
    // so no vector load has to wait on narrower stores of the padding.
    let padded = super::sha256::padded(tail, length);
    // SAFETY: The 16 initialized bytes fill a vector and all bit patterns are valid.
    let lane = |bytes| unsafe { core::mem::transmute::<[u8; 16], __m128i>(bytes) };
    let [low, high] = padded.end;
    let end = lane((u128::from(low) | (u128::from(high) << 64)).to_le_bytes());
    let length = lane((u128::from(padded.length) << 64).to_le_bytes());
    let zero = lane([0; 16]);
    let last = match tail.as_chunks::<16>().0 {
        [] => [end, zero, zero, length],
        [a] => [lane(*a), end, zero, length],
        [a, b] => [lane(*a), lane(*b), end, length],
        [a, b, c, ..] => [lane(*a), lane(*b), lane(*c), end],
    };
    compress_block(&mut abcde, last);
    if padded.lanes == 4 {
        compress_block(&mut abcde, [zero, zero, zero, length]);
    }
    store_state(state, abcde);
}

/// `state` as the SHA extensions hold it: ABCD with A in the top lane, and
/// E in the top lane of the other.
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
fn load_state(state: &[u32; 5]) -> (__m128i, __m128i) {
    // SAFETY: `state` is 5 32-bit words, so the first 4 are readable
    let abcd = unsafe { _mm_loadu_si128(state[0..4].as_ptr().cast()) };
    (
        _mm_shuffle_epi32(abcd, 0b00_01_10_11),
        _mm_set_epi32(state[4] as i32, 0, 0, 0),
    )
}

#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
fn store_state(state: &mut [u32; 5], (abcd, e): (__m128i, __m128i)) {
    let abcd = _mm_shuffle_epi32(abcd, 0b00_01_10_11);
    // SAFETY: `state` is 5 32-bit words, so the first 4 are writable
    unsafe { _mm_storeu_si128(state[0..4].as_mut_ptr().cast(), abcd) };
    state[4] = _mm_extract_epi32::<3>(e) as u32;
}

#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
fn load_block(block: &[u8; 64]) -> [__m128i; 4] {
    // SAFETY: `block` is 64 bytes and readable
    unsafe {
        [
            _mm_loadu_si128(block[0..].as_ptr().cast()),
            _mm_loadu_si128(block[16..].as_ptr().cast()),
            _mm_loadu_si128(block[32..].as_ptr().cast()),
            _mm_loadu_si128(block[48..].as_ptr().cast()),
        ]
    }
}

/// Compresses the block whose bytes `msg` holds into ABCD and E.
//
// The message schedule is interleaved with the rounds as in Intel's
// "Intel SHA Extensions" paper (2013): for each group `g` of four rounds,
// `sha1msg2` finishes W for group g+1, `sha1msg1` starts W for g+3, and the
// xor folds W[t-8] into W for g+2.
#[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
fn compress_block(state: &mut (__m128i, __m128i), msg: [__m128i; 4]) {
    let (abcd_prev, e0_prev) = *state;
    let (mut abcd, mut e0) = *state;
    // Reverses all 16 bytes: big-endian words, with W[0] in the top lane.
    let byte_reverse = _mm_set_epi64x(0x0001020304050607, 0x08090a0b0c0d0e0f);
    let mut msg0 = _mm_shuffle_epi8(msg[0], byte_reverse);
    let mut msg1 = _mm_shuffle_epi8(msg[1], byte_reverse);
    let mut msg2 = _mm_shuffle_epi8(msg[2], byte_reverse);
    let mut msg3 = _mm_shuffle_epi8(msg[3], byte_reverse);

    // Rounds 0-3: the first group adds `e` directly, since it is not
    // derived from a previous `abcd`.
    e0 = _mm_add_epi32(e0, msg0);
    let mut e1 = abcd;
    abcd = _mm_sha1rnds4_epu32::<0>(abcd, e0);

    // Rounds 4-7
    rounds4!(abcd, e1, e0, msg1, 0);
    msg0 = _mm_sha1msg1_epu32(msg0, msg1);

    // Rounds 8-11
    rounds4!(abcd, e0, e1, msg2, 0);
    msg1 = _mm_sha1msg1_epu32(msg1, msg2);
    msg0 = _mm_xor_si128(msg0, msg2);

    // Rounds 12-15
    msg0 = _mm_sha1msg2_epu32(msg0, msg3);
    rounds4!(abcd, e1, e0, msg3, 0);
    msg2 = _mm_sha1msg1_epu32(msg2, msg3);
    msg1 = _mm_xor_si128(msg1, msg3);

    // Rounds 16-19
    msg1 = _mm_sha1msg2_epu32(msg1, msg0);
    rounds4!(abcd, e0, e1, msg0, 0);
    msg3 = _mm_sha1msg1_epu32(msg3, msg0);
    msg2 = _mm_xor_si128(msg2, msg0);

    // Rounds 20-23
    msg2 = _mm_sha1msg2_epu32(msg2, msg1);
    rounds4!(abcd, e1, e0, msg1, 1);
    msg0 = _mm_sha1msg1_epu32(msg0, msg1);
    msg3 = _mm_xor_si128(msg3, msg1);

    // Rounds 24-27
    msg3 = _mm_sha1msg2_epu32(msg3, msg2);
    rounds4!(abcd, e0, e1, msg2, 1);
    msg1 = _mm_sha1msg1_epu32(msg1, msg2);
    msg0 = _mm_xor_si128(msg0, msg2);

    // Rounds 28-31
    msg0 = _mm_sha1msg2_epu32(msg0, msg3);
    rounds4!(abcd, e1, e0, msg3, 1);
    msg2 = _mm_sha1msg1_epu32(msg2, msg3);
    msg1 = _mm_xor_si128(msg1, msg3);

    // Rounds 32-35
    msg1 = _mm_sha1msg2_epu32(msg1, msg0);
    rounds4!(abcd, e0, e1, msg0, 1);
    msg3 = _mm_sha1msg1_epu32(msg3, msg0);
    msg2 = _mm_xor_si128(msg2, msg0);

    // Rounds 36-39
    msg2 = _mm_sha1msg2_epu32(msg2, msg1);
    rounds4!(abcd, e1, e0, msg1, 1);
    msg0 = _mm_sha1msg1_epu32(msg0, msg1);
    msg3 = _mm_xor_si128(msg3, msg1);

    // Rounds 40-43
    msg3 = _mm_sha1msg2_epu32(msg3, msg2);
    rounds4!(abcd, e0, e1, msg2, 2);
    msg1 = _mm_sha1msg1_epu32(msg1, msg2);
    msg0 = _mm_xor_si128(msg0, msg2);

    // Rounds 44-47
    msg0 = _mm_sha1msg2_epu32(msg0, msg3);
    rounds4!(abcd, e1, e0, msg3, 2);
    msg2 = _mm_sha1msg1_epu32(msg2, msg3);
    msg1 = _mm_xor_si128(msg1, msg3);

    // Rounds 48-51
    msg1 = _mm_sha1msg2_epu32(msg1, msg0);
    rounds4!(abcd, e0, e1, msg0, 2);
    msg3 = _mm_sha1msg1_epu32(msg3, msg0);
    msg2 = _mm_xor_si128(msg2, msg0);

    // Rounds 52-55
    msg2 = _mm_sha1msg2_epu32(msg2, msg1);
    rounds4!(abcd, e1, e0, msg1, 2);
    msg0 = _mm_sha1msg1_epu32(msg0, msg1);
    msg3 = _mm_xor_si128(msg3, msg1);

    // Rounds 56-59
    msg3 = _mm_sha1msg2_epu32(msg3, msg2);
    rounds4!(abcd, e0, e1, msg2, 2);
    msg1 = _mm_sha1msg1_epu32(msg1, msg2);
    msg0 = _mm_xor_si128(msg0, msg2);

    // Rounds 60-63
    msg0 = _mm_sha1msg2_epu32(msg0, msg3);
    rounds4!(abcd, e1, e0, msg3, 3);
    msg2 = _mm_sha1msg1_epu32(msg2, msg3);
    msg1 = _mm_xor_si128(msg1, msg3);

    // Rounds 64-67
    msg1 = _mm_sha1msg2_epu32(msg1, msg0);
    rounds4!(abcd, e0, e1, msg0, 3);
    msg3 = _mm_sha1msg1_epu32(msg3, msg0);
    msg2 = _mm_xor_si128(msg2, msg0);

    // Rounds 68-71
    msg2 = _mm_sha1msg2_epu32(msg2, msg1);
    rounds4!(abcd, e1, e0, msg1, 3);
    msg3 = _mm_xor_si128(msg3, msg1);

    // Rounds 72-75
    msg3 = _mm_sha1msg2_epu32(msg3, msg2);
    rounds4!(abcd, e0, e1, msg2, 3);

    // Rounds 76-79
    rounds4!(abcd, e1, e0, msg3, 3);

    e0 = _mm_sha1nexte_epu32(e0, e0_prev);
    *state = (_mm_add_epi32(abcd, abcd_prev), e0);
}

pub(in crate::low) fn sha1_compress_blocks_avx2(
    state: &mut [u32; 5],
    blocks: &[u8],
    _token: super::cpu::HaveAvx2,
) {
    assert!(blocks.len().is_multiple_of(64));
    if blocks.is_empty() {
        return;
    }
    // SAFETY: the length check proves whole readable blocks and the token proves AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha1_block_data_order_avx2(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

/// SHA-1 without the SHA extensions or AVX2 on Intel, with aws-lc's
/// `sha1_block_data_order_avx`, imported by `admin/import-aws-lc`. Like
/// SHA-256's, it rotates with `shld`, which pre-Zen AMD cores run slowly, so
/// aws-lc runs it on Intel only, and so does rind.
pub(in crate::low) fn sha1_compress_blocks_avx(
    state: &mut [u32; 5],
    blocks: &[u8],
    _token: super::cpu::HaveAvx,
) {
    assert!(blocks.len().is_multiple_of(64));
    // The routine runs its loop at least once, so zero blocks would read past
    // `blocks`.
    if blocks.is_empty() {
        return;
    }
    // SAFETY: `blocks` is `blocks.len() / 64` readable blocks, and `_token`
    // proves AVX.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha1_block_data_order_avx(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

/// SHA-1 without the SHA extensions or AVX2 on other vendors' CPUs, with
/// aws-lc's `sha1_block_data_order_ssse3`, as aws-lc runs there.
pub(in crate::low) fn sha1_compress_blocks_ssse3(
    state: &mut [u32; 5],
    blocks: &[u8],
    _token: super::cpu::HaveSsse3,
) {
    assert!(blocks.len().is_multiple_of(64));
    // As for the AVX routine.
    if blocks.is_empty() {
        return;
    }
    // SAFETY: `blocks` is `blocks.len() / 64` readable blocks, and `_token`
    // proves SSSE3.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha1_block_data_order_ssse3(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

/// SHA-1 on CPUs without SSSE3, with aws-lc's integer
/// `sha1_block_data_order_nohw`, as aws-lc runs there.
pub(in crate::low) fn sha1_compress_blocks_nohw(state: &mut [u32; 5], blocks: &[u8]) {
    assert!(blocks.len().is_multiple_of(64));
    // As for the AVX routine.
    if blocks.is_empty() {
        return;
    }
    // SAFETY: The slice holds at least one whole block.
    unsafe { compress_nohw(state, blocks) }
}

/// # Safety
///
/// `blocks` must hold at least one whole block.
unsafe fn compress_nohw(state: &mut [u32; 5], blocks: &[u8]) {
    // SAFETY: `blocks` is `blocks.len() / 64` readable blocks.
    unsafe {
        asm_call!(unsafe extern "sysv64" sha1_block_data_order_nohw(state, blocks.as_ptr(), blocks.len() / 64))
    }
}

#[repr(C, align(64))]
struct Table([u32; 40]);
static K_XX_XX: Table = Table(include!("aws_lc/sha1-x86_64.K_XX_XX.rs"));

macro_rules! routine {
    ($name:ident, $file:literal) => {
        #[unsafe(naked)]
        unsafe extern "sysv64" fn $name(state: *mut [u32; 5], data: *const u8, blocks: usize) {
            #[cfg(not(target_vendor = "apple"))]
            core::arch::naked_asm!(include_str!(concat!("aws_lc/", $file, ".linux.s")), K_XX_XX = sym K_XX_XX, options(att_syntax));
            #[cfg(target_vendor = "apple")]
            core::arch::naked_asm!(include_str!(concat!("aws_lc/", $file, ".apple.s")), K_XX_XX = sym K_XX_XX, options(att_syntax));
        }
    };
}
routine!(sha1_block_data_order_avx2, "sha1_block_data_order_avx2");
routine!(sha1_block_data_order_avx, "sha1_block_data_order_avx");
routine!(sha1_block_data_order_ssse3, "sha1_block_data_order_ssse3");
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_sha1_nohw")
)]
unsafe extern "sysv64" fn sha1_block_data_order_nohw(
    state: *mut [u32; 5],
    data: *const u8,
    blocks: usize,
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        include_str!("aws_lc/sha1_block_data_order_nohw.linux.s"),
        options(att_syntax)
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        include_str!("aws_lc/sha1_block_data_order_nohw.apple.s"),
        options(att_syntax)
    );
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::x86_64::cpu::{HaveAvx, HaveAvx2, HaveSha1, HaveSsse3};
    use crate::low::{ct, generic};

    const START: [u32; 5] = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];

    // The SHA extensions, AVX2, SSSE3, and the vendor hide all but one path from
    // every other test, so each the CPU can run is checked against the
    // portable code directly, on blocks `admin/ctgrind` keeps secret: odd and
    // even block counts, with distinct bytes in every block. That checks
    // Intel's AVX code, which only Intel CPUs without AVX2 pick, on any CPU.
    #[test]
    fn paths_match_generic() {
        let (ssse3, avx, avx2) = (HaveSsse3::check(), HaveAvx::check(), HaveAvx2::check());
        let mut blocks: Vec<u8> = (0..5 * 64u32)
            .map(|i| (i.wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect();
        ct::secret_slice(&mut blocks);
        for n in 0..=5 {
            let blocks = &blocks[..n * 64];
            let mut wanted = START;
            generic::sha1::sha1_compress_blocks(&mut wanted, blocks);
            let wanted = ct::into_public(wanted);

            let mut got = START;
            sha1_compress_blocks_nohw(&mut got, blocks);
            assert_eq!(ct::into_public(got), wanted, "nohw, {n} blocks");
            if let Some(token) = ssse3 {
                let mut got = START;
                sha1_compress_blocks_ssse3(&mut got, blocks, token);
                assert_eq!(ct::into_public(got), wanted, "ssse3, {n} blocks");
            }
            if let Some(token) = avx {
                let mut got = START;
                sha1_compress_blocks_avx(&mut got, blocks, token);
                assert_eq!(ct::into_public(got), wanted, "avx, {n} blocks");
            }
            if let Some(token) = avx2 {
                let mut got = START;
                sha1_compress_blocks_avx2(&mut got, blocks, token);
                assert_eq!(ct::into_public(got), wanted, "avx2, {n} blocks");
            }
        }
    }

    // Every length up to three blocks, so every place the padding can fall
    // after zero to two whole blocks, with bytes past the message that must
    // not count.
    #[test]
    fn padded_matches_generic() {
        let Some(token) = HaveSha1::check() else {
            return;
        };
        let bytes: Vec<u8> = (0..4 * 64u32)
            .map(|i| (i.wrapping_mul(0x9e3779b9) >> 24) as u8)
            .collect();
        let length = 0x0102030405060708u64.to_be_bytes();
        for len in 0..=3 * 64 {
            let message = &bytes[..len];
            let (blocks, rest) = crate::low::split_tail::<64, 8>(message);
            let mut wanted = START;
            generic::sha1::sha1_compress_blocks(&mut wanted, blocks);
            let mut padded = [[0u8; 64]; 2];
            let padded = crate::low::pad(rest, length, &mut padded);
            generic::sha1::sha1_compress_blocks(&mut wanted, padded);
            let mut got = START;
            sha1_compress_padded_shaext(&mut got, message, length, token);
            assert_eq!(got, wanted, "{len} bytes");
        }
    }
}
