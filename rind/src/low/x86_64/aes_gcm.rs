// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//
//! Ref. <https://www.intel.com/content/dam/www/public/us/en/documents/white-papers/communications-ia-cryptographic-paper.pdf>

use core::arch::x86_64::*;
use core::mem;

use super::aes::{AesKey, HwKey, load_stored, store};
use super::aes_ctr;
use super::aes_gcm_avx::AvxKernel;
use super::aes_gcm_vaes::VaesKernel;
use super::cpu::HaveAvx512ForAesGcm;
use super::ghash::{self, Clmul, Ghash, GhashTable, GhashTableAvx512};
use crate::low::ct_equal;

/// Encrypts `cipher_inout` in place under `nonce`, and returns its tag.
pub(crate) fn seal(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    if let Some((hw_key, kernel)) = vale::<true>(key, table, aad, cipher_inout) {
        return kernel.seal(hw_key, nonce, aad, cipher_inout);
    }
    tagged::<true>(key, table, nonce, aad, cipher_inout)
}

/// Decrypts `cipher_inout` in place under `nonce`, and returns whether `tag`
/// is its tag, a secret.
pub(crate) fn open(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    aad: &[u8],
    cipher_inout: &mut [u8],
    tag: &[u8; 16],
) -> bool {
    if let Some((hw_key, kernel)) = vale::<false>(key, table, aad, cipher_inout) {
        return kernel.open(hw_key, nonce, aad, cipher_inout, tag);
    }
    ct_equal(&tagged::<false>(key, table, nonce, aad, cipher_inout), tag)
}

/// Encrypts `blocks`, whole blocks of a longer message, in place from the
/// counter block `nonce || counter`, folds the ciphertext into the GHASH state
/// `xi`, in GCM's byte order, and returns true, if the CPU has a stitched
/// kernel that beats separate CTR and GHASH passes at this length. Otherwise
/// it changes nothing and returns false.
#[inline(always)]
pub(crate) fn seal_blocks(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    counter: u32,
    xi: &mut [u8; 16],
    blocks: &mut [u8],
) -> bool {
    let Some((hw_key, vaes)) = vaes(key, table, blocks.len()) else {
        return false;
    };
    let mut ghash = Ghash::new(table);
    ghash.current = *xi;
    // The kernel starts from the block after the one it is given.
    let y0 = ghash::one_store(aes_ctr::counter_block(nonce, counter.wrapping_sub(1)));
    vaes.cipher::<true>(hw_key, &y0, &mut ghash, blocks);
    *xi = ghash.current;
    true
}

/// The VAES kernel, where it is the fastest path to encrypt `len` bytes.
#[inline(always)]
fn vaes<'a>(
    key: &'a AesKey,
    table: &'a GhashTable,
    len: usize,
) -> Option<(&'a HwKey, &'a VaesKernel)> {
    // First, so a short piece pays one comparison.
    if len < VAES_AVX2_MINIMUM_CIPHER_LEN {
        return None;
    }
    let AesKey::Hw(hw_key) = key else {
        return None;
    };
    match table {
        GhashTable::Avx512(GhashTableAvx512 { vaes, zen5, .. })
            if use_avx512_kernel(*zen5, len) =>
        {
            Some((hw_key, vaes))
        }
        GhashTable::VaesAvx2(vaes, _) => Some((hw_key, vaes)),
        _ => None,
    }
}

/// Vale's AES-GCM, where the CPU runs it, it has a routine for the key size,
/// its proof covers the lengths, and it is the fastest path to encrypt (if
/// `ENC`) or decrypt the message.
fn vale<'a, const ENC: bool>(
    key: &'a AesKey,
    table: &'a GhashTable,
    aad: &[u8],
    cipher_inout: &[u8],
) -> Option<(&'a HwKey, &'a AvxKernel)> {
    let len = cipher_inout.len();
    if !(u32::try_from(aad.len()).is_ok() && u32::try_from(len).is_ok())
        || matches!(key, AesKey::Hw(HwKey::Aes192(_)))
    {
        return None;
    }
    match (key, table) {
        (AesKey::Hw(hw_key), GhashTable::Avx(_, kernel)) if !ENC || len >= AVX_VALE_SEAL_FROM => {
            Some((hw_key, kernel))
        }
        (AesKey::Hw(hw_key), GhashTable::VaesAvx2(.., kernel))
            if !ENC && len < VAES_AVX2_MINIMUM_CIPHER_LEN =>
        {
            Some((hw_key, kernel))
        }
        _ => None,
    }
}

fn tagged<const ENC: bool>(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    tagged_from::<ENC>(key, table, counter_block(nonce), aad, cipher_inout)
}

/// GCM's first counter block for `iv`, of any length but zero: the 96-bit
/// nonce's, or else the GHASH of `iv` and its bit length.
pub(crate) fn initial_counter(table: &GhashTable, iv: &[u8]) -> [u8; 16] {
    if let Ok(nonce) = iv.try_into() {
        return counter_block(nonce);
    }
    let mut ghash = Ghash::new(table);
    ghash.add(iv);
    ghash.add_lengths(0, iv.len());
    ghash.tag(&[0; 16])
}

/// Encrypts (if `ENC`) or decrypts `cipher_inout` in place from the counter
/// block `y0`, and returns its tag.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "each slice length rounded up to blocks is at most 2^60, so their sum fits in usize"
)]
#[inline(always)]
pub(crate) fn tagged_from<const ENC: bool>(
    key: &AesKey,
    table: &GhashTable,
    y0: [u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    if cipher_inout.len() <= 64
        && aad.len().div_ceil(16) + cipher_inout.len().div_ceil(16) < 8
        && let (AesKey::Hw(key), Some(table)) = (key, table.clmul())
    {
        return short::<ENC>(key, table, &y0, aad, cipher_inout);
    }
    // The wider paths load it whole.
    let y0 = ghash::one_store(y0);
    let mut ghash = Ghash::new(table);
    cipher::<ENC>(key, &mut ghash, &y0, aad, cipher_inout);
    ghash.add_lengths(aad.len(), cipher_inout.len());

    // Last, so its AES overlaps the GHASH before it.
    ghash.tag(&key.encrypt_block(&y0))
}

/// Encrypts (if `ENC`) or decrypts up to four blocks, with the tag's mask, in
/// one pass of AES. Packing the two independently padded inputs and lengths
/// into one GHASH tail lets Clmul::ghash use one reduction for the entire
/// record.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "tagged_from admits at most four message blocks and eight total, lengths included"
)]
// Out of line, as `seal` and `open` try faster paths first.
#[inline(never)]
fn short<const ENC: bool>(
    key: &HwKey,
    table: Clmul<'_>,
    y0: &[u8; 16],
    aad: &[u8],
    msg: &mut [u8],
) -> [u8; 16] {
    let a = aad.len().div_ceil(16);
    let m = msg.len().div_ceil(16);
    let n = a + m;

    // The mask, then the message's keystream. It runs before the rest is set
    // up, so the CPU starts it before the previous record's tag is done.
    let mut keystream = [[0u8; 16]; 5];
    aes_ctr::xor_first(key, y0, 1 + m, &mut keystream);

    let mut auth = [[0u8; 16]; 8];
    pack(&mut auth, aad);
    let (blocks, tail) = msg.as_chunks_mut::<16>();
    let whole = blocks.len();
    for i in 0..whole {
        let input = blocks[i];
        let output = xor(&input, &keystream[1 + i]);
        blocks[i] = output;
        auth[a + i] = if ENC { output } else { input };
    }
    if !tail.is_empty() {
        let input = ghash::load_partial(tail);
        ghash::store_partial(tail, xor(&input, &keystream[1 + whole]));
        // Read back, the ciphertext is without the unused keystream.
        auth[a + whole] = if ENC {
            ghash::load_partial(tail)
        } else {
            input
        };
    }
    let lengths = ((aad.len() as u128 * 8) << 64) | (msg.len() as u128 * 8);
    auth[n] = ghash::one_store(lengths.to_be_bytes());

    let mut hash = [0; 16];
    table.ghash(&mut hash, &auth[..n + 1]);
    xor(&hash, &keystream[0])
}

/// Copies `bytes` to the first blocks of `out`, zero-padding the last.
#[expect(
    clippy::indexing_slicing,
    reason = "short's inputs fit its authentication buffer"
)]
#[expect(
    clippy::manual_memcpy,
    reason = "a call to memcpy costs more than these few blocks"
)]
#[inline(always)]
fn pack(out: &mut [[u8; 16]], bytes: &[u8]) {
    let (blocks, tail) = bytes.as_chunks::<16>();
    for i in 0..blocks.len() {
        out[i] = blocks[i];
    }
    if !tail.is_empty() {
        out[blocks.len()] = ghash::load_partial(tail);
    }
}

/// `a` XOR `b`, bytewise, which LLVM makes one vector operation: two words'
/// stores would stall the 16-byte loads that read them.
#[expect(clippy::indexing_slicing, reason = "i < 16")]
#[inline(always)]
pub(super) fn xor(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    let mut out = *a;
    for i in 0..16 {
        out[i] ^= b[i];
    }
    out
}

/// GCM's first counter block for a 96-bit nonce: the nonce, then 1.
fn counter_block(nonce: &[u8; 12]) -> [u8; 16] {
    aes_ctr::counter_block(nonce, 1)
}

// AES-GCM encrypt (if `ENC` is `true`) or decrypt, on the fastest path for
// the CPU the key and GHASH table were made on and the message's length.
#[inline(always)]
fn cipher<const ENC: bool>(
    key: &AesKey,
    ghash: &mut Ghash<'_>,
    initial_counter: &[u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) {
    let len = cipher_inout.len();
    let AesKey::Hw(hw_key) = key else {
        return composed::<ENC>(key, ghash, initial_counter, aad, cipher_inout);
    };
    match ghash.table {
        GhashTable::Avx512(GhashTableAvx512 { vaes, zen5, .. })
            if use_avx512_kernel(*zen5, len) =>
        {
            ghash.add(aad);
            vaes.cipher::<ENC>(hw_key, initial_counter, ghash, cipher_inout);
        }
        GhashTable::Avx512(GhashTableAvx512 { token, .. }) if len >= AVX512_MINIMUM_CIPHER_LEN => {
            // SAFETY: only a `HaveAesHardware` token builds `hw_key`, and
            // `token` proves the remaining features were dynamically checked
            unsafe {
                _cipher_avx512::<ENC>(hw_key, ghash, initial_counter, aad, cipher_inout, *token);
            }
        }
        GhashTable::VaesAvx2(vaes, _) if len >= VAES_AVX2_MINIMUM_CIPHER_LEN => {
            ghash.add(aad);
            vaes.cipher::<ENC>(hw_key, initial_counter, ghash, cipher_inout);
        }
        GhashTable::Ssse3(_) | GhashTable::Nohw(_) => {
            composed::<ENC>(key, ghash, initial_counter, aad, cipher_inout);
        }
        _ => by8::<ENC>(hw_key, ghash, initial_counter, aad, cipher_inout),
    }
}

/// AES-CTR and GHASH in separate passes, for a key without AES-NI, as aws-lc
/// composes vpaes and SSSE3 GHASH, or its SSE2 AES and integer GHASH: they
/// take turns over 3 KB at a time, as aws-lc's `GHASH_CHUNK`, which stays in
/// L1 and spreads each routine's setup.
#[expect(
    clippy::needless_range_loop,
    reason = "Aeneas translates no loop that writes through an iterator"
)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "the 16-byte counter splits into 12 and 4 bytes, and i < groups.len()"
)]
fn composed<const ENC: bool>(
    key: &AesKey,
    ghash: &mut Ghash<'_>,
    initial_counter: &[u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) {
    ghash.add(aad);

    let (nonce, ctr) = initial_counter.split_at(12);
    let nonce = nonce.try_into().unwrap();
    // The first counter block encrypts the tag.
    let mut ctr = u32::from_be_bytes(ctr.try_into().unwrap()).wrapping_add(1);

    let (groups, remainder) = cipher_inout.as_chunks_mut::<3072>();
    for i in 0..groups.len() {
        if !ENC {
            ghash.add(&groups[i]);
        }
        aes_ctr::apply(key, nonce, ctr, &mut groups[i]);
        if ENC {
            ghash.add(&groups[i]);
        }
        // The blocks in a group.
        ctr = ctr.wrapping_add(192);
    }

    if !ENC {
        ghash.add(remainder);
    }
    aes_ctr::apply(key, nonce, ctr, remainder);
    if ENC {
        ghash.add(remainder);
    }
}

/// Encrypts (if `ENC`) or decrypts with AES-CTR eight blocks at a time, and
/// GHASH in a pass of its own, over the ciphertext.
///
/// It is SSE-encoded on every CPU: VEX encoding measured no faster where the
/// CPU has AVX, and the 256- and 512-bit kernels that may run before it leave
/// the upper vector state clean.
#[expect(
    clippy::unwrap_used,
    reason = "the 16-byte counter splits into 12 and 4 bytes"
)]
fn by8<const ENC: bool>(
    key: &HwKey,
    ghash: &mut Ghash<'_>,
    initial_counter: &[u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) {
    ghash.add(aad);
    if !ENC {
        ghash.add(cipher_inout);
    }

    let (nonce, ctr) = initial_counter.split_at(12);
    let nonce = nonce.try_into().unwrap();
    // The first counter block encrypts the tag.
    let ctr = u32::from_be_bytes(ctr.try_into().unwrap()).wrapping_add(1);
    let (chunks, tail) = cipher_inout.as_chunks_mut::<128>();
    key.ctr8(nonce, ctr, chunks);
    if !tail.is_empty() {
        // The counter advances by eight blocks for each full chunk above.
        let ctr = ctr.wrapping_add((chunks.len() as u32).wrapping_mul(8));
        aes_ctr::xor_tail(key, nonce, ctr, tail);
    }

    if ENC {
        ghash.add(cipher_inout);
    }
}

#[target_feature(
    enable = "aes,avx,avx2,avx512bw,avx512f,avx512vl,sse3,ssse3,pclmulqdq,vaes,vpclmulqdq"
)]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "a tail chunk holds 1 to 64 bytes, so 64 - chunk.len() is a shift below 64"
)]
#[expect(
    clippy::unreachable,
    reason = "cipher calls this only with an AVX-512 GHASH table"
)]
fn _cipher_avx512<const ENC: bool>(
    key: &HwKey,
    ghash: &mut Ghash<'_>,
    initial_counter: &[u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
    _feature_token: HaveAvx512ForAesGcm,
) {
    ghash.add(aad);

    let round_keys = key.round_keys_512();
    let (rk_first, rks, rk_last) = round_keys.split();

    let mut counter = Counter512::new(initial_counter);
    let (by16_iter, remainder) = cipher_inout.as_chunks_mut::<AVX512_MINIMUM_CIPHER_LEN>();

    let ghash_avx512 = match ghash.table {
        GhashTable::Avx512(ghash_avx512) => ghash_avx512,
        _ => unreachable!("cipher calls this only with an AVX-512 GHASH table"),
    };

    let mut current = _mm_shuffle_epi8(load_stored(&ghash.current), BYTESWAP);
    for blocks in by16_iter {
        // prefetch to avoid any stall later
        super::cpu::prefetch(blocks, 256);

        let c0123 = counter.next4();
        let c4567 = counter.next4();
        let c89ab = counter.next4();
        let ccdef = counter.next4();

        let mut c0123 = _mm512_xor_epi32(c0123, rk_first);
        let mut c4567 = _mm512_xor_epi32(c4567, rk_first);
        let mut c89ab = _mm512_xor_epi32(c89ab, rk_first);
        let mut ccdef = _mm512_xor_epi32(ccdef, rk_first);

        for rk in rks {
            c0123 = _mm512_aesenc_epi128(c0123, *rk);
            c4567 = _mm512_aesenc_epi128(c4567, *rk);
            c89ab = _mm512_aesenc_epi128(c89ab, *rk);
            ccdef = _mm512_aesenc_epi128(ccdef, *rk);
        }

        let c0123 = _mm512_aesenclast_epi128(c0123, rk_last);
        let c4567 = _mm512_aesenclast_epi128(c4567, rk_last);
        let c89ab = _mm512_aesenclast_epi128(c89ab, rk_last);
        let ccdef = _mm512_aesenclast_epi128(ccdef, rk_last);

        // SAFETY: `blocks` is 256 bytes due to `as_chunks_mut`
        let (p0123, p4567, p89ab, pcdef) = unsafe {
            (
                _mm512_loadu_si512(blocks.as_ptr().add(0).cast()),
                _mm512_loadu_si512(blocks.as_ptr().add(64).cast()),
                _mm512_loadu_si512(blocks.as_ptr().add(128).cast()),
                _mm512_loadu_si512(blocks.as_ptr().add(192).cast()),
            )
        };

        let c0123 = _mm512_xor_epi32(c0123, p0123);
        let c4567 = _mm512_xor_epi32(c4567, p4567);
        let c89ab = _mm512_xor_epi32(c89ab, p89ab);
        let ccdef = _mm512_xor_epi32(ccdef, pcdef);

        // SAFETY: `blocks` is 256 bytes and writable due to `as_chunks_mut`
        unsafe {
            _mm512_storeu_si512(blocks.as_mut_ptr().add(0).cast(), c0123);
            _mm512_storeu_si512(blocks.as_mut_ptr().add(64).cast(), c4567);
            _mm512_storeu_si512(blocks.as_mut_ptr().add(128).cast(), c89ab);
            _mm512_storeu_si512(blocks.as_mut_ptr().add(192).cast(), ccdef);
        }

        let (a0123, a4567, a89ab, acdef) = if ENC {
            (c0123, c4567, c89ab, ccdef)
        } else {
            (p0123, p4567, p89ab, pcdef)
        };

        let a0123 = _mm512_shuffle_epi8(a0123, BYTESWAP_512);
        let a4567 = _mm512_shuffle_epi8(a4567, BYTESWAP_512);
        let a89ab = _mm512_shuffle_epi8(a89ab, BYTESWAP_512);
        let acdef = _mm512_shuffle_epi8(acdef, BYTESWAP_512);

        let c0___ = _mm512_inserti32x4::<0>(_mm512_setzero_si512(), current);
        let a0123 = _mm512_xor_epi64(a0123, c0___);

        current = ghash::_mul16(ghash_avx512, a0123, a4567, a89ab, acdef);
    }

    if remainder.is_empty() {
        ghash.current = store(_mm_shuffle_epi8(current, BYTESWAP));
        return;
    }

    // The tail, under 256 bytes, in one pass of four vectors masked to its
    // length. AES is latency-bound here, so the unused vectors cost little.
    let mut ks = [
        counter.next4(),
        counter.next4(),
        counter.next4(),
        counter.next4(),
    ];
    for k in &mut ks {
        *k = _mm512_xor_epi32(*k, rk_first);
    }
    for rk in rks {
        for k in &mut ks {
            *k = _mm512_aesenc_epi128(*k, *rk);
        }
    }

    let mut tail = [_mm512_setzero_si512(); 4];
    for ((t, k), chunk) in tail.iter_mut().zip(ks).zip(remainder.chunks_mut(64)) {
        // The first `chunk.len()` bytes, at least one.
        let mask = u64::MAX >> (64 - chunk.len());
        // SAFETY: the mask covers `chunk`, and masked-off bytes are not read
        let p = unsafe { _mm512_maskz_loadu_epi8(mask, chunk.as_ptr().cast()) };
        let c = _mm512_xor_epi32(
            _mm512_maskz_mov_epi8(mask, _mm512_aesenclast_epi128(k, rk_last)),
            p,
        );
        // SAFETY: the mask covers `chunk`, and masked-off bytes are not written
        unsafe { _mm512_mask_storeu_epi8(chunk.as_mut_ptr().cast(), mask, c) };
        *t = _mm512_shuffle_epi8(if ENC { c } else { p }, BYTESWAP_512);
    }
    current = ghash::_mul_tail(ghash_avx512, current, tail, remainder.len());
    ghash.current = store(_mm_shuffle_epi8(current, BYTESWAP));
}

/// How many message bytes needed to benefit from the AVX512 by-16 impl
///
/// `cipher_avx512` _works_ for shorter lengths, but is not worth it.
const AVX512_MINIMUM_CIPHER_LEN: usize = 16 * 16;

/// From here the VAES kernel wins on every AVX-512 CPU.
const AVX512_KERNEL_MINIMUM_CIPHER_LEN: usize = 2048;

/// Whether the VAES kernel runs, rather than the by-16 path. On Zen 5 it runs
/// at every length the by-16 path does: on a Ryzen 9 9950X, over 14 lengths
/// from 256 to 2047 bytes, the by-16 path's seals took 0.98 to 1.41x its
/// time, 1.23 to 1.27x at 1350 bytes, and its opens 0.97 to 1.08x.
#[inline(always)]
fn use_avx512_kernel(zen5: bool, len: usize) -> bool {
    len >= if zen5 {
        AVX512_MINIMUM_CIPHER_LEN
    } else {
        AVX512_KERNEL_MINIMUM_CIPHER_LEN
    }
}

/// How many message bytes rind's copies of BoringSSL's 256-bit kernels need to beat the AVX
/// path, whose single blocks are quicker for short messages.
///
/// On Arrow Lake, under the same rind glue, aws-lc's `aesni_gcm_{en,de}crypt`
/// and Vale's six-block AES-CTR/GHASH kernels took 0.73 to 0.83× the time of
/// BoringSSL's VAES AVX2 kernel on E-cores and 1.37 to 1.74× on P-cores at
/// 1350 B, 16 KB, and in rustls bulk transfers. Keep BoringSSL on both core
/// types to retain the P-core speedup with feature-based dispatch.
///
/// Below this cutoff only opens use Vale. They measured
/// 0.83-1.09x the by-8 path's time on Zen 3 (median 0.95x), and 0.74-1.06x
/// on Arrow Lake's P-cores and 0.70-1.08x on its E-cores (medians 0.88x and
/// 0.90x), under an AAD of a partial block, as QUIC's and TLS's are, or of
/// whole ones. From 16 bytes its seals measured 1.04-1.46x on Zen 3 and
/// 0.94-1.38x on Arrow Lake, losing below 176 bytes on both.
///
/// The AVX-512 tier runs no Vale. Below 256 bytes its opens measured
/// 0.95-1.44x the by-8 path's time on Zen 5 (median 1.03x), 0.96-1.37x on
/// Granite Rapids (median 1.07x), and 0.70-1.14x on Zen 4 (median 1.00x),
/// and its seals lost on all three.
///
/// These ratios to the by-8 path predate its AES-NI assembly
/// ([rind#2946](https://github.com/kixel-ai/rind/pull/2946)), and timed the
/// intrinsics it replaced.
const VAES_AVX2_MINIMUM_CIPHER_LEN: usize = 256;

/// The message length from which Vale's AES-GCM seals on the AVX tier, which
/// opens with it at every length. On Coffee Lake (an i7-8700 and two
/// i7-8700Bs), under AADs of 5 to 32 bytes, its seals measured 0.94-1.19x
/// the by-8 path's time from 1 to 128 bytes (medians 1.04-1.06x), 0.93-0.98x
/// at 0, and 0.75-1.08x from 129 to 512 bytes (medians 0.90-0.91x), and its
/// opens 0.72-1.02x at every length. They predate the by-8 path's AES-NI
/// assembly ([rind#2946](https://github.com/kixel-ai/rind/pull/2946)) too.
const AVX_VALE_SEAL_FROM: usize = 129;

/// This stores the current four counter values, in big endian.
#[derive(Debug)]
struct Counter512(__m512i);

impl Counter512 {
    #[inline]
    #[target_feature(enable = "ssse3,avx512f")]
    fn new(bytes: &[u8; 16]) -> Self {
        let y0 = u128::from_le_bytes(*bytes);
        let y0 = _mm_set_epi64x((y0 >> 64) as i64, y0 as i64);
        let y0 = _mm512_broadcast_i32x4(_mm_shuffle_epi8(y0, BYTESWAP_EPI64));
        // From one, since the first counter block encrypts the tag.
        Self(_mm512_add_epi32(y0, COUNTER_512_1234))
    }

    #[target_feature(enable = "sse3,ssse3,avx,avx2,avx512f,avx512bw")]
    #[must_use]
    #[inline]
    fn next4(&mut self) -> __m512i {
        let r = _mm512_shuffle_epi8(self.0, BYTESWAP_512_EPI64);
        // 32-bit lanes, so each counter wraps within its last four bytes, as
        // GCM's from any IV must.
        self.0 = _mm512_add_epi32(self.0, COUNTER_512_4);
        r
    }
}

// SAFETY: [u8; 64] and __m512i have the same size
const COUNTER_512_1234: __m512i = unsafe {
    mem::transmute([
        0u8, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, //
    ])
};

// SAFETY: [u8; 64] and __m512i have the same size
const COUNTER_512_4: __m512i = unsafe {
    mem::transmute([
        0u8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, //
        0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, //
    ])
};

// SAFETY: both u128 and __m128i have the same size and all bits mean the same thing
const BYTESWAP: __m128i = unsafe { mem::transmute(0x00010203_04050607_08090a0b_0c0d0e0fu128) };

// SAFETY: both u128 and __m128i have the same size and all bits mean the same thing
const BYTESWAP_EPI64: __m128i =
    unsafe { mem::transmute(0x08090a0b_0c0d0e0f_00010203_04050607u128) };

// SAFETY: [u8; 64] and __m512i have the same size
const BYTESWAP_512: __m512i = unsafe {
    mem::transmute([
        15u8, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, //
        31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, //
        47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, //
        63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, //
    ])
};

// SAFETY: [u8; 64] and __m512i have the same size
const BYTESWAP_512_EPI64: __m512i = unsafe {
    mem::transmute([
        7, 6, 5, 4, 3, 2, 1, 0, 15u8, 14, 13, 12, 11, 10, 9, 8, //
        23, 22, 21, 20, 19, 18, 17, 16, 31, 30, 29, 28, 27, 26, 25, 24, //
        39, 38, 37, 36, 35, 34, 33, 32, 47, 46, 45, 44, 43, 42, 41, 40, //
        55, 54, 53, 52, 51, 50, 49, 48, 63, 62, 61, 60, 59, 58, 57, 56,
    ])
};

#[cfg(test)]
mod test;
