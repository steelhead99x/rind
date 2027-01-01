// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::aes::HwKey;
use super::aes_gcm_short::{
    aes128_open, aes128_seal, aes192_open, aes192_seal, aes256_open, aes256_seal,
};
use super::aes128_gcm_dec::aes128_gcm_dec;
use super::aes128_gcm_dec_alt::aes128_gcm_dec_alt;
use super::aes128_gcm_enc::aes128_gcm_enc;
use super::aes128_gcm_enc_alt::aes128_gcm_enc_alt;
use super::aes256_gcm_dec::aes256_gcm_dec;
use super::aes256_gcm_dec_alt::aes256_gcm_dec_alt;
use super::aes256_gcm_enc::aes256_gcm_enc;
use super::aes256_gcm_enc_alt::aes256_gcm_enc_alt;
use super::ghash::PmullTable;
use crate::low::ghash::{Ghash, GhashTable};
use crate::low::{AesKey, aes_ctr, ct_equal};

/// Encrypts `cipher_inout` in place under `nonce`, and returns its tag.
///
/// Always inlined, with [`tagged`], into `mid::aes_gcm`'s one caller, so a
/// short message pays one stack frame: left to the inliner, the choice moves
/// with unrelated edits elsewhere in the crate, and on Apple M5 a second frame
/// plus out-of-line DIT entry and exit cost a 32-byte seal about 4 ns.
#[inline(always)]
pub(crate) fn seal(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    tagged::<true>(key, table, nonce, aad, cipher_inout)
}

/// Decrypts `cipher_inout` in place under `nonce`, and returns whether `tag`
/// is its tag, a secret. When it is not, `cipher_inout` holds either the
/// ciphertext or the plaintext. Always inlined, as [`seal`] is.
#[inline(always)]
pub(crate) fn open(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    aad: &[u8],
    cipher_inout: &mut [u8],
    tag: &[u8; 16],
) -> bool {
    ct_equal(&tagged::<false>(key, table, nonce, aad, cipher_inout), tag)
}

/// Encrypts `blocks`, whole blocks of a longer message, in place from the
/// counter block `nonce || counter`, folds the ciphertext into the GHASH state
/// `xi`, in GCM's byte order, and returns true, if a stitched kernel takes the
/// key. Otherwise it changes nothing and returns false.
#[inline(always)]
pub(crate) fn seal_blocks(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    counter: u32,
    xi: &mut [u8; 16],
    blocks: &mut [u8],
) -> bool {
    let (AesKey::Hw(hw_key), GhashTable::Pmull(table)) = (key, table) else {
        return false;
    };
    if let HwKey::Aes192(_) = hw_key {
        return false;
    }
    let y0 = u128::from_be_bytes(counter_block(nonce));
    let mut block = (y0 ^ 1 ^ u128::from(counter)).to_be_bytes();
    stitched::<true>(hw_key, table, xi, &mut block, blocks.as_chunks_mut().0);
    true
}

#[inline(always)]
fn tagged<const ENC: bool>(
    key: &AesKey,
    table: &GhashTable,
    nonce: &[u8; 12],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    tagged_from::<ENC>(key, table, counter_block(nonce), aad, cipher_inout)
}

/// GCM's first counter block for a 96-bit nonce: the nonce, then 1.
fn counter_block(nonce: &[u8; 12]) -> [u8; 16] {
    // In registers, as `short` takes it: a load of the whole block would stall
    // behind separate stores of its parts.
    let [a, b, c, d, e, f, g, h, i, j, k, l] = *nonce;
    let lo = u64::from_le_bytes([a, b, c, d, e, f, g, h]);
    let hi = u64::from(u32::from_le_bytes([i, j, k, l])) | 1 << 56;
    (u128::from(lo) | u128::from(hi) << 64).to_le_bytes()
}

/// GCM's first counter block for `iv`, of any length but zero: the 96-bit
/// nonce's, or else the GHASH of `iv` and its bit length.
pub(crate) fn initial_counter(table: &GhashTable, iv: &[u8]) -> [u8; 16] {
    if let Ok(nonce) = iv.try_into() {
        return counter_block(nonce);
    }
    let mut ghash = Ghash::new(table);
    ghash.add(iv);
    ghash.add(&lengths(0, iv.len()));
    ghash.current
}

/// GCM's last GHASH block: the bit lengths of the AAD and the message.
fn lengths(aad: usize, msg: usize) -> [u8; 16] {
    (((aad as u128 * 8) << 64) | (msg as u128 * 8)).to_be_bytes()
}

/// Encrypts (if `ENC`) or decrypts `cipher_inout` in place from the counter
/// block `y0`, and returns its tag.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "callers cap aad below 2^61 and the message at 2^36 - 32 bytes, so their block counts sum far below \
              usize::MAX"
)]
#[inline(always)]
pub(crate) fn tagged_from<const ENC: bool>(
    key: &AesKey,
    table: &GhashTable,
    y0: [u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    let short_blocks = if ENC {
        SHORT_SEAL_BLOCKS
    } else {
        SHORT_OPEN_BLOCKS
    };
    if let (AesKey::Hw(key), GhashTable::Pmull(table)) = (key, table)
        && aad.len().div_ceil(16) + cipher_inout.len().div_ceil(16) <= short_blocks
    {
        return short::<ENC>(key, &table.htable, y0, aad, cipher_inout);
    }

    let mut ghash = Ghash::new(table);
    cipher::<ENC>(key, &mut ghash, &y0, aad, cipher_inout);
    ghash.add(&lengths(aad.len(), cipher_inout.len()));

    let mask = u128::from_be_bytes(key.encrypt_block(&y0));
    (mask ^ u128::from_be_bytes(ghash.current)).to_be_bytes()
}

/// The most AAD and message blocks [`short`] seals and opens, past which the
/// stitched kernels were faster on Neoverse N2. With the lengths block, each
/// fills whole groups of eight. Sealing stops sooner, as it hashes each block
/// only once its AES is done.
const SHORT_SEAL_BLOCKS: usize = 15;
const SHORT_OPEN_BLOCKS: usize = 31;

/// Encrypts (if `ENC`) or decrypts a short message in one pass, and returns
/// its tag: one GHASH reduction per eight blocks hashes the AAD, the message,
/// and the lengths block, where the kernels' path hashes each of them in a
/// separate call.
#[inline(always)]
fn short<const ENC: bool>(
    key: &HwKey,
    htable: &[[u64; 2]; 12],
    y0: [u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) -> [u8; 16] {
    let y0 = u128::from_le_bytes(y0);
    let (lo, hi) = (y0 as u64, (y0 >> 64) as u64);
    // SAFETY: only a `HaveCryptoExt` token builds a `HwKey`, proving the CPU
    // has the AES instructions and PMULL.
    let tag = unsafe {
        match (key, ENC) {
            (HwKey::Aes128(k), true) => {
                aes128_seal(lo, hi, k.round_keys(), htable, aad, cipher_inout)
            }
            (HwKey::Aes128(k), false) => {
                aes128_open(lo, hi, k.round_keys(), htable, aad, cipher_inout)
            }
            (HwKey::Aes192(k), true) => {
                aes192_seal(lo, hi, k.round_keys(), htable, aad, cipher_inout)
            }
            (HwKey::Aes192(k), false) => {
                aes192_open(lo, hi, k.round_keys(), htable, aad, cipher_inout)
            }
            (HwKey::Aes256(k), true) => {
                aes256_seal(lo, hi, k.round_keys(), htable, aad, cipher_inout)
            }
            (HwKey::Aes256(k), false) => {
                aes256_open(lo, hi, k.round_keys(), htable, aad, cipher_inout)
            }
        }
    };
    tag.to_le_bytes()
}

// AES-GCM encrypt (if `ENC` is `true`) or decrypt.
#[inline(always)]
fn cipher<const ENC: bool>(
    key: &AesKey,
    ghash: &mut Ghash<'_>,
    initial_counter: &[u8; 16],
    aad: &[u8],
    cipher_inout: &mut [u8],
) {
    ghash.add(aad);

    let mut counter = *initial_counter;
    inc32(&mut counter);

    // s2n-bignum's stitched kernels take AES-128 and AES-256 keys only.
    let (AesKey::Hw(hw_key), GhashTable::Pmull(table)) = (key, ghash.table) else {
        return composed::<ENC>(key, ghash, &counter, cipher_inout);
    };
    if let HwKey::Aes192(_) = hw_key {
        return composed::<ENC>(key, ghash, &counter, cipher_inout);
    }

    let (blocks, remainder) = cipher_inout.as_chunks_mut::<16>();

    stitched::<ENC>(hw_key, table, &mut ghash.current, &mut counter, blocks);

    partial::<ENC>(key, ghash, &counter, remainder);
}

/// Encrypts (if `ENC`) or decrypts `remainder`, shorter than a block, with
/// the counter block `counter`, and hashes its ciphertext.
///
/// Its own function, as Aeneas cannot join the branches of an `if` in
/// `cipher`, past its borrow of the table out of `ghash`.
#[inline(always)]
fn partial<const ENC: bool>(
    key: &AesKey,
    ghash: &mut Ghash<'_>,
    counter: &[u8; 16],
    remainder: &mut [u8],
) {
    if remainder.is_empty() {
        return;
    }

    if !ENC {
        ghash.add(remainder);
    }

    let keystream = key.encrypt_block(counter);
    // By index: Aeneas translates no loop that writes through an iterator's
    // references.
    #[expect(
        clippy::indexing_slicing,
        reason = "remainder is as_chunks_mut::<16>'s, so i < remainder.len() < 16 = keystream.len()"
    )]
    for i in 0..remainder.len() {
        remainder[i] ^= keystream[i];
    }

    if ENC {
        ghash.add(remainder);
    }
}

/// Runs the stitched kernel for `key` and `table` over `blocks`, if any, from
/// the counter block `counter` and the running GHASH `tag`, in
/// `Ghash::current`'s byte order, and advances both past them. Checking for no
/// blocks here, not in `cipher`, keeps that `if` out of `cipher`, as
/// `partial` says.
#[inline(always)]
#[expect(
    clippy::unreachable,
    reason = "cipher composes AES-192 instead of calling this"
)]
fn stitched<const ENC: bool>(
    key: &HwKey,
    table: &PmullTable,
    tag: &mut [u8; 16],
    counter: &mut [u8; 16],
    blocks: &mut [[u8; 16]],
) {
    if blocks.is_empty() {
        return;
    }
    let htable = &table.htable;
    let fits = in_low_half(blocks);
    // SAFETY: only a `HaveCryptoExt` token builds a `HwKey`, proving the
    // `aes` cpu feature, and `eight_way` proves `sha3`. s2n-bignum's kernels'
    // theorems (`AES*_GCM_*_NOIBT_SUBROUTINE_{CORRECT,SAFE}`) take the input
    // and output either equal, as here, or disjoint, and every other buffer
    // is a separate borrow; `fits` meets the `_alt` ones' address bound.
    unsafe {
        match (key, ENC, table.eight_way) {
            (HwKey::Aes128(k), true, Some(_)) if fits => {
                aes128_gcm_enc_alt(blocks, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes128(k), false, Some(_)) if fits => {
                aes128_gcm_dec_alt(blocks, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes128(k), true, _) => {
                aes128_gcm_enc(blocks, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes128(k), false, _) => {
                aes128_gcm_dec(blocks, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes256(k), true, Some(_)) if fits => {
                aes256_gcm_enc_alt(blocks, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes256(k), false, Some(_)) if fits => {
                aes256_gcm_dec_alt(blocks, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes256(k), true, _) => {
                aes256_gcm_enc(blocks, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes256(k), false, _) => {
                aes256_gcm_dec(blocks, tag, counter, k.round_keys(), htable)
            }
            (HwKey::Aes192(_), _, _) => unreachable!("composed above"),
        }
    }
}

/// Whether `blocks` ends below address 2^63.
///
/// s2n-bignum's `_alt` kernels' theorems require this, since the kernels
/// compare their pointers as signed integers. A pointer tag setting bit 63,
/// as Android's heap tags (`0xB4` in the top byte) do, breaks it, and the
/// four-way kernels, whose theorems don't, run instead.
///
/// Its own function, as Aeneas has no addresses.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "a slice is at most isize::MAX bytes, so (1 << 63) - size_of_val(blocks) can't wrap"
)]
#[inline(always)]
fn in_low_half(blocks: &[[u8; 16]]) -> bool {
    blocks.as_ptr().addr() < (1 << 63) - size_of_val(blocks)
}

/// AES-CTR and GHASH in separate passes over each eight blocks, for keys
/// without the stitched kernels, as aws-lc composes vpaes and NEON GHASH.
#[expect(
    clippy::needless_range_loop,
    reason = "Aeneas translates no loop that writes through an iterator"
)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "split_at(12) of a 16-byte counter gives 12 and 4 bytes, and i < chunks.len()"
)]
fn composed<const ENC: bool>(
    key: &AesKey,
    ghash: &mut Ghash<'_>,
    counter: &[u8; 16],
    cipher_inout: &mut [u8],
) {
    let (nonce, ctr) = counter.split_at(12);
    let nonce = nonce.try_into().unwrap();
    let mut ctr = u32::from_be_bytes(ctr.try_into().unwrap());

    let (chunks, remainder) = cipher_inout.as_chunks_mut::<128>();
    // By index, as in `partial`.
    for i in 0..chunks.len() {
        if !ENC {
            ghash.add(&chunks[i]);
        }
        aes_ctr::apply(key, nonce, ctr, &mut chunks[i]);
        if ENC {
            ghash.add(&chunks[i]);
        }
        ctr = ctr.wrapping_add(8);
    }

    if !ENC {
        ghash.add(remainder);
    }
    aes_ctr::apply(key, nonce, ctr, remainder);
    if ENC {
        ghash.add(remainder);
    }
}

/// Increments the big-endian 32-bit counter in the last four bytes of `block`.
fn inc32(block: &mut [u8; 16]) {
    let b = u128::from_be_bytes(*block);
    let ctr = (b as u32).wrapping_add(1);
    *block = (b & !0xffff_ffff | ctr as u128).to_be_bytes();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::aarch64::cpu::HaveCryptoExt;
    use crate::low::aarch64::ghash::PmullTable;
    use crate::low::aarch64::ghash_neon_armv8::NeonTable;
    use crate::low::aarch64::vpaes_armv8::VpaesKey;
    use crate::low::ct;
    use crate::low::generic::ghash::gcm_model;

    // Every other test sees only the path the CPU picks, so the stitched
    // kernels and the one-pass short path are checked against vpaes and NEON
    // GHASH here, under a key `admin/ctgrind` keeps secret: each key size,
    // and AAD and message lengths around the block, eight-block, and short
    // path's boundaries, with AAD long enough that the kernels take a single
    // block, both ways, with a tag wrong in either half.
    #[test]
    fn kernels_match_composed() {
        let Some(token) = HaveCryptoExt::check() else {
            return;
        };
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for key_len in [16, 24, 32] {
            let mut key = bytes(key_len, 1);
            ct::secret_slice(&mut key);
            let hw = AesKey::new(&key);
            let vpaes = AesKey::Vpaes(VpaesKey::new(&key));
            let h = vpaes.encrypt_block(&[0; 16]);
            let pmull = GhashTable::Pmull(PmullTable::new(u128::from_be_bytes(h), token));
            let neon = GhashTable::Neon(NeonTable::new(&h));

            for aad_len in [0, 1, 13, 16, 17, 32, 33, 112, 400] {
                for msg_len in [
                    0, 1, 3, 15, 16, 17, 35, 64, 80, 81, 95, 96, 97, 112, 113, 127, 128, 129, 224,
                    225, 240, 255, 256, 480, 481, 496, 1000,
                ] {
                    let nonce = bytes(12, msg_len as u32).try_into().unwrap();
                    let aad = bytes(aad_len, 2);
                    let plain = bytes(msg_len, 3);
                    let what = format!("{key_len} {aad_len} {msg_len}");

                    let mut want = plain.clone();
                    let want_tag = ct::into_public(seal(&vpaes, &neon, &nonce, &aad, &mut want));
                    ct::public_slice(&mut want);
                    let mut got = plain.clone();
                    let tag = ct::into_public(seal(&hw, &pmull, &nonce, &aad, &mut got));
                    ct::public_slice(&mut got);
                    assert_eq!(got, want, "{what}");
                    assert_eq!(tag, want_tag, "{what}");

                    let valid = open(&hw, &pmull, &nonce, &aad, &mut got, &want_tag);
                    ct::public_slice(&mut got);
                    assert!(ct::into_public(valid), "{what}");
                    assert_eq!(got, plain, "{what}");

                    for byte in [0, 15] {
                        let mut wrong = want_tag;
                        wrong[byte] ^= 1;
                        let mut got = want.clone();
                        let valid = open(&hw, &pmull, &nonce, &aad, &mut got, &wrong);
                        assert!(!ct::into_public(valid), "{what}, byte {byte}");
                    }
                }
            }
        }
    }

    // The one-pass short path loads and stores each partial block by its own
    // length, as overlapping words or single bytes, so every pair of partial
    // AAD and message lengths runs, alone and after whole blocks, against the
    // portable model. Bytes around the message must not change.
    #[test]
    fn short_partial_blocks() {
        let Some(token) = HaveCryptoExt::check() else {
            return;
        };
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for key_len in [16, 24, 32] {
            let key = AesKey::new(&bytes(key_len, 1));
            let h = key.encrypt_block(&[0; 16]);
            let table = GhashTable::Pmull(PmullTable::new(u128::from_be_bytes(h), token));
            for (aad_blocks, blocks) in [(0, 0), (1, 5), (8, 4)] {
                for (aad_tail, tail) in (0..16).flat_map(|a| (0..16).map(move |m| (a, m))) {
                    let (aad_len, len) = (16 * aad_blocks + aad_tail, 16 * blocks + tail);
                    let what = format!("{key_len} {aad_len} {len}");
                    let y0 = bytes(16, len as u32).try_into().unwrap();
                    let aad = bytes(aad_len, 2);
                    let plain = bytes(len + 32, 3);
                    let msg = 16..16 + len;
                    let (cipher, want_tag) =
                        gcm_model(|b| key.encrypt_block(b), &y0, &aad, &plain[msg.clone()]);
                    let mut want = plain.clone();
                    want[msg.clone()].copy_from_slice(&cipher);

                    let mut got = plain.clone();
                    let tag = tagged_from::<true>(&key, &table, y0, &aad, &mut got[msg.clone()]);
                    assert_eq!((&got, tag), (&want, want_tag), "{what}");

                    let tag = tagged_from::<false>(&key, &table, y0, &aad, &mut got[msg]);
                    assert_eq!((&got, tag), (&plain, want_tag), "{what}");
                }
            }
        }
    }

    // Valgrind hides SHA3, so `admin/ctgrind` never reaches the eight-way
    // kernels. Under qemu-aarch64, `admin/ct-qemu` traces key and GHASH
    // table setup, then both directions for each key size with a secret
    // key, nonce or IV, AAD, and message. The lengths exercise the one-pass
    // short path and the eight-block loop with a tail of seven blocks and
    // a partial one, and with each whole tail of one to eight blocks, long
    // enough that `open` runs the kernels too. Also traces `seal_blocks`
    // and the sealer for one to eight blocks across key sizes, where
    // AES-192 declines `seal_blocks` and falls back to separate CTR and GHASH.
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_aes_gcm() {
        use crate::low::ct_qemu;
        use crate::mid::aes_gcm::AesGcm;
        use crate::mid::gcm_sealer::State;

        let seed = ct_qemu::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        let token = HaveCryptoExt::check().expect("the crypto extension");
        for key_len in [16, 24, 32] {
            let raw_key = bytes(key_len);
            let (key, table) = ct_qemu::traced(|| {
                let key = AesKey::new(&raw_key);
                let h = key.encrypt_block(&[0; 16]);
                (key, PmullTable::new(u128::from_be_bytes(h), token))
            });
            assert!(matches!(key, AesKey::Hw(_)), "the crypto extension");
            assert!(table.eight_way.is_some(), "SHA3");
            let table = GhashTable::Pmull(table);

            let nonce = bytes(12).try_into().unwrap();
            let iv = bytes(17);
            let tails = (1..=8).map(|tail| (0, 16 * (SHORT_OPEN_BLOCKS + tail)));
            for (aad_len, msg_len) in [(13, 100), (300, 128 * 3 + 16 * 7 + 5)]
                .into_iter()
                .chain(tails)
            {
                let aad = bytes(aad_len);
                let mut msg = bytes(msg_len);
                let tag = ct_qemu::traced(|| seal(&key, &table, &nonce, &aad, &mut msg));
                ct_qemu::traced(|| open(&key, &table, &nonce, &aad, &mut msg, &tag));

                // An IV other than 96 bits, which hashes to a secret counter
                // block.
                ct_qemu::traced(|| {
                    let y0 = initial_counter(&table, &iv);
                    tagged_from::<true>(&key, &table, y0, &aad, &mut msg)
                });
            }

            let gcm_key = ct_qemu::traced(|| AesGcm::new(&raw_key));
            let aad = bytes(13);
            for blocks_count in 1..=8 {
                let len = 16 * blocks_count;
                traced_seal_blocks(&key, &table, &nonce, len, &bytes, key_len != 24);

                let mut piece = bytes(len);
                ct_qemu::traced(|| {
                    let mut sealer = State::new(&gcm_key, &nonce, &[&aad]).unwrap();
                    sealer.update(&gcm_key, &mut piece).unwrap();
                    sealer.finish(&gcm_key)
                });
            }
        }
    }

    /// Seals secret whole blocks of a longer message into a secret GHASH state.
    fn traced_seal_blocks(
        key: &AesKey,
        table: &GhashTable,
        nonce: &[u8; 12],
        len: usize,
        bytes: &impl Fn(usize) -> Vec<u8>,
        expect_taken: bool,
    ) {
        use crate::low::ct_qemu;

        let mut xi: [u8; 16] = bytes(16).try_into().unwrap();
        let mut blocks = bytes(len);
        let orig_xi = xi;
        let orig_blocks = blocks.clone();
        let taken = ct_qemu::traced(|| seal_blocks(key, table, nonce, 2, &mut xi, &mut blocks));
        assert_eq!(
            taken, expect_taken,
            "stitched kernel dispatch for {len} bytes"
        );
        if !taken {
            assert_eq!(xi, orig_xi);
            assert_eq!(blocks, orig_blocks);
        }
    }

    // `seal_blocks` on each path, against CTR a block at a time and the NEON
    // GHASH, from a GHASH state and counters in the middle of a message: the
    // eight-way kernels where the CPU has SHA3, the four-way ones, and AES-192
    // and vpaes, which leave the piece unchanged. Every tail of each kernel's
    // loop, with counters that wrap within a piece or start at zero. A sealer
    // on its own runs only the path the CPU picks.
    #[test]
    fn seal_blocks_matches_model() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        let nonce: [u8; 12] = bytes(12, 4).try_into().unwrap();
        for key_len in [16, 24, 32] {
            let mut raw_key = bytes(key_len, 1);
            ct::secret_slice(&mut raw_key);
            let model = AesKey::Vpaes(VpaesKey::new(&raw_key));
            let h = model.encrypt_block(&[0; 16]);
            let model_table = GhashTable::Neon(NeonTable::new(&h));

            // Each path, and whether it has a stitched kernel.
            let mut paths = vec![(
                AesKey::Vpaes(VpaesKey::new(&raw_key)),
                GhashTable::Neon(NeonTable::new(&h)),
                false,
            )];
            if let Some(token) = HaveCryptoExt::check() {
                let detected = PmullTable::new(u128::from_be_bytes(h), token);
                let mut four_way = PmullTable::new(u128::from_be_bytes(h), token);
                four_way.eight_way = None;
                for table in [detected, four_way] {
                    paths.push((
                        AesKey::new(&raw_key),
                        GhashTable::Pmull(table),
                        key_len != 24,
                    ));
                }
            }

            for len in (16..=400).step_by(16).chain([1344, 4096]) {
                for counter in [2, 0, u32::MAX, u32::MAX - 5, u32::MAX - 10] {
                    let plain = bytes(len, 3);
                    let start: [u8; 16] = bytes(16, 5).try_into().unwrap();
                    let mut want = plain.clone();
                    for (i, block) in want.as_chunks_mut::<16>().0.iter_mut().enumerate() {
                        let mut y = [0; 16];
                        y[..12].copy_from_slice(&nonce);
                        y[12..].copy_from_slice(&counter.wrapping_add(i as u32).to_be_bytes());
                        let pad = model.encrypt_block(&y);
                        *block =
                            (u128::from_ne_bytes(*block) ^ u128::from_ne_bytes(pad)).to_ne_bytes();
                    }
                    let mut ghash = Ghash::new(&model_table);
                    ghash.current = start;
                    ghash.add(&want);
                    let want_xi = ct::into_public(ghash.current);
                    ct::public_slice(&mut want);

                    for (path, (key, table, stitched)) in paths.iter().enumerate() {
                        let what = format!("{key_len} path {path} {len} {counter:x}");
                        let (mut got, mut xi) = (plain.clone(), start);
                        let taken = seal_blocks(key, table, &nonce, counter, &mut xi, &mut got);
                        assert_eq!(taken, *stitched, "{what}");
                        ct::public_slice(&mut got);
                        let xi = ct::into_public(xi);
                        if taken {
                            assert_eq!((&got, xi), (&want, want_xi), "{what}");
                        } else {
                            assert_eq!((&got, xi), (&plain, start), "{what}");
                        }
                    }
                }
            }
        }
    }

    // An IV other than 96 bits hashes to a counter block whose 32-bit
    // counter may wrap within one message, as GCM's increment does mod 2^32
    // without carrying into the rest of the block: on both paths, at lengths
    // that wrap within the short path, the kernels' eight- and four-block
    // loops, and their tails, or not at all.
    #[test]
    fn counter_wraps() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for key_len in [16, 24, 32] {
            let key = bytes(key_len, 1);
            let vpaes = AesKey::Vpaes(VpaesKey::new(&key));
            let h = vpaes.encrypt_block(&[0; 16]);
            let mut paths = vec![(vpaes, GhashTable::Neon(NeonTable::new(&h)))];
            if let Some(token) = HaveCryptoExt::check() {
                let pmull = PmullTable::new(u128::from_be_bytes(h), token);
                paths.push((AesKey::new(&key), GhashTable::Pmull(pmull)));
            }

            for (key, table) in &paths {
                for start in [0xffff_ffffu32, 0xffff_fffe, 0xffff_fff9, 0xffff_ff00, 7] {
                    for msg_len in [3, 16, 17, 48, 100, 128, 200, 300, 1000] {
                        let mut y0: [u8; 16] = bytes(16, msg_len as u32).try_into().unwrap();
                        y0[12..].copy_from_slice(&start.to_be_bytes());
                        let aad = bytes(17, 2);
                        let plain = bytes(msg_len, 3);
                        let what = format!("{key_len} {start:x} {msg_len}");
                        let (want, want_tag) =
                            gcm_model(|b| key.encrypt_block(b), &y0, &aad, &plain);

                        let mut got = plain.clone();
                        let tag = tagged_from::<true>(key, table, y0, &aad, &mut got);
                        assert_eq!((&got, tag), (&want, want_tag), "{what}");

                        let tag = tagged_from::<false>(key, table, y0, &aad, &mut got);
                        assert_eq!((&got, tag), (&plain, want_tag), "{what}");
                    }
                }
            }
        }
    }
}
