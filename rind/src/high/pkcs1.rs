// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::hash::{Hash, HashContext};
use crate::Error;
use crate::error::KeyFormatError;
use crate::low::{ct, ct_equal_word};
use crate::mid::rng::RandomSource;

/// This is EMSA-PKCS1-v1_5-ENCODE
///
/// `out` is the modulus-size output buffer.
/// `digest_info` is a constant `DIGESTINFO_*` from this module.
/// `hash` is the hash of the message.
///
/// panics if the encoding cannot fit.  this is not reachable
/// for the combinations of hash functions / key sizes that
/// we support.
#[allow(
    clippy::needless_range_loop,
    reason = "Aeneas cannot translate the iterator it suggests"
)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "digest_info and hash are at most 83 bytes, and the assert puts every index below em_len"
)]
pub(crate) fn encode_pkcs1_sig(out: &mut [u8], digest_info: &[u8], hash: &[u8]) {
    // 1.  Apply the hash function to the message M to produce a hash
    //     value H:
    // (done by caller)

    // 2.  Encode the algorithm ID for the hash function (...)
    // (in fact, we do the common cheat of concatenating the fixed encoding
    // in `digest_info` and the hash.  see `digestinfos_are_correct` below
    // for cross-checking with a full DER encoder.)

    // 3.  If emLen < tLen + 11, output "intended encoded message length
    //     too short" and stop.
    let t_len = digest_info.len() + hash.len();
    let em_len = out.len();
    assert!(em_len >= t_len + 11);

    // 4. Generate an octet string PS consisting of emLen - tLen - 3
    //    octets with hexadecimal value 0xff.  The length of PS will be
    //    at least 8 octets.
    //
    //  5.  Concatenate PS, the DER encoding T, and other padding to form
    //      the encoded message EM as
    //
    //         EM = 0x00 || 0x01 || PS || 0x00 || T.
    //
    // (by index rather than splitting, which Aeneas cannot translate, so
    // `proofs/` can prove RSA verification)

    let t_start = em_len - t_len;
    out[0] = 0x00;
    out[1] = 0x01;
    for i in 2..t_start - 1 {
        out[i] = 0xff;
    }
    out[t_start - 1] = 0x00;
    out[t_start..t_start + digest_info.len()].copy_from_slice(digest_info);
    out[t_start + digest_info.len()..].copy_from_slice(hash);
}

pub(crate) static DIGESTINFO_SHA1: &[u8] = &[
    0x30, 0x21, 0x30, 0x09, 0x06, 0x05, 0x2b, 0x0e, 0x03, 0x02, 0x1a, 0x05, 0x00, 0x04, 0x14,
];

pub(crate) static DIGESTINFO_SHA256: &[u8] = &[
    0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05,
    0x00, 0x04, 0x20,
];

pub(crate) static DIGESTINFO_SHA384: &[u8] = &[
    0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02, 0x05,
    0x00, 0x04, 0x30,
];

pub(crate) static DIGESTINFO_SHA512: &[u8] = &[
    0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03, 0x05,
    0x00, 0x04, 0x40,
];

/// This is EMSA-PSS-ENCODE.
///
/// `MGF` is `MGF1` with hash `H`.
/// `out` is the output buffer of `emLen = ceil(emBits / 8)` octets, where
/// `em_bits` is one less than the modulus bit length.
/// `hash` is the message hash, made by the caller using `H`.
/// `s_len` is the salt length, which `rng` fills.
///
/// A salt too long for `emLen` is refused as the key's size.
///
/// The checked ranges use `get_mut` with explicit matches, as UPSTREAM.md's
/// "Aeneas crashes on a checked mutable split" describes. `rng` is generic
/// rather than `&mut dyn RandomSource` because Aeneas cannot translate calls
/// through `&dyn` ([AeneasVerif/aeneas#1500]).
///
/// [AeneasVerif/aeneas#1500]: https://github.com/AeneasVerif/aeneas/issues/1500
pub(crate) fn encode_pss_sig<H: Hash>(
    out: &mut [u8],
    em_bits: usize,
    rng: &mut (impl RandomSource + ?Sized),
    hash: &[u8],
    s_len: usize,
) -> Result<(), Error> {
    // 1.  If the length of M is greater than the input limitation for the
    //     hash function (2^61 - 1 octets for SHA-1), output "message too
    //     long" and stop.
    // 2.  Let mHash = Hash(M), an octet string of length hLen.
    // (by caller)

    // 3.  If emLen < hLen + sLen + 2, output "encoding error" and stop.
    let refused = Error::from(KeyFormatError::RsaModulus);
    let h_len = hash.len();
    let em_len = out.len();
    let Some(non_hash_len) = em_len.checked_sub(h_len) else {
        return Err(refused);
    };
    let Some(db_len) = non_hash_len.checked_sub(1) else {
        return Err(refused);
    };
    let Some(salt_start) = db_len.checked_sub(s_len) else {
        return Err(refused);
    };
    let Some(ps_len) = salt_start.checked_sub(1) else {
        return Err(refused);
    };

    // 7.  Generate an octet string PS consisting of emLen - sLen - hLen - 2
    //     zero octets. The length of PS may be 0.
    // 8.  Let DB = PS || 0x01 || salt.
    // (laid out first, so step 4 writes the salt in place)
    let Some(ps) = out.get_mut(..ps_len) else {
        return Err(refused);
    };
    ps.fill(0x00);
    let Some(separator) = out.get_mut(ps_len) else {
        return Err(refused);
    };
    *separator = 0x01;

    // 4.  Generate a random octet string salt of length sLen; if sLen = 0,
    //     then salt is the empty string.
    let Some(salt) = out.get_mut(salt_start..db_len) else {
        return Err(refused);
    };
    rng.fill(salt)?;

    // 5.  Let M' = (0x)00 00 00 00 00 00 00 00 || mHash || salt.
    // 6.  Let H = Hash(M').
    let Some(salt) = out.get(salt_start..db_len) else {
        return Err(refused);
    };
    let mut ctx = H::new();
    ctx.update(&[0u8; 8]);
    ctx.update(hash);
    ctx.update(salt);
    let h = ctx.finish();
    let h = h.as_ref();
    assert_eq!(h.len(), h_len);

    // 9.  Let dbMask = MGF(H, emLen - hLen - 1).
    // 10. Let maskedDB = DB \xor dbMask.
    let Some(db) = out.get_mut(..db_len) else {
        return Err(refused);
    };
    mgf1_xor::<H>(h, h_len, db);

    // 11. Set the leftmost 8emLen - emBits bits of the leftmost octet in
    //     maskedDB to zero.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "callers pass em_len = ceil(em_bits / 8), so 8 em_len - em_bits is 0 to 7"
    )]
    let top_mask = u8::MAX >> (8 * em_len - em_bits);
    let Some(first) = out.get_mut(0) else {
        return Err(refused);
    };
    *first &= top_mask;

    // 12. Let EM = maskedDB || H || 0xbc.
    let Some(trailer_offset) = em_len.checked_sub(1) else {
        return Err(refused);
    };
    let Some(h_out) = out.get_mut(db_len..trailer_offset) else {
        return Err(refused);
    };
    h_out.copy_from_slice(h);
    let Some(trailer) = out.get_mut(trailer_offset) else {
        return Err(refused);
    };
    *trailer = 0xbc;

    // 13. Output EM.
    Ok(())
}

/// This is EMSA-PSS-VERIFY.
///
/// `MGF` is `MGF1` with hash `H`.
///
/// `em` is the input and temporary buffer of `emLen = ceil(emBits / 8)`
/// octets, where `em_bits` is one less than the modulus bit length.
///
/// `m_hash` is the message hash, made by the caller using `H`.
///
/// `s_len` is the salt length, or `None` to take any, as the signature's
/// padding has it: the salt is public, so finding its end needs no constant
/// time.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "callers pass em_len = ceil(em_bits / 8) >= 127; past the length check, emLen - hLen - sLen - 2 >= 0 bounds every index"
)]
pub(crate) fn verify_pss_sig<H: Hash>(
    em: &mut [u8],
    em_bits: usize,
    m_hash: &[u8],
    s_len: Option<usize>,
) -> Result<(), Error> {
    // 1.   If the length of M is greater than the input limitation for
    //      the hash function (2^61 - 1 octets for SHA-1), output
    //      "inconsistent" and stop.
    // 2.   Let mHash = Hash(M), an octet string of length hLen.
    // (done by caller)

    // 3.   If emLen < hLen + sLen + 2, output "inconsistent" and stop.
    let em_len = em.len();
    let top_mask = u8::MAX >> (8 * em_len - em_bits);
    let h_len = m_hash.len();
    if em_len < h_len + s_len.unwrap_or(0) + 2 {
        return Err(Error::BadSignature);
    }

    // 4.   If the rightmost octet of EM does not have hexadecimal value
    //      0xbc, output "inconsistent" and stop.
    // (by index, then one split, which Aeneas translates where splitting
    // twice it cannot, so `proofs/` can prove RSA verification)
    if em[em_len - 1] != 0xbc {
        return Err(Error::BadSignature);
    }

    // 5.   Let maskedDB be the leftmost emLen - hLen - 1 octets of EM,
    //      and let H be the next hLen octets.
    let (masked_db, h_bc) = em.split_at_mut(em_len - h_len - 1);
    let h = &h_bc[..h_len];

    // 6.   If the leftmost 8emLen - emBits bits of the leftmost octet in
    //      maskedDB are not all equal to zero, output "inconsistent" and
    //      stop.
    if masked_db[0] & !top_mask != 0x00 {
        return Err(Error::BadSignature);
    }

    // 7.   Let dbMask = MGF(H, emLen - hLen - 1).
    // 8.   Let DB = maskedDB \xor dbMask.
    mgf1_xor::<H>(h, h_len, masked_db);
    let db = masked_db;

    // 9.   Set the leftmost 8emLen - emBits bits of the leftmost octet
    //      in DB to zero.
    db[0] &= top_mask;

    // 10.  If the emLen - hLen - sLen - 2 leftmost octets of DB are not
    //      zero or if the octet at position emLen - hLen - sLen - 1 (the
    //      leftmost position is "position 1") does not have hexadecimal
    //      value 0x01, output "inconsistent" and stop.
    // 11.  Let salt be the last sLen octets of DB.
    // (with any sLen, PS runs to the first nonzero octet)
    let ps_len = match s_len {
        Some(s_len) => em_len - h_len - s_len - 2,
        None => leading_zeroes(db),
    };
    if leading_zeroes(&db[..ps_len]) != ps_len || ps_len >= db.len() || db[ps_len] != 0x01 {
        return Err(Error::BadSignature);
    }
    let salt = &db[ps_len + 1..];

    // 12.  Let

    //         M' = (0x)00 00 00 00 00 00 00 00 || mHash || salt ;

    //      M' is an octet string of length 8 + hLen + sLen with eight
    //      initial zero octets.
    // 13.  Let H' = Hash(M'), an octet string of length hLen.
    let mut ctx = H::new();
    ctx.update(&[0u8; 8]);
    ctx.update(m_hash);
    ctx.update(salt);
    let h_prime = ctx.finish();

    // 14.  If H = H', output "consistent".  Otherwise, output
    //      "inconsistent".
    if h_prime.ct_equal(h) {
        Ok(())
    } else {
        Err(Error::BadSignature)
    }
}

/// The longest message EME-OAEP with `H` fits in `k` octets, the modulus
/// length; RFC 8017 section 7.1.1, step 1b.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "a hash output is at most 64 bytes"
)]
pub(crate) fn oaep_max_message_len<H: Hash>(k: usize) -> usize {
    k.saturating_sub(2 * H::zeroed_output().as_ref().len() + 2)
}

/// This is EME-OAEP encoding, RFC 8017 section 7.1.1, step 2.
///
/// `MGF` is `MGF1` with hash `H`.
/// `out` is the output buffer of `k` octets, the modulus length.
/// `message` is the plaintext, at most [`oaep_max_message_len`] octets.
/// `rng` is used to generate the seed.
pub(crate) fn encode_oaep<H: Hash>(
    out: &mut [u8],
    rng: &mut dyn RandomSource,
    message: &[u8],
    label: &[u8],
) -> Result<(), Error> {
    // 1b.  If mLen > k - 2hLen - 2, output "message too long" and stop.
    let k = out.len();
    let h_len = H::zeroed_output().as_ref().len();
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "h_len is a hash output length, at most 64"
    )]
    let min_k = 2 * h_len + 2;
    if k < min_k || message.len() > oaep_max_message_len::<H>(k) {
        return Err(Error::WrongLength);
    }

    // 2a.  Let lHash = Hash(L), an octet string of length hLen.
    let l_hash = H::hash(label);

    // 2b.  Generate a padding string PS consisting of k - mLen - 2hLen - 2
    //      zero octets.  The length of PS may be zero.
    // 2c.  Concatenate lHash, PS, a single octet with hexadecimal value
    //      0x01, and the message M to form a data block DB of length
    //      k - hLen - 1 octets as
    //
    //         DB = lHash || PS || 0x01 || M.
    // (each split fits, by the check above)
    let (y, rest) = out.split_first_mut().ok_or(Error::WrongLength)?;
    let (seed, db) = rest.split_at_mut_checked(h_len).ok_or(Error::WrongLength)?;
    let (l_hash_out, ps_one_m) = db.split_at_mut_checked(h_len).ok_or(Error::WrongLength)?;
    let ps_one_len = ps_one_m.len().checked_sub(message.len());
    let ps_one_len = ps_one_len.ok_or(Error::WrongLength)?;
    let (ps_one, m_out) = ps_one_m
        .split_at_mut_checked(ps_one_len)
        .ok_or(Error::WrongLength)?;
    let (one, ps) = ps_one.split_last_mut().ok_or(Error::WrongLength)?;
    l_hash_out.copy_from_slice(l_hash.as_ref());
    ps.fill(0x00);
    *one = 0x01;
    m_out.copy_from_slice(message);

    // 2d.  Generate a random octet string seed of length hLen.  It
    //      unmasks the message, so it is as secret.
    rng.fill(seed)?;
    ct::secret_slice(seed);

    // 2e.  Let dbMask = MGF(seed, k - hLen - 1).
    // 2f.  Let maskedDB = DB \xor dbMask.
    mgf1_xor::<H>(seed, h_len, db);

    // 2g.  Let seedMask = MGF(maskedDB, hLen).
    // 2h.  Let maskedSeed = seed \xor seedMask.
    mgf1_xor::<H>(db, h_len, seed);

    // 2i.  Concatenate a single octet with hexadecimal value 0x00,
    //      maskedSeed, and maskedDB to form an encoded message EM of
    //      length k octets as
    //
    //         EM = 0x00 || maskedSeed || maskedDB.
    *y = 0x00;
    Ok(())
}

/// This is EME-OAEP decoding, RFC 8017 section 7.1.2, step 3, in constant
/// time: every bad `em` fails with [`Error::DecryptFailed`], which reveals
/// nothing of `em` until the padding is found valid, so it is no Manger
/// oracle.
///
/// `MGF` is `MGF1` with hash `H`.
/// `em` is the input and temporary buffer of `k` octets, the modulus length.
/// `out` receives the message, and must hold [`oaep_max_message_len`]
/// octets.
pub(crate) fn decode_oaep<'a, H: Hash>(
    em: &mut [u8],
    label: &[u8],
    out: &'a mut [u8],
) -> Result<&'a [u8], Error> {
    // 1c.  If k < 2hLen + 2, output "decryption error" and stop.
    let h_len = H::zeroed_output().as_ref().len();
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "h_len is a hash output length, at most 64"
    )]
    let min_k = 2 * h_len + 2;
    if em.len() < min_k {
        return Err(Error::DecryptFailed);
    }

    // 3a.  If the label L is not provided, let L be the empty string.  Let
    //      lHash = Hash(L), an octet string of length hLen.
    let l_hash = H::hash(label);

    // 3b.  Separate the encoded message EM into a single octet Y, an octet
    //      string maskedSeed of length hLen, and an octet string maskedDB
    //      of length k - hLen - 1 as
    //
    //         EM = Y || maskedSeed || maskedDB.
    // (each split fits, by the check above)
    let (y, rest) = em.split_first_mut().ok_or(Error::DecryptFailed)?;
    let (seed, db) = rest
        .split_at_mut_checked(h_len)
        .ok_or(Error::DecryptFailed)?;

    // 3c.  Let seedMask = MGF(maskedDB, hLen).
    // 3d.  Let seed = maskedSeed \xor seedMask.
    mgf1_xor::<H>(db, h_len, seed);

    // 3e.  Let dbMask = MGF(seed, k - hLen - 1).
    // 3f.  Let DB = maskedDB \xor dbMask.
    mgf1_xor::<H>(seed, h_len, db);

    // 3g.  Separate DB into an octet string lHash' of length hLen, a
    //      (possibly empty) padding string PS consisting of octets with
    //      hexadecimal value 0x00, and a message M as
    //
    //         DB = lHash' || PS || 0x01 || M.
    //
    //      If there is no octet with hexadecimal value 0x01 to separate PS
    //      from M, if lHash does not equal lHash', or if Y is nonzero,
    //      output "decryption error" and stop.
    //
    // Each check folds into `bad`, an all-ones mask once any fails, and
    // the 0x01 is found by a scan of every octet, so neither which check
    // failed nor where PS ends shows until `bad` is revealed.
    let (l_hash_prime, ps_one_m) = db.split_at_checked(h_len).ok_or(Error::DecryptFailed)?;
    let mut bad = !ct_mask(ct_equal_word(l_hash_prime, l_hash.as_ref())) | !ct_is_zero(*y);
    let mut looking = u8::MAX;
    let mut one_index = 0usize;
    for (i, byte) in ps_one_m.iter().enumerate() {
        let is_one = ct_is_zero(*byte ^ 0x01);
        // The mask itself is hidden: LLVM turns a mask it can trace back to
        // a bit into a branch on 32-bit PowerPC.
        let found = ct::opaque(usize::from(looking & is_one & 1).wrapping_neg());
        one_index ^= (one_index ^ i) & found;
        bad |= looking & !is_one & !ct_is_zero(*byte);
        looking &= !is_one;
    }
    bad |= looking;

    if ct::into_public(bad) != 0 {
        return Err(Error::DecryptFailed);
    }

    // The message length is revealed by the plaintext anyway. The scan
    // found the 0x01 at `one_index`, so `m` follows it.
    let one_m = ps_one_m.get(ct::into_public(one_index)..);
    let (_, m) = one_m
        .and_then(<[u8]>::split_first)
        .ok_or(Error::DecryptFailed)?;
    let out = out.get_mut(..m.len()).ok_or(Error::WrongLength)?;
    out.copy_from_slice(m);
    Ok(out)
}

/// All ones if `b` is zero, else zero, without a branch.
fn ct_is_zero(b: u8) -> u8 {
    ct::opaque((u32::from(ct::opaque(b)).wrapping_sub(1) >> 8) as u8)
}

/// All ones if `b` is 1, else zero, without a branch.
fn ct_mask(b: u64) -> u8 {
    ct::opaque(b.wrapping_neg() as u8)
}

/// How many zero octets `bytes` starts with.
///
/// By index rather than through closures, which Aeneas cannot translate, so
/// `proofs/` can prove RSA verification.
#[allow(
    clippy::needless_range_loop,
    reason = "Aeneas cannot translate the iterator it suggests"
)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < bytes.len() from the range, and len counts at most bytes.len()"
)]
fn leading_zeroes(bytes: &[u8]) -> usize {
    let mut len = 0;
    let mut zeroes = true;
    for i in 0..bytes.len() {
        zeroes &= bytes[i] == 0x00;
        len += usize::from(zeroes);
    }
    len
}

/// Compute MGF1-H, and XOR the result into `out`.
///
/// By index rather than zipping chunks, which Aeneas cannot translate, so
/// `proofs/` can prove RSA verification.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "done < out.len() in the loop, len <= h_len = term.len() as callers pass H's output length, and out is far under 2^32 blocks"
)]
fn mgf1_xor<H: Hash>(seed: &[u8], h_len: usize, out: &mut [u8]) {
    let mut counter = 0u32;
    let mut done = 0;
    while done < out.len() {
        let mut ctx = H::new();
        ctx.update(seed);
        ctx.update(&counter.to_be_bytes());
        let term = ctx.finish();
        let term = term.as_ref();

        let len = h_len.min(out.len() - done);
        for i in 0..len {
            out[done + i] ^= term[i];
        }
        done += len;
        counter += 1;
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::high::asn1::{self, Type, oid, pkix};
    use crate::high::hash;
    use crate::mid::rng::SliceRandomSource;

    #[test]
    fn oaep_needs_two_hashes_and_two_bytes() {
        let h_len = 32;
        for k in [h_len + 4, 2 * h_len, 2 * h_len + 1] {
            let mut em = vec![0u8; k];
            let mut rng = SliceRandomSource(&[7; 32]);
            assert_eq!(
                encode_oaep::<hash::Sha256>(&mut em, &mut rng, b"", b""),
                Err(Error::WrongLength),
                "k {k}"
            );
            assert_eq!(
                decode_oaep::<hash::Sha256>(&mut em, b"", &mut []),
                Err(Error::DecryptFailed),
                "k {k}"
            );
        }

        let mut em = vec![0u8; 2 * h_len + 2];
        let mut rng = SliceRandomSource(&[7; 32]);
        encode_oaep::<hash::Sha256>(&mut em, &mut rng, b"", b"").unwrap();
        assert_eq!(
            decode_oaep::<hash::Sha256>(&mut em, b"", &mut []),
            Ok(&[][..])
        );
    }

    /// Each check fails decoding alone, and so do two together.
    #[test]
    fn oaep_refuses_wrong_label_and_nonzero_first_byte() {
        let mut em = [0u8; 128];
        let mut rng = SliceRandomSource(&[7; 32]);
        encode_oaep::<hash::Sha256>(&mut em, &mut rng, b"hi", b"label").unwrap();
        let mut out = [0u8; 128];
        for (y, label) in [
            (0, &b"label"[..]),
            (0, b"other"),
            (1, b"label"),
            (1, b"other"),
        ] {
            let mut em = em;
            em[0] = y;
            let result = decode_oaep::<hash::Sha256>(&mut em, label, &mut out).map(|m| {
                // Only the test compares the plaintext.
                ct::public_bytes(m).into_vec()
            });
            match (y, label) {
                (0, b"label") => assert_eq!(result, Ok(b"hi".to_vec())),
                _ => assert_eq!(result, Err(Error::DecryptFailed), "{y} {label:?}"),
            }
        }
    }

    #[test]
    fn digestinfos_are_correct() {
        for (algorithm, digest_info, hash_len) in [
            (&oid::id_sha1, DIGESTINFO_SHA1, 20),
            (&oid::id_sha256, DIGESTINFO_SHA256, 32),
            (&oid::id_sha384, DIGESTINFO_SHA384, 48),
            (&oid::id_sha512, DIGESTINFO_SHA512, 64),
        ] {
            let hash = [0xaa; 64];
            let hash = &hash[..hash_len];

            let di = pkix::DigestInfo {
                digestAlgorithm: pkix::AlgorithmIdentifier {
                    algorithm: algorithm.clone(),
                    parameters: Some(asn1::Any::Null(asn1::Null)),
                },
                digest: asn1::OctetString::new(hash),
            };

            let mut correct = vec![0; di.encoded_len()];
            di.encode(&mut asn1::Encoder::new(&mut correct)).unwrap();

            assert_eq!([digest_info, hash].concat(), correct, "{algorithm:?}");
        }
    }

    #[test]
    fn pss_encode_test() {
        // from first wycheproof test in rsa_pss_2048_sha256_mgf1_32_test.json
        let mut buf = [0u8; 256];
        let mut seed = SliceRandomSource(
            b"\xc0\x72\x47\xf0\x8b\xfe\xf7\xe3\xb7\xe8\x8a\x75\x4a\x15\xf1\x85\
              \x7f\x93\x5d\x8b\xe6\x40\xe5\x23\x7c\xb1\x6c\x4d\xa9\x6b\xe0\x6d",
        );
        let hash = b"\xe3\xb0\xc4\x42\x98\xfc\x1c\x14\x9a\xfb\xf4\xc8\x99\x6f\xb9\x24\
                     \x27\xae\x41\xe4\x64\x9b\x93\x4c\xa4\x95\x99\x1b\x78\x52\xb8\x55";
        encode_pss_sig::<hash::Sha256>(&mut buf, 2047, &mut seed, hash, 32).unwrap();

        assert_eq!(
            buf,
            [
                0x35, 0x18, 0x38, 0x0b, 0xba, 0x9e, 0xbb, 0x93, 0xd0, 0xc4, 0x11, 0x14, 0x22, 0x3e,
                0x35, 0x26, 0xe7, 0xb9, 0xa1, 0xa5, 0x81, 0xa1, 0xc7, 0x71, 0x36, 0x58, 0xaf, 0xcb,
                0x58, 0x3d, 0x2f, 0x0b, 0x0c, 0x99, 0x50, 0x03, 0x61, 0x1a, 0xba, 0x84, 0x1d, 0xe3,
                0x3a, 0x0c, 0x12, 0xac, 0x9c, 0xaa, 0xb8, 0x23, 0xe8, 0x57, 0xb5, 0x07, 0x4e, 0xe8,
                0x69, 0x13, 0x7d, 0xd6, 0x3b, 0xca, 0xdd, 0x5b, 0x1c, 0xb6, 0xce, 0x0e, 0xa1, 0xe0,
                0xca, 0xf0, 0xfa, 0x8d, 0xf5, 0x41, 0xe9, 0x64, 0x6c, 0x24, 0x82, 0xe3, 0xfd, 0x23,
                0xde, 0x18, 0xe6, 0x39, 0xd0, 0x87, 0x75, 0xc5, 0x58, 0x2f, 0x6b, 0x6f, 0xb1, 0xbf,
                0xa7, 0xf6, 0x1e, 0xaf, 0x04, 0xb5, 0x52, 0xbd, 0x2b, 0x0c, 0x5b, 0x05, 0xb8, 0x47,
                0x9f, 0x28, 0x04, 0x7f, 0x88, 0x61, 0x43, 0x22, 0x51, 0xa7, 0x8b, 0x41, 0x12, 0x61,
                0xa1, 0x7f, 0x5d, 0x8f, 0xd0, 0xc2, 0xdc, 0x6b, 0x17, 0x57, 0xa1, 0x84, 0x9a, 0x19,
                0x95, 0x1a, 0x86, 0x2b, 0x39, 0x79, 0x46, 0x89, 0xf0, 0xb2, 0x62, 0x96, 0xc4, 0x1e,
                0xc0, 0x0f, 0xea, 0x83, 0xe3, 0x90, 0x7a, 0x97, 0xca, 0x7c, 0xc7, 0xae, 0x20, 0xa4,
                0x78, 0x16, 0x22, 0x8f, 0x52, 0x4a, 0x75, 0x7a, 0xc1, 0x6a, 0x7b, 0x30, 0x01, 0xb5,
                0xc3, 0xf2, 0x92, 0x2c, 0xdf, 0x5e, 0x6b, 0xba, 0x52, 0x69, 0xf4, 0x08, 0x1e, 0xe0,
                0xd4, 0x36, 0x4a, 0xcc, 0x9d, 0xef, 0x4f, 0xca, 0x94, 0xec, 0x45, 0x57, 0x74, 0xb3,
                0xbc, 0x6d, 0x2c, 0xc0, 0xaf, 0xad, 0x83, 0x50, 0x38, 0x33, 0xfa, 0xeb, 0x01, 0x08,
                0x96, 0x98, 0x55, 0xa2, 0x15, 0x13, 0x89, 0x73, 0x4e, 0xa9, 0x57, 0x2e, 0xd1, 0x3c,
                0xf4, 0x94, 0xda, 0xd9, 0xc1, 0x63, 0x25, 0x37, 0x4f, 0x2a, 0x1a, 0x35, 0x5e, 0x1e,
                0xf4, 0x22, 0xd7, 0xbc
            ],
        );

        verify_pss_sig::<hash::Sha256>(&mut buf.clone(), 2047, hash, Some(32)).unwrap();
        verify_pss_sig::<hash::Sha256>(&mut buf, 2047, hash, None).unwrap();
    }
}
