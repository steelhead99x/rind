// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! A NIST curve private key's encodings, SEC1's (RFC 5915) `ECPrivateKey`
//! alone or in PKCS#8, which ECDSA and ECDH keys share.

use super::asn1::der;
use super::asn1::{self, Tag};
use super::curve::{MAX_SCALAR_LEN, MAX_UNCOMPRESSED_PUBLIC_KEY_LEN};
use super::pkcs8;
use crate::error::{Error, KeyFormatError};
use crate::low::ct;

/// The longest `ECPrivateKey`: P-521's scalar and uncompressed point, and
/// its curve.
pub(crate) const MAX_LEN: usize = MAX_SCALAR_LEN + MAX_UNCOMPRESSED_PUBLIC_KEY_LEN + 128;

/// Decompresses an X9.62 compressed point on one curve to its uncompressed
/// encoding, written to the start of the output.
pub(crate) type Decompress = for<'a> fn(&[u8], &'a mut [u8]) -> Result<&'a [u8], Error>;

/// `encoded`, an X9.62 point, as its uncompressed encoding: itself, for the
/// curve's parser to check, or the compressed point `decompress` checks and
/// decompresses into `output`, or the hybrid point [`hybrid`] rewrites there.
pub(crate) fn uncompressed<'a>(
    encoded: &'a [u8],
    decompress: Decompress,
    output: &'a mut [u8],
) -> Result<&'a [u8], Error> {
    match encoded.first() {
        Some(0x04) => Ok(encoded),
        Some(0x02 | 0x03) => decompress(encoded, output),
        Some(0x06 | 0x07) => hybrid(encoded, output),
        Some(_) => Err(KeyFormatError::PointEncoding.into()),
        None => Err(KeyFormatError::WrongLength.into()),
    }
}

/// `encoded`, an X9.62 hybrid point, as the uncompressed one with its
/// coordinates, written to the start of `output`, as aws-lc reads it.
///
/// A hybrid point's prefix, `0x06` or `0x07`, repeats the parity of `y` that
/// its last byte already gives, so one that disagrees is refused. The curve's
/// parser then checks the length and that the point is on the curve.
pub(crate) fn hybrid<'a>(encoded: &[u8], output: &'a mut [u8]) -> Result<&'a [u8], Error> {
    if !is_hybrid(encoded) {
        return Err(KeyFormatError::PointEncoding.into());
    }
    // A `let`-`else` rather than `ok_or` and `?`, which Aeneas cannot
    // translate for a mutable borrow.
    let Some(point) = output.get_mut(..encoded.len()) else {
        return Err(KeyFormatError::WrongLength.into());
    };
    point.copy_from_slice(encoded);
    // Indexed rather than through `split_first_mut`, whose reborrow Aeneas
    // cannot translate.
    #[expect(
        clippy::indexing_slicing,
        reason = "point is as long as encoded, which is_hybrid found nonempty"
    )]
    {
        point[0] = 0x04;
    }
    Ok(point)
}

/// Whether `encoded` is a hybrid point whose prefix agrees with its last
/// byte's parity.
///
/// Apart from [`hybrid`], whose output borrow Aeneas cannot carry through
/// this test's branches, so `proofs/` can prove `ecdsa::PublicKey::new`.
fn is_hybrid(encoded: &[u8]) -> bool {
    match encoded.split_first() {
        Some((&prefix @ (0x06 | 0x07), coordinates)) => {
            last(coordinates).is_some_and(|&y| y & 1 == prefix & 1)
        }
        _ => false,
    }
}

/// The last byte of `bytes`, if there is one: an empty slice's index wraps to
/// `usize::MAX`, past any slice's end. Aeneas's library lacks `last`.
fn last(bytes: &[u8]) -> Option<&u8> {
    bytes.get(bytes.len().wrapping_sub(1))
}

/// A decoded `ECPrivateKey`: its scalar's bytes, and the public key it
/// carries, if any.
pub(crate) struct Decoded<'a> {
    pub(crate) private_key: &'a [u8],
    pub(crate) public_key: Option<&'a [u8]>,
}

/// The `[0] EXPLICIT` curve and the `[1] EXPLICIT` public key.
const CURVE: u8 = Tag::CONTEXT_SPECIFIC | Tag::CONSTRUCTED;
const PUBLIC_KEY: u8 = Tag::CONTEXT_SPECIFIC | Tag::CONSTRUCTED | 1;

/// Decodes an `ECPrivateKey`, refused if it names a curve other than `curve`.
pub(crate) fn decode<'a>(der: &'a [u8], curve: &asn1::ObjectId) -> Result<Decoded<'a>, Error> {
    let (named, key) = match read(der) {
        Ok(key) => key,
        Err(e) => return Err(KeyFormatError::Asn1(e).into()),
    };
    match named {
        None => Ok(key),
        Some(named) if named == *curve => Ok(key),
        Some(_) => Err(KeyFormatError::MismatchedSec1Curve.into()),
    }
}

/// Reads an `ECPrivateKey` and the curve it names, if any.
fn read(der: &[u8]) -> Result<(Option<asn1::ObjectId>, Decoded<'_>), asn1::Error> {
    let (body, after) = der::read_seq(der)?;
    let (v1, rest) = der::read_version(body)?;
    if !v1 {
        return Err(asn1::Error::UnhandledEnumValue);
    }
    let (private_key, rest) = der::read_octet_string(rest)?;
    let (curve, rest) = read_curve(rest)?;
    let public_key = read_public_key(rest)?;
    der::end(after)?;
    Ok((
        curve,
        Decoded {
            private_key,
            public_key,
        },
    ))
}

/// Reads the curve, if there is one.
fn read_curve(input: &[u8]) -> Result<(Option<asn1::ObjectId>, &[u8]), asn1::Error> {
    if let Some(&tag) = input.first()
        && tag == CURVE
    {
        let (body, rest) = der::read_tlv(CURVE, input)?;
        let (oid, inner) = der::read_oid(body)?;
        der::end(inner)?;
        return Ok((Some(oid), rest));
    }
    Ok((None, input))
}

/// Reads the public key that ends the document, if there is one.
fn read_public_key(input: &[u8]) -> Result<Option<&[u8]>, asn1::Error> {
    match input.first() {
        None => return Ok(None),
        Some(&tag) => {
            if tag != PUBLIC_KEY {
                return Err(asn1::Error::UnexpectedTrailingData);
            }
        }
    }
    let (body, rest) = der::read_tlv(PUBLIC_KEY, input)?;
    let (key, inner) = der::read_bit_string(Tag::BIT_STRING, body)?;
    der::end(inner)?;
    der::end(rest)?;
    Ok(Some(key))
}

/// Decodes a PKCS#8 v1 `ECPrivateKey` on `curve`.
pub(crate) fn decode_pkcs8<'a>(
    der: &'a [u8],
    curve: &asn1::ObjectId,
) -> Result<Decoded<'a>, Error> {
    let key = pkcs8::Key::decode(
        der,
        &[&asn1::oid::id_ecPublicKey],
        Some(asn1::Any::ObjectId(curve.clone())),
    )?;
    decode(key.v1_private_key()?, curve)
}

/// Encodes `private_key`, a fixed-length scalar, and its uncompressed
/// `public_key` as an `ECPrivateKey`, naming `parameters` if given.
///
/// The encoding is written to the start of `output`, and the used span is
/// returned. [`Error::WrongLength`] is returned if `output` is not sufficient
/// to contain the full encoding.
pub(crate) fn encode<'a>(
    private_key: &[u8],
    public_key: &[u8],
    parameters: Option<asn1::ObjectId>,
    output: &'a mut [u8],
) -> Result<&'a [u8], Error> {
    let used =
        write(private_key, public_key, parameters, output).map_err(|_| Error::WrongLength)?;

    // The caller owns the encoding, as with the key's `as_bytes`.
    let output = output.get_mut(..used).ok_or(Error::WrongLength)?;
    ct::public_slice(output);
    Ok(output)
}

fn write(
    private_key: &[u8],
    public_key: &[u8],
    curve: Option<asn1::ObjectId>,
    out: &mut [u8],
) -> Result<usize, asn1::Error> {
    let bits_len = der::bit_string_len(public_key.len());
    // The version's three bytes, then the rest.
    let len = 3usize
        .saturating_add(asn1::encoded_length_for(private_key.len()))
        .saturating_add(curve_len(&curve))
        .saturating_add(asn1::encoded_length_for(bits_len));
    let pos = der::write_seq(out, 0, len)?;
    let pos = der::write_tlv(out, pos, Tag::INTEGER, &[1])?;
    let pos = der::write_octet_string(out, pos, private_key)?;
    let pos = write_curve(out, pos, &curve)?;
    let pos = asn1::begin(out, pos, PUBLIC_KEY, bits_len)?;
    der::write_bit_string(out, pos, Tag::BIT_STRING, public_key)
}

/// The length [`write_curve`] writes.
fn curve_len(curve: &Option<asn1::ObjectId>) -> usize {
    match curve {
        None => 0,
        Some(oid) => asn1::encoded_length_for(asn1::encoded_length_for(oid.as_ref().len())),
    }
}

/// Writes the field [`read_curve`] reads, if there is a curve.
fn write_curve(
    out: &mut [u8],
    pos: usize,
    curve: &Option<asn1::ObjectId>,
) -> Result<usize, asn1::Error> {
    match curve {
        None => Ok(pos),
        Some(oid) => {
            let oid = oid.as_ref();
            let pos = asn1::begin(out, pos, CURVE, asn1::encoded_length_for(oid.len()))?;
            der::write_tlv(out, pos, Tag::OBJECT_ID, oid)
        }
    }
}

/// Encodes a key as [`encode`] does, in PKCS#8 v1 on `curve`.
pub(crate) fn encode_pkcs8<'a>(
    private_key: &[u8],
    public_key: &[u8],
    curve: asn1::ObjectId,
    output: &'a mut [u8],
) -> Result<&'a [u8], Error> {
    let mut sec1_buf = [0u8; MAX_LEN];
    let sec1 = encode(private_key, public_key, None, &mut sec1_buf)?;

    let bytes = pkcs8::Key::construct(
        sec1,
        None,
        asn1::oid::id_ecPublicKey.clone(),
        Some(asn1::Any::ObjectId(curve)),
    )
    .encode(output)?;
    Ok(bytes)
}

/// Whether `encoded`, an X9.62 uncompressed, compressed, or hybrid point, is
/// `uncompressed`.
///
/// A compressed point is `x` and the parity of `y`, which name at most
/// one point, so comparing them with `uncompressed`'s matches exactly the
/// encodings that decompress to it, with no square root. A hybrid point is
/// both coordinates and, again, the parity of `y`, which must agree with
/// them, as [`hybrid`] requires.
pub(crate) fn is_public_key(uncompressed: &[u8], encoded: &[u8]) -> bool {
    let Some((_, xy)) = uncompressed.split_first() else {
        return false;
    };
    let (x, y) = xy.split_at(xy.len() / 2);
    match encoded.split_first() {
        Some((&tag @ (0x02 | 0x03), compressed)) => {
            compressed == x && last(y).is_some_and(|&y| tag == 0x02 | (y & 1))
        }
        Some((&tag @ (0x06 | 0x07), coordinates)) => {
            coordinates == xy && last(y).is_some_and(|&y| tag == 0x06 | (y & 1))
        }
        _ => encoded == uncompressed,
    }
}

#[cfg(test)]
mod test;
