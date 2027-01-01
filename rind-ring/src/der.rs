//! The little DER that ring's API needs rind-ring to read itself: a PKCS#8
//! document's version, an RSA one's algorithm, an ECDSA PKCS#8
//! document's public key, and an Ed25519 PKCS#8 document's structure, whose
//! secret seed it slices out but never branches on.

use crate::error::{self, KeyRejected};
use crate::io::der::Tag::{
    BitString, ContextSpecific1, ContextSpecificConstructed0, ContextSpecificConstructed1, Integer,
    OctetString, Sequence,
};
use crate::io::der::expect_tag_and_get_value as read;

/// Refuses a PKCS#8 v2 document, as ring's ECDSA and RSA loaders do, where
/// rind follows aws-lc-rs in taking one without its public key.
pub(crate) fn pkcs8_v1_only(der: &[u8]) -> Result<(), KeyRejected> {
    let mut outer = untrusted::Reader::new(untrusted::Input::from(der));
    let version = read(&mut outer, Sequence)
        .and_then(|body| read(&mut untrusted::Reader::new(body), Integer));
    match version.map(|version| version.as_slice_less_safe()) {
        Ok([1]) => Err(KeyRejected::version_not_supported()),
        // rind refuses anything else that is not version 1.
        _ => Ok(()),
    }
}

/// Refuses an RSA PKCS#8 document unless it is version 1 and names
/// `rsaEncryption`, as ring does, where rind also takes `id-RSAES-OAEP` and
/// `id-ea-rsa`. ring names a wrong algorithm before a v2 document.
pub(crate) fn rsa_pkcs8(der: &[u8]) -> Result<(), KeyRejected> {
    /// 1.2.840.113549.1.1.1, then `NULL`.
    const ALGORITHM: &[u8] = &[
        0x06, 0x09, 0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01, 0x05, 0x00,
    ];

    let mut outer = untrusted::Reader::new(untrusted::Input::from(der));
    let parts = read(&mut outer, Sequence).and_then(|body| {
        let mut body = untrusted::Reader::new(body);
        Ok((read(&mut body, Integer)?, read(&mut body, Sequence)?))
    });
    match parts.map(|(v, id)| (v.as_slice_less_safe(), id.as_slice_less_safe())) {
        Ok(([0 | 1], id)) if id != ALGORITHM => Err(KeyRejected::wrong_algorithm()),
        // rind refuses a document these parts cannot be read from.
        _ => pkcs8_v1_only(der),
    }
}

/// The public key in an ECDSA PKCS#8 document's `ECPrivateKey`, if it has one.
///
/// rind has already checked the document; this only finds the field, and
/// skips the private key without reading it.
pub(crate) fn ecdsa_pkcs8_public_key(der: &[u8]) -> Option<&[u8]> {
    fn ec_private_key<'a>(
        input: &mut untrusted::Reader<'a>,
    ) -> Result<&'a [u8], error::Unspecified> {
        read(input, Integer)?;
        read(input, OctetString)?;
        if input.peek(ContextSpecificConstructed0.into()) {
            read(input, ContextSpecificConstructed0)?;
        }
        let bits = read(input, ContextSpecificConstructed1)?
            .read_all(error::Unspecified, |bits| read(bits, BitString))?;
        match bits.as_slice_less_safe() {
            [0, public_key @ ..] => Ok(public_key),
            _ => Err(error::Unspecified),
        }
    }
    untrusted::Input::from(der)
        .read_all(error::Unspecified, |outer| {
            read(outer, Sequence)?.read_all(error::Unspecified, |input| {
                read(input, Integer)?;
                read(input, Sequence)?;
                let key = read(input, OctetString)?;
                input.skip_to_end();
                key.read_all(error::Unspecified, |key| {
                    read(key, Sequence)?.read_all(error::Unspecified, ec_private_key)
                })
            })
        })
        .ok()
}

/// An Ed25519 PKCS#8 document's parts, as ring reads them.
pub(crate) struct Ed25519Pkcs8<'a> {
    /// The 32-byte seed, or another length the caller refuses.
    pub(crate) seed: &'a [u8],
    /// The public key, which only a v2 document carries.
    pub(crate) public_key: Option<&'a [u8]>,
}

/// Reads an Ed25519 PKCS#8 document as ring does, which rind's stricter
/// parser does not: a v2 public key may be tagged `[1] EXPLICIT`, as early
/// ring versions wrote it.
///
/// `v1` says whether a v1 document, which carries no public key, is taken.
/// The seed is only sliced out, never branched on.
pub(crate) fn ed25519_pkcs8(der: &[u8], v1: bool) -> Result<Ed25519Pkcs8<'_>, KeyRejected> {
    const ALGORITHM: &[u8] = &[0x06, 0x03, 0x2b, 0x65, 0x70];

    let invalid = |_| KeyRejected::invalid_encoding();
    let mut outer = untrusted::Reader::new(untrusted::Input::from(der));
    let mut input = untrusted::Reader::new(read(&mut outer, Sequence).map_err(invalid)?);
    if !outer.at_end() {
        return Err(KeyRejected::invalid_encoding());
    }

    let version = match read(&mut input, Integer)
        .map_err(invalid)?
        .as_slice_less_safe()
    {
        [version @ (0 | 1)] => *version,
        [2..=0x7f] => return Err(KeyRejected::version_not_supported()),
        _ => return Err(KeyRejected::invalid_encoding()),
    };
    if read(&mut input, Sequence)
        .map_err(invalid)?
        .as_slice_less_safe()
        != ALGORITHM
    {
        return Err(KeyRejected::wrong_algorithm());
    }
    if version == 0 && !v1 {
        return Err(KeyRejected::version_not_supported());
    }

    let seed = read(&mut input, OctetString)
        .and_then(|key| key.read_all(error::Unspecified, |key| read(key, OctetString)))
        .map_err(invalid)?
        .as_slice_less_safe();

    if input.peek(ContextSpecificConstructed0.into()) {
        read(&mut input, ContextSpecificConstructed0).map_err(invalid)?;
    }

    let public_key = match version {
        0 => None,
        _ if input.at_end() => return Err(KeyRejected::public_key_is_missing()),
        _ => {
            // ring's early `[1] EXPLICIT` form, or the `[1] IMPLICIT` one.
            let bits = match input.peek(ContextSpecificConstructed1.into()) {
                true => read(&mut input, ContextSpecificConstructed1).and_then(|bits| {
                    bits.read_all(error::Unspecified, |bits| read(bits, BitString))
                }),
                false => read(&mut input, ContextSpecific1),
            };
            match bits.map_err(invalid)?.as_slice_less_safe() {
                [0, public_key @ ..] => Some(public_key),
                _ => return Err(KeyRejected::invalid_encoding()),
            }
        }
    };
    if !input.at_end() {
        return Err(KeyRejected::invalid_encoding());
    }
    Ok(Ed25519Pkcs8 { seed, public_key })
}

#[cfg(test)]
mod tests {
    use super::ed25519_pkcs8;

    #[test]
    fn ed25519_pkcs8_refuses_the_versions_ring_refuses() {
        // Version 2 is in range but not a version ring reads.
        let oid = tlv(0x06, &[0x2b, 0x65, 0x70]);
        let seed = tlv(0x04, &tlv(0x04, &[0x11; 32]));
        let unsupported = tlv(0x30, &[tlv(0x02, &[2]), tlv(0x30, &oid), seed].concat());
        let Err(error) = ed25519_pkcs8(&unsupported, false) else {
            panic!("version 2 was accepted");
        };
        assert_eq!(error.to_string(), "VersionNotSupported");
    }

    fn tlv(tag: u8, body: &[u8]) -> Vec<u8> {
        assert!(body.len() < 128);
        let mut out = vec![tag, body.len() as u8];
        out.extend_from_slice(body);
        out
    }
}
