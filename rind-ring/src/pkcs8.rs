//! PKCS#8 private key documents.

use zeroize::Zeroize;

/// ring's capacity: a P-384 document, the longest.
const MAX_LEN: usize = 185;

/// A PKCS#8 private key document, wiped on drop.
///
/// Held inline, as ring's is, so generating one needs no allocator.
pub struct Document {
    bytes: [u8; MAX_LEN],
    len: usize,
}

/// The DER around the two fixed-length fields of a key's document, as ring's
/// own templates hold it.
pub(crate) struct Template {
    /// Before the private key.
    prefix: &'static [u8],
    /// Between the private key and the public key, which ends the document.
    middle: &'static [u8],
}

/// PKCS#8 v2 (RFC 8410), with the public key as `[1] IMPLICIT`.
pub(crate) static ED25519: Template = Template {
    prefix: &[
        0x30, 0x51, 0x02, 0x01, 0x01, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04,
        0x20,
    ],
    middle: &[0x81, 0x21, 0x00],
};

/// PKCS#8 v1 around an `ECPrivateKey` (RFC 5915) that names no curve itself.
pub(crate) static P256: Template = Template {
    prefix: &[
        0x30, 0x81, 0x87, 0x02, 0x01, 0x00, 0x30, 0x13, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d,
        0x02, 0x01, 0x06, 0x08, 0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07, 0x04, 0x6d, 0x30,
        0x6b, 0x02, 0x01, 0x01, 0x04, 0x20,
    ],
    middle: &[0xa1, 0x44, 0x03, 0x42, 0x00],
};

/// As [`P256`], on P-384.
pub(crate) static P384: Template = Template {
    prefix: &[
        0x30, 0x81, 0xb6, 0x02, 0x01, 0x00, 0x30, 0x10, 0x06, 0x07, 0x2a, 0x86, 0x48, 0xce, 0x3d,
        0x02, 0x01, 0x06, 0x05, 0x2b, 0x81, 0x04, 0x00, 0x22, 0x04, 0x81, 0x9e, 0x30, 0x81, 0x9b,
        0x02, 0x01, 0x01, 0x04, 0x30,
    ],
    middle: &[0xa1, 0x64, 0x03, 0x62, 0x00],
};

impl Document {
    /// Fills `template` with a key rind encoded for its algorithm.
    #[expect(
        clippy::expect_used,
        reason = "P-384's document, the longest, fills the buffer"
    )]
    pub(crate) fn new(template: &Template, private_key: &[u8], public_key: &[u8]) -> Self {
        let mut document = Self {
            bytes: [0; MAX_LEN],
            len: 0,
        };
        let mut rest = document.bytes.as_mut_slice();
        for part in [template.prefix, private_key, template.middle, public_key] {
            let (out, after) = rest
                .split_at_mut_checked(part.len())
                .expect("P-384's document, the longest, fills the buffer");
            out.copy_from_slice(part);
            rest = after;
        }
        let unused = rest.len();
        document.len = MAX_LEN.saturating_sub(unused);
        document
    }
}

impl AsRef<[u8]> for Document {
    #[expect(clippy::expect_used, reason = "`new` held the length to the buffer's")]
    fn as_ref(&self) -> &[u8] {
        self.bytes
            .get(..self.len)
            .expect("`new` held the length to the buffer's")
    }
}

impl Drop for Document {
    fn drop(&mut self) {
        self.bytes.zeroize();
        self.len.zeroize();
    }
}

#[cfg(test)]
mod test;
