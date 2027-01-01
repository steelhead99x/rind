//! Reads the first private key in a PEM file, as object_store's aws-lc-rs
//! provider does with rustls-pki-types' `PrivateKeyDer::from_pem_slice`, but
//! into buffers wiped when dropped, and decoding the base64 in constant time.
//!
//! rustls-pki-types' grammar, matched here: input splits into lines at each
//! CR or LF. A `-----BEGIN <label>-----` line opens a section (another one
//! relabels it), and a line starting `-----END <label>-----` closes it. Lines
//! outside a section are ignored. A section whose label it does not know is
//! skipped unread; one it knows but that holds no private key has its base64
//! checked, then is skipped. Base64 may hold whitespace anywhere, may omit its
//! padding, and may leave nonzero bits after the last byte.

use base64ct::{Base64Unpadded, Encoding};
use zeroize::Zeroizing;

/// The longest section rustls-pki-types reads, whitespace included.
const MAX_SECTION: usize = 256 * 1024 * 1024;

/// A private key's DER, by format.
pub(crate) enum Key {
    Pkcs8(Zeroizing<Vec<u8>>),
    Pkcs1(Zeroizing<Vec<u8>>),
    Sec1,
}

/// What a section label names, among those rustls-pki-types knows.
#[derive(Clone, Copy)]
enum Kind {
    Pkcs8,
    Pkcs1,
    Sec1,
    /// A certificate, public key, CRL, CSR, or ECH configuration list.
    Public,
}

impl Kind {
    fn from_label(label: &[u8]) -> Option<Self> {
        Some(match label {
            b"PRIVATE KEY" => Self::Pkcs8,
            b"RSA PRIVATE KEY" => Self::Pkcs1,
            b"EC PRIVATE KEY" => Self::Sec1,
            b"CERTIFICATE"
            | b"PUBLIC KEY"
            | b"X509 CRL"
            | b"CERTIFICATE REQUEST"
            | b"ECHCONFIG" => Self::Public,
            _ => return None,
        })
    }
}

/// Returns the first private key in `pem`, or why there is none.
pub(crate) fn first_key(pem: &[u8]) -> Result<Key, &'static str> {
    let mut rest = pem;
    let mut base64 = Zeroizing::new(Vec::with_capacity(section_capacity(pem.len(), MAX_SECTION)));
    loop {
        let (kind, len) =
            next_section(&mut rest, &mut base64, MAX_SECTION)?.ok_or("no items found")?;
        // Whole groups of four characters decode to three bytes each.
        #[expect(clippy::arithmetic_side_effects, reason = "shrinks the length")]
        let mut der = Zeroizing::new(vec![0; base64.len() / 4 * 3]);
        Base64Unpadded::decode(base64.as_slice(), &mut der).or(Err("base64 decode error"))?;
        der.truncate(len);
        match kind {
            Kind::Pkcs8 => return Ok(Key::Pkcs8(der)),
            Kind::Pkcs1 => return Ok(Key::Pkcs1(der)),
            Kind::Sec1 => return Ok(Key::Sec1),
            Kind::Public => {}
        }
    }
}

/// Room for the longest section an input of `len` bytes can hold and the fill
/// `next_section` adds, so its buffer never reallocates, which would free an
/// unwiped copy.
fn section_capacity(len: usize, max_section: usize) -> usize {
    len.min(max_section).saturating_add(3)
}

/// Reads lines from `rest` through the end of the next section with a known
/// label, leaving in `base64` its characters without whitespace or padding
/// and filled with `A`s, which decode to zero bits, to whole groups of four,
/// and returning its label's kind and decoded length.
///
/// Where the line ends, whitespace, padding, and boundaries sit is public, as
/// in rustls-pki-types, so this branches on it. Its own frame, never inlined,
/// so that `admin/ctgrind.supp` can name it; it decodes no base64 itself.
#[inline(never)]
fn next_section(
    rest: &mut &[u8],
    base64: &mut Vec<u8>,
    max_section: usize,
) -> Result<Option<(Kind, usize)>, &'static str> {
    base64.clear();
    let mut label = None;
    let mut read = 0usize;
    loop {
        let Some(line) = next_line(rest) else {
            return match label {
                Some(_) => Err("missing section end marker"),
                None => Ok(None),
            };
        };
        // Base64 holds no `-`, so its lines never reach the longer compares.
        let boundary = line.first() == Some(&b'-');
        if boundary && let Some(after) = line.strip_prefix(b"-----BEGIN ") {
            label = Some(begin_label(after).ok_or("illegal section start")?);
            continue;
        }
        let Some(open) = label else { continue };
        if boundary && is_end(line, open) {
            let Some(kind) = Kind::from_label(open) else {
                label = None;
                read = 0;
                base64.clear();
                continue;
            };
            return Ok(Some((kind, finish(base64)?)));
        }
        read = read.saturating_add(line.len());
        if read > max_section {
            return Err("section too large");
        }
        // `base64` holds at most `read` bytes, so this never reallocates.
        base64.extend(line.iter().filter(|c| !is_whitespace(**c)));
    }
}

/// Splits the next line off `rest`, at its first CR or LF.
fn next_line<'a>(rest: &mut &'a [u8]) -> Option<&'a [u8]> {
    if rest.is_empty() {
        return None;
    }
    let (line, after) = match rest.iter().position(|&c| c == b'\n' || c == b'\r') {
        Some(at) => (rest.get(..at)?, rest.get(at.checked_add(1)?..)?),
        None => (*rest, &[][..]),
    };
    *rest = after;
    Some(line)
}

/// The label of a BEGIN line, given what follows `-----BEGIN `: everything
/// before exactly five closing hyphens, which may have spaces among them.
fn begin_label(after: &[u8]) -> Option<&[u8]> {
    let (mut hyphens, mut end) = (0u8, after.len());
    for (at, &c) in after.iter().enumerate().rev() {
        match c {
            b'-' => {
                hyphens = hyphens.saturating_add(1);
                end = at;
            }
            b' ' => {}
            _ => break,
        }
    }
    (hyphens == 5).then(|| after.get(..end)).flatten()
}

/// Whether `line` starts `-----END <label>-----`.
fn is_end(line: &[u8], label: &[u8]) -> bool {
    line.strip_prefix(b"-----END ")
        .and_then(|rest| rest.strip_prefix(label))
        .is_some_and(|rest| rest.starts_with(b"-----"))
}

/// rustls-pki-types' base64 whitespace: tab through carriage return, and space.
fn is_whitespace(c: u8) -> bool {
    matches!(c, b'\t'..=b'\r' | b' ')
}

/// Checks the padding of the base64 in `base64` and swaps it, and any
/// characters it omits, for `A`s, returning how many bytes it decodes to.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "padding is at most the length, and the rest stays within three more than it"
)]
fn finish(base64: &mut Vec<u8>) -> Result<usize, &'static str> {
    const INVALID: &str = "base64 decode error";
    let padding = base64.iter().rev().take_while(|&&c| c == b'=').count();
    let data = base64.len() - padding;
    // Padding fills out the last group of four, with at least two characters
    // of data in it; one character alone is never whole.
    let valid = match padding {
        0 => data % 4 != 1,
        1 | 2 => base64.len().is_multiple_of(4),
        _ => false,
    };
    if !valid {
        return Err(INVALID);
    }
    base64.truncate(data);
    base64.resize(data.div_ceil(4) * 4, b'A');
    // Each character carries six bits; leftover bits make no byte.
    Ok(data * 6 / 8)
}

#[cfg(test)]
mod test;
