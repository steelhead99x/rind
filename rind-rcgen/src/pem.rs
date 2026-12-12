//! PEM as rcgen's `pem` crate (4.0) reads and writes it, with base64ct's
//! constant-time base64 in place of `pem`'s, which indexes a table with each
//! secret character.
//!
//! Parsing accepts exactly what `pem::parse` does: text around the block, any
//! label, RFC 1421 headers, and any line wrapping or whitespace. Finding the
//! delimiters and whitespace compares secret characters with public ones,
//! which reveals only where they sit.

use base64ct::{Base64, Encoding};
use rcgen::Error;
use zeroize::Zeroizing;

/// Decodes the first PEM block in `pem`, as `pem::parse` does, into a buffer
/// wiped when dropped.
// Never inlined, so that `admin/ctgrind.supp` can name the frame its
// suppressions end in, whatever the build inlines into the callers.
#[inline(never)]
pub(crate) fn decode(pem: &str) -> Result<Zeroizing<Vec<u8>>, Error> {
    let malformed = || Error::PemError("malformedframing".to_string());
    let input = pem.as_bytes();
    let (input, _) = read_until(input, b"-----BEGIN ").ok_or_else(malformed)?;
    let (input, begin) = read_until(input, b"-----").ok_or_else(malformed)?;
    let input = skip_whitespace(input);
    let (input, payload) = read_until(input, b"-----END ").ok_or_else(malformed)?;
    let (headers, data) = match read_until(payload, b"\n\n") {
        Some((data, headers)) => (headers, data),
        None => match read_until(payload, b"\r\n\r\n") {
            Some((data, headers)) => (headers, data),
            None => (&[][..], payload),
        },
    };
    let (_, end) = read_until(input, b"-----").ok_or_else(malformed)?;

    // Checked in `pem`'s order, so malformed input reports the same error.
    if begin.is_empty() {
        return Err(Error::PemError("missing BEGIN tag".to_string()));
    }
    if end.is_empty() {
        return Err(Error::PemError("missing END tag".to_string()));
    }
    // A BEGIN line missing its closing hyphens runs the tag on into the
    // base64, so the error names neither tag.
    if begin != end {
        return Err(Error::PemError(
            "mismatching BEGIN and END tags".to_string(),
        ));
    }

    // `data` lies between ASCII delimiters, so it is a slice of `pem` at
    // character boundaries. One `get` over its whole range keeps release
    // builds branch-free on its first, secret, byte; a `get(at..)` branches.
    let at = data.as_ptr().addr().checked_sub(pem.as_ptr().addr());
    let range = at.and_then(|at| Some(at..at.checked_add(data.len())?));
    let data = range
        .and_then(|range| pem.get(range))
        .ok_or_else(malformed)?;
    let base64 = strip_whitespace(data);
    // Three bytes for each four characters, rounded up: room for any valid
    // base64, so nothing reallocates and frees an unwiped copy.
    let mut der = Zeroizing::new(vec![0; base64.len().div_ceil(4).saturating_mul(3)]);
    let len = Base64::decode(base64.as_bytes(), &mut der)
        .map_err(|e| Error::PemError(format!("invalid data: {e}")))?
        .len();
    der.truncate(len);

    // `pem` reads headers line by line, each needing a colon. Text before a
    // blank line inside the base64 lands here too, so the error names no line.
    if headers
        .split_inclusive(|&c| c == b'\n')
        .any(|line| !line.contains(&b':'))
    {
        return Err(Error::PemError("invalid header".to_string()));
    }
    Ok(der)
}

/// Encodes `contents` as `pem::encode_config` does, with rcgen's line endings.
///
/// The output is sized up front and each line encoded straight into it, so
/// no partial copy of a private key is freed along the way.
pub(crate) fn encode(label: &str, contents: &[u8]) -> String {
    /// The bytes that encode to one 64-character line.
    const LINE_BYTES: usize = 48;
    let line_ending = if cfg!(target_family = "windows") {
        "\r\n"
    } else {
        "\n"
    };
    let lines = contents.len().div_ceil(LINE_BYTES);
    let len = [
        "-----BEGIN -----".len(),
        "-----END -----".len(),
        label.len().saturating_mul(2),
        Base64::encoded_len(contents),
        lines.saturating_add(2).saturating_mul(line_ending.len()),
    ]
    .iter()
    .fold(0, |total: usize, part| total.saturating_add(*part));
    let mut out = String::with_capacity(len);
    for part in ["-----BEGIN ", label, "-----", line_ending] {
        out.push_str(part);
    }
    let mut line = [0; 64];
    for chunk in contents.chunks(LINE_BYTES) {
        // 48 bytes or fewer always fit in 64 characters.
        out.push_str(Base64::encode(chunk, &mut line).unwrap_or_default());
        out.push_str(line_ending);
    }
    for part in ["-----END ", label, "-----", line_ending] {
        out.push_str(part);
    }
    out
}

/// `data` without the Unicode whitespace `pem` strips, in a buffer wiped when
/// dropped. Joining the runs between whitespace, rather than filtering
/// characters, keeps the length public: a branch-free filter would count each
/// kept character from its secret value.
fn strip_whitespace(data: &str) -> Zeroizing<String> {
    let mut out = Zeroizing::new(String::with_capacity(data.len()));
    for run in data.split(char::is_whitespace) {
        out.push_str(run);
    }
    out
}
/// `pem`'s `[ \t\n\r]*`.
fn skip_whitespace(mut input: &[u8]) -> &[u8] {
    while let [b' ' | b'\t' | b'\n' | b'\r', rest @ ..] = input {
        input = rest;
    }
    input
}

/// Splits `input` at the first `marker`, returning what follows it and what
/// precedes it. Like `pem`'s, a partial match that fails restarts after the
/// failing byte rather than at it, so `------BEGIN ` holds no `-----BEGIN `.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "callers pass a nonempty marker, and found < marker.len() at each read since reaching it returns; found <= index + 1 <= input.len()"
)]
fn read_until<'a>(input: &'a [u8], marker: &[u8]) -> Option<(&'a [u8], &'a [u8])> {
    let mut found = 0;
    for (index, &byte) in input.iter().enumerate() {
        if byte == marker[found] {
            found += 1;
        } else {
            found = 0;
        }
        if found == marker.len() {
            return Some((&input[index + 1..], &input[..index + 1 - found]));
        }
    }
    None
}

#[cfg(test)]
mod test;
