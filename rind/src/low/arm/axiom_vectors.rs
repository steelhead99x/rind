// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! `axiom_vectors.txt`'s calls, which the tests beside the wrappers run and
//! `admin/test-hol-axioms-armv7.lean` evaluates the generated axioms on.

/// Each call of the wrapper `axiom` is about: its fields' bytes, in order.
pub(super) fn calls<const N: usize>(axiom: &str) -> Vec<[Vec<u8>; N]> {
    let calls: Vec<_> = include_str!("axiom_vectors.txt")
        .lines()
        .filter_map(|line| line.strip_prefix(axiom)?.strip_prefix(' '))
        .map(|fields| {
            let fields: Vec<_> = fields.split(' ').map(unhex).collect();
            fields.try_into().expect("the axiom's fields")
        })
        .collect();
    assert!(!calls.is_empty(), "no calls of {axiom}");
    calls
}

/// The little-endian words `bytes` holds.
pub(super) fn words<const N: usize>(bytes: &[u8]) -> [u64; N] {
    assert_eq!(bytes.len(), 8 * N);
    core::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..][..8].try_into().unwrap()))
}

fn unhex(hex: &str) -> Vec<u8> {
    assert_eq!(hex.len() % 2, 0);
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}
