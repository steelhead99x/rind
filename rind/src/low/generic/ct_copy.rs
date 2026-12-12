// Written for Graviola by Joe Birr-Pixton, 2026.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::hint::black_box;

// The negations wrap, since a debug build's overflow check would branch on
// the secret.

/// Copy `if_false` into `output` if `cond` is 0, keeping `output` if it is 1.
/// `cond` is a word, not a bool: PowerPC makes a bool a value with a branch.
// Indexed rather than zipped, which Aeneas cannot translate.
#[allow(
    clippy::needless_range_loop,
    reason = "indexes, for Aeneas, as the comment above says"
)]
#[expect(clippy::indexing_slicing, reason = "i < N, the length of both arrays")]
pub(crate) fn ct_copy<const N: usize>(cond: u64, output: &mut [u8; N], if_false: &[u8; N]) {
    let mask = black_box(cond).wrapping_neg() as u8;
    for i in 0..N {
        output[i] = if_false[i] ^ (mask & (output[i] ^ if_false[i]));
    }
}

/// Return `bit ? if_set : if_unset`.
pub(crate) fn ct_select_i16(bit: u8, if_set: i16, if_unset: i16) -> i16 {
    let mask = (black_box(bit as i32).wrapping_neg() >> 16) as u16;
    let if_set = if_set as u16;
    let if_unset = if_unset as u16;
    (if_unset ^ (mask & (if_set ^ if_unset))) as i16
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    #[test]
    fn selects_every_byte_independently() {
        // every byte position must follow the condition, including 0x00/0xff
        // values that could expose a broken mask.
        let mut output = [0x00, 0xff, 0xaa, 0x55, 0x01, 0x80];
        let if_false = [0xff, 0x00, 0x55, 0xaa, 0x80, 0x01];

        let mut kept = output;
        ct_copy(1, &mut kept, &if_false);
        assert_eq!(kept, output);

        ct_copy(0, &mut output, &if_false);
        assert_eq!(output, if_false);
    }

    #[test]
    fn select_bit_set_returns_if_set() {
        for bit in 1..=0xff {
            assert_eq!(ct_select_i16(bit, 1234, -5678), 1234);
        }
    }

    #[test]
    fn select_covers_full_i16_range() {
        // exercise the extremes and sign-bit-heavy values to catch a broken
        // mask in any bit position.
        let interesting = [
            0i16,
            1,
            -1,
            i16::MAX,
            i16::MIN,
            0x5555u16 as i16,
            0xaaaau16 as i16,
            0x00ff,
            -256,
        ];
        for &set in &interesting {
            for &unset in &interesting {
                assert_eq!(ct_select_i16(1, set, unset), set);
                assert_eq!(ct_select_i16(0, set, unset), unset);
            }
        }
    }
}
