// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::zeroise::Zeroable;

/// An `Option<T>` that a wiped value may hold: all-bits-zero is `None`.
///
/// Rust promises no tag for `Option<T>`'s `None` unless `T` is a pointer,
/// and `repr(u8)` puts this one's at zero.
#[repr(u8)]
pub(crate) enum ZeroableOption<T> {
    None = 0,
    Some(T) = 1,
}

// SAFETY: all-zero is the `None` variant, at tag zero, which holds nothing.
unsafe impl<T> Zeroable for ZeroableOption<T> {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::zeroise_value;

    #[test]
    fn wiped_is_none() {
        let mut value = ZeroableOption::Some([0xffu8; 32]);
        zeroise_value(&mut value);
        assert!(matches!(value, ZeroableOption::None));
    }
}
