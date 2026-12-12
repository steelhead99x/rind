// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! `poly1305_32`'s aligned word load, in a file of its own: that file's debug
//! checks may not sit beside `unsafe` (`low::tests`).

/// `bytes` as words, when it starts on a word and is whole words: Xtensa has
/// no misaligned load, so a block loads as words only then. Where `bytes`
/// starts is public. Not `align_to`, which is a call to `align_offset` at
/// opt-level s, and `admin/esp32s3-poly1305` refuses calls in `blocks`.
#[inline(always)]
pub(super) fn aligned(bytes: &[u8]) -> Option<&[u32]> {
    let ptr = bytes.as_ptr();
    if (ptr.addr() | bytes.len()) & 3 != 0 {
        return None;
    }
    // SAFETY: `ptr` is aligned for `u32` and points at `bytes.len()`
    // initialized bytes, which are `bytes.len() / 4` words, and every bit
    // pattern is a `u32`. The words borrow `bytes`.
    Some(unsafe { core::slice::from_raw_parts(ptr.cast::<u32>(), bytes.len() / 4) })
}
