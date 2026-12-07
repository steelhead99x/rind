// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//! Reading and writing the `OSSL_PARAM` arrays OpenSSL passes, as its
//! `params.c` does for the types this provider takes and gives.
//!
//! OpenSSL vouches for an array's shape: a null key ends it, and each value
//! is readable for its size, directly or through a pointer as its type
//! specifies. The values themselves are checked as hostile.

use core::ffi::{CStr, c_int, c_uint};
use core::marker::PhantomData;
use core::slice;

use crate::ffi::{
    INTEGER, OCTET_PTR, OCTET_STRING, Param, REAL, UNSIGNED_INTEGER, UTF8_PTR, UTF8_STRING,
};

/// A parameter array OpenSSL passes in, or none.
#[derive(Clone, Copy)]
pub(crate) struct Params<'a> {
    first: *const Param,
    _array: PhantomData<&'a Param>,
}

impl<'a> Params<'a> {
    /// # Safety
    ///
    /// `first` is null or the start of a parameter array valid for `'a`.
    pub(crate) unsafe fn new(first: *const Param) -> Self {
        Self {
            first,
            _array: PhantomData,
        }
    }

    /// The first parameter named `name`, as `OSSL_PARAM_locate_const` finds it.
    pub(crate) fn find(self, name: &CStr) -> Option<&'a Param> {
        // SAFETY: the array is valid for `'a`, per `new`.
        unsafe { locate(self.first, name).as_ref() }
    }

    /// Whether more than one parameter is named `name`, which OpenSSL 3.6's
    /// generated decoders refuse.
    pub(crate) fn repeats(self, name: &CStr) -> bool {
        // SAFETY: the array is valid, per `new`, and a parameter `locate`
        // found is no terminator, so the array goes on past it.
        unsafe {
            let first = locate(self.first, name);
            !first.is_null() && !locate(first.add(1), name).is_null()
        }
    }
}

/// The first parameter named `name` in the array at `first`, or null.
///
/// # Safety
///
/// `first` is null or the start of a parameter array.
unsafe fn locate(first: *const Param, name: &CStr) -> *const Param {
    let mut at = first;
    while !at.is_null() {
        // SAFETY: `at` is in the array, which has not ended yet.
        let key = unsafe { (*at).key };
        if key.is_null() {
            break;
        }
        // SAFETY: a parameter's key is a C string.
        if unsafe { CStr::from_ptr(key) } == name {
            return at;
        }
        // SAFETY: the array goes on to its terminator.
        at = unsafe { at.add(1) };
    }
    core::ptr::null()
}

/// A parameter array OpenSSL passes for this provider to fill, or none.
pub(crate) struct ParamsMut<'a> {
    first: *mut Param,
    _array: PhantomData<&'a mut Param>,
}

impl<'a> ParamsMut<'a> {
    /// # Safety
    ///
    /// `first` is null or the start of a writable parameter array valid for
    /// `'a`.
    pub(crate) unsafe fn new(first: *mut Param) -> Self {
        Self {
            first,
            _array: PhantomData,
        }
    }

    /// The first parameter named `name`, as `OSSL_PARAM_locate` finds it.
    pub(crate) fn find(&mut self, name: &CStr) -> Option<&mut Param> {
        // SAFETY: the array is valid and writable for `'a`, per `new`, and
        // `self` holds the only access to it.
        unsafe { locate(self.first, name).cast_mut().as_mut() }
    }
}

impl Param {
    /// The inline bytes of a parameter of type `data_type`, refused as
    /// another type, without data, or with a size no slice can have.
    fn inline(&self, data_type: c_uint) -> Option<&[u8]> {
        if self.data_type != data_type
            || self.data.is_null()
            || self.data_size > isize::MAX as usize
        {
            return None;
        }
        // SAFETY: a parameter's data is valid for its size, which fits a
        // slice.
        Some(unsafe { slice::from_raw_parts(self.data.cast::<u8>(), self.data_size) })
    }

    /// The bytes of an `OSSL_PARAM_OCTET_STRING`, refused as another type or
    /// without data, as `OSSL_PARAM_get_octet_string` does.
    pub(crate) fn octets(&self) -> Option<&[u8]> {
        self.inline(OCTET_STRING)
    }

    /// Reads inline or referenced key bytes, like `OSSL_PARAM_get_octet_string_ptr`.
    pub(crate) fn key_octets(&self) -> Option<&[u8]> {
        if self.data_type != OCTET_PTR {
            return self.octets();
        }
        if self.data.is_null() || self.data_size > isize::MAX as usize {
            return None;
        }
        // SAFETY: OCTET_PTR data holds a pointer. Its data_size describes
        // the referenced bytes, which remain valid while the parameter lives.
        let bytes = unsafe { self.data.cast::<*const u8>().read_unaligned() };
        if bytes.is_null() {
            return (self.data_size == 0).then_some(&[]);
        }
        // SAFETY: the non-null pointer is valid for data_size bytes, as above.
        Some(unsafe { slice::from_raw_parts(bytes, self.data_size) })
    }

    /// The bytes of an `OSSL_PARAM_UTF8_STRING` up to its first NUL, refused
    /// as another type or without data.
    pub(crate) fn utf8(&self) -> Option<&[u8]> {
        self.utf8_within(usize::MAX)
    }

    /// As [`utf8`](Self::utf8), reading no more than `limit` bytes plus one,
    /// so a longer value is told apart from one of `limit` without a scan of
    /// all of it.
    pub(crate) fn utf8_within(&self, limit: usize) -> Option<&[u8]> {
        let bytes = self.inline(UTF8_STRING)?;
        let bytes = bytes.get(..limit.saturating_add(1)).unwrap_or(bytes);
        bytes.split(|&b| b == 0).next()
    }

    /// As [`utf8_within`](Self::utf8_within), but also reading an
    /// `OSSL_PARAM_UTF8_PTR`, as OpenSSL's `group_new_from_name` takes a
    /// curve name either way. The pointed-to string is read as the C string
    /// OpenSSL reads, whatever the size, and refused when the pointer is null.
    pub(crate) fn name_within(&self, limit: usize) -> Option<&[u8]> {
        if self.data_type != UTF8_PTR {
            return self.utf8_within(limit);
        }
        if self.data.is_null() {
            return None;
        }
        // SAFETY: UTF8_PTR data holds a pointer.
        let name = unsafe { self.data.cast::<*const u8>().read_unaligned() };
        if name.is_null() {
            return None;
        }
        let bound = limit.saturating_add(1);
        let mut len = 0;
        // SAFETY: the pointer is to a NUL-terminated string that lives as long
        // as the parameter, and no byte past its NUL is read.
        while len < bound && unsafe { name.add(len).read() } != 0 {
            len += 1;
        }
        // SAFETY: the `len` bytes just read are in the string.
        Some(unsafe { slice::from_raw_parts(name, len) })
    }

    /// The value of an `OSSL_PARAM_INTEGER` of 1, 2, 4, or 8 bytes, as
    /// `OSSL_PARAM_get_int` reads it, refused if it does not fit a `c_int`.
    pub(crate) fn int(&self) -> Option<c_int> {
        let bytes = self.inline(INTEGER)?;
        let value = match *bytes {
            [a] => i64::from(i8::from_ne_bytes([a])),
            [a, b] => i64::from(i16::from_ne_bytes([a, b])),
            [a, b, c, d] => i64::from(i32::from_ne_bytes([a, b, c, d])),
            [a, b, c, d, e, f, g, h] => i64::from_ne_bytes([a, b, c, d, e, f, g, h]),
            _ => return None,
        };
        c_int::try_from(value).ok()
    }

    /// The value of an `OSSL_PARAM_UNSIGNED_INTEGER` of 1, 2, 4, or 8 bytes,
    /// as `OSSL_PARAM_get_uint` reads it, refused if it does not fit a
    /// `c_uint`.
    pub(crate) fn uint(&self) -> Option<c_uint> {
        let bytes = self.inline(UNSIGNED_INTEGER)?;
        let value = match *bytes {
            [a] => u64::from(a),
            [a, b] => u64::from(u16::from_ne_bytes([a, b])),
            [a, b, c, d] => u64::from(u32::from_ne_bytes([a, b, c, d])),
            [a, b, c, d, e, f, g, h] => u64::from_ne_bytes([a, b, c, d, e, f, g, h]),
            _ => return None,
        };
        c_uint::try_from(value).ok()
    }

    /// Reads an `OSSL_PARAM_UNSIGNED_INTEGER` of any size into `out`,
    /// big-endian and padded with leading zeros, as `OSSL_PARAM_get_BN` and
    /// `BN_bn2binpad` do: `None` as another type or without data, and
    /// `Some(false)` when the value does not fit `out`.
    ///
    /// The value may be a private key's, so whether it fits is told without
    /// branching on its bytes, and it is copied nowhere but `out`.
    pub(crate) fn unsigned_be(&self, out: &mut [u8]) -> Option<bool> {
        fn fill<'a>(out: &mut [u8], least_first: impl Iterator<Item = &'a u8>) -> bool {
            out.fill(0);
            let mut slots = out.iter_mut().rev();
            let mut excess = 0u8;
            for &byte in least_first {
                match slots.next() {
                    Some(slot) => *slot = byte,
                    // Folded behind an optimization barrier, which a compiler
                    // cannot turn into a loop that stops at the first set
                    // byte.
                    None => excess = core::hint::black_box(excess | byte),
                }
            }
            // `verify` declassifies only whether any excess byte is set.
            rind::constant_time::verify(&[excess], &[0]).is_ok()
        }
        let native = self.inline(UNSIGNED_INTEGER)?;
        Some(match cfg!(target_endian = "little") {
            true => fill(out, native.iter()),
            false => fill(out, native.iter().rev()),
        })
    }

    /// Sets an `OSSL_PARAM_UNSIGNED_INTEGER` to the big-endian `value`: in the
    /// parameter's native byte order, padded with zeros to its size, refused
    /// if its size is smaller than `value`. A null `data` asks only the size.
    ///
    /// It keeps `value`'s length, rather than stripping its leading zeros as
    /// `OSSL_PARAM_set_BN` does, so that a private key's length is not a
    /// secret-dependent size the caller reads.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "k < size, and at = value.len() - 1 - k only when that does not underflow"
    )]
    pub(crate) fn set_unsigned_be(&mut self, value: &[u8]) -> bool {
        if self.data_type != UNSIGNED_INTEGER {
            self.return_size = 0;
            return false;
        }
        self.return_size = value.len();
        if self.data.is_null() {
            return true;
        }
        if self.data_size < value.len() {
            return false;
        }
        let size = self.data_size;
        let data = self.data.cast::<u8>();
        for k in 0..size {
            // The k-th least significant byte.
            let byte = match value.len().checked_sub(1 + k) {
                Some(at) => value[at],
                None => 0,
            };
            let at = match cfg!(target_endian = "little") {
                true => k,
                false => size - 1 - k,
            };
            // SAFETY: a parameter's data is valid for its size, and `at` is
            // below it.
            unsafe { data.add(at).write(byte) };
        }
        true
    }

    /// Sets a `size_t` parameter, as `OSSL_PARAM_set_size_t` does: a null
    /// `data` asks for the size of a `size_t`, not of an `int`. `value` is
    /// small, as a digest's length is.
    pub(crate) fn set_size(&mut self, value: usize) -> bool {
        if self.data_type == UNSIGNED_INTEGER && self.data.is_null() {
            self.return_size = size_of::<usize>();
            return true;
        }
        match c_int::try_from(value) {
            Ok(value) => self.set_int(value),
            Err(_) => false,
        }
    }

    /// Sets an integer or real parameter of any size that holds `value`,
    /// as `OSSL_PARAM_set_int` does; a null `data` asks only the size.
    pub(crate) fn set_int(&mut self, value: c_int) -> bool {
        self.return_size = 0;
        let wide = i64::from(value);
        match self.data_type {
            INTEGER => {}
            UNSIGNED_INTEGER if value >= 0 => {}
            REAL => {
                self.return_size = size_of::<f64>();
                if self.data.is_null() {
                    return true;
                }
                if self.data_size != size_of::<f64>() {
                    return false;
                }
                // SAFETY: the data is valid for its size, a double's, and
                // OpenSSL aligns real data for it. A double holds every
                // `c_int` exactly.
                unsafe { self.data.cast::<f64>().write(wide as f64) };
                return true;
            }
            _ => return false,
        }
        self.return_size = size_of::<c_int>();
        if self.data.is_null() {
            return true;
        }
        // The value in `data_size` native-endian bytes, sign-extended or
        // truncated, refused unless the truncated bytes are all sign and
        // what is left keeps the sign, as `params.c`'s `copy_integer` does.
        let size = self.data_size;
        #[expect(
            clippy::arithmetic_side_effects,
            reason = "size is 1 to 7 in the shifting arms, so 8 * size - 1 is 7 to 55 and -half fits in i64"
        )]
        let fits = match size {
            0 => false,
            8.. => true,
            _ if self.data_type == INTEGER => {
                let half = 1i64 << (8 * size - 1);
                (-half..half).contains(&wide)
            }
            _ => wide < 1i64 << (8 * size),
        };
        if !fits {
            return false;
        }
        let le = wide.to_le_bytes();
        let pad = if value < 0 { 0xff } else { 0 };
        let data = self.data.cast::<u8>();
        for k in 0..size {
            let byte = le.get(k).copied().unwrap_or(pad);
            #[expect(clippy::arithmetic_side_effects, reason = "k < size")]
            let at = match cfg!(target_endian = "little") {
                true => k,
                false => size - 1 - k,
            };
            // SAFETY: a parameter's data is valid for its size, and `at` is
            // below it.
            unsafe { data.add(at).write(byte) };
        }
        self.return_size = size;
        true
    }

    /// Sets an `OSSL_PARAM_OCTET_STRING`, as `OSSL_PARAM_set_octet_string`
    /// does; a null `data` asks only the size.
    pub(crate) fn set_octets(&mut self, value: &[u8]) -> bool {
        self.set_string(value, OCTET_STRING)
    }

    /// Sets an `OSSL_PARAM_UTF8_STRING`, NUL-terminated if it fits, as
    /// `OSSL_PARAM_set_utf8_string` does.
    pub(crate) fn set_utf8(&mut self, value: &CStr) -> bool {
        self.set_string(value.to_bytes(), UTF8_STRING)
    }

    fn set_string(&mut self, value: &[u8], data_type: u32) -> bool {
        if self.data_type != data_type {
            self.return_size = 0;
            return false;
        }
        self.return_size = value.len();
        if self.data.is_null() {
            return true;
        }
        if self.data_size < value.len() {
            return false;
        }
        // SAFETY: a parameter's data is valid for its size, which holds
        // `value`, and is the caller's own buffer, apart from `value`.
        unsafe {
            core::ptr::copy_nonoverlapping(value.as_ptr(), self.data.cast::<u8>(), value.len());
            if data_type == UTF8_STRING && self.data_size > value.len() {
                self.data.cast::<u8>().add(value.len()).write(0);
            }
        }
        true
    }

    /// Points an `OSSL_PARAM_UTF8_PTR` at `value`, as
    /// `OSSL_PARAM_set_utf8_ptr` does.
    pub(crate) fn set_utf8_ptr(&mut self, value: &'static CStr) -> bool {
        if self.data_type != UTF8_PTR {
            self.return_size = 0;
            return false;
        }
        self.return_size = value.to_bytes().len();
        if !self.data.is_null() {
            // SAFETY: a `UTF8_PTR` parameter's data holds a pointer, which
            // OpenSSL aligns.
            unsafe {
                self.data
                    .cast::<*const core::ffi::c_char>()
                    .write(value.as_ptr())
            };
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use core::ffi::c_void;

    use super::*;

    fn param(key: &'static CStr, data_type: u32, data: *mut c_void, data_size: usize) -> Param {
        Param {
            key: key.as_ptr(),
            data_type,
            data,
            data_size,
            return_size: crate::ffi::UNMODIFIED,
        }
    }

    #[test]
    fn find_takes_the_first_match() {
        let mut first = [1u8];
        let mut second = [2u8];
        let params = [
            param(c"pub", OCTET_STRING, first.as_mut_ptr().cast(), 1),
            param(c"pub", OCTET_STRING, second.as_mut_ptr().cast(), 1),
            Param::END,
        ];
        // SAFETY: the array is terminated and outlives its use.
        let params = unsafe { Params::new(params.as_ptr()) };
        assert_eq!(params.find(c"pub").unwrap().octets(), Some(&[1u8][..]));
        assert!(params.find(c"priv").is_none());
        // SAFETY: a null array is none.
        let none = unsafe { Params::new(core::ptr::null()) };
        assert!(none.find(c"pub").is_none());
    }

    #[test]
    fn reads_refuse_another_type() {
        let mut data = *b"x25519\0junk";
        let utf8 = param(c"group", UTF8_STRING, data.as_mut_ptr().cast(), data.len());
        assert_eq!(utf8.utf8(), Some(&b"x25519"[..]));
        assert_eq!(utf8.octets(), None);
        let missing = param(c"pub", OCTET_STRING, core::ptr::null_mut(), 0);
        assert_eq!(missing.octets(), None);
    }

    #[test]
    fn names_read_inline_or_through_a_pointer_within_a_bound() {
        let mut inline = *b"P-256\0";
        let p = param(c"group", UTF8_STRING, inline.as_mut_ptr().cast(), 6);
        assert_eq!(p.name_within(23), Some(&b"P-256"[..]));
        let mut name = c"brainpoolP256r1".as_ptr();
        let p = param(c"group", UTF8_PTR, (&raw mut name).cast(), 0);
        assert_eq!(p.name_within(23), Some(&b"brainpoolP256r1"[..]));
        assert_eq!(p.name_within(4), Some(&b"brain"[..]));
        assert_eq!(p.utf8(), None);
        let mut none: *const core::ffi::c_char = core::ptr::null();
        let p = param(c"group", UTF8_PTR, (&raw mut none).cast(), 0);
        assert_eq!(p.name_within(23), None);
    }

    #[test]
    fn set_int_converts_as_openssl_does() {
        let mut four = 0i32;
        let mut p = param(c"bits", INTEGER, (&raw mut four).cast(), 4);
        assert!(p.set_int(253));
        assert_eq!((four, p.return_size), (253, 4));

        let mut eight = 0u64;
        let mut p = param(c"bits", UNSIGNED_INTEGER, (&raw mut eight).cast(), 8);
        assert!(p.set_int(253));
        assert_eq!((eight, p.return_size), (253, 8));
        assert!(!p.set_int(-1));
        assert_eq!(p.return_size, 0);

        // Any size that holds the value, sign-extended past eight bytes.
        let mut two = 0i16;
        let mut p = param(c"bits", INTEGER, (&raw mut two).cast(), 2);
        assert!(p.set_int(253));
        assert_eq!((two, p.return_size), (253, 2));
        assert!(p.set_int(-32768));
        assert_eq!(two, -32768);
        assert!(!p.set_int(32768));
        let mut sixteen = [0u8; 16];
        let mut p = param(c"bits", INTEGER, sixteen.as_mut_ptr().cast(), 16);
        assert!(p.set_int(-2));
        assert_eq!(i128::from_ne_bytes(sixteen), -2);
        let mut one = 0u8;
        let mut p = param(c"bits", UNSIGNED_INTEGER, (&raw mut one).cast(), 1);
        assert!(p.set_int(255));
        assert_eq!(one, 255);
        assert!(!p.set_int(256));
        let mut p = param(c"bits", INTEGER, (&raw mut one).cast(), 1);
        assert!(!p.set_int(128));
        let mut p = param(c"bits", INTEGER, (&raw mut one).cast(), 0);
        assert!(!p.set_int(0));

        let mut real = 0f64;
        let mut p = param(c"bits", REAL, (&raw mut real).cast(), 8);
        assert!(p.set_int(253));
        assert_eq!((real, p.return_size), (253.0, 8));

        let mut p = param(c"bits", OCTET_STRING, (&raw mut four).cast(), 4);
        assert!(!p.set_int(1));
        let mut p = param(c"bits", OCTET_STRING, core::ptr::null_mut(), 0);
        assert!(!p.set_int(1));
        assert_eq!(p.return_size, 0);
    }

    #[test]
    fn set_string_refuses_another_type_before_its_size() {
        let mut p = param(c"pub", UTF8_STRING, core::ptr::null_mut(), 0);
        assert!(!p.set_octets(&[7; 32]));
        assert_eq!(p.return_size, 0);
    }

    #[test]
    fn set_octets_asks_size_then_fills() {
        let mut p = param(c"pub", OCTET_STRING, core::ptr::null_mut(), 0);
        assert!(p.set_octets(&[7; 32]));
        assert_eq!(p.return_size, 32);

        let mut short = [0u8; 31];
        let mut p = param(c"pub", OCTET_STRING, short.as_mut_ptr().cast(), 31);
        assert!(!p.set_octets(&[7; 32]));

        let mut buf = [0u8; 40];
        let mut p = param(c"pub", OCTET_STRING, buf.as_mut_ptr().cast(), 40);
        assert!(p.set_octets(&[7; 32]));
        assert_eq!(p.return_size, 32);
        assert_eq!((&buf[..32], buf[32]), (&[7; 32][..], 0));
    }

    #[test]
    fn set_utf8_terminates_when_it_fits() {
        let mut buf = [0xffu8; 4];
        let mut p = param(c"mandatory-digest", UTF8_STRING, buf.as_mut_ptr().cast(), 4);
        assert!(p.set_utf8(c""));
        assert_eq!((buf[0], p.return_size), (0, 0));
    }

    #[test]
    fn unsigned_integers_keep_their_length_and_native_order() {
        // A value with leading zeros keeps them, into a buffer of its size.
        let value = [0, 0, 1, 2, 3];
        let mut buf = [0xffu8; 5];
        let mut p = param(c"priv", UNSIGNED_INTEGER, buf.as_mut_ptr().cast(), 5);
        assert!(p.set_unsigned_be(&value));
        assert_eq!(p.return_size, 5);
        let mut expected = value;
        if cfg!(target_endian = "little") {
            expected.reverse();
        }
        assert_eq!(buf, expected);
        let mut out = [0xffu8; 5];
        assert_eq!(p.unsigned_be(&mut out), Some(true));
        assert_eq!(out, value);
        // A longer buffer pads, and a shorter one takes only leading zeros.
        let mut out = [0xffu8; 7];
        assert_eq!(p.unsigned_be(&mut out), Some(true));
        assert_eq!(out, [0, 0, 0, 0, 1, 2, 3]);
        let mut out = [0xffu8; 3];
        assert_eq!(p.unsigned_be(&mut out), Some(true));
        assert_eq!(out, [1, 2, 3]);
        let mut out = [0xffu8; 2];
        assert_eq!(p.unsigned_be(&mut out), Some(false));

        // A larger buffer pads, a smaller one refuses, a null one asks.
        let mut big = [0xffu8; 8];
        let mut p = param(c"priv", UNSIGNED_INTEGER, big.as_mut_ptr().cast(), 8);
        assert!(p.set_unsigned_be(&value));
        let mut out = [0xffu8; 8];
        assert_eq!(p.unsigned_be(&mut out), Some(true));
        assert_eq!(out, [0, 0, 0, 0, 0, 1, 2, 3]);
        let mut small = [0u8; 4];
        let mut p = param(c"priv", UNSIGNED_INTEGER, small.as_mut_ptr().cast(), 4);
        assert!(!p.set_unsigned_be(&value));
        let mut p = param(c"priv", UNSIGNED_INTEGER, core::ptr::null_mut(), 0);
        assert!(p.set_unsigned_be(&value));
        assert_eq!(p.return_size, 5);
        let mut p = param(c"priv", OCTET_STRING, big.as_mut_ptr().cast(), 8);
        assert!(!p.set_unsigned_be(&value));
        assert_eq!(p.unsigned_be(&mut out), None);
    }

    #[test]
    fn int_reads_each_size() {
        let mut four = -7i32;
        let p = param(c"mode", INTEGER, (&raw mut four).cast(), 4);
        assert_eq!(p.int(), Some(-7));
        let mut eight = 1i64 << 40;
        let p = param(c"mode", INTEGER, (&raw mut eight).cast(), 8);
        assert_eq!(p.int(), None);
        let mut unsigned = 1u32;
        let p = param(c"mode", UNSIGNED_INTEGER, (&raw mut unsigned).cast(), 4);
        assert_eq!(p.int(), None);
    }
}
