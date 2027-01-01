// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! AES on NEON alone, using aws-lc's `vpaes-armv8` routines, for CPUs without
//! the AES instructions.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`. Its S-box is
//! Mike Hamburg's vector permutation AES, which computes with `tbl` lookups
//! into registers, never memory, so its timing is independent of the key and
//! data. The Lean proofs in `proofs/Rind/Aarch64/Vpaes*.lean` cover the
//! Linux build's key setup, single blocks, CTR and CBC, including branch
//! and address traces. `admin/assembly-wrapper-bindings` describes each
//! raw-pointer call for the AAPCS64 calling rule, and Aeneas translates the rest.

use crate::low;

/// An expanded AES-128, AES-192, or AES-256 encryption key, in vpaes's own format:
/// aws-lc's `AES_KEY`.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct VpaesKey {
    rd_key: [u32; 60],
    rounds: u32,
}

impl VpaesKey {
    /// Expands a 16-, 24-, or 32-byte key.
    pub(crate) fn new(key: &[u8]) -> Self {
        let mut r = Self {
            rd_key: [0; 60],
            rounds: 0,
        };
        // SAFETY: `key_bits` checks the length and returns it in bits.
        let ret = unsafe { set_encrypt_key_asm(key, key_bits(key), &mut r) };
        // aws-lc's always succeeds.
        assert_eq!(ret, 0);
        r
    }

    /// Encrypts one block.
    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0u8; 16];
        // SAFETY: `new` set `rounds`.
        unsafe { encrypt_asm(self, block, &mut out) };
        out
    }

    /// XORs counter-mode keystream into whole blocks.
    ///
    /// The counter blocks are `ivec`, then `ivec` with its last four bytes,
    /// a big-endian counter, incremented with 32-bit wrapping.
    pub(crate) fn ctr32(&self, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
        // SAFETY: `new` set `rounds`.
        unsafe { ctr32_asm(self, ivec, inout) }
    }

    /// Encrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    pub(crate) fn cbc_encrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        // The routine leaves the next IV here; callers start afresh.
        let mut ivec = *iv;
        // SAFETY: `new` set `rounds`.
        unsafe { cbc_encrypt_asm(blocks, self, &mut ivec) }
    }
}

impl Drop for VpaesKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: integers only.
unsafe impl low::generic::zeroise::Zeroable for VpaesKey {}

/// An expanded AES-128, AES-192, or AES-256 decryption key, in vpaes's own format:
/// aws-lc's `AES_KEY`.
#[repr(C, align(16))]
pub(crate) struct VpaesDecKey {
    rd_key: [u32; 60],
    rounds: u32,
}

impl VpaesDecKey {
    /// Expands a 16-, 24-, or 32-byte key.
    pub(crate) fn new(key: &[u8]) -> Self {
        let mut r = Self {
            rd_key: [0; 60],
            rounds: 0,
        };
        // SAFETY: `key_bits` checks the length and returns it in bits.
        let ret = unsafe { set_decrypt_key_asm(key, key_bits(key), &mut r) };
        // aws-lc's always succeeds.
        assert_eq!(ret, 0);
        r
    }

    /// Decrypts one block in place.
    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        // SAFETY: `new` set `rounds`.
        unsafe { decrypt_asm(self, inout) }
    }

    /// Decrypts whole blocks in place in CBC mode, the first chained from
    /// `iv`.
    pub(crate) fn cbc_decrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        // The routine leaves the next IV here; callers start afresh.
        let mut ivec = *iv;
        // SAFETY: `new` set `rounds`.
        unsafe { cbc_decrypt_asm(blocks, self, &mut ivec) }
    }
}

impl Drop for VpaesDecKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: integers only.
unsafe impl low::generic::zeroise::Zeroable for VpaesDecKey {}

/// # Safety
///
/// `key` must hold 16, 24 or 32 bytes, and `bits` be 8 times as many.
#[inline(always)]
unsafe fn set_encrypt_key_asm(key: &[u8], bits: u32, out: &mut VpaesKey) -> i32 {
    // SAFETY: the routine reads `bits / 8` bytes of `key` and writes the schedule and its rounds.
    unsafe { asm_call!(unsafe extern "C" vpaes_set_encrypt_key(key.as_ptr(), bits, out)) }
}

/// # Safety
///
/// `key` must hold 16, 24 or 32 bytes, and `bits` be 8 times as many.
#[inline(always)]
unsafe fn set_decrypt_key_asm(key: &[u8], bits: u32, out: &mut VpaesDecKey) -> i32 {
    // SAFETY: the routine reads `bits / 8` bytes of `key` and writes the schedule and its rounds.
    unsafe { asm_call!(unsafe extern "C" vpaes_set_decrypt_key(key.as_ptr(), bits, out)) }
}

// The routines below read `key.rounds + 2` round keys, of the 15 that `rd_key` holds.

/// # Safety
///
/// `key.rounds` must be 9, 11 or 13.
#[inline(always)]
unsafe fn encrypt_asm(key: &VpaesKey, block: &[u8; 16], out: &mut [u8; 16]) {
    // SAFETY: both buffers hold one block, and the caller checked the rounds.
    unsafe { asm_call!(unsafe extern "C" vpaes_encrypt(block.as_ptr(), out.as_mut_ptr(), key)) }
}

/// # Safety
///
/// `key.rounds` must be 9, 11 or 13.
#[inline(always)]
unsafe fn decrypt_asm(key: &VpaesDecKey, inout: &mut [u8; 16]) {
    let io = inout.as_mut_ptr();
    // SAFETY: the routine decrypts a block in place, and the caller checked the rounds.
    unsafe { asm_call!(unsafe extern "C" vpaes_decrypt(io, io, key)) }
}

/// # Safety
///
/// `key.rounds` must be 9, 11 or 13.
#[inline(always)]
unsafe fn ctr32_asm(key: &VpaesKey, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
    let io = inout.as_mut_ptr().cast::<u8>();
    // SAFETY: the routine takes any number of blocks in place, and the caller checked the rounds.
    unsafe {
        asm_call!(unsafe extern "C" vpaes_ctr32_encrypt_blocks(io, io, inout.len(), key, ivec))
    }
}

/// # Safety
///
/// `key.rounds` must be 9, 11 or 13.
#[inline(always)]
unsafe fn cbc_encrypt_asm(inout: &mut [[u8; 16]], key: &VpaesKey, ivec: &mut [u8; 16]) {
    let io = inout.as_mut_ptr().cast::<u8>();
    // SAFETY: the routine takes any number of blocks in place, and the caller checked the rounds.
    unsafe {
        asm_call!(unsafe extern "C" vpaes_cbc_encrypt(
            io, io, size_of_val(inout), core::ptr::from_ref(key).cast(), ivec, 1,
        ))
    }
}

/// # Safety
///
/// `key.rounds` must be 9, 11 or 13.
#[inline(always)]
unsafe fn cbc_decrypt_asm(inout: &mut [[u8; 16]], key: &VpaesDecKey, ivec: &mut [u8; 16]) {
    let io = inout.as_mut_ptr().cast::<u8>();
    // SAFETY: the routine takes any number of blocks in place, and the caller checked the rounds.
    unsafe {
        asm_call!(unsafe extern "C" vpaes_cbc_encrypt(
            io, io, size_of_val(inout), core::ptr::from_ref(key).cast(), ivec, 0,
        ))
    }
}

/// `key`'s length in bits, which vpaes's key schedules take.
#[expect(clippy::unreachable, reason = "callers check the AES key length")]
fn key_bits(key: &[u8]) -> u32 {
    match key.len() {
        16 => 128,
        24 => 192,
        32 => 256,
        _ => unreachable!("callers check the AES key length"),
    }
}

/// aws-lc's `_vpaes_consts`. `_vpaes_schedule_mangle` steps through its
/// `.Lk_sr` rows by masking an address, which needs them 128-byte aligned.
#[repr(C, align(128))]
struct Consts([u64; 94]);

static VPAES_CONSTS: Consts = Consts(include!("aws_lc/vpaes-armv8.vpaes_consts.rs"));

/// Defines a naked function running an imported routine, which reaches its
/// table and helpers through the `sym` operands listed.
macro_rules! vpaes_routine {
    ($name:ident $params:tt -> $ret:tt { $($op:ident = $sym:ident),* }) => {
        #[unsafe(naked)]
        unsafe extern "C" fn $name $params -> $ret {
            #[cfg(not(target_vendor = "apple"))]
            core::arch::naked_asm!(
                include_str!(concat!("aws_lc/", stringify!($name), ".linux.s"))
                $(, $op = sym $sym)*
            );
            #[cfg(target_vendor = "apple")]
            core::arch::naked_asm!(
                include_str!(concat!("aws_lc/", stringify!($name), ".apple.s"))
                $(, $op = sym $sym)*
            );
        }
    };
}

vpaes_routine!(vpaes_set_encrypt_key(user_key: *const u8, bits: u32, key: *mut VpaesKey) -> i32 {
    vpaes_schedule_core = vpaes_schedule_core
});
vpaes_routine!(vpaes_set_decrypt_key(user_key: *const u8, bits: u32, key: *mut VpaesDecKey) -> i32 {
    vpaes_schedule_core = vpaes_schedule_core
});
vpaes_routine!(vpaes_encrypt(input: *const u8, output: *mut u8, key: *const VpaesKey) -> () {
    vpaes_encrypt_preheat = vpaes_encrypt_preheat,
    vpaes_encrypt_core = vpaes_encrypt_core
});
vpaes_routine!(vpaes_decrypt(input: *const u8, output: *mut u8, key: *const VpaesDecKey) -> () {
    vpaes_decrypt_preheat = vpaes_decrypt_preheat,
    vpaes_decrypt_core = vpaes_decrypt_core
});
vpaes_routine!(vpaes_ctr32_encrypt_blocks(
    input: *const u8,
    output: *mut u8,
    blocks: usize,
    key: *const VpaesKey,
    ivec: *const [u8; 16]
) -> () {
    vpaes_encrypt_preheat = vpaes_encrypt_preheat,
    vpaes_encrypt_core = vpaes_encrypt_core,
    vpaes_encrypt_2x = vpaes_encrypt_2x
});

vpaes_routine!(vpaes_cbc_encrypt(
    input: *const u8,
    output: *mut u8,
    len: usize,
    key: *const u8,
    ivec: *mut [u8; 16],
    enc: i32
) -> () {
    vpaes_encrypt_preheat = vpaes_encrypt_preheat,
    vpaes_encrypt_core = vpaes_encrypt_core,
    vpaes_decrypt_preheat = vpaes_decrypt_preheat,
    vpaes_decrypt_core = vpaes_decrypt_core,
    vpaes_decrypt_2x = vpaes_decrypt_2x
});

// The routines' helpers, which pass their arguments in registers of their
// own choosing rather than by the C ABI, so only the routines call them.
vpaes_routine!(vpaes_encrypt_preheat() -> () { vpaes_consts = VPAES_CONSTS });
vpaes_routine!(vpaes_encrypt_core() -> () { vpaes_consts = VPAES_CONSTS });
vpaes_routine!(vpaes_encrypt_2x() -> () { vpaes_consts = VPAES_CONSTS });
vpaes_routine!(vpaes_decrypt_preheat() -> () { vpaes_consts = VPAES_CONSTS });
vpaes_routine!(vpaes_decrypt_core() -> () { vpaes_consts = VPAES_CONSTS });
vpaes_routine!(vpaes_decrypt_2x() -> () { vpaes_consts = VPAES_CONSTS });
vpaes_routine!(vpaes_key_preheat() -> () { vpaes_consts = VPAES_CONSTS });
vpaes_routine!(vpaes_schedule_core() -> () {
    vpaes_consts = VPAES_CONSTS,
    vpaes_key_preheat = vpaes_key_preheat,
    vpaes_schedule_192_smear = vpaes_schedule_192_smear,
    vpaes_schedule_round = vpaes_schedule_round,
    vpaes_schedule_low_round = vpaes_schedule_low_round,
    vpaes_schedule_transform = vpaes_schedule_transform,
    vpaes_schedule_mangle = vpaes_schedule_mangle
});
vpaes_routine!(vpaes_schedule_192_smear() -> () {});
vpaes_routine!(vpaes_schedule_round() -> () {});
vpaes_routine!(vpaes_schedule_low_round() -> () {});
vpaes_routine!(vpaes_schedule_transform() -> () {});
vpaes_routine!(vpaes_schedule_mangle() -> () {});
