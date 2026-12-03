//! Every key here, and each clone, wipes its whole value on drop, as AGENTS.md
//! requires of a key type: the wrapper holds nothing but rind's key, which
//! wipes itself.

use core::mem::size_of;
use core::ptr;
use std::alloc::{Layout, dealloc};

use aead::KeyInit;
use rind_aead::aes_gcm::{Aes128Gcm, Aes256Gcm};
use rind_aead::chacha20poly1305::ChaCha20Poly1305;

#[test]
fn keys_and_clones() {
    fn check<A: KeyInit + Clone>() {
        let key = A::new_from_slice(&vec![0x42; A::key_size()]).unwrap();
        check_zeroed_on_drop(Box::new(key.clone()));
        check_zeroed_on_drop(Box::new(key));
    }
    check::<Aes128Gcm>();
    check::<Aes256Gcm>();
    check::<ChaCha20Poly1305>();
}

/// Checks that dropping `value` zeroes every byte of it, by dropping it in
/// place and reading its memory before freeing it.
///
/// A deliberate read after drop, as `rind/tests/zeroing.rs` does: unsound in
/// principle, but deterministic, since nothing can reuse the allocation
/// before the read.
fn check_zeroed_on_drop<T>(value: Box<T>) {
    let len = size_of::<T>();
    assert_ne!(len, 0);
    let addr = Box::into_raw(value);
    let ptr = addr as *const u8;
    // SAFETY: `addr` came from a valid `Box<T>`, and is dropped only here.
    unsafe { ptr::drop_in_place(addr) };
    // SAFETY: the allocation is still live, and `len` bytes long.
    let after: Vec<u8> = (0..len)
        .map(|i| unsafe { ptr::read_volatile(ptr.add(i)) })
        .collect();
    // SAFETY: `addr` came from a `Box<T>`, so it was allocated with `T`'s layout.
    unsafe { dealloc(addr as *mut u8, Layout::new::<T>()) };
    if let Some(i) = after.iter().position(|&b| b != 0) {
        panic!("byte {i} of {len} was not cleared after drop: {after:02x?}");
    }
}
