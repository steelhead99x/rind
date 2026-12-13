//! `Debug`, which upstream's types offer, prints none of a key.

use aead::KeyInit;
use rind_aead::aes_gcm::{Aes128Gcm, Aes256Gcm};
use rind_aead::chacha20poly1305::ChaCha20Poly1305;

#[test]
fn debug_prints_no_key() {
    let a = Aes128Gcm::new(&Default::default());
    assert_eq!(format!("{a:?}"), "Aes128Gcm { .. }");
    let b = Aes256Gcm::new(&Default::default());
    assert_eq!(format!("{b:?}"), "Aes256Gcm { .. }");
    let c = ChaCha20Poly1305::new(&Default::default());
    assert_eq!(format!("{c:?}"), "ChaCha20Poly1305 { .. }");
}
