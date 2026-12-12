//! The impls upstream offers that the differential tests do not reach: each
//! type's `Debug`, which prints none of its state, and HMAC's `KeyInit::new`
//! from a block-sized key.

use digest::{Key, KeyInit, Mac};
use rind_digest::hmac::{Hmac, HmacReset};
use rind_digest::sha2::{Sha256, Sha384, Sha512, Sha512_256};
use rind_digest::sha3::{Sha3_256, Sha3_384, Sha3_512};

#[test]
fn debug_prints_no_state() {
    assert_eq!(format!("{:?}", Sha256::default()), "Sha256 { .. }");
    assert_eq!(format!("{:?}", Sha384::default()), "Sha384 { .. }");
    assert_eq!(format!("{:?}", Sha512::default()), "Sha512 { .. }");
    assert_eq!(format!("{:?}", Sha512_256::default()), "Sha512_256 { .. }");
    assert_eq!(format!("{:?}", Sha3_256::default()), "Sha3_256 { .. }");
    assert_eq!(format!("{:?}", Sha3_384::default()), "Sha3_384 { .. }");
    assert_eq!(format!("{:?}", Sha3_512::default()), "Sha3_512 { .. }");
    let key = [7u8; 20];
    let hmac = Hmac::<Sha256>::new_from_slice(&key).unwrap();
    assert_eq!(format!("{hmac:?}"), "Hmac { ... }");
    let hmac = HmacReset::<Sha384>::new_from_slice(&key).unwrap();
    assert_eq!(format!("{hmac:?}"), "HmacReset { ... }");
}

#[test]
fn a_block_sized_key_is_the_same_key_as_its_slice() {
    fn check<M: KeyInit + Mac>() {
        let key = Key::<M>::default();
        let a = <M as KeyInit>::new(&key).chain_update(b"key").finalize();
        let b = <M as KeyInit>::new_from_slice(key.as_slice())
            .unwrap()
            .chain_update(b"key")
            .finalize();
        assert!(a == b);
    }
    check::<Hmac<Sha256>>();
    check::<Hmac<Sha384>>();
    check::<Hmac<Sha512>>();
    check::<HmacReset<Sha256>>();
    check::<HmacReset<Sha384>>();
    check::<HmacReset<Sha512>>();
}
