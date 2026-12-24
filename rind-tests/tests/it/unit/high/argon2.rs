// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::{Error, argon2::*};

use crate::unit::ct;

// The least memory each lane may have, to keep the tests fast.
const SMALL: Params = match Params::new(Config {
    memory_kib: 16,
    passes: 2,
    lanes: 2,
}) {
    Ok(params) => params,
    Err(_) => panic!(),
};

#[test]
fn debug_shows_no_secret() {
    assert_eq!(format!("{:?}", Secret::new(b"password")), "Secret(..)");
}

#[test]
fn lengths() {
    let secret = Secret::new(b"password");
    let mut out = [0u8; 4];
    assert_eq!(
        secret.derive(SMALL, &[0; 7], &mut out),
        Err(Error::WrongLength)
    );
    assert_eq!(
        secret.verify(SMALL, &[0; 7], &[0; 16]),
        Err(Error::WrongLength)
    );
    assert_eq!(out, [0; 4]);
    // RFC 9106's shortest tag is 4 bytes.
    let mut short = [0u8; 3];
    assert_eq!(
        secret.derive(SMALL, &[0; 8], &mut short),
        Err(Error::WrongLength)
    );
    assert_eq!(
        secret.verify(SMALL, &[0; 8], &short),
        Err(Error::WrongLength)
    );
    let empty = Secret::new(b"");
    let mut key = [0; 16];
    empty.derive(SMALL, &[0; 8], &mut key).unwrap();
    assert_eq!(empty.verify(SMALL, &[0; 8], &key), Ok(()));
}

#[test]
fn verify_requires_at_least_16_bytes() {
    let secret = Secret::new(b"password");
    let salt = b"saltsalt";

    for len in 4..16 {
        let mut key = vec![0; len];
        secret.derive(SMALL, salt, &mut key).unwrap();
        assert_eq!(
            secret.verify(SMALL, salt, &key),
            Err(Error::WrongLength),
            "{len} bytes"
        );
    }

    let mut key = [0; 16];
    secret.derive(SMALL, salt, &mut key).unwrap();
    assert_eq!(secret.verify(SMALL, salt, &key), Ok(()));
}

// Only a 32-bit address space is too small for Argon2's largest memory,
// 4 TiB; a 64-bit host may overcommit it and fail only once it is
// touched.
#[cfg(target_pointer_width = "32")]
#[test]
fn unallocatable() {
    let mut out = [0u8; 4];
    let huge = Params::new(Config {
        memory_kib: u32::MAX,
        passes: 1,
        lanes: 1,
    })
    .unwrap();
    assert_eq!(
        Secret::new(b"password").derive(huge, &[0; 8], &mut out),
        Err(Error::OutOfMemory)
    );
    assert_eq!(out, [0; 4]);
    assert_eq!(
        Secret::new(b"password").verify(huge, &[0; 8], &[0; 16]),
        Err(Error::OutOfMemory)
    );
}

#[test]
fn verify_checks_every_byte() {
    let salt = b"saltsalt";
    let secret = Secret::new(b"password");
    let mut key = [0u8; 20];
    secret.derive(SMALL, salt, &mut key).unwrap();
    assert_eq!(secret.verify(SMALL, salt, &key), Ok(()));
    for i in 0..key.len() {
        let mut wrong = key;
        wrong[i] ^= 1;
        assert_eq!(secret.verify(SMALL, salt, &wrong), Err(Error::BadSignature));
    }
    assert_eq!(
        Secret::new(b"passwore").verify(SMALL, salt, &key),
        Err(Error::BadSignature)
    );
    assert_eq!(
        secret.verify(SMALL, b"saltsalu", &key),
        Err(Error::BadSignature)
    );
    let more = Params::new(Config {
        memory_kib: 16,
        passes: 3,
        lanes: 2,
    })
    .unwrap();
    assert_eq!(secret.verify(more, salt, &key), Err(Error::BadSignature));
    // The tag length is hashed in, so a prefix of a longer key differs.
    let mut longer = [0u8; 21];
    secret.derive(SMALL, salt, &mut longer).unwrap();
    assert_ne!(longer[..20], key);
}

#[test]
fn secret_password() {
    // Under `admin/ctgrind`, nothing may branch on or index by the
    // password or anything derived from it, until the derived key or
    // verify's answer is declassified, except the data-dependent
    // references, which `mid::argon2` declassifies one by one. Two
    // passes and two lanes reach every kind of reference: the first
    // pass's data-independent half and data-dependent half, the later
    // passes', and other lanes'.
    let mut password = [0x5a; 40];
    let salt = b"saltsalt";
    let mut wanted = [0u8; 32];
    Secret::new(&password)
        .derive(SMALL, salt, &mut wanted)
        .unwrap();

    ct::secret_slice(&mut password);
    let secret = Secret::new(&password);
    let mut got = [0u8; 32];
    secret.derive(SMALL, salt, &mut got).unwrap();
    ct::public_slice(&mut got);
    assert_eq!(got, wanted);
    assert_eq!(secret.verify(SMALL, salt, &wanted), Ok(()));
}
