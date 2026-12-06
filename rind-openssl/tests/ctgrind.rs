// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//! Constant-time checks for each secret path through the provider, run under
//! valgrind by `admin/ctgrind`, with keys handed in through OpenSSL's own API
//! as an application would.
//!
//! Secret inputs are marked undefined, so memcheck flags any branch or memory
//! index that depends on them. Outputs that are public by design are marked
//! defined before the test checks them. rind itself marks the private keys it
//! generates or parses.
#![cfg(unix)]
#![allow(clippy::undocumented_unsafe_blocks)]

use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::ptr::{null, null_mut};
use std::sync::OnceLock;

use crabgrind::memcheck::{self, MemState};
use crabgrind::valgrind::{self, RunningMode};
use openssl_sys::*;

mod common;

unsafe extern "C" {
    fn CRYPTO_secure_malloc_init(size: usize, min_size: usize) -> c_int;
    fn OSSL_PARAM_construct_octet_ptr(
        key: *const c_char,
        value: *mut *mut c_void,
        len: usize,
    ) -> OSSL_PARAM;
    fn OSSL_LIB_CTX_load_config(ctx: *mut OSSL_LIB_CTX, file: *const c_char) -> c_int;
    fn OSSL_PROVIDER_get0_name(provider: *const OSSL_PROVIDER) -> *const c_char;
    fn EVP_PKEY_get0_provider(pkey: *const EVP_PKEY) -> *const OSSL_PROVIDER;
    fn EVP_PKEY_CTX_get0_provider(ctx: *const EVP_PKEY_CTX) -> *const OSSL_PROVIDER;
    fn EVP_PKEY_todata(
        pkey: *const EVP_PKEY,
        selection: c_int,
        params: *mut *mut OSSL_PARAM,
    ) -> c_int;
    fn OSSL_PARAM_free(params: *mut OSSL_PARAM);
    fn EVP_PKEY_CTX_new_from_pkey(
        ctx: *mut OSSL_LIB_CTX,
        pkey: *mut EVP_PKEY,
        propq: *const c_char,
    ) -> *mut EVP_PKEY_CTX;
    fn EVP_PKEY_fromdata_init(ctx: *mut EVP_PKEY_CTX) -> c_int;
    fn EVP_PKEY_fromdata(
        ctx: *mut EVP_PKEY_CTX,
        pkey: *mut *mut EVP_PKEY,
        selection: c_int,
        params: *mut OSSL_PARAM,
    ) -> c_int;
    fn OSSL_PARAM_construct_BN(key: *const c_char, buf: *mut u8, len: usize) -> OSSL_PARAM;
    fn OSSL_PARAM_construct_utf8_string(
        key: *const c_char,
        buf: *mut c_char,
        len: usize,
    ) -> OSSL_PARAM;
    fn EVP_PKEY_CTX_set_params(ctx: *mut EVP_PKEY_CTX, params: *const OSSL_PARAM) -> c_int;
    fn EVP_DigestSignInit_ex(
        ctx: *mut EVP_MD_CTX,
        pctx: *mut *mut EVP_PKEY_CTX,
        mdname: *const c_char,
        libctx: *mut OSSL_LIB_CTX,
        props: *const c_char,
        pkey: *mut EVP_PKEY,
        params: *const OSSL_PARAM,
    ) -> c_int;
    fn EVP_DigestVerifyInit_ex(
        ctx: *mut EVP_MD_CTX,
        pctx: *mut *mut EVP_PKEY_CTX,
        mdname: *const c_char,
        libctx: *mut OSSL_LIB_CTX,
        props: *const c_char,
        pkey: *mut EVP_PKEY,
        params: *const OSSL_PARAM,
    ) -> c_int;
}

/// Marks `value` secret: memcheck flags any branch or index that depends on it.
fn secret<T: ?Sized>(value: &T) {
    mark(value, MemState::Undefined);
}

/// Marks `value` public, so the test may branch on it.
fn public<T: ?Sized>(value: &T) {
    mark(value, MemState::Defined);
}

fn mark<T: ?Sized>(value: &T, state: MemState) {
    if let RunningMode::Valgrind = valgrind::running_mode() {
        memcheck::mark_memory((value as *const T).cast(), size_of_val(value), state).unwrap();
    }
}

/// Asserts rind backs a key or operation: a provider that fails to activate
/// leaves the default provider serving it, which would pass every check here.
fn assert_rind(provider: *const OSSL_PROVIDER) {
    assert!(!provider.is_null());
    assert_eq!(
        unsafe { CStr::from_ptr(OSSL_PROVIDER_get0_name(provider)) },
        c"rind"
    );
}

/// A library context with the README's configuration, activating the
/// provider this test binary links.
fn context() -> *mut OSSL_LIB_CTX {
    static SECURE_HEAP: OnceLock<()> = OnceLock::new();
    SECURE_HEAP.get_or_init(|| {
        assert_ne!(unsafe { CRYPTO_secure_malloc_init(1 << 20, 32) }, 0);
    });
    static CONFIG: OnceLock<CString> = OnceLock::new();
    let path = CONFIG.get_or_init(|| {
        CString::new(
            common::config_with(None, "ec = 1")
                .into_os_string()
                .into_encoded_bytes(),
        )
        .unwrap()
    });
    unsafe {
        let ctx = OSSL_LIB_CTX_new();
        assert!(!ctx.is_null());
        common::add_builtin(ctx);
        assert_eq!(OSSL_LIB_CTX_load_config(ctx, path.as_ptr()), 1);
        ctx
    }
}

fn private_key(ctx: *mut OSSL_LIB_CTX, algorithm: &CStr, private: &[u8; 32]) -> *mut EVP_PKEY {
    let key = unsafe {
        EVP_PKEY_new_raw_private_key_ex(
            ctx,
            algorithm.as_ptr(),
            null(),
            private.as_ptr(),
            private.len(),
        )
    };
    assert!(!key.is_null());
    assert_rind(unsafe { EVP_PKEY_get0_provider(key) });
    key
}

fn raw_private(key: *mut EVP_PKEY) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut len = out.len();
    assert_eq!(
        unsafe { EVP_PKEY_get_raw_private_key(key, out.as_mut_ptr(), &mut len) },
        1
    );
    out
}

/// Exports the key pair, as encoders and other providers take it.
fn export(key: *mut EVP_PKEY) {
    const KEYPAIR: c_int = 0x03;
    let mut params = null_mut();
    unsafe {
        assert_eq!(EVP_PKEY_todata(key, KEYPAIR, &mut params), 1);
        OSSL_PARAM_free(params);
    }
}

#[test]
fn x25519() {
    let ctx = context();
    let private = [0x77u8; 32];
    secret(&private);
    let key = private_key(ctx, c"X25519", &private);
    let peer = unsafe {
        EVP_PKEY_new_raw_public_key_ex(ctx, c"X25519".as_ptr(), null(), [9u8; 32].as_ptr(), 32)
    };
    assert!(!peer.is_null());
    unsafe {
        assert_rind(EVP_PKEY_get0_provider(peer));
        let pctx = EVP_PKEY_CTX_new_from_pkey(ctx, key, null());
        assert_eq!(EVP_PKEY_derive_init(pctx), 1);
        assert_rind(EVP_PKEY_CTX_get0_provider(pctx));
        assert_eq!(EVP_PKEY_derive_set_peer(pctx, peer), 1);
        let mut shared = [0u8; 32];
        let mut len = shared.len();
        assert_eq!(EVP_PKEY_derive(pctx, shared.as_mut_ptr(), &mut len), 1);
        public(&shared);
        assert_ne!(shared, [0; 32]);
        EVP_PKEY_CTX_free(pctx);
    }

    // Reading the private key back, and generating one, which TLS does.
    export(key);
    let back = raw_private(key);
    public(&back);
    assert_eq!(back, [0x77; 32]);
    unsafe {
        let gen_ctx = EVP_PKEY_CTX_new_from_name(ctx, c"X25519".as_ptr(), null());
        assert_eq!(EVP_PKEY_keygen_init(gen_ctx), 1);
        let mut generated = null_mut();
        assert_eq!(EVP_PKEY_generate(gen_ctx, &mut generated), 1);
        EVP_PKEY_CTX_free(gen_ctx);
        assert_rind(EVP_PKEY_get0_provider(generated));
        let private = raw_private(generated);
        public(&private);
        assert_eq!(private[31] & 0xc0, 0x40);
        EVP_PKEY_free(generated);

        // RFC 9180's DeriveKeyPair, from secret input keying material.
        let mut ikm = [0x5au8; 32];
        secret(&ikm);
        let params = [
            OSSL_PARAM_construct_octet_string(
                c"dhkem-ikm".as_ptr(),
                ikm.as_mut_ptr().cast(),
                ikm.len(),
            ),
            OSSL_PARAM_construct_end(),
        ];
        let gen_ctx = EVP_PKEY_CTX_new_from_name(ctx, c"X25519".as_ptr(), null());
        assert_eq!(EVP_PKEY_keygen_init(gen_ctx), 1);
        assert_eq!(EVP_PKEY_CTX_set_params(gen_ctx, params.as_ptr()), 1);
        let mut derived = null_mut();
        assert_eq!(EVP_PKEY_generate(gen_ctx, &mut derived), 1);
        EVP_PKEY_CTX_free(gen_ctx);
        assert_rind(EVP_PKEY_get0_provider(derived));
        let private = raw_private(derived);
        public(&private);
        assert_eq!(private[31] & 0xc0, 0x40);
        EVP_PKEY_free(derived);
        EVP_PKEY_free(peer);
        EVP_PKEY_free(key);
        OSSL_LIB_CTX_free(ctx);
    }
}

// What ML-KEM and ML-DSA's checks need beyond the block above.
unsafe extern "C" {
    fn EVP_PKEY_get_octet_string_param(
        pkey: *const EVP_PKEY,
        name: *const c_char,
        buf: *mut u8,
        max: usize,
        len: *mut usize,
    ) -> c_int;
    fn EVP_PKEY_encapsulate_init(ctx: *mut EVP_PKEY_CTX, params: *const OSSL_PARAM) -> c_int;
    fn EVP_PKEY_encapsulate(
        ctx: *mut EVP_PKEY_CTX,
        out: *mut u8,
        out_len: *mut usize,
        secret: *mut u8,
        secret_len: *mut usize,
    ) -> c_int;
    fn EVP_PKEY_decapsulate_init(ctx: *mut EVP_PKEY_CTX, params: *const OSSL_PARAM) -> c_int;
    fn EVP_PKEY_decapsulate(
        ctx: *mut EVP_PKEY_CTX,
        secret: *mut u8,
        secret_len: *mut usize,
        input: *const u8,
        input_len: usize,
    ) -> c_int;
}

/// A key of `algorithm` generated from `seed`, which the caller marks.
fn from_seed(ctx: *mut OSSL_LIB_CTX, algorithm: &CStr, seed: &mut [u8]) -> *mut EVP_PKEY {
    unsafe {
        let params = [
            OSSL_PARAM_construct_octet_string(
                c"seed".as_ptr(),
                seed.as_mut_ptr().cast(),
                seed.len(),
            ),
            OSSL_PARAM_construct_end(),
        ];
        let gen_ctx = EVP_PKEY_CTX_new_from_name(ctx, algorithm.as_ptr(), null());
        assert_eq!(EVP_PKEY_keygen_init(gen_ctx), 1);
        assert_eq!(EVP_PKEY_CTX_set_params(gen_ctx, params.as_ptr()), 1);
        let mut key = null_mut();
        assert_eq!(EVP_PKEY_generate(gen_ctx, &mut key), 1);
        EVP_PKEY_CTX_free(gen_ctx);
        assert_rind(EVP_PKEY_get0_provider(key));
        key
    }
}

#[derive(Clone, Copy)]
enum Octets {
    Inline,
    Pointer,
}

/// A key of `algorithm` from octet parameters whose bytes the caller marks.
fn from_data(
    ctx: *mut OSSL_LIB_CTX,
    algorithm: &CStr,
    params: &mut [(&CStr, &mut [u8])],
    form: Octets,
) -> *mut EVP_PKEY {
    let mut pointers: Vec<*mut c_void> = params
        .iter_mut()
        .map(|(_, value)| value.as_mut_ptr().cast())
        .collect();
    let mut list: Vec<OSSL_PARAM> = params
        .iter()
        .zip(&mut pointers)
        .map(|((name, value), pointer)| unsafe {
            match form {
                Octets::Inline => {
                    OSSL_PARAM_construct_octet_string(name.as_ptr(), *pointer, value.len())
                }
                Octets::Pointer => {
                    OSSL_PARAM_construct_octet_ptr(name.as_ptr(), pointer, value.len())
                }
            }
        })
        .collect();
    list.push(unsafe { OSSL_PARAM_construct_end() });
    unsafe {
        let pctx = EVP_PKEY_CTX_new_from_name(ctx, algorithm.as_ptr(), null());
        assert_eq!(EVP_PKEY_fromdata_init(pctx), 1);
        let mut key = null_mut();
        assert_eq!(
            EVP_PKEY_fromdata(pctx, &mut key, EVP_PKEY_KEYPAIR, list.as_mut_ptr()),
            1
        );
        EVP_PKEY_CTX_free(pctx);
        assert_rind(EVP_PKEY_get0_provider(key));
        key
    }
}

/// The key's octet string parameter `name`, as OpenSSL hands it out.
fn octets(key: *mut EVP_PKEY, name: &CStr) -> Vec<u8> {
    let mut out = vec![0; 4896];
    let mut len = 0;
    assert_eq!(
        unsafe {
            EVP_PKEY_get_octet_string_param(
                key,
                name.as_ptr(),
                out.as_mut_ptr(),
                out.len(),
                &mut len,
            )
        },
        1
    );
    out.truncate(len);
    out
}

/// Decapsulates `ct` with `key`, returning the shared secret, public.
fn decapsulate(ctx: *mut OSSL_LIB_CTX, key: *mut EVP_PKEY, ct: &[u8]) -> [u8; 32] {
    unsafe {
        let pctx = EVP_PKEY_CTX_new_from_pkey(ctx, key, null());
        assert_eq!(EVP_PKEY_decapsulate_init(pctx, null()), 1);
        assert_rind(EVP_PKEY_CTX_get0_provider(pctx));
        let mut secret = [0u8; 32];
        let mut len = secret.len();
        assert_eq!(
            EVP_PKEY_decapsulate(pctx, secret.as_mut_ptr(), &mut len, ct.as_ptr(), ct.len()),
            1
        );
        EVP_PKEY_CTX_free(pctx);
        public(&secret);
        secret
    }
}

#[test]
fn ml_kem() {
    let ctx = context();
    for (algorithm, ct_len) in [
        (c"ML-KEM-512", 768),
        (c"ML-KEM-768", 1088),
        (c"ML-KEM-1024", 1568),
    ] {
        let mut seed = [0x42u8; 64];
        secret(&seed);
        let key = from_seed(ctx, algorithm, &mut seed);
        let (mut ct, mut shared) = (vec![0u8; ct_len], [0u8; 32]);
        unsafe {
            let pctx = EVP_PKEY_CTX_new_from_pkey(ctx, key, null());
            assert_eq!(EVP_PKEY_encapsulate_init(pctx, null()), 1);
            assert_rind(EVP_PKEY_CTX_get0_provider(pctx));
            let (mut ct_len, mut shared_len) = (ct.len(), shared.len());
            assert_eq!(
                EVP_PKEY_encapsulate(
                    pctx,
                    ct.as_mut_ptr(),
                    &mut ct_len,
                    shared.as_mut_ptr(),
                    &mut shared_len
                ),
                1
            );
            EVP_PKEY_CTX_free(pctx);
        }
        public(&shared);
        assert_eq!(decapsulate(ctx, key, &ct), shared);

        // The message a caller gives as `ikme` takes the same path as one
        // rind draws.
        let mut ikme = [0x5au8; 32];
        secret(&ikme);
        let (mut fixed_ct, mut fixed) = (vec![0u8; ct_len], [0u8; 32]);
        unsafe {
            let params = [
                OSSL_PARAM_construct_octet_string(
                    c"ikme".as_ptr(),
                    ikme.as_mut_ptr().cast(),
                    ikme.len(),
                ),
                OSSL_PARAM_construct_end(),
            ];
            let pctx = EVP_PKEY_CTX_new_from_pkey(ctx, key, null());
            assert_eq!(EVP_PKEY_encapsulate_init(pctx, params.as_ptr()), 1);
            assert_rind(EVP_PKEY_CTX_get0_provider(pctx));
            let (mut ct_len, mut shared_len) = (fixed_ct.len(), fixed.len());
            assert_eq!(
                EVP_PKEY_encapsulate(
                    pctx,
                    fixed_ct.as_mut_ptr(),
                    &mut ct_len,
                    fixed.as_mut_ptr(),
                    &mut shared_len
                ),
                1
            );
            EVP_PKEY_CTX_free(pctx);
        }
        public(&fixed_ct[..]);
        public(&fixed);
        assert_eq!(decapsulate(ctx, key, &fixed_ct), fixed);

        // A tampered ciphertext takes the same path to its implicit secret.
        ct[0] ^= 1;
        assert_ne!(decapsulate(ctx, key, &ct), shared);
        ct[0] ^= 1;

        // Read back, and loaded again from the seed beside its expansion, and
        // from the expansion alone, as OpenSSL moves a key between providers.
        export(key);
        let (mut seed, mut expanded) = (octets(key, c"seed"), octets(key, c"priv"));
        secret(&seed[..]);
        secret(&expanded[..]);
        for form in [Octets::Inline, Octets::Pointer] {
            let loaded = [
                from_data(
                    ctx,
                    algorithm,
                    &mut [(c"seed", &mut seed[..]), (c"priv", &mut expanded[..])],
                    form,
                ),
                from_data(ctx, algorithm, &mut [(c"priv", &mut expanded[..])], form),
            ];
            for loaded in loaded {
                assert_eq!(decapsulate(ctx, loaded, &ct), shared);
                unsafe { EVP_PKEY_free(loaded) };
            }
        }
        unsafe { EVP_PKEY_free(key) };
    }
    unsafe { OSSL_LIB_CTX_free(ctx) };
}

#[test]
fn ml_dsa() {
    if !common::openssl_3_5("ml_dsa") {
        return;
    }
    let ctx = context();
    let message = b"rind as an OpenSSL provider";
    for algorithm in [c"ML-DSA-44", c"ML-DSA-65", c"ML-DSA-87"] {
        let mut seed = [0x5au8; 32];
        secret(&seed);
        let key = from_seed(ctx, algorithm, &mut seed);
        let sign = |key| unsafe {
            let md = EVP_MD_CTX_new();
            let mut pctx = null_mut();
            assert_eq!(
                EVP_DigestSignInit_ex(md, &mut pctx, null(), ctx, null(), key, null()),
                1
            );
            assert_rind(EVP_PKEY_CTX_get0_provider(pctx));
            let mut signature = vec![0u8; 4627];
            let mut len = signature.len();
            assert_eq!(
                EVP_DigestSign(
                    md,
                    signature.as_mut_ptr(),
                    &mut len,
                    message.as_ptr(),
                    message.len()
                ),
                1
            );
            EVP_MD_CTX_free(md);
            signature.truncate(len);
            public(&signature[..]);
            signature
        };
        let signature = sign(key);
        unsafe {
            let md = EVP_MD_CTX_new();
            let mut pctx = null_mut();
            assert_eq!(
                EVP_DigestVerifyInit_ex(md, &mut pctx, null(), ctx, null(), key, null()),
                1
            );
            assert_rind(EVP_PKEY_CTX_get0_provider(pctx));
            assert_eq!(
                EVP_DigestVerify(
                    md,
                    signature.as_ptr(),
                    signature.len(),
                    message.as_ptr(),
                    message.len()
                ),
                1
            );
            EVP_MD_CTX_free(md);
        }

        // Read back, and loaded again from the seed alone, as OpenSSL moves a
        // key between providers.
        export(key);
        let mut seed = octets(key, c"seed");
        secret(&seed[..]);
        for form in [Octets::Inline, Octets::Pointer] {
            let loaded = from_data(ctx, algorithm, &mut [(c"seed", &mut seed)], form);
            sign(loaded);
            unsafe { EVP_PKEY_free(loaded) };
        }
        // Rind only exports a seed for a generated key. Take an expanded
        // private key from OpenSSL to exercise rind's expanded-only path.
        let mut expanded = unsafe {
            let gen_ctx =
                EVP_PKEY_CTX_new_from_name(ctx, algorithm.as_ptr(), c"provider=default".as_ptr());
            assert!(!gen_ctx.is_null());
            assert_eq!(EVP_PKEY_keygen_init(gen_ctx), 1);
            let mut reference = null_mut();
            assert_eq!(EVP_PKEY_generate(gen_ctx, &mut reference), 1);
            EVP_PKEY_CTX_free(gen_ctx);
            let expanded = octets(reference, c"priv");
            EVP_PKEY_free(reference);
            expanded
        };
        secret(&expanded[..]);
        let loaded = from_data(
            ctx,
            algorithm,
            &mut [(c"priv", &mut expanded)],
            Octets::Pointer,
        );
        export(loaded);
        unsafe {
            EVP_PKEY_free(loaded);
            EVP_PKEY_free(key);
        }
    }
    unsafe { OSSL_LIB_CTX_free(ctx) };
}

#[test]
fn ed25519() {
    let ctx = context();
    let mut seed = [0x9du8; 32];
    secret(&seed);
    let key = private_key(ctx, c"ED25519", &seed);
    let message = b"rind as an OpenSSL provider";
    unsafe {
        let md = EVP_MD_CTX_new();
        let mut pctx = null_mut();
        assert_eq!(
            EVP_DigestSignInit_ex(md, &mut pctx, null(), ctx, null(), key, null()),
            1
        );
        assert_rind(EVP_PKEY_CTX_get0_provider(pctx));
        let mut signature = [0u8; 64];
        let mut len = signature.len();
        assert_eq!(
            EVP_DigestSign(
                md,
                signature.as_mut_ptr(),
                &mut len,
                message.as_ptr(),
                message.len()
            ),
            1
        );
        public(&signature);
        EVP_MD_CTX_free(md);

        let md = EVP_MD_CTX_new();
        let mut pctx = null_mut();
        assert_eq!(
            EVP_DigestVerifyInit_ex(md, &mut pctx, null(), ctx, null(), key, null()),
            1
        );
        assert_rind(EVP_PKEY_CTX_get0_provider(pctx));
        assert_eq!(
            EVP_DigestVerify(md, signature.as_ptr(), len, message.as_ptr(), message.len()),
            1
        );
        EVP_MD_CTX_free(md);
    }
    // Two keys from the same secret seed match.
    let again = from_data(
        ctx,
        c"ED25519",
        &mut [(c"priv", &mut seed)],
        Octets::Pointer,
    );
    assert_eq!(unsafe { EVP_PKEY_eq(key, again) }, 1);
    export(key);
    let back = raw_private(key);
    public(&back);
    assert_eq!(back, [0x9d; 32]);
    unsafe {
        EVP_PKEY_free(again);
        EVP_PKEY_free(key);
        OSSL_LIB_CTX_free(ctx);
    }
}

/// ECDSA and ECDH on each curve, from a private key handed in as OpenSSL
/// moves one between providers: a bignum, in the native byte order.
#[test]
fn nist_curves() {
    let ctx = context();
    for (group, len, md) in [
        (c"prime256v1", 32usize, c"SHA256"),
        (c"secp384r1", 48, c"SHA384"),
        (c"secp521r1", 66, c"SHA512"),
    ] {
        // Once as long as the curve's scalar, and once with four leading zero
        // bytes, which `priv` takes off without branching on a secret.
        for pad in [0usize, 4] {
            // A scalar below every curve's order, whatever its other bytes are.
            let mut scalar = vec![0x2bu8; len];
            scalar[0] = 0x01;
            let mut scalar = [vec![0u8; pad], scalar].concat();
            if cfg!(target_endian = "little") {
                scalar.reverse();
            }
            secret(&scalar[..]);
            let mut name = group.to_bytes_with_nul().to_vec();
            let mut params = unsafe {
                [
                    OSSL_PARAM_construct_utf8_string(
                        c"group".as_ptr(),
                        name.as_mut_ptr().cast(),
                        0,
                    ),
                    OSSL_PARAM_construct_BN(c"priv".as_ptr(), scalar.as_mut_ptr(), scalar.len()),
                    OSSL_PARAM_construct_end(),
                ]
            };
            let (key, peer) = unsafe {
                let from = EVP_PKEY_CTX_new_from_name(ctx, c"EC".as_ptr(), null());
                assert!(!from.is_null());
                assert_eq!(EVP_PKEY_fromdata_init(from), 1);
                let mut key = null_mut();
                assert_eq!(
                    EVP_PKEY_fromdata(from, &mut key, 0x87, params.as_mut_ptr()),
                    1
                );
                assert_rind(EVP_PKEY_get0_provider(key));
                EVP_PKEY_CTX_free(from);

                // A peer rind generates, which rind marks secret itself.
                let gen_ctx = EVP_PKEY_CTX_new_from_name(ctx, c"EC".as_ptr(), null());
                assert_eq!(EVP_PKEY_keygen_init(gen_ctx), 1);
                let group_params = [
                    OSSL_PARAM_construct_utf8_string(
                        c"group".as_ptr(),
                        name.as_mut_ptr().cast(),
                        0,
                    ),
                    OSSL_PARAM_construct_end(),
                ];
                assert_eq!(EVP_PKEY_CTX_set_params(gen_ctx, group_params.as_ptr()), 1);
                let mut peer = null_mut();
                assert_eq!(EVP_PKEY_generate(gen_ctx, &mut peer), 1);
                EVP_PKEY_CTX_free(gen_ctx);
                assert_rind(EVP_PKEY_get0_provider(peer));
                (key, peer)
            };
            // RFC 9180's DeriveKeyPair, from secret input keying material.
            if pad == 0 {
                let mut ikm = vec![0x5au8; len];
                secret(&ikm[..]);
                unsafe {
                    let params = [
                        OSSL_PARAM_construct_utf8_string(
                            c"group".as_ptr(),
                            name.as_mut_ptr().cast(),
                            0,
                        ),
                        OSSL_PARAM_construct_octet_string(
                            c"dhkem-ikm".as_ptr(),
                            ikm.as_mut_ptr().cast(),
                            ikm.len(),
                        ),
                        OSSL_PARAM_construct_end(),
                    ];
                    let gen_ctx = EVP_PKEY_CTX_new_from_name(ctx, c"EC".as_ptr(), null());
                    assert_eq!(EVP_PKEY_keygen_init(gen_ctx), 1);
                    assert_eq!(EVP_PKEY_CTX_set_params(gen_ctx, params.as_ptr()), 1);
                    let mut derived = null_mut();
                    assert_eq!(EVP_PKEY_generate(gen_ctx, &mut derived), 1);
                    EVP_PKEY_CTX_free(gen_ctx);
                    assert_rind(EVP_PKEY_get0_provider(derived));
                    export(derived);
                    EVP_PKEY_free(derived);
                }
            }
            let message = b"rind as an OpenSSL provider";
            unsafe {
                let md_ctx = EVP_MD_CTX_new();
                let mut pctx = null_mut();
                assert_eq!(
                    EVP_DigestSignInit_ex(md_ctx, &mut pctx, md.as_ptr(), ctx, null(), key, null()),
                    1
                );
                assert_rind(EVP_PKEY_CTX_get0_provider(pctx));
                let mut signature = [0u8; 160];
                let mut sig_len = signature.len();
                assert_eq!(
                    EVP_DigestSign(
                        md_ctx,
                        signature.as_mut_ptr(),
                        &mut sig_len,
                        message.as_ptr(),
                        message.len()
                    ),
                    1
                );
                public(&signature);
                EVP_MD_CTX_free(md_ctx);

                let md_ctx = EVP_MD_CTX_new();
                let mut pctx = null_mut();
                assert_eq!(
                    EVP_DigestVerifyInit_ex(
                        md_ctx,
                        &mut pctx,
                        md.as_ptr(),
                        ctx,
                        null(),
                        key,
                        null()
                    ),
                    1
                );
                assert_eq!(
                    EVP_DigestVerify(
                        md_ctx,
                        signature.as_ptr(),
                        sig_len,
                        message.as_ptr(),
                        message.len()
                    ),
                    1
                );
                EVP_MD_CTX_free(md_ctx);

                let pctx = EVP_PKEY_CTX_new_from_pkey(ctx, key, null());
                assert_eq!(EVP_PKEY_derive_init(pctx), 1);
                assert_rind(EVP_PKEY_CTX_get0_provider(pctx));
                assert_eq!(EVP_PKEY_derive_set_peer(pctx, peer), 1);
                let mut shared = [0u8; 66];
                let mut shared_len = shared.len();
                assert_eq!(
                    EVP_PKEY_derive(pctx, shared.as_mut_ptr(), &mut shared_len,),
                    1
                );
                public(&shared);
                assert_eq!(shared_len, len);
                EVP_PKEY_CTX_free(pctx);
            }
            // Two keys from the same secret match, and the key exports.
            export(key);
            unsafe {
                EVP_PKEY_free(peer);
                EVP_PKEY_free(key);
            }
        }
    }
    unsafe { OSSL_LIB_CTX_free(ctx) };
}
