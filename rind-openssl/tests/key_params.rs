// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//! Key parameters through OpenSSL's EVP API and both providers.
#![cfg(unix)]
#![allow(clippy::undocumented_unsafe_blocks)]

use std::ffi::{CStr, c_char, c_int, c_void};
use std::ptr::null_mut;
use std::sync::Mutex;

use openssl_sys::*;

mod common;

use common::{Context, DEFAULT, Key, RIND};

unsafe extern "C" {
    fn EVP_PKEY_CTX_set_group_name(ctx: *mut EVP_PKEY_CTX, group: *const c_char) -> c_int;
    fn OSSL_PARAM_construct_octet_ptr(
        name: *const c_char,
        pointer: *mut *mut c_void,
        len: usize,
    ) -> OSSL_PARAM;
    fn CRYPTO_secure_malloc_init(size: usize, min_size: usize) -> c_int;
    fn CRYPTO_secure_malloc_done() -> c_int;
    fn CRYPTO_secure_allocated(pointer: *const c_void) -> c_int;
    fn CRYPTO_secure_used() -> usize;
}

// OpenSSL's secure heap is process-wide.
static OPENSSL: Mutex<()> = Mutex::new(());

impl Context {
    fn key_context(&self, algorithm: &CStr, provider: &CStr) -> *mut EVP_PKEY_CTX {
        let ctx =
            unsafe { EVP_PKEY_CTX_new_from_name(self.0, algorithm.as_ptr(), provider.as_ptr()) };
        assert!(!ctx.is_null(), "{algorithm:?} {provider:?}");
        ctx
    }

    fn generate(&self, algorithm: &CStr, provider: &CStr, selection: c_int) -> Key {
        unsafe {
            let ctx = self.key_context(algorithm, provider);
            let init = if selection == EVP_PKEY_KEY_PARAMETERS {
                EVP_PKEY_paramgen_init(ctx)
            } else {
                EVP_PKEY_keygen_init(ctx)
            };
            assert_eq!(init, 1);
            if algorithm == c"EC" {
                assert_eq!(EVP_PKEY_CTX_set_group_name(ctx, c"P-256".as_ptr()), 1);
            }
            let mut key = null_mut();
            assert_eq!(EVP_PKEY_generate(ctx, &mut key), 1);
            EVP_PKEY_CTX_free(ctx);
            Key(key)
        }
    }

    fn import(
        &self,
        algorithm: &CStr,
        provider: &CStr,
        selection: c_int,
        params: &mut [OSSL_PARAM],
    ) -> Option<Key> {
        unsafe {
            let ctx = self.key_context(algorithm, provider);
            assert_eq!(EVP_PKEY_fromdata_init(ctx), 1);
            let mut key = null_mut();
            let ok = EVP_PKEY_fromdata(ctx, &mut key, selection, params.as_mut_ptr());
            EVP_PKEY_CTX_free(ctx);
            (ok == 1).then(|| Key(key))
        }
    }
}

impl Key {
    fn assert_provider(&self, expected: &CStr) {
        assert_eq!(
            expected.to_bytes().strip_prefix(b"provider="),
            Some(self.provider().as_bytes())
        );
    }

    fn export(&self, selection: c_int) -> Export {
        let mut params = null_mut();
        assert_eq!(
            unsafe { EVP_PKEY_todata(self.0, selection, &mut params) },
            1
        );
        Export(params)
    }
}

struct Export(*mut OSSL_PARAM);

impl Export {
    fn param(&self, name: &CStr) -> &OSSL_PARAM {
        let param = unsafe { OSSL_PARAM_locate_const(self.0, name.as_ptr()) };
        unsafe { param.as_ref() }.unwrap_or_else(|| panic!("missing {name:?}"))
    }

    fn bytes(&self, name: &CStr) -> &[u8] {
        let param = self.param(name);
        unsafe { std::slice::from_raw_parts(param.data.cast(), param.data_size) }
    }
}

impl Drop for Export {
    fn drop(&mut self) {
        unsafe { OSSL_PARAM_free(self.0) };
    }
}

#[test]
fn imports_octet_pointers() {
    let _lock = OPENSSL.lock().unwrap_or_else(|error| error.into_inner());
    let ctx = Context::try_new("ec = 1").unwrap();
    let mut cases = vec![];
    if common::openssl_3_5("PQ octet pointers") {
        for algorithm in [c"ML-KEM-768", c"ML-DSA-65"] {
            cases.extend([(algorithm, c"seed"), (algorithm, c"priv")]);
        }
    }
    for (algorithm, field) in cases {
        let reference = ctx.generate(algorithm, DEFAULT, EVP_PKEY_KEYPAIR);
        let expected = reference.export(EVP_PKEY_KEYPAIR);
        let mut value = expected.param(field).data;
        let mut public = expected.param(c"pub").data;
        let mut params = vec![unsafe {
            OSSL_PARAM_construct_octet_ptr(
                field.as_ptr(),
                &mut value,
                expected.param(field).data_size,
            )
        }];
        params.push(unsafe {
            OSSL_PARAM_construct_octet_ptr(
                c"pub".as_ptr(),
                &mut public,
                expected.param(c"pub").data_size,
            )
        });
        let mut absent_seed = null_mut();
        if algorithm == c"ML-KEM-768" && field == c"priv" {
            // OpenSSL treats a zero-length referenced field as omitted.
            params.push(unsafe {
                OSSL_PARAM_construct_octet_ptr(c"seed".as_ptr(), &mut absent_seed, 0)
            });
        }
        params.push(unsafe { OSSL_PARAM_construct_end() });
        for provider in [DEFAULT, RIND] {
            let loaded = ctx
                .import(algorithm, provider, EVP_PKEY_KEYPAIR, &mut params)
                .unwrap_or_else(|| {
                    panic!("{algorithm:?} {provider:?} refused {field:?} by pointer")
                });
            loaded.assert_provider(provider);
            let exported = loaded.export(EVP_PKEY_KEYPAIR);
            assert_eq!(exported.bytes(field), expected.bytes(field));
            assert_eq!(exported.bytes(c"pub"), expected.bytes(c"pub"));
        }
        params[0].data_size -= 1;
        assert!(
            ctx.import(algorithm, RIND, EVP_PKEY_KEYPAIR, &mut params)
                .is_none()
        );
        unsafe { ERR_clear_error() };
    }
}

/// EC and the 25519 keys take only inline octets, as OpenSSL 3.6's default
/// provider does, which reads them with `OSSL_PARAM_get_octet_string`.
#[test]
fn classical_keys_refuse_octet_pointers() {
    let _lock = OPENSSL.lock().unwrap_or_else(|error| error.into_inner());
    let ctx = Context::try_new("ec = 1").unwrap();
    for (algorithm, field) in [
        (c"X25519", c"priv"),
        (c"X25519", c"pub"),
        (c"ED25519", c"priv"),
        (c"ED25519", c"pub"),
        (c"EC", c"pub"),
    ] {
        let ec = algorithm == c"EC";
        let reference = ctx.generate(algorithm, DEFAULT, EVP_PKEY_KEYPAIR);
        let expected = reference.export(EVP_PKEY_KEYPAIR);
        let param = |name: &CStr| {
            let p = expected.param(name);
            OSSL_PARAM {
                key: p.key,
                data_type: p.data_type,
                data: p.data,
                data_size: p.data_size,
                return_size: p.return_size,
            }
        };
        let selection = if ec {
            EVP_PKEY_PUBLIC_KEY
        } else {
            EVP_PKEY_KEYPAIR
        };
        let with = |first: OSSL_PARAM| {
            let mut params = vec![first];
            if ec {
                params.push(param(c"group"));
            } else if field == c"priv" {
                params.push(param(c"pub"));
            }
            params.push(unsafe { OSSL_PARAM_construct_end() });
            params
        };
        let mut value = expected.param(field).data;
        let mut params = with(unsafe {
            OSSL_PARAM_construct_octet_ptr(
                field.as_ptr(),
                &mut value,
                expected.param(field).data_size,
            )
        });
        // The same parameters inline load, so only the pointer is refused.
        let mut inline = with(param(field));
        for provider in [DEFAULT, RIND] {
            let loaded = ctx.import(algorithm, provider, selection, &mut inline);
            loaded
                .unwrap_or_else(|| panic!("{algorithm:?} {provider:?} refused {field:?} inline"))
                .assert_provider(provider);
            assert!(
                ctx.import(algorithm, provider, selection, &mut params)
                    .is_none(),
                "{algorithm:?} {provider:?} took {field:?} by pointer"
            );
            unsafe { ERR_clear_error() };
        }
    }
}

/// ML-KEM takes `encoded-pub-key` by pointer; X25519 and EC take it only
/// inline, as OpenSSL 3.6's default provider does.
#[test]
fn sets_encoded_public_key_by_pointer() {
    let _lock = OPENSSL.lock().unwrap_or_else(|error| error.into_inner());
    let ctx = Context::try_new("ec = 1").unwrap();
    for (algorithm, providers, takes) in [
        (c"X25519", &[DEFAULT, RIND][..], false),
        (c"EC", &[DEFAULT, RIND][..], false),
        (c"ML-KEM-768", &[RIND][..], true),
    ] {
        for &provider in providers {
            let reference = ctx.generate(algorithm, provider, EVP_PKEY_KEYPAIR);
            let expected = reference.export(EVP_PKEY_PUBLIC_KEY);
            let key = ctx.generate(algorithm, provider, EVP_PKEY_KEY_PARAMETERS);
            key.assert_provider(provider);
            let public = expected.param(c"pub");
            let mut pointer = public.data;
            let mut params = unsafe {
                [
                    OSSL_PARAM_construct_octet_ptr(
                        c"encoded-pub-key".as_ptr(),
                        &mut pointer,
                        public.data_size,
                    ),
                    OSSL_PARAM_construct_end(),
                ]
            };
            let set = unsafe { EVP_PKEY_set_params(key.0, params.as_mut_ptr()) } == 1;
            assert_eq!(set, takes, "{algorithm:?} {provider:?}");
            unsafe { ERR_clear_error() };
            if takes {
                assert_eq!(
                    key.export(EVP_PKEY_PUBLIC_KEY).bytes(c"pub"),
                    expected.bytes(c"pub")
                );
            }
        }
    }
}

#[test]
fn exports_private_fields_in_the_secure_heap() {
    let _lock = OPENSSL.lock().unwrap_or_else(|error| error.into_inner());
    assert_ne!(unsafe { CRYPTO_secure_malloc_init(1 << 20, 32) }, 0);
    {
        let ctx = Context::try_new("ec = 1").unwrap();
        let mut cases = vec![];
        if common::openssl_3_5("PQ secure exports") {
            cases.extend([
                (c"ML-KEM-768", &[c"seed", c"priv"][..]),
                (c"ML-DSA-65", &[c"seed"][..]),
            ]);
        }
        cases.extend([
            (c"X25519", &[c"priv"][..]),
            (c"ED25519", &[c"priv"][..]),
            (c"EC", &[c"priv"][..]),
        ]);
        for (algorithm, fields) in cases {
            // OpenSSL's default ML-DSA provider exports from the key's
            // ordinary heap buffers. Check rind's secure copy independently.
            let providers = if algorithm == c"ML-DSA-65" {
                &[RIND][..]
            } else {
                &[DEFAULT, RIND][..]
            };
            for &provider in providers {
                let key = ctx.generate(algorithm, provider, EVP_PKEY_KEYPAIR);
                key.assert_provider(provider);
                let used = unsafe { CRYPTO_secure_used() };
                let exported = key.export(EVP_PKEY_KEYPAIR);
                for field in fields {
                    let allocated = unsafe { CRYPTO_secure_allocated(exported.param(field).data) };
                    assert_eq!(allocated, 1, "{algorithm:?} {provider:?} {field:?}");
                }
                assert_eq!(
                    unsafe { CRYPTO_secure_allocated(exported.param(c"pub").data) },
                    0
                );
                drop(exported);
                assert_eq!(unsafe { CRYPTO_secure_used() }, used);
            }
        }
    }
    assert_eq!(unsafe { CRYPTO_secure_malloc_done() }, 1);

    // The seed fits but the expanded ML-KEM private key does not. A failed
    // export frees the temporary seed and publishes no parameters.
    let ctx = Context::try_new("ec = 1").unwrap();
    let key = ctx.generate(c"ML-KEM-768", RIND, EVP_PKEY_KEYPAIR);
    assert_ne!(unsafe { CRYPTO_secure_malloc_init(2048, 32) }, 0);
    let mut params = null_mut();
    assert_eq!(
        unsafe { EVP_PKEY_todata(key.0, EVP_PKEY_KEYPAIR, &mut params) },
        0
    );
    assert!(params.is_null());
    assert_eq!(unsafe { CRYPTO_secure_used() }, 0);
    assert_eq!(unsafe { CRYPTO_secure_malloc_done() }, 1);
    unsafe { ERR_clear_error() };
}
