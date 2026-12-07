// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//! ML-KEM and ML-DSA from the provider this crate builds, loaded into the
//! system's OpenSSL 3 with the configuration the README documents, and
//! checked against OpenSSL's default provider: the same keys in each must
//! give the same outputs.
//!
//! The default provider has ML-KEM and ML-DSA from OpenSSL 3.5, as do its
//! encoders and its TLS groups and signature schemes, and older releases
//! refuse rind's ML-DSA signature functions, so the tests that need either
//! pass vacuously, saying so, where the linked OpenSSL is older, as Ubuntu
//! 24.04's 3.0 is; Ubuntu 26.04's, the macOS runners' Homebrew OpenSSL, and
//! the Nix dev shell's run them. The rest run on every OpenSSL 3.
#![cfg(unix)]
#![allow(clippy::undocumented_unsafe_blocks)]

use std::ffi::{CStr, c_char, c_int, c_void};
use std::ptr::{null, null_mut};

use openssl_sys::*;

mod common;

use common::{Context, DEFAULT, Key, RIND, check, errors, name, non_null};

// What `openssl-sys` does not bind, all in OpenSSL 3.0, so that the binary
// links against any OpenSSL 3.
unsafe extern "C" {
    fn OSSL_PROVIDER_get_capabilities(
        provider: *const OSSL_PROVIDER,
        capability: *const c_char,
        callback: unsafe extern "C" fn(*const OSSL_PARAM, *mut c_void) -> c_int,
        arg: *mut c_void,
    ) -> c_int;
    fn OSSL_PARAM_get_uint(param: *const OSSL_PARAM, value: *mut std::ffi::c_uint) -> c_int;
    fn EVP_PKEY_CTX_get0_provider(ctx: *const EVP_PKEY_CTX) -> *const OSSL_PROVIDER;
    fn EVP_PKEY_CTX_new_from_pkey(
        ctx: *mut OSSL_LIB_CTX,
        pkey: *mut EVP_PKEY,
        propq: *const c_char,
    ) -> *mut EVP_PKEY_CTX;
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
    fn EVP_PKEY_CTX_dup(ctx: *const EVP_PKEY_CTX) -> *mut EVP_PKEY_CTX;
    fn EVP_PKEY_decapsulate(
        ctx: *mut EVP_PKEY_CTX,
        secret: *mut u8,
        secret_len: *mut usize,
        input: *const u8,
        input_len: usize,
    ) -> c_int;
    fn EVP_KEM_fetch(
        ctx: *mut OSSL_LIB_CTX,
        algorithm: *const c_char,
        propq: *const c_char,
    ) -> *mut c_void;
    fn EVP_KEM_get0_provider(kem: *const c_void) -> *const OSSL_PROVIDER;
    fn EVP_KEM_free(kem: *mut c_void);
    fn EVP_SIGNATURE_fetch(
        ctx: *mut OSSL_LIB_CTX,
        algorithm: *const c_char,
        propq: *const c_char,
    ) -> *mut c_void;
    fn EVP_SIGNATURE_get0_provider(signature: *const c_void) -> *const OSSL_PROVIDER;
    fn EVP_SIGNATURE_free(signature: *mut c_void);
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
    fn OSSL_PARAM_construct_int(key: *const c_char, buf: *mut c_int) -> OSSL_PARAM;
    fn OSSL_PARAM_construct_int64(key: *const c_char, buf: *mut i64) -> OSSL_PARAM;
    fn EVP_PKEY_get_int_param(pkey: *const EVP_PKEY, name: *const c_char, out: *mut c_int)
    -> c_int;
    fn OSSL_PARAM_construct_octet_ptr(
        name: *const c_char,
        pointer: *mut *mut c_void,
        len: usize,
    ) -> OSSL_PARAM;
    fn EVP_PKEY_get0_type_name(pkey: *const EVP_PKEY) -> *const c_char;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
}

/// `RTLD_DEFAULT`, which looks a symbol up in every loaded library.
#[cfg(any(target_os = "linux", target_os = "android"))]
const RTLD_DEFAULT: *mut c_void = null_mut();
#[cfg(not(any(target_os = "linux", target_os = "android")))]
const RTLD_DEFAULT: *mut c_void = -2isize as *mut c_void;

/// The function `name` of the linked OpenSSL, if it has one, looked up as
/// the program runs so that the binary links against any OpenSSL 3.
///
/// # Safety
///
/// `F` is the function's type.
unsafe fn symbol<F: Copy>(name: &CStr) -> Option<F> {
    assert_eq!(size_of::<F>(), size_of::<*mut c_void>());
    let found = unsafe { dlsym(RTLD_DEFAULT, name.as_ptr()) };
    (!found.is_null()).then(|| unsafe { core::mem::transmute_copy(&found) })
}

const ML_KEM: [&CStr; 3] = [c"ML-KEM-512", c"ML-KEM-768", c"ML-KEM-1024"];
const ML_DSA: [&CStr; 3] = [c"ML-DSA-44", c"ML-DSA-65", c"ML-DSA-87"];

impl Context {
    /// A fresh key of `algorithm`, in the provider `propq` picks, from
    /// `seed` if one is given.
    fn generate(&self, algorithm: &CStr, propq: Option<&CStr>, seed: Option<&[u8]>) -> Key {
        unsafe {
            let ctx = non_null(EVP_PKEY_CTX_new_from_name(
                self.0,
                algorithm.as_ptr(),
                propq.map_or(null(), CStr::as_ptr),
            ));
            check(EVP_PKEY_keygen_init(ctx));
            if let Some(seed) = seed {
                let mut seed = seed.to_vec();
                let params = [
                    OSSL_PARAM_construct_octet_string(
                        c"seed".as_ptr(),
                        seed.as_mut_ptr().cast(),
                        seed.len(),
                    ),
                    OSSL_PARAM_construct_end(),
                ];
                check(EVP_PKEY_CTX_set_params(ctx, params.as_ptr()));
            }
            let mut key = null_mut();
            check(EVP_PKEY_generate(ctx, &mut key));
            EVP_PKEY_CTX_free(ctx);
            Key(key)
        }
    }

    /// A key of `algorithm` from its parameters, each name and its bytes, in
    /// the provider `propq` picks, or why OpenSSL refused it.
    fn load(
        &self,
        algorithm: &CStr,
        propq: &CStr,
        selection: c_int,
        params: &[(&CStr, &[u8])],
    ) -> Result<Key, String> {
        let mut values: Vec<Vec<u8>> = params.iter().map(|(_, value)| value.to_vec()).collect();
        let mut list: Vec<OSSL_PARAM> = params
            .iter()
            .zip(&mut values)
            .map(|((name, _), value)| unsafe {
                OSSL_PARAM_construct_octet_string(
                    name.as_ptr(),
                    value.as_mut_ptr().cast(),
                    value.len(),
                )
            })
            .collect();
        list.push(unsafe { OSSL_PARAM_construct_end() });
        unsafe {
            let pctx = non_null(EVP_PKEY_CTX_new_from_name(
                self.0,
                algorithm.as_ptr(),
                propq.as_ptr(),
            ));
            check(EVP_PKEY_fromdata_init(pctx));
            let mut key = null_mut();
            let ok = EVP_PKEY_fromdata(pctx, &mut key, selection, list.as_mut_ptr());
            EVP_PKEY_CTX_free(pctx);
            match ok {
                1 => Ok(Key(key)),
                _ => Err(errors()),
            }
        }
    }

    /// Encapsulates to `key` on the provider `propq` picks, returning the
    /// ciphertext, the shared secret, and the provider that made them.
    fn encapsulate(
        &self,
        key: &Key,
        propq: Option<&CStr>,
    ) -> Result<(Vec<u8>, Vec<u8>, String), String> {
        unsafe {
            let ctx = non_null(EVP_PKEY_CTX_new_from_pkey(
                self.0,
                key.0,
                propq.map_or(null(), CStr::as_ptr),
            ));
            let result = if EVP_PKEY_encapsulate_init(ctx, null()) == 1 {
                encapsulate(ctx)
                    .map(|(ct, secret)| (ct, secret, name(EVP_PKEY_CTX_get0_provider(ctx))))
            } else {
                Err(errors())
            };
            EVP_PKEY_CTX_free(ctx);
            result
        }
    }

    /// Decapsulates `ct` with `key` on the provider `propq` picks.
    fn decapsulate(
        &self,
        key: &Key,
        propq: Option<&CStr>,
        ct: &[u8],
    ) -> Result<(Vec<u8>, String), String> {
        unsafe {
            let ctx = non_null(EVP_PKEY_CTX_new_from_pkey(
                self.0,
                key.0,
                propq.map_or(null(), CStr::as_ptr),
            ));
            let result = (|| {
                let mut len = 0;
                if EVP_PKEY_decapsulate_init(ctx, null()) != 1
                    || EVP_PKEY_decapsulate(ctx, null_mut(), &mut len, ct.as_ptr(), ct.len()) != 1
                {
                    return Err(errors());
                }
                let mut secret = vec![0; len];
                if EVP_PKEY_decapsulate(ctx, secret.as_mut_ptr(), &mut len, ct.as_ptr(), ct.len())
                    != 1
                {
                    return Err(errors());
                }
                secret.truncate(len);
                Ok((secret, name(EVP_PKEY_CTX_get0_provider(ctx))))
            })();
            EVP_PKEY_CTX_free(ctx);
            result
        }
    }

    /// Signs `message` with `key` as `EVP_DigestSign` does, on the provider
    /// `propq` picks, with `params`.
    fn sign(
        &self,
        key: &Key,
        message: &[u8],
        propq: Option<&CStr>,
        params: *const OSSL_PARAM,
    ) -> Result<(Vec<u8>, String), String> {
        unsafe {
            let md = non_null(EVP_MD_CTX_new());
            let mut pctx = null_mut();
            let result = (|| {
                if EVP_DigestSignInit_ex(
                    md,
                    &mut pctx,
                    null(),
                    self.0,
                    propq.map_or(null(), CStr::as_ptr),
                    key.0,
                    params,
                ) != 1
                {
                    return Err(errors());
                }
                let mut len = 0;
                if EVP_DigestSign(md, null_mut(), &mut len, message.as_ptr(), message.len()) != 1 {
                    return Err(errors());
                }
                let mut signature = vec![0; len];
                if EVP_DigestSign(
                    md,
                    signature.as_mut_ptr(),
                    &mut len,
                    message.as_ptr(),
                    message.len(),
                ) != 1
                {
                    return Err(errors());
                }
                signature.truncate(len);
                Ok((signature, name(EVP_PKEY_CTX_get0_provider(pctx))))
            })();
            EVP_MD_CTX_free(md);
            result
        }
    }

    /// Verifies as `EVP_DigestVerify` does, on the provider `propq` picks,
    /// returning whether it passed and the provider that checked it.
    fn verify(
        &self,
        key: &Key,
        propq: Option<&CStr>,
        message: &[u8],
        signature: &[u8],
    ) -> (bool, String) {
        self.verify_with(key, propq, message, signature, null())
    }

    /// As [`Self::verify`], with `params` set on the operation.
    fn verify_with(
        &self,
        key: &Key,
        propq: Option<&CStr>,
        message: &[u8],
        signature: &[u8],
        params: *const OSSL_PARAM,
    ) -> (bool, String) {
        unsafe {
            let md = non_null(EVP_MD_CTX_new());
            let mut pctx = null_mut();
            check(EVP_DigestVerifyInit_ex(
                md,
                &mut pctx,
                null(),
                self.0,
                propq.map_or(null(), CStr::as_ptr),
                key.0,
                params,
            ));
            let ok = EVP_DigestVerify(
                md,
                signature.as_ptr(),
                signature.len(),
                message.as_ptr(),
                message.len(),
            );
            let provider = name(EVP_PKEY_CTX_get0_provider(pctx));
            EVP_MD_CTX_free(md);
            ERR_clear_error();
            (ok == 1, provider)
        }
    }
}

impl Key {
    /// The octet string parameter `param`, if the key has it.
    fn octets(&self, param: &CStr) -> Option<Vec<u8>> {
        let mut out = vec![0; 8192];
        let mut len = 0;
        let ok = unsafe {
            EVP_PKEY_get_octet_string_param(
                self.0,
                param.as_ptr(),
                out.as_mut_ptr(),
                out.len(),
                &mut len,
            )
        };
        unsafe { ERR_clear_error() };
        (ok == 1).then(|| {
            out.truncate(len);
            out
        })
    }
}

/// rind backs ML-KEM and ML-DSA keys and operations, including the ML-KEM-768
/// that OpenSSL's hybrid X25519MLKEM768 fetches.
#[test]
fn rind_backs_ml_kem_and_ml_dsa() {
    let ctx = Context::new();
    for algorithm in ML_KEM.iter().chain(&ML_DSA) {
        assert_eq!(ctx.generate(algorithm, None, None).provider(), "rind");
    }
    for algorithm in ML_KEM {
        let kem = non_null(unsafe { EVP_KEM_fetch(ctx.0, algorithm.as_ptr(), null()) });
        assert_eq!(name(unsafe { EVP_KEM_get0_provider(kem) }), "rind");
        unsafe { EVP_KEM_free(kem) };
    }
    if !common::openssl_3_5("rind_backs_ml_kem_and_ml_dsa (the ML-DSA signatures)") {
        return;
    }
    for algorithm in ML_DSA {
        let signature = non_null(unsafe { EVP_SIGNATURE_fetch(ctx.0, algorithm.as_ptr(), null()) });
        assert_eq!(
            name(unsafe { EVP_SIGNATURE_get0_provider(signature) }),
            "rind"
        );
        unsafe { EVP_SIGNATURE_free(signature) };
    }
}

/// Collects each TLS signature scheme a provider offers: its name, and its
/// code point, which `ssl/t1_lib.c` takes as `uint`.
unsafe extern "C" fn collect_sigalg(params: *const OSSL_PARAM, sigalgs: *mut c_void) -> c_int {
    let (mut name, mut code_point) = (null(), 0);
    unsafe {
        let found = OSSL_PARAM_locate_const(params, c"tls-sigalg-iana-name".as_ptr());
        assert!(!found.is_null());
        assert_eq!(OSSL_PARAM_get_utf8_string_ptr(found, &mut name), 1);
        let found = OSSL_PARAM_locate_const(params, c"tls-sigalg-code-point".as_ptr());
        assert!(!found.is_null());
        assert_eq!(OSSL_PARAM_get_uint(found, &mut code_point), 1);
        let sigalgs = &mut *sigalgs.cast::<Vec<(String, u32)>>();
        sigalgs.push((CStr::from_ptr(name).to_str().unwrap().into(), code_point));
    }
    1
}

/// TLS offers a provider's signature scheme only when that provider also
/// backs its key type, so with rind preferred the default provider's ML-DSA
/// schemes are dropped and rind lists them. Only the handshake below shows
/// that; this shows what rind lists on every release.
#[test]
fn rind_offers_the_ml_dsa_tls_sigalgs() {
    let ctx = Context::new();
    let provider = non_null(unsafe { OSSL_PROVIDER_try_load(ctx.0, c"rind".as_ptr(), 1) });
    let mut sigalgs: Vec<(String, u32)> = Vec::new();
    check(unsafe {
        OSSL_PROVIDER_get_capabilities(
            provider,
            c"TLS-SIGALG".as_ptr(),
            collect_sigalg,
            (&raw mut sigalgs).cast(),
        )
    });
    // draft-ietf-tls-mldsa's code points.
    assert_eq!(
        sigalgs,
        [
            ("mldsa44".to_string(), 0x0904),
            ("mldsa65".to_string(), 0x0905),
            ("mldsa87".to_string(), 0x0906),
        ]
    );
}

/// A key generated from a seed is the default provider's from that seed,
/// each way: the same seed, expanded private key, and public key.
#[test]
fn keys_from_a_seed_match_the_default_provider() {
    if !common::openssl_3_5("keys_from_a_seed_match_the_default_provider") {
        return;
    }
    let ctx = Context::new();
    for algorithm in ML_KEM.iter().chain(&ML_DSA) {
        let theirs = ctx.generate(algorithm, Some(DEFAULT), None);
        assert_eq!(theirs.provider(), "default");
        let seed = theirs.octets(c"seed").unwrap();
        let ours = ctx.generate(algorithm, Some(RIND), Some(&seed));
        assert_eq!(ours.provider(), "rind");
        assert_eq!(ours.octets(c"seed").unwrap(), seed);
        assert_eq!(ours.octets(c"pub"), theirs.octets(c"pub"));
        assert!(ours.eq(&theirs));
        if ML_KEM.contains(algorithm) {
            assert_eq!(ours.octets(c"priv"), theirs.octets(c"priv"));
            // What TLS reads to send the key share.
            assert_eq!(ours.octets(c"encoded-pub-key"), theirs.octets(c"pub"));
        } else {
            // rind keeps an ML-DSA key's seed, not its expansion, which
            // OpenSSL's `priv` asks for: the README lists it.
            assert_eq!(ours.octets(c"priv"), None);
        }

        // And rind's fresh key, given to the default provider.
        let ours = ctx.generate(algorithm, Some(RIND), None);
        let seed = ours.octets(c"seed").unwrap();
        let theirs = ctx.generate(algorithm, Some(DEFAULT), Some(&seed));
        assert_eq!(ours.octets(c"pub"), theirs.octets(c"pub"));
    }
}

/// A generation context given a seed reuses it as the default provider
/// does: for every ML-DSA key it generates, and for only the first ML-KEM
/// key, after which it generates fresh ones. Both drop a seed when a
/// replacement for it is refused.
#[test]
fn a_generation_seed_is_reused_as_the_default_provider_reuses_it() {
    if !common::openssl_3_5("a_generation_seed_is_reused_as_the_default_provider_reuses_it") {
        return;
    }
    let ctx = Context::new();
    for algorithm in ML_KEM.iter().chain(&ML_DSA) {
        let seed = vec![7u8; if ML_KEM.contains(algorithm) { 64 } else { 32 }];
        let mut long = seed.clone();
        long.push(7);
        // Two keys from one context given `seed`, then `refused` if any,
        // which it refuses.
        let generate = |propq: &CStr, refused: Option<&[u8]>| unsafe {
            let gen_ctx = non_null(EVP_PKEY_CTX_new_from_name(
                ctx.0,
                algorithm.as_ptr(),
                propq.as_ptr(),
            ));
            check(EVP_PKEY_keygen_init(gen_ctx));
            for (i, seed) in [Some(&seed[..]), refused].into_iter().flatten().enumerate() {
                let mut seed = seed.to_vec();
                let params = [
                    OSSL_PARAM_construct_octet_string(
                        c"seed".as_ptr(),
                        seed.as_mut_ptr().cast(),
                        seed.len(),
                    ),
                    OSSL_PARAM_construct_end(),
                ];
                let ok = EVP_PKEY_CTX_set_params(gen_ctx, params.as_ptr());
                assert_eq!(ok == 1, i == 0, "{algorithm:?} {propq:?}");
            }
            ERR_clear_error();
            let keys = [(); 2].map(|()| {
                let mut key = null_mut();
                check(EVP_PKEY_generate(gen_ctx, &mut key));
                Key(key)
            });
            EVP_PKEY_CTX_free(gen_ctx);
            keys
        };
        let [first, second] = generate(RIND, None);
        assert_eq!(first.provider(), "rind");
        let [theirs, theirs_again] = generate(DEFAULT, None);
        assert!(first.eq(&theirs), "{algorithm:?}");
        assert_eq!(second.eq(&first), theirs_again.eq(&theirs), "{algorithm:?}");
        assert_eq!(
            second.eq(&first),
            ML_DSA.contains(algorithm),
            "{algorithm:?}"
        );
        for propq in [RIND, DEFAULT] {
            let [fresh, _] = generate(propq, Some(&long));
            assert!(!fresh.eq(&first), "{algorithm:?} {propq:?}");
        }
    }
}

/// Each provider decapsulates what the other encapsulates, to keys either
/// made, and both reject a tampered ciphertext to the same implicit secret.
#[test]
fn ml_kem_agrees_with_the_default_provider() {
    let ctx = Context::new();
    let reference =
        common::openssl_3_5("ml_kem_agrees_with_the_default_provider (the cross-checks)");
    for algorithm in ML_KEM {
        let ours = ctx.generate(algorithm, None, None);
        let (ct, secret, provider) = ctx.encapsulate(&ours, None).unwrap();
        assert_eq!((secret.len(), provider.as_str()), (32, "rind"));
        assert_eq!(
            ctx.decapsulate(&ours, None, &ct).unwrap(),
            (secret.clone(), "rind".into())
        );
        let mut tampered = ct.clone();
        tampered[0] ^= 1;
        let (rejected, _) = ctx.decapsulate(&ours, None, &tampered).unwrap();
        assert_ne!(rejected, secret);
        // A ciphertext of another length is refused, not rejected implicitly.
        assert!(ctx.decapsulate(&ours, None, &ct[1..]).is_err());

        if !reference {
            continue;
        }
        // The key moves to the default provider to encapsulate, and back.
        let (ct, secret, provider) = ctx.encapsulate(&ours, Some(DEFAULT)).unwrap();
        assert_eq!(provider, "default");
        assert_eq!(ctx.decapsulate(&ours, None, &ct).unwrap().0, secret);
        assert_eq!(
            ctx.decapsulate(&ours, Some(DEFAULT), &tampered).unwrap().0,
            rejected
        );

        let theirs = ctx.generate(algorithm, Some(DEFAULT), None);
        let (ct, secret, provider) = ctx.encapsulate(&theirs, None).unwrap();
        assert_eq!(provider, "rind");
        assert_eq!(
            ctx.decapsulate(&theirs, Some(DEFAULT), &ct).unwrap(),
            (secret.clone(), "default".into())
        );
        assert_eq!(
            ctx.decapsulate(&theirs, None, &ct).unwrap(),
            (secret, "rind".into())
        );
    }
}

/// A key given only its expanded form, FIPS 203's `dk`, which has no seed,
/// loads into rind and decapsulates as the default provider does; one whose
/// embedded public key hash is wrong is refused at each use.
#[test]
fn ml_kem_loads_an_expanded_key() {
    if !common::openssl_3_5("ml_kem_loads_an_expanded_key") {
        return;
    }
    let ctx = Context::new();
    for algorithm in ML_KEM {
        let theirs = ctx.generate(algorithm, Some(DEFAULT), None);
        let private = theirs.octets(c"priv").unwrap();
        let public = theirs.octets(c"pub").unwrap();
        let ours = ctx
            .load(algorithm, RIND, EVP_PKEY_KEYPAIR, &[(c"priv", &private)])
            .unwrap();
        assert_eq!(ours.provider(), "rind");
        assert_eq!(ours.octets(c"seed"), None);
        assert_eq!(ours.octets(c"priv").unwrap(), private);
        assert_eq!(ours.octets(c"pub").unwrap(), public);
        let (ct, secret, _) = ctx.encapsulate(&theirs, Some(DEFAULT)).unwrap();
        assert_eq!(
            ctx.decapsulate(&ours, None, &ct).unwrap(),
            (secret, "rind".into())
        );

        // `H(ek)` sits 64 bytes from the end.
        let mut corrupt = private.clone();
        let at = corrupt.len() - 64;
        corrupt[at] ^= 1;
        let refused = ctx
            .load(algorithm, RIND, EVP_PKEY_KEYPAIR, &[(c"priv", &corrupt)])
            .unwrap();
        let error = ctx.decapsulate(&refused, None, &ct).unwrap_err();
        assert!(error.contains("key rejected"), "{error}");

        // Another key's secret vector, `dkPKE`, which FIPS 203's checks
        // pass beside this key's public half: only a pairwise test finds it.
        let other = ctx
            .generate(algorithm, Some(DEFAULT), None)
            .octets(c"priv")
            .unwrap();
        let mut spliced = private.clone();
        let k = (spliced.len() - 96) / 768;
        spliced[..384 * k].copy_from_slice(&other[..384 * k]);
        let refused = ctx
            .load(algorithm, RIND, EVP_PKEY_KEYPAIR, &[(c"priv", &spliced)])
            .unwrap();
        let error = ctx.decapsulate(&refused, None, &ct).unwrap_err();
        assert!(error.contains("not a pair"), "{error}");
    }
}

/// Each provider verifies what the other signs, with keys either made, and
/// neither verifies a tampered signature or message.
#[test]
fn ml_dsa_agrees_with_the_default_provider() {
    if !common::openssl_3_5("ml_dsa_agrees_with_the_default_provider") {
        return;
    }
    let ctx = Context::new();
    let message = b"rind as an OpenSSL provider";
    for algorithm in ML_DSA {
        let ours = ctx.generate(algorithm, None, None);
        let (signature, provider) = ctx.sign(&ours, message, None, null()).unwrap();
        assert_eq!(provider, "rind");
        assert_eq!(
            ctx.verify(&ours, None, message, &signature),
            (true, "rind".into())
        );
        assert!(!ctx.verify(&ours, None, b"another message", &signature).0);
        assert!(!ctx.verify(&ours, None, message, &signature[1..]).0);
        let mut tampered = signature.clone();
        tampered[0] ^= 1;
        assert!(!ctx.verify(&ours, None, message, &tampered).0);

        assert_eq!(
            ctx.verify(&ours, Some(DEFAULT), message, &signature),
            (true, "default".into())
        );
        assert!(!ctx.verify(&ours, Some(DEFAULT), message, &tampered).0);
        let (signature, provider) = ctx.sign(&ours, message, Some(DEFAULT), null()).unwrap();
        assert_eq!(provider, "default");
        assert!(ctx.verify(&ours, None, message, &signature).0);

        let theirs = ctx.generate(algorithm, Some(DEFAULT), None);
        let (signature, provider) = ctx.sign(&theirs, message, None, null()).unwrap();
        assert_eq!(provider, "rind");
        assert!(ctx.verify(&theirs, Some(DEFAULT), message, &signature).0);

        // A key given only its expanded form signs as one from its seed.
        let private = theirs.octets(c"priv").unwrap();
        let expanded = ctx
            .load(algorithm, RIND, EVP_PKEY_KEYPAIR, &[(c"priv", &private)])
            .unwrap();
        assert_eq!(expanded.provider(), "rind");
        assert_eq!(expanded.octets(c"priv").unwrap(), private);
        assert!(expanded.eq(&theirs));
        let (signature, _) = ctx.sign(&expanded, message, None, null()).unwrap();
        assert!(ctx.verify(&theirs, Some(DEFAULT), message, &signature).0);
    }
}

/// The `context-string` parameter for `context`, ended.
fn context_params(context: &mut [u8]) -> [OSSL_PARAM; 2] {
    unsafe {
        [
            OSSL_PARAM_construct_octet_string(
                c"context-string".as_ptr(),
                context.as_mut_ptr().cast(),
                context.len(),
            ),
            OSSL_PARAM_construct_end(),
        ]
    }
}

/// A context string signs and verifies as the default provider's does: each
/// provider verifies the other's signature under it, neither verifies under
/// another, one past 255 bytes is refused, and the operation keeps the last
/// one it was given, the empty string included.
#[test]
fn ml_dsa_binds_the_context_string() {
    if !common::openssl_3_5("ml_dsa_binds_the_context_string") {
        return;
    }
    let ctx = Context::new();
    let message = b"rind as an OpenSSL provider";
    for algorithm in ML_DSA {
        let key = ctx.generate(algorithm, None, None);
        let mut context = *b"context";
        let mut other = *b"another";
        let with = context_params(&mut context);
        let (signature, provider) = ctx.sign(&key, message, None, with.as_ptr()).unwrap();
        assert_eq!(provider, "rind");
        let verify = |params: &[OSSL_PARAM; 2], propq| {
            ctx.verify_with(&key, propq, message, &signature, params.as_ptr())
        };
        assert_eq!(verify(&with, None), (true, "rind".into()));
        assert!(!ctx.verify(&key, None, message, &signature).0);
        assert!(!verify(&context_params(&mut other), None).0);
        assert!(!verify(&context_params(&mut []), None).0);
        // Only the empty context signs what an unset one verifies.
        let (empty, _) = ctx
            .sign(&key, message, None, context_params(&mut []).as_ptr())
            .unwrap();
        assert!(ctx.verify(&key, None, message, &empty).0);
        assert!(
            !ctx.verify_with(&key, None, message, &empty, with.as_ptr())
                .0
        );

        assert_eq!(verify(&with, Some(DEFAULT)), (true, "default".into()));
        assert!(!verify(&context_params(&mut other), Some(DEFAULT)).0);
        assert!(!ctx.verify(&key, Some(DEFAULT), message, &signature).0);
        let (theirs, provider) = ctx
            .sign(&key, message, Some(DEFAULT), with.as_ptr())
            .unwrap();
        assert_eq!(provider, "default");
        assert!(
            ctx.verify_with(&key, None, message, &theirs, with.as_ptr())
                .0
        );

        // 255 bytes is the longest, and one more is refused, as OpenSSL
        // refuses it.
        let mut longest = [7u8; 255];
        let params = context_params(&mut longest);
        let (long, _) = ctx.sign(&key, message, None, params.as_ptr()).unwrap();
        assert!(
            ctx.verify_with(&key, None, message, &long, params.as_ptr())
                .0
        );
        let mut too_long = [7u8; 256];
        let params = context_params(&mut too_long);
        let error = ctx.sign(&key, message, None, params.as_ptr()).unwrap_err();
        assert!(error.contains("255 bytes"), "{error}");

        // The operation keeps the context it was given, until a refused one
        // clears it.
        unsafe {
            let (md, pctx) = sign_init(&ctx, &key);
            check(EVP_PKEY_CTX_set_params(pctx, with.as_ptr()));
            let signature = digest_sign_bytes(md, message).unwrap();
            assert!(
                ctx.verify_with(&key, None, message, &signature, with.as_ptr())
                    .0
            );
            assert!(!ctx.verify(&key, None, message, &signature).0);
            EVP_MD_CTX_free(md);

            let (md, pctx) = sign_init(&ctx, &key);
            check(EVP_PKEY_CTX_set_params(pctx, with.as_ptr()));
            assert_ne!(EVP_PKEY_CTX_set_params(pctx, params.as_ptr()), 1);
            ERR_clear_error();
            let signature = digest_sign_bytes(md, message).unwrap();
            assert!(ctx.verify(&key, None, message, &signature).0);
            EVP_MD_CTX_free(md);
        }
    }
}

/// What OpenSSL takes but rind does not back fails with rind's error, rather
/// than signing something else.
#[test]
fn ml_dsa_refuses_what_rind_cannot_back() {
    if !common::openssl_3_5("ml_dsa_refuses_what_rind_cannot_back") {
        return;
    }
    let ctx = Context::new();
    let key = ctx.generate(c"ML-DSA-65", None, None);
    let mut entropy = [0u8; 32];
    let (mut deterministic, mut raw, mut mu) = (1 as c_int, 0 as c_int, 1 as c_int);
    let cases = unsafe {
        [
            OSSL_PARAM_construct_octet_string(
                c"test-entropy".as_ptr(),
                entropy.as_mut_ptr().cast(),
                entropy.len(),
            ),
            OSSL_PARAM_construct_int(c"deterministic".as_ptr(), &mut deterministic),
            OSSL_PARAM_construct_int(c"message-encoding".as_ptr(), &mut raw),
            OSSL_PARAM_construct_int(c"mu".as_ptr(), &mut mu),
        ]
    };
    for case in cases {
        let params = [case, unsafe { OSSL_PARAM_construct_end() }];
        let error = ctx
            .sign(&key, b"message", None, params.as_ptr())
            .unwrap_err();
        assert!(error.contains("unsupported by rind"), "{error}");
    }
    // OpenSSL signs with fresh randomness at `deterministic` 2.
    let mut hedged = 2 as c_int;
    let params = unsafe {
        [
            OSSL_PARAM_construct_int(c"deterministic".as_ptr(), &mut hedged),
            OSSL_PARAM_construct_end(),
        ]
    };
    ctx.sign(&key, b"message", None, params.as_ptr()).unwrap();

    // Test entropy of the wrong size is refused and drops what was set
    // before.
    unsafe {
        let (md, pctx) = sign_init(&ctx, &key);
        let entropy = |len| {
            [
                OSSL_PARAM_construct_octet_string(
                    c"test-entropy".as_ptr(),
                    entropy.as_ptr().cast_mut().cast(),
                    len,
                ),
                OSSL_PARAM_construct_end(),
            ]
        };
        check(EVP_PKEY_CTX_set_params(pctx, entropy(32).as_ptr()));
        assert_ne!(EVP_PKEY_CTX_set_params(pctx, entropy(1).as_ptr()), 1);
        assert!(errors().contains("32 bytes"));
        assert_eq!(digest_sign(md), Ok(()));
        EVP_MD_CTX_free(md);
    }
}

/// OpenSSL's ML-DSA stores `deterministic` as it reads it, ahead of the
/// parameters after it (`ml_dsa_set_ctx_params` in OpenSSL 3.5's
/// `ml_dsa_sig.c` reads the context string, test entropy, `deterministic`,
/// message encoding, then `mu`), so a call it refuses after that leaves the
/// operation deterministic, which rind then refuses to sign. OpenSSL reads
/// `deterministic` as an `int`, refusing a value outside that range without
/// storing it.
#[test]
fn ml_dsa_keeps_what_was_set_before_a_refusal() {
    if !common::openssl_3_5("ml_dsa_keeps_what_was_set_before_a_refusal") {
        return;
    }
    let ctx = Context::new();
    let key = ctx.generate(c"ML-DSA-65", None, None);
    let (mut deterministic, mut raw) = (1 as c_int, 0 as c_int);
    unsafe {
        let (md, pctx) = sign_init(&ctx, &key);
        let params = [
            OSSL_PARAM_construct_int(c"deterministic".as_ptr(), &mut deterministic),
            OSSL_PARAM_construct_int(c"message-encoding".as_ptr(), &mut raw),
            OSSL_PARAM_construct_end(),
        ];
        assert_ne!(EVP_PKEY_CTX_set_params(pctx, params.as_ptr()), 1);
        ERR_clear_error();
        let error = digest_sign(md).unwrap_err();
        assert!(error.contains("hedged, not deterministically"), "{error}");
        EVP_MD_CTX_free(md);

        // 2^32 + 1 is 1 when truncated to an `int`, so it is refused whole.
        let (md, pctx) = sign_init(&ctx, &key);
        let mut wide = (1_i64 << 32) | 1;
        let params = [
            OSSL_PARAM_construct_int64(c"deterministic".as_ptr(), &mut wide),
            OSSL_PARAM_construct_end(),
        ];
        assert_ne!(EVP_PKEY_CTX_set_params(pctx, params.as_ptr()), 1);
        ERR_clear_error();
        assert_eq!(digest_sign(md), Ok(()));
        EVP_MD_CTX_free(md);
    }
}

/// A signing operation on `key`, under rind.
unsafe fn sign_init(ctx: &Context, key: &Key) -> (*mut EVP_MD_CTX, *mut EVP_PKEY_CTX) {
    unsafe {
        let md = non_null(EVP_MD_CTX_new());
        let mut pctx = null_mut();
        check(EVP_DigestSignInit_ex(
            md,
            &mut pctx,
            null(),
            ctx.0,
            RIND.as_ptr(),
            key.0,
            null(),
        ));
        (md, pctx)
    }
}

/// Signs a message, as the operation's parameters allow.
unsafe fn digest_sign(md: *mut EVP_MD_CTX) -> Result<(), String> {
    unsafe { digest_sign_bytes(md, b"message") }.map(drop)
}

/// Signs `message`, as the operation's parameters allow.
unsafe fn digest_sign_bytes(md: *mut EVP_MD_CTX, message: &[u8]) -> Result<Vec<u8>, String> {
    unsafe {
        let mut len = 0;
        check(EVP_DigestSign(
            md,
            null_mut(),
            &mut len,
            message.as_ptr(),
            message.len(),
        ));
        let mut signature = vec![0; len];
        if EVP_DigestSign(
            md,
            signature.as_mut_ptr(),
            &mut len,
            message.as_ptr(),
            message.len(),
        ) != 1
        {
            return Err(errors());
        }
        signature.truncate(len);
        Ok(signature)
    }
}

/// Queries lengths and encapsulates on an initialized context.
unsafe fn encapsulate(ctx: *mut EVP_PKEY_CTX) -> Result<(Vec<u8>, Vec<u8>), String> {
    unsafe {
        let (mut ct_len, mut secret_len) = (0, 0);
        if EVP_PKEY_encapsulate(ctx, null_mut(), &mut ct_len, null_mut(), &mut secret_len) != 1 {
            return Err(errors());
        }
        let (mut ct, mut secret) = (vec![0; ct_len], vec![0; secret_len]);
        if EVP_PKEY_encapsulate(
            ctx,
            ct.as_mut_ptr(),
            &mut ct_len,
            secret.as_mut_ptr(),
            &mut secret_len,
        ) != 1
        {
            return Err(errors());
        }
        ct.truncate(ct_len);
        secret.truncate(secret_len);
        Ok((ct, secret))
    }
}

/// The same `ikme` determines a single encapsulation in either provider,
/// even with a length query first. Decapsulation ignores it, and neither
/// operation duplicates its context.
#[test]
fn ml_kem_operations_take_what_the_default_provider_takes() {
    let ctx = Context::new();
    let reference = common::openssl_3_5(
        "ml_kem_operations_take_what_the_default_provider_takes (the cross-checks)",
    );
    let mut ikme = [0x5au8; 32];
    let params = unsafe {
        [
            OSSL_PARAM_construct_octet_string(
                c"ikme".as_ptr(),
                ikme.as_mut_ptr().cast(),
                ikme.len(),
            ),
            OSSL_PARAM_construct_end(),
        ]
    };
    for algorithm in ML_KEM {
        let key = ctx.generate(algorithm, None, None);
        let mut expected = None;
        for propq in [RIND].into_iter().chain(reference.then_some(DEFAULT)) {
            unsafe {
                let pctx = non_null(EVP_PKEY_CTX_new_from_pkey(ctx.0, key.0, propq.as_ptr()));
                check(EVP_PKEY_encapsulate_init(pctx, params.as_ptr()));
                assert_eq!(
                    name(EVP_PKEY_CTX_get0_provider(pctx)),
                    &propq.to_str().unwrap()[9..]
                );
                assert!(EVP_PKEY_CTX_dup(pctx).is_null(), "{propq:?}");
                ERR_clear_error();

                let result = encapsulate(pctx).unwrap();
                assert_eq!(ctx.decapsulate(&key, None, &result.0).unwrap().0, result.1);
                assert_ne!(encapsulate(pctx).unwrap().0, result.0);

                check(EVP_PKEY_CTX_set_params(pctx, params.as_ptr()));
                let (mut ct, mut secret) = (vec![0; result.0.len()], [0; 32]);
                let (mut ct_len, mut secret_len) = (ct.len() - 1, secret.len());
                assert_ne!(
                    EVP_PKEY_encapsulate(
                        pctx,
                        ct.as_mut_ptr(),
                        &mut ct_len,
                        secret.as_mut_ptr(),
                        &mut secret_len,
                    ),
                    1
                );
                ERR_clear_error();
                assert_ne!(encapsulate(pctx).unwrap().0, result.0);

                for len in [0, 31, 33] {
                    let mut bad_ikme = [0u8; 33];
                    let bad_params = [
                        OSSL_PARAM_construct_octet_string(
                            c"ikme".as_ptr(),
                            bad_ikme.as_mut_ptr().cast(),
                            len,
                        ),
                        OSSL_PARAM_construct_end(),
                    ];
                    assert_ne!(EVP_PKEY_CTX_set_params(pctx, bad_params.as_ptr()), 1);
                    let error = errors();
                    if propq == RIND {
                        assert!(error.contains("invalid argument"), "{error}");
                    }
                }

                check(EVP_PKEY_decapsulate_init(pctx, params.as_ptr()));
                assert_eq!(
                    name(EVP_PKEY_CTX_get0_provider(pctx)),
                    &propq.to_str().unwrap()[9..]
                );
                assert!(EVP_PKEY_CTX_dup(pctx).is_null(), "{propq:?}");
                ERR_clear_error();
                EVP_PKEY_CTX_free(pctx);

                if let Some(expected) = &expected {
                    assert_eq!(&result, expected, "{algorithm:?}");
                } else {
                    expected = Some(result);
                }
            }
        }
    }
}

/// NIST's ACVP encapsulation vectors, each key's `ek` with its message as
/// `ikme`, give their ciphertexts and secrets through `EVP_PKEY_encapsulate`.
#[test]
fn ml_kem_passes_the_acvp_encapsulation_vectors() {
    let ctx = Context::new();
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../thirdparty/acvp/ML-KEM-encapDecap-FIPS203-tr1.json"
    );
    let file: serde_json::Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let unhex = |value: &serde_json::Value| {
        let text = value.as_str().unwrap();
        (0..text.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
            .collect::<Vec<u8>>()
    };
    let mut ran = 0;
    for group in file["testGroups"].as_array().unwrap() {
        if group["function"] != "encapsulation" {
            continue;
        }
        let set = group["parameterSet"].as_str().unwrap();
        let algorithm = ML_KEM
            .into_iter()
            .find(|name| name.to_str().unwrap() == set)
            .unwrap();
        for test in group["tests"].as_array().unwrap() {
            let ek = unhex(&test["ek"]);
            let key = ctx
                .load(algorithm, RIND, EVP_PKEY_PUBLIC_KEY, &[(c"pub", &ek)])
                .unwrap();
            let expected = unhex(&test["c"]);
            let mut ikme = unhex(&test["m"]);
            let (ct, secret) = unsafe {
                let params = [
                    OSSL_PARAM_construct_octet_string(
                        c"ikme".as_ptr(),
                        ikme.as_mut_ptr().cast(),
                        ikme.len(),
                    ),
                    OSSL_PARAM_construct_end(),
                ];
                let pctx = non_null(EVP_PKEY_CTX_new_from_pkey(ctx.0, key.0, RIND.as_ptr()));
                check(EVP_PKEY_encapsulate_init(pctx, params.as_ptr()));
                assert_eq!(name(EVP_PKEY_CTX_get0_provider(pctx)), "rind");
                let result = encapsulate(pctx).unwrap();
                EVP_PKEY_CTX_free(pctx);
                result
            };
            assert_eq!(
                (ct, secret),
                (expected, unhex(&test["k"])),
                "{set} {}",
                test["tcId"]
            );
            ran += 1;
        }
    }
    assert_eq!(ran, 75);
}

/// A private key beside another's public key, or a seed beside another's
/// expansion, fails each use with rind's error: were rind to refuse the
/// import instead, OpenSSL would run the use on the default provider.
#[test]
fn a_mismatched_key_fails_every_use() {
    let ctx = Context::new();
    let ml_dsa = common::openssl_3_5("a_mismatched_key_fails_every_use (ML-DSA)");
    for algorithm in ML_KEM.iter().chain(ML_DSA.iter().filter(|_| ml_dsa)) {
        let ours = ctx.generate(algorithm, None, None);
        let theirs = ctx.generate(algorithm, None, None);
        let seed = ours.octets(c"seed").unwrap();
        let public = theirs.octets(c"pub").unwrap();
        let mut cases = vec![[(c"seed", &seed[..]), (c"pub", &public[..])]];
        let expanded = theirs.octets(c"priv");
        if let Some(expanded) = &expanded {
            cases.push([(c"seed", &seed[..]), (c"priv", &expanded[..])]);
        }
        for params in cases {
            let key = ctx
                .load(algorithm, RIND, EVP_PKEY_KEYPAIR, &params)
                .unwrap();
            assert_eq!(key.provider(), "rind");
            let error = if ML_KEM.contains(algorithm) {
                let (ct, _, _) = ctx.encapsulate(&ours, None).unwrap();
                ctx.decapsulate(&key, None, &ct).unwrap_err()
            } else {
                ctx.sign(&key, b"message", None, null()).unwrap_err()
            };
            assert!(error.contains("key rejected"), "{algorithm:?}: {error}");
        }
    }
}

/// Keys move through OpenSSL's encoders and decoders, which are the default
/// provider's, and come back usable.
#[test]
fn keys_round_trip_through_pem() {
    if !common::openssl_3_5("keys_round_trip_through_pem") {
        return;
    }
    let ctx = Context::new();
    for algorithm in ML_KEM.iter().chain(&ML_DSA) {
        let key = ctx.generate(algorithm, None, None);
        let (decoded, public) = common::pem_round_trip(&ctx, &key);
        assert_eq!(decoded.octets(c"seed"), key.octets(c"seed"));

        if ML_KEM.contains(algorithm) {
            let (ct, secret, _) = ctx.encapsulate(&public, None).unwrap();
            assert_eq!(
                ctx.decapsulate(&decoded, None, &ct).unwrap(),
                (secret, "rind".into())
            );
        } else {
            let (signature, provider) = ctx.sign(&decoded, b"message", None, null()).unwrap();
            assert_eq!(provider, "rind");
            assert!(ctx.verify(&public, None, b"message", &signature).0);
        }
    }
}

/// A TLS 1.3 handshake whose only group is the hybrid X25519MLKEM768, which
/// OpenSSL's default provider builds from rind's ML-KEM-768 and X25519, and
/// whose certificate is an ML-DSA-65 key's, which rind signed and signs the
/// handshake with.
#[test]
fn tls13_handshake_over_x25519mlkem768_and_ml_dsa() {
    if !common::openssl_3_5("tls13_handshake_over_x25519mlkem768_and_ml_dsa") {
        return;
    }
    let ctx = Context::new();
    let key = ctx.generate(c"ML-DSA-65", None, None);
    assert_eq!(key.provider(), "rind");
    // X25519MLKEM768's code point, which OpenSSL tags as a group with no NID
    // of its own (`TLSEXT_nid_unknown`).
    assert_eq!(
        common::tls13_handshake(&ctx, &key, c"X25519MLKEM768", c"mldsa65"),
        0x0100_0000 | 0x11ec
    );
}

/// Whether the linked OpenSSL is 3.6 or later, whose default provider
/// reports `security-category` and takes an ML-DSA message in pieces, so
/// that a test checks rind's against it there and against FIPS 203's and
/// FIPS 204's values alone on 3.5.
fn openssl_3_6() -> bool {
    (unsafe { OpenSSL_version_num() }) >= 0x3060_0000
}

/// Each key's `security-category`: FIPS 203's and FIPS 204's NIST category
/// for ML-KEM and ML-DSA, and 0 for X25519 and Ed25519, as OpenSSL 3.6's
/// default provider reports them, through `EVP_PKEY_get_int_param` and, on
/// 3.6, `EVP_PKEY_get_security_category`.
#[test]
fn security_category_matches_the_default_provider() {
    type GetCategory = unsafe extern "C" fn(*const EVP_PKEY) -> c_int;
    let get_category: Option<GetCategory> = unsafe { symbol(c"EVP_PKEY_get_security_category") };
    assert_eq!(get_category.is_some(), openssl_3_6());
    let category = |key: &Key| {
        let mut value = -1;
        let ok =
            unsafe { EVP_PKEY_get_int_param(key.0, c"security-category".as_ptr(), &mut value) };
        unsafe { ERR_clear_error() };
        (ok == 1).then_some(value)
    };
    let ctx = Context::new();
    let reference =
        common::openssl_3_5("security_category_matches_the_default_provider (ML-KEM and ML-DSA)");
    let algorithms = [
        (c"X25519", 0),
        (c"ED25519", 0),
        (c"ML-KEM-512", 1),
        (c"ML-KEM-768", 3),
        (c"ML-KEM-1024", 5),
        (c"ML-DSA-44", 2),
        (c"ML-DSA-65", 3),
        (c"ML-DSA-87", 5),
    ];
    for (algorithm, expected) in algorithms {
        if algorithm.to_bytes().starts_with(b"ML-") && !reference {
            continue;
        }
        let ours = ctx.generate(algorithm, Some(RIND), None);
        assert_eq!(ours.provider(), "rind");
        assert_eq!(category(&ours), Some(expected), "{algorithm:?}");
        if let Some(get_category) = get_category {
            assert_eq!(unsafe { get_category(ours.0) }, expected, "{algorithm:?}");
            let theirs = ctx.generate(algorithm, Some(DEFAULT), None);
            assert_eq!(category(&theirs), Some(expected), "{algorithm:?}");
            assert_eq!(unsafe { get_category(theirs.0) }, expected, "{algorithm:?}");
        }
    }
}

/// A parameter rind reads as an octet string is refused as an
/// `OSSL_PARAM_OCTET_PTR` exactly where the default provider refuses one:
/// a generation seed, an ML-DSA context string or test entropy, and the
/// signature `EVP_PKEY_verify_message_final` checks, which OpenSSL reads
/// with `OSSL_PARAM_get_octet_string`. Imported keys, which it reads with
/// `OSSL_PARAM_get_octet_string_ptr`, take either, as `key_params.rs`
/// checks.
#[test]
fn octet_pointers_are_refused_where_the_default_provider_refuses_them() {
    if !common::openssl_3_5("octet_pointers_are_refused_where_the_default_provider_refuses_them") {
        return;
    }
    let ctx = Context::new();
    let pointer = |name: &CStr, bytes: &mut [u8], storage: &mut *mut c_void| {
        *storage = bytes.as_mut_ptr().cast();
        unsafe {
            [
                OSSL_PARAM_construct_octet_ptr(name.as_ptr(), storage, bytes.len()),
                OSSL_PARAM_construct_end(),
            ]
        }
    };
    let mut storage = null_mut();
    for propq in [RIND, DEFAULT] {
        for algorithm in ML_KEM.iter().chain(&ML_DSA) {
            let mut seed = vec![7u8; if ML_KEM.contains(algorithm) { 64 } else { 32 }];
            let params = pointer(c"seed", &mut seed, &mut storage);
            unsafe {
                let pctx = non_null(EVP_PKEY_CTX_new_from_name(
                    ctx.0,
                    algorithm.as_ptr(),
                    propq.as_ptr(),
                ));
                check(EVP_PKEY_keygen_init(pctx));
                assert_ne!(
                    EVP_PKEY_CTX_set_params(pctx, params.as_ptr()),
                    1,
                    "{propq:?} {algorithm:?}"
                );
                ERR_clear_error();
                EVP_PKEY_CTX_free(pctx);
            }
        }
        let key = ctx.generate(c"ML-DSA-65", None, None);
        let mut context = *b"context";
        let mut entropy = [0u8; 32];
        for params in [
            pointer(c"context-string", &mut context, &mut storage),
            pointer(c"test-entropy", &mut entropy, &mut storage),
        ] {
            let error = ctx.sign(&key, b"message", Some(propq), params.as_ptr());
            assert!(error.is_err(), "{propq:?}");
        }
    }
    let Some(streaming) = Streaming::new() else {
        return;
    };
    let key = ctx.generate(c"ML-DSA-65", None, None);
    let (signature, _) = ctx.sign(&key, b"message", None, null()).unwrap();
    for propq in [RIND].into_iter().chain(openssl_3_6().then_some(DEFAULT)) {
        // The refused replacement also drops the signature set before it.
        let op = streaming.verify_init(&ctx, &key, propq, null());
        check(unsafe { (streaming.set_signature)(op.0, signature.as_ptr(), signature.len()) });
        let mut copy = signature.clone();
        let params = pointer(c"signature", &mut copy, &mut storage);
        assert_ne!(
            unsafe { EVP_PKEY_CTX_set_params(op.0, params.as_ptr()) },
            1,
            "{propq:?}"
        );
        streaming.verify_update(&op, &[b"message"]).unwrap();
        assert_ne!(unsafe { (streaming.verify_final)(op.0) }, 1, "{propq:?}");
        unsafe { ERR_clear_error() };
    }
}

/// A parameter given twice in one array is refused, before any is applied,
/// as OpenSSL 3.6's default provider refuses it, so a second `signature`
/// cannot be ignored for the first.
#[test]
fn ml_dsa_refuses_a_repeated_parameter() {
    if !common::openssl_3_5("ml_dsa_refuses_a_repeated_parameter") {
        return;
    }
    let Some(streaming) = Streaming::new() else {
        return;
    };
    let ctx = Context::new();
    let key = ctx.generate(c"ML-DSA-65", None, None);
    let (mut signature, _) = ctx.sign(&key, b"message", None, null()).unwrap();
    let mut forged = vec![0u8; signature.len()];
    let mut context = *b"context";
    let mut other = *b"other";
    let octets = |name: &CStr, bytes: &mut [u8]| unsafe {
        OSSL_PARAM_construct_octet_string(name.as_ptr(), bytes.as_mut_ptr().cast(), bytes.len())
    };
    let repeats = [
        [
            octets(c"signature", &mut signature),
            octets(c"signature", &mut forged),
            unsafe { OSSL_PARAM_construct_end() },
        ],
        [
            octets(c"context-string", &mut context),
            octets(c"context-string", &mut other),
            unsafe { OSSL_PARAM_construct_end() },
        ],
    ];
    for propq in [RIND].into_iter().chain(openssl_3_6().then_some(DEFAULT)) {
        for params in &repeats {
            let op = streaming.verify_init(&ctx, &key, propq, null());
            assert_ne!(
                unsafe { EVP_PKEY_CTX_set_params(op.0, params.as_ptr()) },
                1,
                "{propq:?}"
            );
            unsafe { ERR_clear_error() };
        }
    }
}

/// A repeated `ikme` is refused in either operation, as OpenSSL 3.6's
/// default provider refuses it, so a second one cannot be ignored for the
/// first.
#[test]
fn ml_kem_refuses_a_repeated_ikme() {
    let ctx = Context::new();
    let key = ctx.generate(c"ML-KEM-768", None, None);
    let (mut first, mut second) = ([1u8; 32], [2u8; 32]);
    let params = unsafe {
        [
            OSSL_PARAM_construct_octet_string(c"ikme".as_ptr(), first.as_mut_ptr().cast(), 32),
            OSSL_PARAM_construct_octet_string(c"ikme".as_ptr(), second.as_mut_ptr().cast(), 32),
            OSSL_PARAM_construct_end(),
        ]
    };
    for propq in [RIND].into_iter().chain(openssl_3_6().then_some(DEFAULT)) {
        unsafe {
            let pctx = non_null(EVP_PKEY_CTX_new_from_pkey(ctx.0, key.0, propq.as_ptr()));
            assert_ne!(
                EVP_PKEY_encapsulate_init(pctx, params.as_ptr()),
                1,
                "{propq:?}"
            );
            ERR_clear_error();
            check(EVP_PKEY_encapsulate_init(pctx, null()));
            assert_ne!(
                EVP_PKEY_CTX_set_params(pctx, params.as_ptr()),
                1,
                "{propq:?}"
            );
            ERR_clear_error();
            assert_ne!(
                EVP_PKEY_decapsulate_init(pctx, params.as_ptr()),
                1,
                "{propq:?}"
            );
            ERR_clear_error();
            EVP_PKEY_CTX_free(pctx);
        }
    }
}

/// OpenSSL 3.4's calls that sign and verify a message given in pieces, which
/// the binary looks up as it runs, as it links against any OpenSSL 3.
struct Streaming {
    sign_init: unsafe extern "C" fn(*mut EVP_PKEY_CTX, *mut c_void, *const OSSL_PARAM) -> c_int,
    sign_update: unsafe extern "C" fn(*mut EVP_PKEY_CTX, *const u8, usize) -> c_int,
    sign_final: unsafe extern "C" fn(*mut EVP_PKEY_CTX, *mut u8, *mut usize) -> c_int,
    verify_init: unsafe extern "C" fn(*mut EVP_PKEY_CTX, *mut c_void, *const OSSL_PARAM) -> c_int,
    verify_update: unsafe extern "C" fn(*mut EVP_PKEY_CTX, *const u8, usize) -> c_int,
    verify_final: unsafe extern "C" fn(*mut EVP_PKEY_CTX) -> c_int,
    set_signature: unsafe extern "C" fn(*mut EVP_PKEY_CTX, *const u8, usize) -> c_int,
}

/// An operation's context, freed on drop.
struct Operation(*mut EVP_PKEY_CTX);

impl Drop for Operation {
    fn drop(&mut self) {
        unsafe { EVP_PKEY_CTX_free(self.0) };
    }
}

impl Streaming {
    fn new() -> Option<Self> {
        unsafe {
            Some(Self {
                sign_init: symbol(c"EVP_PKEY_sign_message_init")?,
                sign_update: symbol(c"EVP_PKEY_sign_message_update")?,
                sign_final: symbol(c"EVP_PKEY_sign_message_final")?,
                verify_init: symbol(c"EVP_PKEY_verify_message_init")?,
                verify_update: symbol(c"EVP_PKEY_verify_message_update")?,
                verify_final: symbol(c"EVP_PKEY_verify_message_final")?,
                set_signature: symbol(c"EVP_PKEY_CTX_set_signature")?,
            })
        }
    }

    /// A context for `init` on `key`, with the provider `propq` picks.
    fn begin(
        ctx: &Context,
        key: &Key,
        propq: &CStr,
        params: *const OSSL_PARAM,
        init: unsafe extern "C" fn(*mut EVP_PKEY_CTX, *mut c_void, *const OSSL_PARAM) -> c_int,
    ) -> Operation {
        unsafe {
            // The key's type names its signature algorithm.
            let algorithm = CStr::from_ptr(EVP_PKEY_get0_type_name(key.0));
            let op = Operation(non_null(EVP_PKEY_CTX_new_from_pkey(
                ctx.0,
                key.0,
                propq.as_ptr(),
            )));
            let signature = non_null(EVP_SIGNATURE_fetch(
                ctx.0,
                algorithm.as_ptr(),
                propq.as_ptr(),
            ));
            let ok = init(op.0, signature, params);
            EVP_SIGNATURE_free(signature);
            check(ok);
            assert_eq!(
                name(EVP_PKEY_CTX_get0_provider(op.0)),
                &propq.to_str().unwrap()[9..]
            );
            op
        }
    }

    fn sign_init(
        &self,
        ctx: &Context,
        key: &Key,
        propq: &CStr,
        params: *const OSSL_PARAM,
    ) -> Operation {
        Self::begin(ctx, key, propq, params, self.sign_init)
    }

    fn verify_init(
        &self,
        ctx: &Context,
        key: &Key,
        propq: &CStr,
        params: *const OSSL_PARAM,
    ) -> Operation {
        Self::begin(ctx, key, propq, params, self.verify_init)
    }

    /// Gives `op` each piece of a message in turn.
    fn sign_update(&self, op: &Operation, pieces: &[&[u8]]) -> Result<(), String> {
        for piece in pieces {
            if unsafe { (self.sign_update)(op.0, piece.as_ptr(), piece.len()) } != 1 {
                return Err(errors());
            }
        }
        Ok(())
    }

    fn verify_update(&self, op: &Operation, pieces: &[&[u8]]) -> Result<(), String> {
        for piece in pieces {
            if unsafe { (self.verify_update)(op.0, piece.as_ptr(), piece.len()) } != 1 {
                return Err(errors());
            }
        }
        Ok(())
    }

    /// Ends `op`'s signature, after asking its length as callers do.
    fn sign_final(&self, op: &Operation) -> Result<Vec<u8>, String> {
        unsafe {
            let mut len = 0;
            if (self.sign_final)(op.0, null_mut(), &mut len) != 1 {
                return Err(errors());
            }
            let mut signature = vec![0; len];
            if (self.sign_final)(op.0, signature.as_mut_ptr(), &mut len) != 1 {
                return Err(errors());
            }
            signature.truncate(len);
            Ok(signature)
        }
    }

    /// Signs `pieces` whole with `key` on the provider `propq` picks.
    fn sign(
        &self,
        ctx: &Context,
        key: &Key,
        propq: &CStr,
        params: *const OSSL_PARAM,
        pieces: &[&[u8]],
    ) -> Result<Vec<u8>, String> {
        let op = self.sign_init(ctx, key, propq, params);
        self.sign_update(&op, pieces)?;
        self.sign_final(&op)
    }

    /// Whether `signature` verifies over `pieces` under `key` on the
    /// provider `propq` picks.
    fn verify(
        &self,
        ctx: &Context,
        key: &Key,
        propq: &CStr,
        params: *const OSSL_PARAM,
        pieces: &[&[u8]],
        signature: &[u8],
    ) -> bool {
        let op = self.verify_init(ctx, key, propq, params);
        check(unsafe { (self.set_signature)(op.0, signature.as_ptr(), signature.len()) });
        self.verify_update(&op, pieces).unwrap();
        let ok = unsafe { (self.verify_final)(op.0) };
        unsafe { ERR_clear_error() };
        ok == 1
    }
}

/// A message given in pieces signs and verifies as it does whole, on both
/// providers each way, under a context string, in pieces that straddle
/// SHAKE256's 136-byte blocks; a copy of the operation part way through
/// carries on alone; and a final with no update before it fails, as OpenSSL
/// 3.6's default provider fails it.
#[test]
fn ml_dsa_signs_a_message_given_in_pieces() {
    if !common::openssl_3_5("ml_dsa_signs_a_message_given_in_pieces") {
        return;
    }
    let streaming = Streaming::new().expect("OpenSSL 3.5 has the message calls");
    // The default provider takes a message in pieces from 3.6.
    let streams = [RIND]
        .into_iter()
        .chain(openssl_3_6().then_some(DEFAULT))
        .collect::<Vec<_>>();
    let ctx = Context::new();
    let message: Vec<u8> = (0..1000u32).map(|i| (i * 7 + i / 13) as u8).collect();
    let (a, rest) = message.split_at(1);
    let (b, rest) = rest.split_at(134);
    let (c, rest) = rest.split_at(137);
    let pieces: [&[u8]; 5] = [a, b, &[], c, rest];
    let mut context = *b"context";
    let with = context_params(&mut context);
    for algorithm in ML_DSA {
        let key = ctx.generate(algorithm, None, None);
        for &signer in &streams {
            let signature = streaming
                .sign(&ctx, &key, signer, with.as_ptr(), &pieces)
                .unwrap();
            for propq in [RIND, DEFAULT] {
                assert!(
                    ctx.verify_with(&key, Some(propq), &message, &signature, with.as_ptr())
                        .0,
                    "{signer:?} {propq:?}"
                );
                assert!(!ctx.verify(&key, Some(propq), &message, &signature).0);
            }
            for &verifier in &streams {
                let verify = |pieces: &[&[u8]], signature: &[u8]| {
                    streaming.verify(&ctx, &key, verifier, with.as_ptr(), pieces, signature)
                };
                assert!(verify(&pieces, &signature), "{signer:?} {verifier:?}");
                assert!(verify(&[&message], &signature));
                assert!(!verify(&[&message[1..]], &signature));
                assert!(!verify(&pieces, &signature[1..]));
                let mut tampered = signature.clone();
                tampered[0] ^= 1;
                assert!(!verify(&pieces, &tampered));
                // Longer than any ML-DSA signature, which each holds as one
                // that fails.
                let mut long = signature.clone();
                long.resize(8192, 0);
                assert!(!verify(&pieces, &long));
                // Under no context string.
                assert!(!streaming.verify(&ctx, &key, verifier, null(), &pieces, &signature));
            }
        }
        // Each takes the default provider's one-shot signature.
        let (signature, _) = ctx
            .sign(&key, &message, Some(DEFAULT), with.as_ptr())
            .unwrap();
        for &verifier in &streams {
            assert!(streaming.verify(&ctx, &key, verifier, with.as_ptr(), &pieces, &signature));
        }

        for &propq in &streams {
            // A copy part way through signs its own message.
            let op = streaming.sign_init(&ctx, &key, propq, with.as_ptr());
            streaming.sign_update(&op, &[a, b]).unwrap();
            let copy = Operation(non_null(unsafe { EVP_PKEY_CTX_dup(op.0) }));
            streaming.sign_update(&op, &[c, rest]).unwrap();
            streaming.sign_update(&copy, &[b"another ending"]).unwrap();
            let whole = streaming.sign_final(&op).unwrap();
            let other = streaming.sign_final(&copy).unwrap();
            assert!(streaming.verify(&ctx, &key, RIND, with.as_ptr(), &pieces, &whole));
            assert!(streaming.verify(
                &ctx,
                &key,
                RIND,
                with.as_ptr(),
                &[a, b, b"another ending"],
                &other
            ));

            // A final with no update fails, even asked for its length.
            let op = streaming.sign_init(&ctx, &key, propq, null());
            let mut len = 0;
            assert_ne!(
                unsafe { (streaming.sign_final)(op.0, null_mut(), &mut len) },
                1,
                "{propq:?}"
            );
            unsafe { ERR_clear_error() };
            let op = streaming.verify_init(&ctx, &key, propq, null());
            check(unsafe { (streaming.set_signature)(op.0, signature.as_ptr(), signature.len()) });
            assert_ne!(unsafe { (streaming.verify_final)(op.0) }, 1, "{propq:?}");
            unsafe { ERR_clear_error() };
        }
    }
}
