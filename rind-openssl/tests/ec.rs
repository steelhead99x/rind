// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//! The NIST curves the provider backs when its configuration sets `ec = 1`,
//! loaded into the system's OpenSSL 3 and checked against OpenSSL's default
//! provider: the same keys in each must give the same outputs.
#![cfg(unix)]
#![allow(clippy::undocumented_unsafe_blocks)]

use std::ffi::{CStr, CString, c_char, c_int};
use std::ptr::{null, null_mut};

use openssl_sys::*;

mod common;

use common::{Context, DEFAULT, Key, RIND, check, errors, name, non_null};

unsafe extern "C" {
    fn OSSL_PROVIDER_available(ctx: *mut OSSL_LIB_CTX, name: *const c_char) -> c_int;
    fn EVP_PKEY_CTX_get0_provider(ctx: *const EVP_PKEY_CTX) -> *const OSSL_PROVIDER;
    fn EVP_PKEY_CTX_new_from_pkey(
        ctx: *mut OSSL_LIB_CTX,
        pkey: *mut EVP_PKEY,
        propq: *const c_char,
    ) -> *mut EVP_PKEY_CTX;
    fn EVP_PKEY_CTX_set_params(ctx: *mut EVP_PKEY_CTX, params: *const OSSL_PARAM) -> c_int;
    fn EVP_PKEY_CTX_get_params(ctx: *mut EVP_PKEY_CTX, params: *mut OSSL_PARAM) -> c_int;
    fn OSSL_PARAM_construct_int(key: *const c_char, buf: *mut c_int) -> OSSL_PARAM;
    fn OSSL_PARAM_construct_utf8_ptr(
        key: *const c_char,
        buf: *mut *mut c_char,
        len: usize,
    ) -> OSSL_PARAM;
    fn OSSL_PARAM_construct_BN(key: *const c_char, buf: *mut u8, len: usize) -> OSSL_PARAM;
    fn EVP_PKEY_set_utf8_string_param(
        pkey: *mut EVP_PKEY,
        key: *const c_char,
        value: *const c_char,
    ) -> c_int;
    fn EVP_PKEY_sign_init(ctx: *mut EVP_PKEY_CTX) -> c_int;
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
    fn OSSL_PARAM_construct_utf8_string(
        key: *const c_char,
        buf: *mut c_char,
        len: usize,
    ) -> OSSL_PARAM;
    fn EVP_PKEY_get_bn_param(
        pkey: *const EVP_PKEY,
        name: *const c_char,
        bn: *mut *mut BIGNUM,
    ) -> c_int;
    fn EVP_PKEY_get1_encoded_public_key(pkey: *mut EVP_PKEY, public: *mut *mut u8) -> usize;
}

const CURVES: [&str; 3] = ["prime256v1", "secp384r1", "secp521r1"];

impl Context {
    /// The configuration with `ec = 1`.
    fn ec() -> Self {
        Self::try_new("ec = 1").unwrap()
    }

    fn rind_available(&self) -> bool {
        // SAFETY: the context is live and the static name is NUL-terminated.
        unsafe { OSSL_PROVIDER_available(self.0, c"rind".as_ptr()) == 1 }
    }

    /// A fresh key on `curve`, in the provider `propq` picks.
    fn generate(&self, curve: &str, propq: &CStr) -> Result<Key, String> {
        unsafe {
            let pctx = non_null(EVP_PKEY_CTX_new_from_name(
                self.0,
                c"EC".as_ptr(),
                propq.as_ptr(),
            ));
            let result = (|| {
                if EVP_PKEY_keygen_init(pctx) != 1 {
                    return Err(errors());
                }
                let mut group = CString::new(curve).unwrap().into_bytes_with_nul();
                let params = [
                    OSSL_PARAM_construct_utf8_string(
                        c"group".as_ptr(),
                        group.as_mut_ptr().cast(),
                        0,
                    ),
                    OSSL_PARAM_construct_end(),
                ];
                if EVP_PKEY_CTX_set_params(pctx, params.as_ptr()) != 1 {
                    return Err(errors());
                }
                let mut key = null_mut();
                if EVP_PKEY_generate(pctx, &mut key) != 1 {
                    return Err(errors());
                }
                Ok(Key(key))
            })();
            EVP_PKEY_CTX_free(pctx);
            result
        }
    }

    /// Signs as `EVP_DigestSign` does, with the digest `md` names, or the
    /// key's default if it is null.
    fn sign(
        &self,
        key: &Key,
        md: *const c_char,
        message: &[u8],
        propq: *const c_char,
    ) -> Result<(Vec<u8>, String), String> {
        unsafe {
            let ctx = non_null(EVP_MD_CTX_new());
            let mut pctx = null_mut();
            let result = (|| {
                if EVP_DigestSignInit_ex(ctx, &mut pctx, md, self.0, propq, key.0, null()) != 1 {
                    return Err(errors());
                }
                let mut len = 0;
                if EVP_DigestSign(ctx, null_mut(), &mut len, message.as_ptr(), message.len()) != 1 {
                    return Err(errors());
                }
                let mut signature = vec![0u8; len];
                if EVP_DigestSign(
                    ctx,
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
            EVP_MD_CTX_free(ctx);
            result
        }
    }

    /// Verifies as `EVP_DigestVerify` does, returning whether it passed and
    /// the provider that checked it.
    fn verify(
        &self,
        key: &Key,
        md: *const c_char,
        message: &[u8],
        signature: &[u8],
        propq: *const c_char,
    ) -> Result<(bool, String), String> {
        unsafe {
            let ctx = non_null(EVP_MD_CTX_new());
            let mut pctx = null_mut();
            if EVP_DigestVerifyInit_ex(ctx, &mut pctx, md, self.0, propq, key.0, null()) != 1 {
                EVP_MD_CTX_free(ctx);
                return Err(errors());
            }
            let ok = EVP_DigestVerify(
                ctx,
                signature.as_ptr(),
                signature.len(),
                message.as_ptr(),
                message.len(),
            );
            let provider = name(EVP_PKEY_CTX_get0_provider(pctx));
            EVP_MD_CTX_free(ctx);
            ERR_clear_error();
            Ok((ok == 1, provider))
        }
    }

    fn derive(
        &self,
        key: &Key,
        peer: &Key,
        propq: *const c_char,
        capacity: Option<usize>,
    ) -> Result<(Vec<u8>, String), String> {
        unsafe {
            let ctx = non_null(EVP_PKEY_CTX_new_from_pkey(self.0, key.0, propq));
            let result = (|| {
                if EVP_PKEY_derive_init(ctx) != 1 || EVP_PKEY_derive_set_peer(ctx, peer.0) != 1 {
                    return Err(errors());
                }
                let mut len = 0;
                if EVP_PKEY_derive(ctx, null_mut(), &mut len) != 1 {
                    return Err(errors());
                }
                len = capacity.unwrap_or(len);
                let mut secret = vec![0; len.max(1)];
                if EVP_PKEY_derive(ctx, secret.as_mut_ptr(), &mut len) != 1 {
                    return Err(errors());
                }
                assert!(len <= secret.len());
                secret.truncate(len);
                Ok((secret, name(EVP_PKEY_CTX_get0_provider(ctx))))
            })();
            EVP_PKEY_CTX_free(ctx);
            result
        }
    }
}

impl Key {
    /// A parameter that is an octet string.
    fn octets(&self, param: &CStr) -> Vec<u8> {
        let mut out = vec![0u8; 133];
        let mut len = 0;
        check(unsafe {
            EVP_PKEY_get_octet_string_param(
                self.0,
                param.as_ptr(),
                out.as_mut_ptr(),
                out.len(),
                &mut len,
            )
        });
        out.truncate(len);
        out
    }

    /// A parameter that is a UTF-8 string.
    fn utf8(&self, param: &CStr) -> String {
        let mut out = [0u8; 64];
        check(unsafe {
            EVP_PKEY_get_utf8_string_param(
                self.0,
                param.as_ptr(),
                out.as_mut_ptr().cast(),
                out.len(),
                null_mut(),
            )
        });
        CStr::from_bytes_until_nul(&out)
            .unwrap()
            .to_string_lossy()
            .into_owned()
    }

    /// The encoded public key TLS and HPKE send.
    fn encoded_public(&self) -> Vec<u8> {
        unsafe {
            let mut encoded = null_mut();
            let len = EVP_PKEY_get1_encoded_public_key(self.0, &mut encoded);
            assert_ne!(len, 0, "{}", errors());
            let out = std::slice::from_raw_parts(encoded, len).to_vec();
            OPENSSL_free(encoded.cast());
            out
        }
    }

    /// A parameter that is a bignum, big-endian.
    fn bn(&self, param: &CStr) -> Vec<u8> {
        unsafe {
            let mut bn = null_mut();
            check(EVP_PKEY_get_bn_param(self.0, param.as_ptr(), &mut bn));
            let mut out = vec![0u8; ((BN_num_bits(bn) + 7) / 8) as usize];
            BN_bn2bin(bn, out.as_mut_ptr());
            BN_free(bn);
            out
        }
    }
}

#[test]
fn ec_is_registered_only_by_the_config() {
    let flags = [
        (["0", "no", "NO", "false", "FALSE", "off", "OFF"], "default"),
        (["1", "yes", "YES", "true", "TRUE", "on", "ON"], "rind"),
    ];
    let settings = flags
        .into_iter()
        .flat_map(|(values, provider)| values.map(|value| (format!("ec = {value}"), provider)));
    for (extra, provider) in std::iter::once((String::new(), "default")).chain(settings) {
        let ctx = Context::try_new(&extra).unwrap();
        assert!(ctx.rind_available(), "{extra:?}");
        assert_eq!(
            ctx.generate("prime256v1", c"").unwrap().provider(),
            provider,
            "{extra:?}"
        );
        // Signing follows the key type's registration.
        assert_eq!(
            ctx.sign(
                &ctx.generate("prime256v1", c"").unwrap(),
                null(),
                b"m",
                null()
            )
            .unwrap()
            .1,
            provider
        );
    }
}

#[test]
fn a_misspelled_switch_stops_rind_loading() {
    // OpenSSL either fails its configuration or carries on without rind.
    for extra in ["ec = Yes", "ec = 2", "ec ="] {
        if let Ok(ctx) = Context::try_new(extra) {
            assert!(!ctx.rind_available(), "{extra:?}");
        }
    }
}

#[test]
fn ecdsa_agrees_with_the_default_provider() {
    let ctx = Context::ec();
    for curve in CURVES {
        let rind = ctx.generate(curve, c"").unwrap();
        assert_eq!(rind.provider(), "rind");
        let default = ctx.generate(curve, DEFAULT).unwrap();
        assert_eq!(default.provider(), "default");
        let message = b"rind signs and OpenSSL verifies";
        // The curve's own hash, the key's default, and the three that rind
        // verifies with.
        let own = match curve {
            "prime256v1" => c"SHA256",
            "secp384r1" => c"SHA384",
            _ => c"SHA512",
        };
        for key in [&rind, &default] {
            let (signature, signer) = ctx.sign(key, own.as_ptr(), message, null()).unwrap();
            // Signing is rind's under the configuration, whichever provider
            // made the key.
            assert_eq!(signer, "rind", "{curve}");
            // The default provider verifies what rind signs, and rind too.
            let (ok, verifier) = ctx
                .verify(key, own.as_ptr(), message, &signature, DEFAULT.as_ptr())
                .unwrap();
            assert!(ok && verifier == "default", "{curve}: {verifier}");
            let (ok, verifier) = ctx
                .verify(key, own.as_ptr(), message, &signature, RIND.as_ptr())
                .unwrap();
            assert!(ok && verifier == "rind", "{curve}: {verifier}");
            let mut bad = signature.clone();
            *bad.last_mut().unwrap() ^= 1;
            assert!(
                !ctx.verify(key, own.as_ptr(), message, &bad, null())
                    .unwrap()
                    .0
            );
            assert!(
                !ctx.verify(key, own.as_ptr(), b"another", &signature, null())
                    .unwrap()
                    .0
            );
        }
        // A signature the default provider makes over each hash verifies.
        for md in [c"SHA256", c"SHA384", c"SHA512"] {
            let (signature, signer) = ctx
                .sign(&default, md.as_ptr(), message, DEFAULT.as_ptr())
                .unwrap();
            assert_eq!(signer, "default");
            let (ok, verifier) = ctx
                .verify(&default, md.as_ptr(), message, &signature, RIND.as_ptr())
                .unwrap();
            assert!(ok && verifier == "rind", "{curve} {md:?}");
        }
        // A key with no digest named signs with the curve's own, which
        // verifies as that.
        let (signature, _) = ctx.sign(&rind, null(), message, null()).unwrap();
        assert!(
            ctx.verify(&rind, own.as_ptr(), message, &signature, DEFAULT.as_ptr())
                .unwrap()
                .0
        );
    }
}

#[test]
fn ecdsa_refuses_what_rind_cannot_back() {
    let ctx = Context::ec();
    let key = ctx.generate("secp384r1", c"").unwrap();
    // SHA-1 neither signs nor verifies.
    let error = ctx.sign(&key, c"SHA1".as_ptr(), b"m", null()).unwrap_err();
    assert!(error.contains("unsupported by rind"), "{error}");
    let (signature, _) = ctx.sign(&key, null(), b"m", null()).unwrap();
    let error = ctx
        .verify(&key, c"SHA1".as_ptr(), b"m", &signature, null())
        .unwrap_err();
    assert!(error.contains("unsupported by rind"), "{error}");

    // A signature over a digest the caller made is not rind's to make.
    unsafe {
        let pctx = non_null(EVP_PKEY_CTX_new_from_pkey(ctx.0, key.0, null()));
        assert!(EVP_PKEY_sign_init(pctx) <= 0);
        let error = errors();
        assert!(error.contains("unsupported by rind"), "{error}");
        EVP_PKEY_CTX_free(pctx);
    }
}

#[test]
fn a_signing_digest_the_curve_does_not_own_fails_at_init() {
    let ctx = Context::ec();
    for (curve, wrong) in [
        ("prime256v1", c"SHA384"),
        ("secp384r1", c"SHA256"),
        ("secp521r1", c"SHA256"),
    ] {
        let key = ctx.generate(curve, c"").unwrap();
        unsafe {
            // Signing fails at init, before any message is hashed.
            let md_ctx = non_null(EVP_MD_CTX_new());
            let mut pctx = null_mut();
            let status = EVP_DigestSignInit_ex(
                md_ctx,
                &mut pctx,
                wrong.as_ptr(),
                ctx.0,
                null(),
                key.0,
                null(),
            );
            let error = errors();
            EVP_MD_CTX_free(md_ctx);
            assert!(status <= 0, "{curve} with {wrong:?} began signing");
            assert!(error.contains("unsupported by rind"), "{curve}: {error}");
            // Verifying with another digest is not refused at init: the
            // signature simply does not verify.
            let md_ctx = non_null(EVP_MD_CTX_new());
            let mut pctx = null_mut();
            assert_eq!(
                EVP_DigestVerifyInit_ex(
                    md_ctx,
                    &mut pctx,
                    wrong.as_ptr(),
                    ctx.0,
                    null(),
                    key.0,
                    null()
                ),
                1,
                "{curve}"
            );
            EVP_MD_CTX_free(md_ctx);
        }
    }
}

#[test]
fn ecdh_cofactor_mode_reads_back_as_openssl_does() {
    let ctx = Context::ec();
    let key = ctx.generate("prime256v1", c"").unwrap();
    unsafe {
        let pctx = non_null(EVP_PKEY_CTX_new_from_pkey(ctx.0, key.0, null()));
        assert_eq!(EVP_PKEY_derive_init(pctx), 1);
        let read = || {
            let mut mode: c_int = 99;
            let mut params = [
                OSSL_PARAM_construct_int(c"ecdh-cofactor-mode".as_ptr(), &mut mode),
                OSSL_PARAM_construct_end(),
            ];
            assert_eq!(EVP_PKEY_CTX_get_params(pctx, params.as_mut_ptr()), 1);
            mode
        };
        let set = |mut mode: c_int| {
            let params = [
                OSSL_PARAM_construct_int(c"ecdh-cofactor-mode".as_ptr(), &mut mode),
                OSSL_PARAM_construct_end(),
            ];
            EVP_PKEY_CTX_set_params(pctx, params.as_ptr())
        };
        // OpenSSL's default provider starts with the mode off: -1 reads as 0.
        assert_eq!(read(), 0);
        assert_eq!(set(1), 1);
        assert_eq!(read(), 1);
        assert_eq!(set(0), 1);
        assert_eq!(read(), 0);
        assert_eq!(set(1), 1);
        assert_eq!(set(-1), 1);
        assert_eq!(read(), 0);
        // Nothing else is a mode, and a refused one leaves the last in place.
        assert_eq!(set(1), 1);
        assert!(set(2) <= 0);
        let error = errors();
        assert!(error.contains("ecdh-cofactor-mode"), "{error}");
        assert_eq!(read(), 1);
        EVP_PKEY_CTX_free(pctx);
    }
}

/// A `kdf-type` rind cannot read, such as a UTF-8 pointer, is refused as
/// the default provider refuses it, rather than giving the raw secret to a
/// caller that asked for a derived one.
#[test]
fn ecdh_refuses_an_unreadable_kdf_type() {
    let ctx = Context::ec();
    let key = ctx.generate("prime256v1", c"").unwrap();
    let mut kdf = *b"X963KDF\0";
    let mut pointer = kdf.as_mut_ptr().cast::<c_char>();
    let params = unsafe {
        [
            OSSL_PARAM_construct_utf8_ptr(c"kdf-type".as_ptr(), &mut pointer, 7),
            OSSL_PARAM_construct_end(),
        ]
    };
    // An empty `kdf-type` cannot hide a requested derivation behind it.
    let (mut empty, mut x963) = (*b"\0", *b"X963KDF\0");
    let repeated = unsafe {
        [
            OSSL_PARAM_construct_utf8_string(c"kdf-type".as_ptr(), empty.as_mut_ptr().cast(), 0),
            OSSL_PARAM_construct_utf8_string(c"kdf-type".as_ptr(), x963.as_mut_ptr().cast(), 0),
            OSSL_PARAM_construct_end(),
        ]
    };
    for (propq, params) in [
        (RIND, &params[..]),
        (DEFAULT, &params[..]),
        // OpenSSL 3.6's default provider refuses it too; 3.5's reads the first.
        (RIND, &repeated[..]),
    ] {
        unsafe {
            let pctx = non_null(EVP_PKEY_CTX_new_from_pkey(ctx.0, key.0, propq.as_ptr()));
            assert_eq!(EVP_PKEY_derive_init(pctx), 1);
            let provider = name(EVP_PKEY_CTX_get0_provider(pctx));
            assert_eq!(
                propq.to_str().unwrap().strip_prefix("provider="),
                Some(&*provider)
            );
            assert_ne!(
                EVP_PKEY_CTX_set_params(pctx, params.as_ptr()),
                1,
                "{propq:?}"
            );
            ERR_clear_error();
            EVP_PKEY_CTX_free(pctx);
        }
    }
}

/// `EVP_PKEY_get_size`, the longest DER signature, is the default
/// provider's on every curve: 139 bytes on P-521, whose order needs no
/// sign byte.
#[test]
fn sizes_are_what_the_default_provider_reports() {
    let ctx = Context::ec();
    for curve in CURVES {
        let ours = ctx.generate(curve, RIND).unwrap();
        let theirs = ctx.generate(curve, DEFAULT).unwrap();
        assert_eq!(ours.provider(), "rind");
        let sizes = unsafe { (EVP_PKEY_get_size(ours.0), EVP_PKEY_get_size(theirs.0)) };
        assert_eq!(sizes.0, sizes.1, "{curve}");
    }
}

#[test]
fn other_curves_are_refused_not_handed_on() {
    let ctx = Context::ec();
    // Generating one fails.
    for curve in ["secp256k1", "brainpoolP256r1"] {
        let error = ctx.generate(curve, c"").unwrap_err();
        assert!(error.contains("unsupported by rind"), "{curve}: {error}");
        // The default provider still makes it.
        assert_eq!(ctx.generate(curve, DEFAULT).unwrap().provider(), "default");
    }
    // A key the default provider made fails each use with rind's error,
    // rather than running on the default provider.
    let k1 = ctx.generate("secp256k1", DEFAULT).unwrap();
    let error = ctx.sign(&k1, c"SHA256".as_ptr(), b"m", null()).unwrap_err();
    assert!(error.contains("unsupported by rind"), "{error}");
    let peer = ctx.generate("secp256k1", DEFAULT).unwrap();
    let error = ctx.derive(&k1, &peer, null(), None).unwrap_err();
    assert!(error.contains("unsupported by rind"), "{error}");
    // And the default provider's own use of it works.
    assert!(
        ctx.sign(&k1, c"SHA256".as_ptr(), b"m", DEFAULT.as_ptr())
            .is_ok()
    );
}

#[test]
fn curve_name_case_agrees_with_the_default_provider() {
    let ctx = Context::ec();
    for (short, nist, lowercase, canonical) in [
        ("PRIME256V1", "P-256", "p-256", "prime256v1"),
        ("SeCp384R1", "P-384", "p-384", "secp384r1"),
        ("SECP521R1", "P-521", "p-521", "secp521r1"),
    ] {
        for (propq, provider) in [(DEFAULT, "default"), (RIND, "rind")] {
            for group in [short, nist] {
                let key = ctx.generate(group, propq).unwrap();
                assert_eq!(key.provider(), provider, "{group}");
                assert_eq!(key.utf8(c"group"), canonical, "{group}");
            }
            assert!(
                ctx.generate(lowercase, propq).is_err(),
                "{provider}: {lowercase}"
            );
        }
    }
}

#[test]
fn names_the_default_provider_refuses_are_refused() {
    let ctx = Context::ec();
    for group in [
        "secp256r1",
        "SECP256R1",
        "NIST P-256",
        "NIST P-384",
        "NIST P-521",
        "1.2.840.10045.3.1.7",
        "1.3.132.0.34",
        "1.3.132.0.35",
    ] {
        assert!(ctx.generate(group, DEFAULT).is_err(), "default: {group}");
        let error = ctx.generate(group, RIND).unwrap_err();
        assert!(error.contains("rind backs only"), "{group}: {error}");
    }
}

impl Context {
    /// Imports domain parameters naming `group`, inline or through a pointer,
    /// and a `point-format` if given, into the provider `propq` picks, as
    /// OpenSSL moves a key between them.
    fn import_group(
        &self,
        propq: &CStr,
        group: &str,
        pointer: bool,
        point_format: Option<&str>,
    ) -> Result<Key, String> {
        let mut group = CString::new(group).unwrap().into_bytes_with_nul();
        let mut group_ptr: *mut c_char = group.as_mut_ptr().cast();
        let mut format = point_format.map(|f| CString::new(f).unwrap().into_bytes_with_nul());
        unsafe {
            let mut params = vec![if pointer {
                OSSL_PARAM_construct_utf8_ptr(c"group".as_ptr(), &mut group_ptr, 0)
            } else {
                OSSL_PARAM_construct_utf8_string(c"group".as_ptr(), group_ptr, 0)
            }];
            if let Some(format) = format.as_mut() {
                params.push(OSSL_PARAM_construct_utf8_string(
                    c"point-format".as_ptr(),
                    format.as_mut_ptr().cast(),
                    0,
                ));
            }
            params.push(OSSL_PARAM_construct_end());
            let pctx = non_null(EVP_PKEY_CTX_new_from_name(
                self.0,
                c"EC".as_ptr(),
                propq.as_ptr(),
            ));
            check(EVP_PKEY_fromdata_init(pctx));
            let mut key = null_mut();
            let ok =
                EVP_PKEY_fromdata(pctx, &mut key, EVP_PKEY_KEY_PARAMETERS, params.as_mut_ptr());
            EVP_PKEY_CTX_free(pctx);
            match ok {
                1 => Ok(Key(key)),
                _ => Err(errors()),
            }
        }
    }
}

/// A group name OpenSSL does not resolve, inline or through a pointer, fails
/// the import as it does in the default provider, whatever else the import
/// sets, instead of returning a key whose every use fails. A name it resolves but rind cannot back still
/// imports under both, and rind's key fails its uses with rind's error.
#[test]
fn an_unknown_group_fails_the_import_as_in_the_default_provider() {
    let ctx = Context::ec();
    let long = "P".repeat(1 << 20);
    for group in [
        "foo",
        "p-256",
        "secp256r1",
        "NIST P-256",
        "",
        "P-256 ",
        long.as_str(),
    ] {
        for (pointer, format) in [false, true]
            .into_iter()
            .flat_map(|p| [None, Some("uncompressed"), Some("hybrid")].map(|f| (p, f)))
        {
            assert!(
                ctx.import_group(DEFAULT, group, pointer, format).is_err(),
                "default: {group:?} {pointer} {format:?}"
            );
            let error = ctx.import_group(RIND, group, pointer, format).unwrap_err();
            assert!(
                error.contains("names no curve"),
                "{group:?} {pointer} {format:?}: {error}"
            );
        }
    }
    // A name OpenSSL resolves, on a curve rind does not back.
    // Not a binary curve: a distribution's OpenSSL may be built without those.
    for group in ["secp256k1", "brainpoolP256r1", "SECP256K1", "P-224"] {
        for pointer in [false, true] {
            assert!(
                ctx.import_group(DEFAULT, group, pointer, None).is_ok(),
                "default: {group} {pointer}"
            );
            let key = ctx.import_group(RIND, group, pointer, None).unwrap();
            assert_eq!(key.provider(), "rind", "{group}");
            let error = ctx
                .sign(&key, c"SHA256".as_ptr(), b"m", null())
                .unwrap_err();
            assert!(error.contains("unsupported by rind"), "{group}: {error}");
        }
    }
    // A name rind backs imports through a pointer as inline.
    let key = ctx.import_group(RIND, "P-256", true, None).unwrap();
    assert_eq!(key.provider(), "rind");
}

/// Key generation takes its group only as an inline string, as OpenSSL's
/// `ec_gen_set_params` does: a pointer is refused under both providers.
#[test]
fn generation_refuses_a_pointer_form_group() {
    let ctx = Context::ec();
    for propq in [DEFAULT, RIND] {
        unsafe {
            let pctx = non_null(EVP_PKEY_CTX_new_from_name(
                ctx.0,
                c"EC".as_ptr(),
                propq.as_ptr(),
            ));
            check(EVP_PKEY_keygen_init(pctx));
            let mut name = c"P-256".as_ptr().cast_mut();
            let params = [
                OSSL_PARAM_construct_utf8_ptr(c"group".as_ptr(), &mut name, 0),
                OSSL_PARAM_construct_end(),
            ];
            let ok = EVP_PKEY_CTX_set_params(pctx, params.as_ptr());
            EVP_PKEY_CTX_free(pctx);
            assert_ne!(ok, 1, "{propq:?}");
        }
    }
}

#[test]
fn ecdh_agrees_with_the_default_provider() {
    let ctx = Context::ec();
    for curve in CURVES {
        let group = curve.to_ascii_uppercase();
        let a = ctx.generate(&group, RIND).unwrap();
        let b = ctx.generate(&group, DEFAULT).unwrap();
        let (reference, provider) = ctx.derive(&b, &a, DEFAULT.as_ptr(), None).unwrap();
        assert_eq!(provider, "default");
        for (key, peer) in [(&a, &b), (&b, &a)] {
            let (secret, provider) = ctx.derive(key, peer, null(), None).unwrap();
            assert_eq!(
                (&secret, provider.as_str()),
                (&reference, "rind"),
                "{curve}"
            );
        }
        for (propq, provider) in [(DEFAULT, "default"), (RIND, "rind")] {
            assert!(ctx.derive(&b, &a, propq.as_ptr(), Some(0)).is_err());
            for capacity in [1, reference.len() - 1, reference.len() + 1] {
                let actual = ctx.derive(&b, &a, propq.as_ptr(), Some(capacity)).unwrap();
                let len = capacity.min(reference.len());
                assert_eq!(
                    (actual.0.as_slice(), actual.1.as_str()),
                    (&reference[..len], provider),
                    "{curve}, capacity {capacity}"
                );
            }
        }
    }
    // Keys on different curves do not agree.
    let (p256, p384) = (
        ctx.generate("prime256v1", c"").unwrap(),
        ctx.generate("secp384r1", c"").unwrap(),
    );
    assert!(ctx.derive(&p256, &p384, null(), None).is_err());
}

/// The Wycheproof vector file `name`.
fn wycheproof(name: &str) -> serde_json::Value {
    let path = format!(
        "{}/../thirdparty/vectors/wycheproof/testvectors_v1/{name}",
        env!("CARGO_MANIFEST_DIR")
    );
    serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap()
}

/// OpenSSL's name for a Wycheproof curve: its default provider has no
/// `secp256r1`.
fn openssl_curve(value: &serde_json::Value) -> &str {
    match value.as_str().unwrap() {
        "secp256r1" => "prime256v1",
        curve => curve,
    }
}

fn unhex(value: &serde_json::Value) -> Vec<u8> {
    let text = value.as_str().unwrap();
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
        .collect()
}

impl Context {
    /// Imports a key on `group` into rind, as OpenSSL moves one between
    /// providers: `public` as a point, `private` as a big-endian bignum.
    fn import(
        &self,
        group: &str,
        public: Option<&[u8]>,
        private: Option<&[u8]>,
    ) -> Result<Key, String> {
        let mut group = CString::new(group).unwrap().into_bytes_with_nul();
        let mut public = public.map(<[u8]>::to_vec);
        // `OSSL_PARAM_construct_BN` takes the native byte order.
        let mut private = private.map(|be| {
            let mut native = be.to_vec();
            if cfg!(target_endian = "little") {
                native.reverse();
            }
            native
        });
        unsafe {
            let mut params = vec![OSSL_PARAM_construct_utf8_string(
                c"group".as_ptr(),
                group.as_mut_ptr().cast(),
                0,
            )];
            if let Some(public) = public.as_mut() {
                params.push(OSSL_PARAM_construct_octet_string(
                    c"pub".as_ptr(),
                    public.as_mut_ptr().cast(),
                    public.len(),
                ));
            }
            if let Some(private) = private.as_mut() {
                params.push(OSSL_PARAM_construct_BN(
                    c"priv".as_ptr(),
                    private.as_mut_ptr(),
                    private.len(),
                ));
            }
            params.push(OSSL_PARAM_construct_end());
            let selection = match private {
                Some(_) => EVP_PKEY_KEYPAIR,
                None => EVP_PKEY_PUBLIC_KEY,
            };
            let pctx = non_null(EVP_PKEY_CTX_new_from_name(
                self.0,
                c"EC".as_ptr(),
                RIND.as_ptr(),
            ));
            check(EVP_PKEY_fromdata_init(pctx));
            let mut key = null_mut();
            let ok = EVP_PKEY_fromdata(pctx, &mut key, selection, params.as_mut_ptr());
            EVP_PKEY_CTX_free(pctx);
            match ok {
                1 => Ok(Key(key)),
                _ => Err(errors()),
            }
        }
    }
}

/// Wycheproof's ECDSA and ECDH vectors on the three curves, through the
/// provider as OpenSSL calls it: a valid case passes, an invalid one fails at
/// import or at use, and an acceptable one that passes gives the right
/// secret.
#[test]
fn wycheproof_through_the_provider() {
    let ctx = Context::ec();
    for name in [
        "ecdsa_secp256r1_sha256_test.json",
        "ecdsa_secp256r1_sha512_test.json",
        "ecdsa_secp384r1_sha256_test.json",
        "ecdsa_secp384r1_sha384_test.json",
        "ecdsa_secp384r1_sha512_test.json",
        "ecdsa_secp521r1_sha512_test.json",
    ] {
        let file = wycheproof(name);
        let mut ran = 0;
        for group in file["testGroups"].as_array().unwrap() {
            let curve = openssl_curve(&group["publicKey"]["curve"]);
            // OpenSSL 3.0 finds `SHA256` but not `SHA-256` under
            // `provider=rind`, which offers no digests.
            let md = CString::new(group["sha"].as_str().unwrap().replace('-', "")).unwrap();
            let key = ctx
                .import(
                    curve,
                    Some(&unhex(&group["publicKey"]["uncompressed"])),
                    None,
                )
                .unwrap();
            assert_eq!(key.provider(), "rind");
            for test in group["tests"].as_array().unwrap() {
                let (ok, verifier) = ctx
                    .verify(
                        &key,
                        md.as_ptr(),
                        &unhex(&test["msg"]),
                        &unhex(&test["sig"]),
                        RIND.as_ptr(),
                    )
                    .unwrap();
                assert_eq!(verifier, "rind");
                let id = &test["tcId"];
                match test["result"].as_str().unwrap() {
                    "valid" => assert!(ok, "{name} {id}"),
                    "invalid" => assert!(!ok, "{name} {id}"),
                    _ => {}
                }
                ran += 1;
            }
        }
        ran_all(name, &file, ran);
    }
    for name in [
        "ecdh_secp256r1_ecpoint_test.json",
        "ecdh_secp384r1_ecpoint_test.json",
        "ecdh_secp521r1_ecpoint_test.json",
    ] {
        let file = wycheproof(name);
        let mut ran = 0;
        for group in file["testGroups"].as_array().unwrap() {
            let curve = openssl_curve(&group["curve"]);
            for test in group["tests"].as_array().unwrap() {
                let id = &test["tcId"];
                let key = ctx
                    .import(curve, None, Some(&unhex(&test["private"])))
                    .unwrap();
                assert_eq!(key.provider(), "rind");
                let secret = ctx
                    .import(curve, Some(&unhex(&test["public"])), None)
                    .and_then(|peer| ctx.derive(&key, &peer, RIND.as_ptr(), None));
                unsafe { ERR_clear_error() };
                match (test["result"].as_str().unwrap(), secret) {
                    ("invalid", secret) => assert!(secret.is_err(), "{name} {id}"),
                    ("valid", Err(error)) => panic!("{name} {id}: {error}"),
                    (_, Ok((secret, provider))) => {
                        assert_eq!(provider, "rind");
                        assert_eq!(secret, unhex(&test["shared"]), "{name} {id}");
                    }
                    (_, Err(_)) => {}
                }
                ran += 1;
            }
        }
        ran_all(name, &file, ran);
    }
}

/// Fails unless `ran` is the Wycheproof `file`'s `numberOfTests`.
fn ran_all(name: &str, file: &serde_json::Value, ran: u64) {
    assert_eq!(
        Some(ran),
        file["numberOfTests"].as_u64(),
        "{name}: ran the wrong number of tests"
    );
}

/// `OSSL_HPKE_keygen`'s RFC 9180 `DeriveKeyPair` from `dhkem-ikm` gives
/// RFC 9180's keys (appendix A.3 and A.6), and from OpenSSL 3.2, whose
/// default provider takes `dhkem-ikm`, the key it derives; input shorter
/// than a scalar, or empty, is refused, as there.
#[test]
fn dhkem_ikm_derives_rfc_9180s_keys() {
    let ctx = Context::ec();
    let default_derives = unsafe { OpenSSL_version_num() } >= 0x3020_0000;
    for (curve, len, known) in [
        (
            "prime256v1",
            32,
            Some((
                "4270e54ffd08d79d5928020af4686d8f6b7d35dbe470265f1f5aa22816ce860e",
                "4995788ef4b9d6132b249ce59a77281493eb39af373d236a1fe415cb0c2d7beb",
            )),
        ),
        ("secp384r1", 48, None),
        (
            "secp521r1",
            66,
            Some((
                "5040af7a10269b11f78bb884812ad20041866db8bbd749a6a69e3f33e54da7164598f005bce09a9fe190e29c2f42df9e9e3aad040fccc625ddbd7aa99063fc594f40",
                "000ae237a3250c6365acb81ceb2c1d517404bc68e9d6ecbf0bc42cd2d02a18a2944e13d9b11830d632ce4a0348dcbcb479450d6e29c39f5784fb07df25e6573eb280",
            )),
        ),
    ] {
        let derive = |propq: &CStr, ikm: &mut [u8]| unsafe {
            let pctx = non_null(EVP_PKEY_CTX_new_from_name(
                ctx.0,
                c"EC".as_ptr(),
                propq.as_ptr(),
            ));
            check(EVP_PKEY_keygen_init(pctx));
            let mut group = CString::new(curve).unwrap().into_bytes_with_nul();
            let params = [
                OSSL_PARAM_construct_utf8_string(c"group".as_ptr(), group.as_mut_ptr().cast(), 0),
                OSSL_PARAM_construct_octet_string(
                    c"dhkem-ikm".as_ptr(),
                    ikm.as_mut_ptr().cast(),
                    ikm.len(),
                ),
                OSSL_PARAM_construct_end(),
            ];
            let mut key = null_mut();
            let ok = EVP_PKEY_CTX_set_params(pctx, params.as_ptr()) == 1
                && EVP_PKEY_generate(pctx, &mut key) == 1;
            EVP_PKEY_CTX_free(pctx);
            ERR_clear_error();
            ok.then(|| Key(key))
        };
        // `bn` drops leading zeros.
        let trimmed = |bytes: Vec<u8>| {
            bytes
                .into_iter()
                .skip_while(|&b| b == 0)
                .collect::<Vec<_>>()
        };
        if let Some((ikm, private)) = known {
            let key = derive(c"", &mut unhex(&ikm.into())).unwrap();
            assert_eq!(key.provider(), "rind");
            assert_eq!(key.bn(c"priv"), trimmed(unhex(&private.into())), "{curve}");
        }
        let mut ikm: Vec<u8> = (0..len as u8).collect();
        let rind = derive(c"", &mut ikm).unwrap();
        assert_eq!(rind.provider(), "rind");
        let mut short = vec![7u8; len - 1];
        assert!(derive(c"", &mut short).is_none(), "{curve}");
        assert!(derive(c"", &mut []).is_none(), "{curve}");
        if default_derives {
            let default = derive(DEFAULT, &mut ikm).unwrap();
            assert_eq!(rind.bn(c"priv"), default.bn(c"priv"), "{curve}");
            assert!(derive(DEFAULT, &mut short).is_none(), "{curve}");
            assert!(derive(DEFAULT, &mut []).is_none(), "{curve}");
        }
    }
}

/// A public key rind holds moves to the default provider whole, and one the
/// default provider prefers compressed moves to rind.
#[test]
fn public_keys_move_either_way() {
    let ctx = Context::ec();
    for curve in CURVES {
        let key = ctx.generate(curve, c"").unwrap();
        let message = b"public halves";
        // Named, since the default provider's default is SHA-256 on every
        // curve and rind's the curve's own.
        let md = match curve {
            "prime256v1" => c"SHA256",
            "secp384r1" => c"SHA384",
            _ => c"SHA512",
        }
        .as_ptr();
        let (signature, _) = ctx.sign(&key, md, message, null()).unwrap();
        let public = ctx.import(curve, Some(&key.octets(c"pub")), None).unwrap();
        assert_eq!(public.provider(), "rind");
        let (ok, verifier) = ctx
            .verify(&public, md, message, &signature, DEFAULT.as_ptr())
            .unwrap();
        assert!(ok && verifier == "default", "{curve}");

        let compressed = ctx.generate(curve, DEFAULT).unwrap();
        check(unsafe {
            EVP_PKEY_set_utf8_string_param(
                compressed.0,
                c"point-format".as_ptr(),
                c"compressed".as_ptr(),
            )
        });
        let (signature, signer) = ctx.sign(&compressed, md, message, null()).unwrap();
        assert_eq!(signer, "rind", "{curve}");
        let (ok, verifier) = ctx
            .verify(&compressed, md, message, &signature, DEFAULT.as_ptr())
            .unwrap();
        assert!(ok && verifier == "default", "{curve}");

        // rind writes a key it holds in the format it is set to, as the
        // default provider does.
        let uncompressed = ctx
            .import(curve, Some(&compressed.octets(c"pub")), None)
            .unwrap();
        assert_eq!(uncompressed.provider(), "rind");
        assert_eq!(uncompressed.octets(c"pub")[0], 4, "{curve}");
        check(unsafe {
            EVP_PKEY_set_utf8_string_param(
                uncompressed.0,
                c"point-format".as_ptr(),
                c"compressed".as_ptr(),
            )
        });
        assert_eq!(
            uncompressed.octets(c"pub"),
            compressed.octets(c"pub"),
            "{curve}"
        );
    }
}

/// As in the default provider: a key's `point-format`, whatever its case,
/// sets how `pub` is written, `encoded-pub-key` is always uncompressed, and
/// a generated key writes uncompressed points whatever its generation or its
/// template asks.
#[test]
fn point_formats_follow_the_default_provider() {
    let ctx = Context::ec();
    for curve in CURVES {
        for (propq, provider) in [(c"", "rind"), (DEFAULT, "default")] {
            let generate = |template: Option<&Key>| unsafe {
                let pctx = non_null(match template {
                    Some(template) => EVP_PKEY_CTX_new_from_pkey(ctx.0, template.0, propq.as_ptr()),
                    None => EVP_PKEY_CTX_new_from_name(ctx.0, c"EC".as_ptr(), propq.as_ptr()),
                });
                check(EVP_PKEY_keygen_init(pctx));
                let mut group = CString::new(curve).unwrap().into_bytes_with_nul();
                let mut format = *b"COMPRESSED\0";
                let mut params = vec![OSSL_PARAM_construct_utf8_string(
                    c"point-format".as_ptr(),
                    format.as_mut_ptr().cast(),
                    0,
                )];
                if template.is_none() {
                    params.push(OSSL_PARAM_construct_utf8_string(
                        c"group".as_ptr(),
                        group.as_mut_ptr().cast(),
                        0,
                    ));
                }
                params.push(OSSL_PARAM_construct_end());
                check(EVP_PKEY_CTX_set_params(pctx, params.as_ptr()));
                let mut key = null_mut();
                check(EVP_PKEY_generate(pctx, &mut key));
                EVP_PKEY_CTX_free(pctx);
                Key(key)
            };
            // Before 3.0.8 the default provider wrote `pub` compressed
            // whatever the key's `point-format` (openssl/openssl@999509c235).
            let pub_follows_format =
                provider == "rind" || unsafe { OpenSSL_version_num() } >= 0x3000_0080;
            let key = generate(None);
            assert_eq!(key.provider(), provider);
            let uncompressed = key.encoded_public();
            assert_eq!(uncompressed[0], 4, "{curve} {provider}");
            if pub_follows_format {
                assert_eq!(key.octets(c"pub"), uncompressed, "{curve} {provider}");
            }
            assert_eq!(key.utf8(c"point-format"), "uncompressed");

            check(unsafe {
                EVP_PKEY_set_utf8_string_param(
                    key.0,
                    c"point-format".as_ptr(),
                    c"Compressed".as_ptr(),
                )
            });
            assert_eq!(key.utf8(c"point-format"), "compressed");
            let compressed = key.octets(c"pub");
            assert!(matches!(compressed[0], 2 | 3), "{curve} {provider}");
            assert_eq!(compressed[1..], uncompressed[1..compressed.len()]);
            assert_eq!(key.encoded_public(), uncompressed, "{curve} {provider}");

            let child = generate(Some(&key));
            assert_eq!(child.provider(), provider);
            assert_eq!(child.encoded_public()[0], 4, "{curve} {provider}");
            if pub_follows_format {
                assert_eq!(child.octets(c"pub")[0], 4, "{curve} {provider}");
            }
            assert_eq!(child.utf8(c"point-format"), "uncompressed");
        }
    }
}

/// A private key given with a public point rind refuses, such as the point
/// at infinity, holds neither and fails each use, as a mismatched pair does,
/// rather than signing on the default provider.
#[test]
fn a_private_key_with_an_invalid_point_fails_every_use() {
    let ctx = Context::ec();
    let mut scalar = vec![0x11u8; 32];
    scalar[0] = 1;
    let key = ctx.import("prime256v1", Some(&[0]), Some(&scalar)).unwrap();
    let error = ctx.sign(&key, null(), b"m", null()).unwrap_err();
    assert!(error.contains("not the private key's"), "{error}");
}

#[test]
fn tls13_handshake_over_the_nist_curves() {
    let ctx = Context::ec();
    for (curve, group, sigalg) in [
        ("prime256v1", c"secp256r1", c"ecdsa_secp256r1_sha256"),
        ("secp384r1", c"secp384r1", c"ecdsa_secp384r1_sha384"),
        ("secp521r1", c"secp521r1", c"ecdsa_secp521r1_sha512"),
    ] {
        let key = ctx.generate(curve, c"").unwrap();
        common::tls13_handshake(&ctx, &key, group, sigalg);
    }
}

/// Prints rind's rate over the default provider's for each curve and
/// operation, as the README's table:
/// `cargo nextest run --release -p rind-openssl --test ec --run-ignored ignored-only --no-capture benchmark`.
/// The providers run in alternating slices, so load from other programs
/// weighs on both alike, and each line gives the lowest, median, and highest
/// ratio of seven rounds. The default provider is the system's OpenSSL, so
/// the numbers depend on its build.
#[test]
#[ignore = "a benchmark"]
fn benchmark_against_the_default_provider() {
    use std::time::{Duration, Instant};

    fn rate(mut op: impl FnMut()) -> f64 {
        for _ in 0..5 {
            op();
        }
        let (start, mut n) = (Instant::now(), 0u32);
        while start.elapsed() < Duration::from_millis(250) {
            op();
            n += 1;
        }
        f64::from(n) / start.elapsed().as_secs_f64()
    }

    let ctx = Context::ec();
    let message = [0x78u8; 64];
    for curve in CURVES {
        // rind has no digests of its own, so it runs as the preference.
        let setup = [DEFAULT, c""].map(|propq| {
            let key = ctx.generate(curve, propq).unwrap();
            let peer = ctx.generate(curve, propq).unwrap();
            let (signature, _) = ctx.sign(&key, null(), &message, propq.as_ptr()).unwrap();
            (propq, key, peer, signature)
        });
        for op in ["sign", "verify", "ecdh", "keygen"] {
            let run = |at: usize| {
                let (propq, key, peer, signature) = &setup[at];
                match op {
                    "sign" => drop(ctx.sign(key, null(), &message, propq.as_ptr()).unwrap()),
                    "verify" => {
                        let (ok, _) = ctx
                            .verify(key, null(), &message, signature, propq.as_ptr())
                            .unwrap();
                        assert!(ok);
                    }
                    "ecdh" => drop(ctx.derive(key, peer, propq.as_ptr(), None).unwrap()),
                    _ => drop(ctx.generate(curve, propq).unwrap()),
                }
            };
            let mut ratios: Vec<f64> = (0..7)
                .map(|_| {
                    let default = rate(|| run(0));
                    rate(|| run(1)) / default
                })
                .collect();
            ratios.sort_by(f64::total_cmp);
            println!(
                "{curve:11} {op:6} rind/default {:.2} {:.2} {:.2}",
                ratios[0], ratios[3], ratios[6]
            );
        }
    }
}
