// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//! What the provider and ctgrind tests share: loading rind with the README's
//! configuration, telling whether the linked OpenSSL can use its ML-DSA, and
//! the contexts, keys, PEM round trip, and TLS 1.3 handshake they drive.
//!
//! The tests link rind's provider into the test binary and register it with
//! OpenSSL as a built-in, so they always check the build under test, with its
//! features and flags. The shared library is another build's output that no
//! test can name: Cargo keeps each unit's output in its own
//! `build/<package>/<hash>/out`, hands a test no path to its package's own
//! library, and leaves one library per feature or flag set in the target
//! directory. Only `documented_config_loads_rind` loads a library file, to
//! check that the configuration's `module =` line works; any build passes it.
#![allow(dead_code)]

use std::ffi::{CStr, CString, c_char, c_int, c_long, c_ulong, c_void};
use std::path::{Path, PathBuf};
use std::ptr::{null, null_mut};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::SystemTime;

use openssl_sys::*;

// What `openssl-sys` does not bind, all in OpenSSL 3.0.
unsafe extern "C" {
    fn OSSL_LIB_CTX_load_config(ctx: *mut OSSL_LIB_CTX, file: *const c_char) -> c_int;
    fn OSSL_PROVIDER_get0_name(provider: *const OSSL_PROVIDER) -> *const c_char;
    fn EVP_PKEY_get0_provider(pkey: *const EVP_PKEY) -> *const OSSL_PROVIDER;
    fn ERR_error_string_n(error: c_ulong, buf: *mut c_char, len: usize);
    fn X509_new_ex(libctx: *mut OSSL_LIB_CTX, propq: *const c_char) -> *mut X509;
    fn SSL_CTX_new_ex(
        libctx: *mut OSSL_LIB_CTX,
        propq: *const c_char,
        method: *const SSL_METHOD,
    ) -> *mut SSL_CTX;
    fn BIO_new_bio_pair(
        bio1: *mut *mut BIO,
        size1: usize,
        bio2: *mut *mut BIO,
        size2: usize,
    ) -> c_int;
    fn PEM_read_bio_PrivateKey_ex(
        bio: *mut BIO,
        key: *mut *mut EVP_PKEY,
        callback: *mut c_void,
        arg: *mut c_void,
        libctx: *mut OSSL_LIB_CTX,
        propq: *const c_char,
    ) -> *mut EVP_PKEY;
    fn PEM_read_bio_PUBKEY_ex(
        bio: *mut BIO,
        key: *mut *mut EVP_PKEY,
        callback: *mut c_void,
        arg: *mut c_void,
        libctx: *mut OSSL_LIB_CTX,
        propq: *const c_char,
    ) -> *mut EVP_PKEY;
    fn OSSL_PROVIDER_add_builtin(
        ctx: *mut OSSL_LIB_CTX,
        name: *const c_char,
        init: unsafe extern "C" fn(
            *const c_void,
            *const c_void,
            *mut *const c_void,
            *mut *mut c_void,
        ) -> c_int,
    ) -> c_int;
}

/// Whether the linked OpenSSL is 3.5 or later, which a test of ML-DSA
/// signatures needs, saying when it cannot run: OpenSSL 3.0 refuses rind's
/// signature functions for ML-DSA, which follow 3.5's default provider in
/// offering message and digest initialisation but no `sign_init`. 3.5's
/// default provider is also the first with ML-KEM and ML-DSA of its own to
/// check rind's against.
pub fn openssl_3_5(test: &str) -> bool {
    let has = unsafe { openssl_sys::OpenSSL_version_num() } >= 0x3050_0000;
    if !has {
        eprintln!("{test}: skipped, as it needs OpenSSL 3.5 or later");
    }
    has
}

/// Makes rind's provider, linked into this binary, the one `ctx` activates
/// for the `rind` section of its configuration. A null `ctx` is OpenSSL's
/// default library context.
pub fn add_builtin(ctx: *mut OSSL_LIB_CTX) {
    let ok = unsafe {
        OSSL_PROVIDER_add_builtin(ctx, c"rind".as_ptr(), rind_openssl::OSSL_provider_init)
    };
    assert_eq!(ok, 1);
}

/// The README's configuration, written to a file. `module` is the library
/// its `module =` line names; `None` drops the line, so the section
/// activates the built-in that [`add_builtin`] registered.
pub fn config(module: Option<&Path>) -> PathBuf {
    config_with(module, "")
}

/// As [`config`], with `extra` lines added to the `rind` section, such as
/// `ec = 1`.
pub fn config_with(module: Option<&Path>, extra: &str) -> PathBuf {
    let mut found = false;
    let config: String = include_str!("../../openssl.cnf")
        .lines()
        .map(|line| match (line.starts_with("module = "), module) {
            (false, _) => format!("{line}\n"),
            (true, None) => {
                found = true;
                extra_lines(extra)
            }
            (true, Some(path)) => {
                found = true;
                format!("module = {}\n{}", conf_value(path), extra_lines(extra))
            }
        })
        .collect();
    assert!(found, "the documented configuration names no module");
    // Tests run in parallel, and under nextest each in a process of its own.
    static FILES: AtomicUsize = AtomicUsize::new(0);
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
        "rind-openssl-{}-{}.cnf",
        std::process::id(),
        FILES.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::write(&path, config).unwrap();
    path
}

fn extra_lines(extra: &str) -> String {
    extra.lines().map(|line| format!("{line}\n")).collect()
}

/// `path` as an `openssl.cnf` value: each ASCII character but a letter,
/// digit, or `/._-` escaped, as a `#` would start a comment and a `$` a
/// variable.
fn conf_value(path: &Path) -> String {
    let mut out = String::new();
    for c in path.display().to_string().chars() {
        if c.is_ascii() && !(c.is_ascii_alphanumeric() || "/._-".contains(c)) {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

/// A shared library some test build made: beside the test binary where
/// Cargo puts it there, else the newest in the sibling unit directories of
/// Cargo's newer build layout. Not necessarily this build's, as the
/// module comment says.
pub fn library() -> PathBuf {
    let name = format!(
        "{}rind_openssl{}",
        std::env::consts::DLL_PREFIX,
        std::env::consts::DLL_SUFFIX
    );
    let exe = std::env::current_exe().unwrap();
    let beside = exe.with_file_name(&name);
    if beside.exists() {
        return beside;
    }
    let units = exe.ancestors().nth(3).unwrap_or_else(|| {
        panic!("{} is too shallow to find {name} from", exe.display());
    });
    let mut found: Vec<(SystemTime, PathBuf)> = std::fs::read_dir(units)
        .unwrap_or_else(|error| panic!("cannot list {}: {error}", units.display()))
        .filter_map(|unit| {
            let path = unit.ok()?.path().join("out").join(&name);
            Some((path.metadata().ok()?.modified().ok()?, path))
        })
        .collect();
    found.sort();
    match found.pop() {
        Some((_, path)) => path,
        None => panic!(
            "no {name} beside {} or in a sibling of its directory",
            exe.display()
        ),
    }
}

pub const RIND: &CStr = c"provider=rind";
pub const DEFAULT: &CStr = c"provider=default";

/// The errors OpenSSL holds for this thread, taken off its queue.
pub fn errors() -> String {
    let mut out = String::new();
    loop {
        let mut data = null();
        let mut flags = 0;
        let code =
            unsafe { ERR_get_error_all(null_mut(), null_mut(), null_mut(), &mut data, &mut flags) };
        if code == 0 {
            return out;
        }
        let mut buf = [0 as c_char; 256];
        unsafe { ERR_error_string_n(code, buf.as_mut_ptr(), buf.len()) };
        out += &unsafe { CStr::from_ptr(buf.as_ptr()) }.to_string_lossy();
        if !data.is_null() {
            out += ": ";
            out += &unsafe { CStr::from_ptr(data) }.to_string_lossy();
        }
        out += "\n";
    }
}

#[track_caller]
pub fn check(ok: c_int) {
    assert_eq!(ok, 1, "OpenSSL failed:\n{}", errors());
}

#[track_caller]
pub fn non_null<T>(ptr: *mut T) -> *mut T {
    assert!(!ptr.is_null(), "OpenSSL failed:\n{}", errors());
    ptr
}

pub fn name(provider: *const OSSL_PROVIDER) -> String {
    assert!(!provider.is_null());
    unsafe { CStr::from_ptr(OSSL_PROVIDER_get0_name(provider)) }
        .to_string_lossy()
        .into_owned()
}

/// A library context configured as the README says, with the rind section's
/// extra lines, and the provider this test binary links.
pub struct Context(pub *mut OSSL_LIB_CTX);

impl Context {
    /// Loads the configuration, or says why OpenSSL refused it.
    pub fn try_new(extra: &str) -> Result<Self, String> {
        let ctx = non_null(unsafe { OSSL_LIB_CTX_new() });
        add_builtin(ctx);
        let config = config_with(None, extra);
        let config = CString::new(config.as_os_str().as_encoded_bytes()).unwrap();
        let this = Self(ctx);
        match unsafe { OSSL_LIB_CTX_load_config(ctx, config.as_ptr()) } {
            1 => Ok(this),
            _ => Err(errors()),
        }
    }

    pub fn new() -> Self {
        Self::try_new("").unwrap()
    }
}

impl Drop for Context {
    fn drop(&mut self) {
        unsafe { OSSL_LIB_CTX_free(self.0) };
    }
}

#[derive(Debug)]
pub struct Key(pub *mut EVP_PKEY);

impl Key {
    pub fn provider(&self) -> String {
        name(unsafe { EVP_PKEY_get0_provider(self.0) })
    }

    pub fn eq(&self, other: &Key) -> bool {
        unsafe { EVP_PKEY_eq(self.0, other.0) == 1 }
    }
}

impl Drop for Key {
    fn drop(&mut self) {
        unsafe { EVP_PKEY_free(self.0) };
    }
}

/// `key` written as PEM by OpenSSL's encoders and read back by its decoders,
/// as a private key and as a public key, each equal to `key`.
pub fn pem_round_trip(ctx: &Context, key: &Key) -> (Key, Key) {
    unsafe {
        let bio = non_null(BIO_new(BIO_s_mem()));
        check(PEM_write_bio_PrivateKey(
            bio,
            key.0,
            null(),
            null_mut(),
            0,
            None,
            null_mut(),
        ));
        let private = Key(non_null(PEM_read_bio_PrivateKey_ex(
            bio,
            null_mut(),
            null_mut(),
            null_mut(),
            ctx.0,
            null(),
        )));
        check(PEM_write_bio_PUBKEY(bio, key.0));
        let public = Key(non_null(PEM_read_bio_PUBKEY_ex(
            bio,
            null_mut(),
            null_mut(),
            null_mut(),
            ctx.0,
            null(),
        )));
        BIO_free_all(bio);
        assert!(private.eq(key) && public.eq(key));
        (private, public)
    }
}

/// `SSL_CTRL_GET_NEGOTIATED_GROUP`, behind OpenSSL's
/// `SSL_get_negotiated_group` macro.
const SSL_CTRL_GET_NEGOTIATED_GROUP: c_int = 134;

/// Runs a TLS 1.3 handshake whose only group is `group` and only signature
/// scheme `sigalg`, with a certificate `key` signs for itself, and returns
/// the group the client negotiated.
pub fn tls13_handshake(ctx: &Context, key: &Key, group: &CStr, sigalg: &CStr) -> c_long {
    unsafe {
        let cert = non_null(X509_new_ex(ctx.0, null()));
        check(X509_set_version(cert, 2));
        check(ASN1_INTEGER_set(X509_get_serialNumber(cert), 1));
        non_null(X509_gmtime_adj(X509_getm_notBefore(cert), -60));
        non_null(X509_gmtime_adj(X509_getm_notAfter(cert), 3600));
        check(X509_set_pubkey(cert, key.0));
        let subject = X509_get_subject_name(cert);
        check(X509_NAME_add_entry_by_txt(
            subject,
            c"CN".as_ptr(),
            MBSTRING_ASC,
            c"rind".as_ptr().cast(),
            -1,
            -1,
            0,
        ));
        check(X509_set_issuer_name(cert, subject));
        assert!(
            X509_sign(cert, key.0, null()) > 0,
            "{group:?}: {}",
            errors()
        );

        let server = non_null(SSL_CTX_new_ex(ctx.0, null(), TLS_server_method()));
        let client = non_null(SSL_CTX_new_ex(ctx.0, null(), TLS_client_method()));
        check(SSL_CTX_use_certificate(server, cert));
        check(SSL_CTX_use_PrivateKey(server, key.0));
        check(X509_STORE_add_cert(SSL_CTX_get_cert_store(client), cert));
        SSL_CTX_set_verify(client, SSL_VERIFY_PEER, None);
        for side in [server, client] {
            check(SSL_CTX_set_min_proto_version(side, TLS1_3_VERSION) as c_int);
            check(SSL_CTX_set1_groups_list(side, group.as_ptr()) as c_int);
            check(SSL_CTX_set1_sigalgs_list(side, sigalg.as_ptr()) as c_int);
        }

        let (s, c) = (non_null(SSL_new(server)), non_null(SSL_new(client)));
        let (mut a, mut b) = (null_mut(), null_mut());
        check(BIO_new_bio_pair(&mut a, 0, &mut b, 0));
        SSL_set_bio(s, a, a);
        SSL_set_bio(c, b, b);
        SSL_set_accept_state(s);
        SSL_set_connect_state(c);
        let mut done = false;
        for _ in 0..8 {
            let (rc, rs) = (SSL_do_handshake(c), SSL_do_handshake(s));
            if rc == 1 && rs == 1 {
                done = true;
                break;
            }
            for (ssl, ret) in [(c, rc), (s, rs)] {
                let error = SSL_get_error(ssl, ret);
                assert!(
                    ret == 1 || error == SSL_ERROR_WANT_READ || error == SSL_ERROR_WANT_WRITE,
                    "{group:?}: handshake failed: {error}\n{}",
                    errors()
                );
            }
        }
        assert!(done, "{group:?}: the handshake did not finish");
        assert_eq!(SSL_get_verify_result(c), X509_V_OK as c_long);
        let negotiated = SSL_ctrl(c, SSL_CTRL_GET_NEGOTIATED_GROUP, 0, null_mut());

        SSL_free(s);
        SSL_free(c);
        SSL_CTX_free(server);
        SSL_CTX_free(client);
        X509_free(cert);
        negotiated
    }
}
