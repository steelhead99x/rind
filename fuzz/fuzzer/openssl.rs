//! Drives rind-openssl as OpenSSL does: through `OSSL_provider_init` and
//! the dispatch tables it returns, with `OSSL_PARAM` arrays whose keys,
//! types, sizes, and values the caller picks, and output buffers of any
//! size. Every answer must match rind's own API, which the `sign`, `verify`,
//! and `kx` targets compare with aws-lc-rs, and every error must reach the
//! core as a known reason and a format with no conversions to read.
//! [`pq`] drives ML-KEM's and ML-DSA's tables the same way.

#![no_main]

mod openssl_pq;
use std::ffi::{CStr, CString, c_char, c_int, c_uint, c_void};
use std::ptr::{null, null_mut};
use std::sync::OnceLock;

use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary, fuzz_target};
use openssl_pq as pq;
use rind::agreement::{ECDH_P256, ECDH_P384, ECDH_P521, PrivateKey, X25519};
use rind::ecdsa;
use rind::ed25519::{KeyPair, PublicKey};

fuzz_target!(|input: Input| {
    let provider = provider();
    match input {
        Input::Import {
            ed25519,
            selection,
            params,
        } => {
            let keymgmt = provider.keymgmt(ed25519);
            let key = keymgmt.import(selection.into(), &params);
            if !key.is_null() {
                let public = keymgmt.check(key);
                // A key holding nothing fails each use.
                assert_eq!(provider.begins(ed25519, key), public);
                keymgmt.free(key);
            }
        }
        Input::Generate {
            ed25519,
            selection,
            params,
        } => {
            let keymgmt = provider.keymgmt(ed25519);
            let key = keymgmt.generate(selection.into(), &params);
            if !key.is_null() {
                let public = keymgmt.check(key);
                // A key holding nothing, such as a private key imported
                // beside another's public key, fails each use.
                assert_eq!(provider.begins(ed25519, key), public);
                keymgmt.free(key);
            }
        }
        Input::Pair {
            ed25519,
            private,
            mut public,
            matching,
        } => {
            let derived = public_of(ed25519, &private);
            if matching {
                public.copy_from_slice(&derived);
            }
            let keymgmt = provider.keymgmt(ed25519);
            let key = keymgmt.import(
                KEYPAIR,
                &[Arg::octets(c"priv", &private), Arg::octets(c"pub", &public)],
            );
            // A mismatched pair imports too, so that OpenSSL never reruns its
            // use on the provider it came from, and holds nothing, so that
            // each use fails.
            assert!(!key.is_null());
            let held = public[..] == derived[..];
            assert_eq!(keymgmt.check(key), held);
            assert_eq!(provider.begins(ed25519, key), held);
            keymgmt.free(key);
        }
        Input::Sign {
            seed,
            mdname,
            params,
            size,
            message,
        } => sign(provider, &seed, mdname, &params, size, &message),
        Input::Verify {
            mut public,
            signed,
            params,
            mut signature,
            message,
        } => {
            if let Some(seed) = signed {
                let pair = KeyPair::from_seed(&seed).unwrap();
                public.copy_from_slice(pair.public_key().as_ref());
                signature = pair.sign(&message).as_ref().to_vec();
            }
            let keymgmt = provider.keymgmt(true);
            let key = keymgmt.import(PUBLIC_KEY, &[Arg::octets(c"pub", &public)]);
            assert!(!key.is_null());
            let ctx = provider.signature_ctx();
            let init: DigestInit = provider.signature(DIGEST_VERIFY_INIT);
            // SAFETY: the context and key are live, and the parameters end.
            let initialized = unsafe { init(ctx, null(), key, Params::new(&params).as_ptr()) };
            // Without parameters nothing can refuse a key that imported.
            if params.is_empty() {
                assert_eq!(initialized, 1);
            }
            if initialized == 1 {
                let verified = provider.signature::<DigestVerify>(DIGEST_VERIFY);
                // SAFETY: each buffer is valid for its length.
                let ok = unsafe {
                    verified(
                        ctx,
                        signature.as_ptr(),
                        signature.len(),
                        message.as_ptr(),
                        message.len(),
                    )
                };
                let expected = PublicKey::new(&public)
                    .and_then(|key| key.verify(&message, &signature))
                    .is_ok();
                // Parameters may still refuse a valid signature, as a context
                // string does, but never accept an invalid one.
                match params.is_empty() {
                    true => assert_eq!(ok == 1, expected),
                    false => assert!(ok != 1 || expected),
                }
            }
            provider.free_signature_ctx(ctx);
            keymgmt.free(key);
        }
        Input::Derive {
            private,
            peer,
            encoded,
            size,
        } => derive(provider, &private, &peer, encoded, size),
        Input::EcImport { selection, params } => ec_import(provider, selection.into(), &params),
        Input::EcGenerate { selection, params } => {
            let key = provider.ec_keymgmt.generate(selection.into(), &params);
            if !key.is_null() {
                ec_check(provider, key);
                provider.ec_keymgmt.free(key);
            }
        }
        Input::EcSign {
            curve,
            scalar,
            mdname,
            params,
            size,
            message,
        } => ec_sign(provider, curve, &scalar, mdname, &params, size, &message),
        Input::EcVerify {
            curve,
            scalar,
            hash,
            sign_it,
            signature,
            message,
        } => ec_verify(provider, curve, &scalar, hash, sign_it, signature, &message),
        Input::EcDerive {
            curve,
            scalar,
            peer,
            peer_scalar,
            encoded,
            size,
        } => ec_derive(provider, curve, &scalar, &peer, peer_scalar, encoded, size),
        Input::Pq(input) => pq::run(provider, input),
    }
});

#[derive(Arbitrary, Debug)]
enum Input {
    /// Imports a key from any parameters, then reads it back.
    Import {
        ed25519: bool,
        selection: u8,
        params: Vec<Arg>,
    },
    /// Generates a key with any parameters, then reads it back.
    Generate {
        ed25519: bool,
        selection: u8,
        params: Vec<Arg>,
    },
    /// Imports a private key beside a public key, its own when `matching`,
    /// as OpenSSL moves a key another provider holds.
    Pair {
        ed25519: bool,
        private: [u8; 32],
        public: [u8; 32],
        matching: bool,
    },
    /// Signs as `EVP_DigestSign` does, with any digest name and parameters.
    Sign {
        seed: [u8; 32],
        mdname: Option<Vec<u8>>,
        params: Vec<Arg>,
        size: u8,
        message: Vec<u8>,
    },
    /// Verifies as `EVP_DigestVerify` does. With a seed, the key is the
    /// seed's and the signature its own over the message, so verification
    /// passes too, not only random signatures that fail.
    Verify {
        public: [u8; 32],
        signed: Option<[u8; 32]>,
        params: Vec<Arg>,
        signature: Vec<u8>,
        message: Vec<u8>,
    },
    /// Agrees as `EVP_PKEY_derive` does, with the peer's key imported or,
    /// as TLS gives it, set as an encoded key on an empty one.
    Derive {
        private: [u8; 32],
        peer: Vec<u8>,
        encoded: bool,
        size: u8,
    },
    /// Imports an EC key from any parameters, then reads it back.
    EcImport { selection: u8, params: Vec<Arg> },
    /// Generates an EC key with any parameters, then reads it back.
    EcGenerate { selection: u8, params: Vec<Arg> },
    /// Signs as `EVP_DigestSign` does with a key of the curve, any digest
    /// name and parameters, and a buffer of any size, and checks the
    /// signature with rind's API.
    EcSign {
        curve: EcCurve,
        scalar: Vec<u8>,
        mdname: Option<Vec<u8>>,
        params: Vec<Arg>,
        size: u8,
        message: Vec<u8>,
    },
    /// Verifies as `EVP_DigestVerify` does, with a signature the key made
    /// when `sign_it`, so that verification passes too.
    EcVerify {
        curve: EcCurve,
        scalar: Vec<u8>,
        hash: u8,
        sign_it: bool,
        signature: Vec<u8>,
        message: Vec<u8>,
    },
    /// Agrees as `EVP_PKEY_derive` does, with the peer's key from a scalar
    /// or any bytes, imported or set as an encoded key on a key with a group.
    EcDerive {
        curve: EcCurve,
        scalar: Vec<u8>,
        peer: Vec<u8>,
        peer_scalar: Option<Vec<u8>>,
        encoded: bool,
        size: u8,
    },
    /// ML-KEM's and ML-DSA's key management, KEM, and signatures.
    Pq(pq::Input),
}

#[derive(Arbitrary, Debug, Clone, Copy)]
enum EcCurve {
    P256,
    P384,
    P521,
}

impl EcCurve {
    fn group(self) -> &'static CStr {
        match self {
            Self::P256 => c"prime256v1",
            Self::P384 => c"secp384r1",
            Self::P521 => c"secp521r1",
        }
    }

    fn len(self) -> usize {
        match self {
            Self::P256 => 32,
            Self::P384 => 48,
            Self::P521 => 66,
        }
    }

    fn agreement(self) -> &'static rind::agreement::Algorithm {
        match self {
            Self::P256 => &ECDH_P256,
            Self::P384 => &ECDH_P384,
            Self::P521 => &ECDH_P521,
        }
    }

    fn signing(self) -> &'static ecdsa::SigningAlgorithm {
        match self {
            Self::P256 => &ecdsa::sign::P256_SHA256_ASN1,
            Self::P384 => &ecdsa::sign::P384_SHA384_ASN1,
            Self::P521 => &ecdsa::sign::P521_SHA512_ASN1,
        }
    }

    /// A scalar of the curve's length from `bytes`, if it is in range.
    fn scalar(self, bytes: &[u8]) -> Option<Vec<u8>> {
        let mut scalar = bytes.get(..self.len())?.to_vec();
        if matches!(self, Self::P521) {
            scalar[0] &= 1;
        }
        PrivateKey::from_scalar(self.agreement(), &scalar).ok()?;
        Some(scalar)
    }
}

/// A parameter of a name the provider reads, or any other, holding a value
/// of any type the caller can pass.
#[derive(Arbitrary, Debug)]
struct Arg {
    key: Name,
    value: Value,
}

#[derive(Arbitrary, Debug)]
enum Name {
    Pub,
    Priv,
    EncodedPubKey,
    Group,
    Properties,
    DhkemIkm,
    Instance,
    ContextString,
    Encoding,
    PointFormat,
    Digest,
    NonceType,
    CofactorMode,
    KdfType,
    Other(Vec<u8>),
    Seed,
    Ikme,
    Signature,
    Deterministic,
    TestEntropy,
    Mu,
    MessageEncoding,
}

impl Name {
    /// The key a parameter of this name has.
    fn key(&self) -> CString {
        match self {
            Self::Pub => c"pub".to_owned(),
            Self::Priv => c"priv".to_owned(),
            Self::EncodedPubKey => c"encoded-pub-key".to_owned(),
            Self::Group => c"group".to_owned(),
            Self::Properties => c"properties".to_owned(),
            Self::DhkemIkm => c"dhkem-ikm".to_owned(),
            Self::Instance => c"instance".to_owned(),
            Self::ContextString => c"context-string".to_owned(),
            Self::Encoding => c"encoding".to_owned(),
            Self::PointFormat => c"point-format".to_owned(),
            Self::Digest => c"digest".to_owned(),
            Self::NonceType => c"nonce-type".to_owned(),
            Self::CofactorMode => c"ecdh-cofactor-mode".to_owned(),
            Self::KdfType => c"kdf-type".to_owned(),
            Self::Other(key) => {
                CString::new(key.iter().copied().filter(|&b| b != 0).collect::<Vec<_>>()).unwrap()
            }
            Self::Seed => c"seed".to_owned(),
            Self::Ikme => c"ikme".to_owned(),
            Self::Signature => c"signature".to_owned(),
            Self::Deterministic => c"deterministic".to_owned(),
            Self::TestEntropy => c"test-entropy".to_owned(),
            Self::Mu => c"mu".to_owned(),
            Self::MessageEncoding => c"message-encoding".to_owned(),
        }
    }
}

#[derive(Arbitrary, Debug)]
enum Value {
    Octets(Vec<u8>),
    Utf8(Vec<u8>),
    Int(i32),
    Long(i64),
    Uint(u32),
    /// An unsigned integer of any size, in the native byte order, as a
    /// bignum parameter is.
    Bignum(Vec<u8>),
    /// A parameter with no data, as `OSSL_PARAM_construct_*` makes from a
    /// null pointer.
    Empty(u8),
    /// An `OCTET_PTR` parameter, whose data holds a pointer to the bytes, or
    /// a null pointer.
    OctetPtr(Option<Vec<u8>>),
}

impl Arg {
    fn text(key: &CStr, value: &CStr) -> Self {
        Self {
            key: Name::Other(key.to_bytes().to_vec()),
            value: Value::Utf8(value.to_bytes().to_vec()),
        }
    }

    /// A big-endian bignum, as OpenSSL moves a private key.
    fn bignum(key: &CStr, value: &[u8]) -> Self {
        Self {
            key: Name::Other(key.to_bytes().to_vec()),
            value: Value::Bignum(value.to_vec()),
        }
    }

    fn octets(key: &CStr, value: &[u8]) -> Self {
        Self {
            key: Name::Other(key.to_bytes().to_vec()),
            value: Value::Octets(value.to_vec()),
        }
    }
}

const INTEGER: c_uint = 1;
const UNSIGNED_INTEGER: c_uint = 2;
const UTF8_STRING: c_uint = 4;
const OCTET_STRING: c_uint = 5;
const OCTET_PTR: c_uint = 7;

#[repr(C)]
struct Dispatch {
    id: c_int,
    function: Option<unsafe extern "C" fn()>,
}

#[repr(C)]
struct Algorithm {
    names: *const c_char,
    properties: *const c_char,
    implementation: *const Dispatch,
    description: *const c_char,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Param {
    key: *const c_char,
    data_type: c_uint,
    data: *mut c_void,
    data_size: usize,
    return_size: usize,
}

const END: Param = Param {
    key: null(),
    data_type: 0,
    data: null_mut(),
    data_size: 0,
    return_size: 0,
};

/// A parameter array and the keys and data it points into.
struct Params {
    params: Vec<Param>,
    _keys: Vec<CString>,
    _data: Vec<Vec<u64>>,
    /// What `OCTET_PTR` parameters point to.
    _pointed: Vec<Vec<u8>>,
}

impl Params {
    fn new(args: &[Arg]) -> Self {
        let mut keys = Vec::new();
        let mut data = Vec::new();
        let mut pointed = Vec::new();
        let mut params = Vec::new();
        for arg in args {
            let key = arg.key.key();
            // Integer data is aligned for its type, as OpenSSL's is.
            let (data_type, bytes): (c_uint, Vec<u8>) = match &arg.value {
                Value::Octets(bytes) => (OCTET_STRING, bytes.clone()),
                Value::Utf8(bytes) => (UTF8_STRING, bytes.clone()),
                Value::Int(value) => (INTEGER, value.to_ne_bytes().to_vec()),
                Value::Long(value) => (INTEGER, value.to_ne_bytes().to_vec()),
                Value::Uint(value) => (UNSIGNED_INTEGER, value.to_ne_bytes().to_vec()),
                Value::Bignum(bytes) => {
                    let mut native = bytes.clone();
                    if cfg!(target_endian = "little") {
                        native.reverse();
                    }
                    (UNSIGNED_INTEGER, native)
                }
                Value::Empty(data_type) => (c_uint::from(*data_type % 8), Vec::new()),
                Value::OctetPtr(_) => (OCTET_PTR, Vec::new()),
            };
            let mut words = vec![0u64; bytes.len().div_ceil(8).max(1)];
            // SAFETY: the words hold at least as many bytes.
            unsafe {
                core::ptr::copy_nonoverlapping(
                    bytes.as_ptr(),
                    words.as_mut_ptr().cast::<u8>(),
                    bytes.len(),
                )
            };
            let mut data_size = bytes.len();
            if let Value::OctetPtr(target) = &arg.value {
                let target = target.clone();
                data_size = target.as_ref().map_or(0, Vec::len);
                let ptr = target.as_ref().map_or(null(), |bytes| bytes.as_ptr());
                // SAFETY: a word holds a pointer, and is aligned for one.
                unsafe { words.as_mut_ptr().cast::<*const u8>().write(ptr) };
                pointed.extend(target);
            }
            let empty = matches!(arg.value, Value::Empty(_));
            params.push(Param {
                key: key.as_ptr(),
                data_type,
                data: if empty {
                    null_mut()
                } else {
                    words.as_mut_ptr().cast()
                },
                data_size,
                return_size: usize::MAX,
            });
            keys.push(key);
            data.push(words);
        }
        params.push(END);
        Self {
            params,
            _keys: keys,
            _data: data,
            _pointed: pointed,
        }
    }

    fn as_ptr(&self) -> *const Param {
        self.params.as_ptr()
    }
}

/// The core's view of the provider's configuration section, which sets
/// `ec = 1` so that the NIST curves register.
unsafe extern "C" fn get_params(_handle: *const c_void, params: *mut Param) -> c_int {
    let mut at = params;
    loop {
        // SAFETY: the array runs to its terminator.
        let param = unsafe { &mut *at };
        if param.key.is_null() {
            return 1;
        }
        // SAFETY: keys are C strings.
        if unsafe { CStr::from_ptr(param.key) } == c"ec" {
            assert_eq!(param.data_type, UTF8_PTR);
            // SAFETY: a `UTF8_PTR` parameter's data holds a pointer.
            unsafe { param.data.cast::<*const c_char>().write(c"1".as_ptr()) };
            param.return_size = 1;
        }
        // SAFETY: the array has not ended.
        at = unsafe { at.add(1) };
    }
}

// The core's error functions, which check what the provider raises.
unsafe extern "C" fn new_error(_handle: *const c_void) {}

unsafe extern "C" fn vset_error(
    _handle: *const c_void,
    reason: u32,
    format: *const c_char,
    _args: *mut c_void,
) {
    assert!((1..=4).contains(&reason), "unknown reason {reason}");
    // SAFETY: the provider passes a C string.
    let format = unsafe { CStr::from_ptr(format) }.to_bytes();
    let mut at = 0;
    while at < format.len() {
        if format[at] == b'%' {
            assert_eq!(
                format.get(at + 1),
                Some(&b'%'),
                "a conversion in {format:?}"
            );
            at += 1;
        }
        at += 1;
    }
}

const CORE_GET_PARAMS: c_int = 2;
const UTF8_PTR: c_uint = 6;
const CORE_NEW_ERROR: c_int = 5;
const CORE_VSET_ERROR: c_int = 7;
const CRYPTO_SECURE_MALLOC: c_int = 26;
const CRYPTO_SECURE_CLEAR_FREE: c_int = 29;
const QUERY_OPERATION: c_int = 1027;
const OP_KEYMGMT: c_int = 10;
const OP_KEYEXCH: c_int = 11;
const OP_SIGNATURE: c_int = 12;
const OP_KEM: c_int = 14;

const PRIVATE_KEY: c_int = 1;
const PUBLIC_KEY: c_int = 2;
const KEYPAIR: c_int = 3;

const KEYMGMT_NEW: c_int = 1;
const KEYMGMT_GEN_INIT: c_int = 2;
const KEYMGMT_GEN: c_int = 6;
const KEYMGMT_GEN_CLEANUP: c_int = 7;
const KEYMGMT_FREE: c_int = 10;
const KEYMGMT_GET_PARAMS: c_int = 11;
const KEYMGMT_SET_PARAMS: c_int = 13;
const KEYMGMT_HAS: c_int = 21;
const KEYMGMT_MATCH: c_int = 23;
const KEYMGMT_IMPORT: c_int = 40;
const KEYMGMT_EXPORT: c_int = 42;
const KEYMGMT_DUP: c_int = 44;

const KEYEXCH_NEWCTX: c_int = 1;
const KEYEXCH_INIT: c_int = 2;
const KEYEXCH_DERIVE: c_int = 3;
const KEYEXCH_SET_PEER: c_int = 4;
const KEYEXCH_FREECTX: c_int = 5;

const SIGNATURE_NEWCTX: c_int = 1;
const DIGEST_SIGN_INIT: c_int = 8;
const DIGEST_SIGN: c_int = 11;
const DIGEST_VERIFY_INIT: c_int = 12;
const DIGEST_VERIFY: c_int = 15;
const SIGNATURE_FREECTX: c_int = 16;

type QueryOperation = unsafe extern "C" fn(*mut c_void, c_int, *mut c_int) -> *const Algorithm;
type SecureMalloc = unsafe extern "C" fn(usize, *const c_char, c_int) -> *mut c_void;
type SecureClearFree = unsafe extern "C" fn(*mut c_void, usize, *const c_char, c_int);
type New = unsafe extern "C" fn(*mut c_void) -> *mut c_void;
type Free = unsafe extern "C" fn(*mut c_void);
type GenInit = unsafe extern "C" fn(*mut c_void, c_int, *const Param) -> *mut c_void;
type Gen = unsafe extern "C" fn(*mut c_void, *const c_void, *mut c_void) -> *mut c_void;
type GetParams = unsafe extern "C" fn(*mut c_void, *mut Param) -> c_int;
type SetParams = unsafe extern "C" fn(*mut c_void, *const Param) -> c_int;
type Has = unsafe extern "C" fn(*const c_void, c_int) -> c_int;
type Match = unsafe extern "C" fn(*const c_void, *const c_void, c_int) -> c_int;
type Import = unsafe extern "C" fn(*mut c_void, c_int, *const Param) -> c_int;
type Callback = unsafe extern "C" fn(*const Param, *mut c_void) -> c_int;
type Export = unsafe extern "C" fn(*mut c_void, c_int, Callback, *mut c_void) -> c_int;
type Dup = unsafe extern "C" fn(*const c_void, c_int) -> *mut c_void;
type NewCtx = unsafe extern "C" fn(*mut c_void, *const c_char) -> *mut c_void;
/// A key exchange's context takes no property query, unlike a signature's.
type ExchangeNewCtx = unsafe extern "C" fn(*mut c_void) -> *mut c_void;
type ExchangeInit = unsafe extern "C" fn(*mut c_void, *mut c_void, *const Param) -> c_int;
type SetPeer = unsafe extern "C" fn(*mut c_void, *mut c_void) -> c_int;
type Derive = unsafe extern "C" fn(*mut c_void, *mut u8, *mut usize, usize) -> c_int;
type DigestInit =
    unsafe extern "C" fn(*mut c_void, *const c_char, *mut c_void, *const Param) -> c_int;
type DigestSign =
    unsafe extern "C" fn(*mut c_void, *mut u8, *mut usize, usize, *const u8, usize) -> c_int;
type DigestVerify = unsafe extern "C" fn(*mut c_void, *const u8, usize, *const u8, usize) -> c_int;

/// The function `id` names in `table`, as the signature `F` its id gives.
fn lookup<F: Copy>(table: *const Dispatch, id: c_int) -> F {
    assert_eq!(size_of::<F>(), size_of::<unsafe extern "C" fn()>());
    let mut at = table;
    loop {
        // SAFETY: the table runs to an entry with id 0.
        let entry = unsafe { &*at };
        assert_ne!(entry.id, 0, "no function {id}");
        if entry.id == id {
            let function = entry.function.unwrap();
            // SAFETY: OpenSSL's ABI gives each id one signature, which `F` is.
            return unsafe { core::mem::transmute_copy(&function) };
        }
        // SAFETY: the table has not ended.
        at = unsafe { at.add(1) };
    }
}

/// The provider, started once, as OpenSSL starts it for a library context.
struct Provider {
    provctx: *mut c_void,
    x25519: Keymgmt,
    ed25519: Keymgmt,
    keyexch: *const Dispatch,
    signature: *const Dispatch,
    ec_keymgmt: Keymgmt,
    ec_keyexch: *const Dispatch,
    ec_signature: *const Dispatch,
    /// ML-KEM-512, -768, and -1024's, then ML-DSA-44, -65, and -87's.
    pq_keymgmt: [Keymgmt; 6],
    /// ML-KEM-512, -768, and -1024's.
    kem: [*const Dispatch; 3],
    /// ML-DSA-44, -65, and -87's.
    pq_signature: [*const Dispatch; 3],
}

// SAFETY: the provider serves every thread, and the fuzzer runs one.
unsafe impl Send for Provider {}
// SAFETY: as for `Send`.
unsafe impl Sync for Provider {}

#[derive(Clone, Copy)]
struct Keymgmt {
    provctx: *mut c_void,
    table: *const Dispatch,
    ed25519: bool,
}

// Model OpenSSL with its secure heap disabled. The provider still needs the
// core's allocator pair for the export callback's temporary buffers.
unsafe extern "C" fn secure_malloc(len: usize, _: *const c_char, _: c_int) -> *mut c_void {
    let layout = std::alloc::Layout::array::<u8>(len).unwrap();
    assert_ne!(len, 0);
    // SAFETY: layout has nonzero size.
    unsafe { std::alloc::alloc(layout).cast() }
}

unsafe extern "C" fn secure_clear_free(ptr: *mut c_void, len: usize, _: *const c_char, _: c_int) {
    let layout = std::alloc::Layout::array::<u8>(len).unwrap();
    let bytes = ptr.cast::<u8>();
    // SAFETY: the provider returns a live allocation from secure_malloc
    // with its original length.
    unsafe {
        for offset in 0..len {
            bytes.add(offset).write_volatile(0);
        }
        std::alloc::dealloc(bytes, layout);
    }
}

fn provider() -> &'static Provider {
    static PROVIDER: OnceLock<Provider> = OnceLock::new();
    PROVIDER.get_or_init(|| {
        let core = [
            Dispatch {
                id: CORE_NEW_ERROR,
                // SAFETY: OpenSSL's ABI passes each function as `void (*)(void)`.
                function: Some(unsafe {
                    core::mem::transmute::<
                        unsafe extern "C" fn(*const c_void),
                        unsafe extern "C" fn(),
                    >(new_error)
                }),
            },
            Dispatch {
                id: CORE_GET_PARAMS,
                // SAFETY: as above.
                function: Some(unsafe {
                    core::mem::transmute::<
                        unsafe extern "C" fn(*const c_void, *mut Param) -> c_int,
                        unsafe extern "C" fn(),
                    >(get_params)
                }),
            },
            Dispatch {
                id: CORE_VSET_ERROR,
                // SAFETY: as above.
                function: Some(unsafe {
                    core::mem::transmute::<
                        unsafe extern "C" fn(*const c_void, u32, *const c_char, *mut c_void),
                        unsafe extern "C" fn(),
                    >(vset_error)
                }),
            },
            Dispatch {
                id: CRYPTO_SECURE_MALLOC,
                // SAFETY: as above.
                function: Some(unsafe {
                    core::mem::transmute::<SecureMalloc, unsafe extern "C" fn()>(secure_malloc)
                }),
            },
            Dispatch {
                id: CRYPTO_SECURE_CLEAR_FREE,
                // SAFETY: as above.
                function: Some(unsafe {
                    core::mem::transmute::<SecureClearFree, unsafe extern "C" fn()>(
                        secure_clear_free,
                    )
                }),
            },
            Dispatch {
                id: 0,
                function: None,
            },
        ];
        let (mut out, mut provctx): (*const Dispatch, _) = (null(), null_mut());
        // SAFETY: the core table ends, and both outputs are writable. The
        // provider reads the core table only as it starts.
        let started = unsafe {
            rind_openssl::OSSL_provider_init(
                null(),
                core.as_ptr().cast(),
                (&raw mut out).cast(),
                &mut provctx,
            )
        };
        assert_eq!(started, 1);
        let query: QueryOperation = lookup(out, QUERY_OPERATION);
        let algorithms = |operation| {
            let mut no_store = 1;
            // SAFETY: the context is live, and the flag writable.
            let list = unsafe { query(provctx, operation, &mut no_store) };
            let mut found = Vec::new();
            for at in 0.. {
                // SAFETY: the list runs to an entry with no names.
                let algorithm = unsafe { &*list.add(at) };
                if algorithm.names.is_null() {
                    break;
                }
                // SAFETY: names are C strings.
                let names = unsafe { CStr::from_ptr(algorithm.names) }.to_str().unwrap();
                found.push((
                    names.split(':').next().unwrap().to_owned(),
                    algorithm.implementation,
                ));
            }
            found
        };
        let find = |operation, name: &str| {
            algorithms(operation)
                .into_iter()
                .find(|(found, _)| found == name)
                .unwrap()
                .1
        };
        Provider {
            provctx,
            x25519: Keymgmt {
                provctx,
                table: find(OP_KEYMGMT, "X25519"),
                ed25519: false,
            },
            ed25519: Keymgmt {
                provctx,
                table: find(OP_KEYMGMT, "ED25519"),
                ed25519: true,
            },
            keyexch: find(OP_KEYEXCH, "X25519"),
            signature: find(OP_SIGNATURE, "ED25519"),
            ec_keymgmt: Keymgmt {
                provctx,
                table: find(OP_KEYMGMT, "EC"),
                ed25519: false,
            },
            ec_keyexch: find(OP_KEYEXCH, "ECDH"),
            ec_signature: find(OP_SIGNATURE, "ECDSA"),
            pq_keymgmt: pq::NAMES.map(|name| Keymgmt {
                provctx,
                table: find(OP_KEYMGMT, name),
                ed25519: false,
            }),
            kem: [0, 1, 2].map(|at| find(OP_KEM, pq::NAMES[at])),
            pq_signature: [3, 4, 5].map(|at| find(OP_SIGNATURE, pq::NAMES[at])),
        }
    })
}

impl Provider {
    fn keymgmt(&self, ed25519: bool) -> Keymgmt {
        if ed25519 { self.ed25519 } else { self.x25519 }
    }

    fn signature<F: Copy>(&self, id: c_int) -> F {
        lookup(self.signature, id)
    }

    fn signature_ctx(&self) -> *mut c_void {
        let new: NewCtx = self.signature(SIGNATURE_NEWCTX);
        // SAFETY: the provider's context is live.
        let ctx = unsafe { new(self.provctx, null()) };
        assert!(!ctx.is_null());
        ctx
    }

    fn free_signature_ctx(&self, ctx: *mut c_void) {
        let free: Free = self.signature(SIGNATURE_FREECTX);
        // SAFETY: the context is live, and this is its last use.
        unsafe { free(ctx) };
    }

    /// Whether `key` begins an operation: verification for Ed25519, an
    /// exchange for X25519.
    fn begins(&self, ed25519: bool, key: *mut c_void) -> bool {
        if ed25519 {
            let ctx = self.signature_ctx();
            let init: DigestInit = self.signature(DIGEST_VERIFY_INIT);
            // SAFETY: the context and key are live, and the parameters end.
            let ok = unsafe { init(ctx, null(), key, Params::new(&[]).as_ptr()) } == 1;
            self.free_signature_ctx(ctx);
            ok
        } else {
            let new: ExchangeNewCtx = lookup(self.keyexch, KEYEXCH_NEWCTX);
            let init: ExchangeInit = lookup(self.keyexch, KEYEXCH_INIT);
            let free: Free = lookup(self.keyexch, KEYEXCH_FREECTX);
            // SAFETY: the provider's context and the key are live, and the
            // exchange's context is freed after its last use.
            unsafe {
                let ctx = new(self.provctx);
                let ok = init(ctx, key, null()) == 1;
                free(ctx);
                ok
            }
        }
    }
}

/// The public key of a 32-byte private key, by rind's own API.
fn public_of(ed25519: bool, private: &[u8]) -> Vec<u8> {
    if ed25519 {
        KeyPair::from_seed(private)
            .unwrap()
            .public_key()
            .as_ref()
            .to_vec()
    } else {
        PrivateKey::from_scalar(&X25519, private)
            .unwrap()
            .public_key()
            .as_ref()
            .to_vec()
    }
}

/// A key's halves, as `export` gives them.
#[derive(Default, Debug, PartialEq)]
struct Exported {
    public: Option<Vec<u8>>,
    private: Option<Vec<u8>>,
}

unsafe extern "C" fn collect(params: *const Param, arg: *mut c_void) -> c_int {
    // SAFETY: `export` passes the `Exported` its caller gave.
    let out = unsafe { &mut *arg.cast::<Exported>() };
    let mut at = params;
    loop {
        // SAFETY: the array runs to its terminator.
        let param = unsafe { &*at };
        if param.key.is_null() {
            return 1;
        }
        assert_eq!(param.data_type, OCTET_STRING);
        // SAFETY: the data is valid for its size.
        let bytes =
            unsafe { core::slice::from_raw_parts(param.data.cast::<u8>(), param.data_size) }
                .to_vec();
        // SAFETY: keys are C strings.
        match unsafe { CStr::from_ptr(param.key) }.to_bytes() {
            b"pub" => out.public = Some(bytes),
            b"priv" => out.private = Some(bytes),
            key => panic!("exported {key:?}"),
        }
        // SAFETY: the array has not ended.
        at = unsafe { at.add(1) };
    }
}

/// As [`collect`], for an EC key, which also exports its curve and
/// encodings as UTF-8 strings, and `priv` as a native-endian unsigned
/// integer, kept big-endian here.
unsafe extern "C" fn ec_collect(params: *const Param, arg: *mut c_void) -> c_int {
    // SAFETY: `ec_export` passes the `Exported` its caller gave.
    let out = unsafe { &mut *arg.cast::<Exported>() };
    let mut at = params;
    loop {
        // SAFETY: the array runs to its terminator.
        let param = unsafe { &*at };
        if param.key.is_null() {
            return 1;
        }
        // SAFETY: the data is valid for its size.
        let mut bytes =
            unsafe { core::slice::from_raw_parts(param.data.cast::<u8>(), param.data_size) }
                .to_vec();
        // SAFETY: keys are C strings.
        match (
            unsafe { CStr::from_ptr(param.key) }.to_bytes(),
            param.data_type,
        ) {
            (b"group" | b"encoding" | b"point-format", UTF8_STRING) => {}
            (b"pub", OCTET_STRING) => out.public = Some(bytes),
            (b"priv", UNSIGNED_INTEGER) => {
                if cfg!(target_endian = "little") {
                    bytes.reverse();
                }
                out.private = Some(bytes);
            }
            (key, data_type) => panic!("exported {key:?} of type {data_type}"),
        }
        // SAFETY: the array has not ended.
        at = unsafe { at.add(1) };
    }
}

impl Keymgmt {
    fn get<F: Copy>(&self, id: c_int) -> F {
        lookup(self.table, id)
    }

    fn import(&self, selection: c_int, args: &[Arg]) -> *mut c_void {
        let new: New = self.get(KEYMGMT_NEW);
        let import: Import = self.get(KEYMGMT_IMPORT);
        // SAFETY: the provider's context is live.
        let key = unsafe { new(self.provctx) };
        assert!(!key.is_null());
        let params = Params::new(args);
        // SAFETY: the key is live, and the parameters end.
        if unsafe { import(key, selection, params.as_ptr()) } == 1 {
            key
        } else {
            self.free(key);
            null_mut()
        }
    }

    fn generate(&self, selection: c_int, args: &[Arg]) -> *mut c_void {
        let init: GenInit = self.get(KEYMGMT_GEN_INIT);
        let generate: Gen = self.get(KEYMGMT_GEN);
        let cleanup: Free = self.get(KEYMGMT_GEN_CLEANUP);
        let params = Params::new(args);
        // SAFETY: the provider's context is live, and the parameters end.
        let ctx = unsafe { init(self.provctx, selection, params.as_ptr()) };
        if ctx.is_null() {
            return null_mut();
        }
        // SAFETY: the context is live; OpenSSL may pass no callback.
        let key = unsafe { generate(ctx, null(), null_mut()) };
        // SAFETY: the context's last use.
        unsafe { cleanup(ctx) };
        key
    }

    fn free(&self, key: *mut c_void) {
        let free: Free = self.get(KEYMGMT_FREE);
        // SAFETY: the key is live, and this is its last use.
        unsafe { free(key) };
    }

    fn export(&self, key: *mut c_void, selection: c_int) -> Option<Exported> {
        self.export_with(key, selection, collect)
    }

    fn export_with(
        &self,
        key: *mut c_void,
        selection: c_int,
        collect: unsafe extern "C" fn(*const Param, *mut c_void) -> c_int,
    ) -> Option<Exported> {
        let export: Export = self.get(KEYMGMT_EXPORT);
        let mut out = Exported::default();
        // SAFETY: the key is live, and the callback takes the `Exported`.
        let ok = unsafe { export(key, selection, collect, (&raw mut out).cast()) };
        (ok == 1).then_some(out)
    }

    /// What a key holds must agree with itself and with rind, however it is
    /// read. Returns whether it holds a public key.
    fn check(&self, key: *mut c_void) -> bool {
        let has: Has = self.get(KEYMGMT_HAS);
        // SAFETY: the key is live.
        let (public, private) = unsafe { (has(key, PUBLIC_KEY) == 1, has(key, PRIVATE_KEY) == 1) };
        assert!(public || !private, "a private key without its public half");
        // An empty key, which parameter generation gives, exports nothing.
        let exported = self.export(key, KEYPAIR);
        assert_eq!(exported.is_some(), public);
        let exported = exported.unwrap_or_default();
        assert_eq!(
            (exported.public.is_some(), exported.private.is_some()),
            (public, private)
        );
        if let Some(private) = &exported.private {
            let derived = public_of(self.ed25519, private);
            assert_eq!(exported.public.as_deref(), Some(&derived[..]));
        }

        // `get_params` gives the same halves, into a buffer of each size.
        let get: GetParams = self.get(KEYMGMT_GET_PARAMS);
        for (name, half) in [(c"pub", &exported.public), (c"priv", &exported.private)] {
            for size in [0, 31, 32, 64] {
                // Exactly `size`, so a sanitizer catches a write past it.
                let mut buf = vec![0u8; size];
                let mut params = [
                    Param {
                        key: name.as_ptr(),
                        data_type: OCTET_STRING,
                        data: buf.as_mut_ptr().cast(),
                        data_size: size,
                        return_size: usize::MAX,
                    },
                    END,
                ];
                // SAFETY: the key is live, and the buffer valid for its size.
                let ok = unsafe { get(key, params.as_mut_ptr()) } == 1;
                match half {
                    Some(half) if size >= half.len() => {
                        assert!(ok);
                        assert_eq!(&buf[..params[0].return_size], &half[..]);
                    }
                    Some(_) => assert!(!ok),
                    None => assert!(ok && params[0].return_size == usize::MAX),
                }
            }
        }

        // A duplicate of either half matches the original on it.
        let dup: Dup = self.get(KEYMGMT_DUP);
        let matches: Match = self.get(KEYMGMT_MATCH);
        for selection in [PUBLIC_KEY, KEYPAIR] {
            // SAFETY: the key is live.
            let copy = unsafe { dup(key, selection) };
            assert!(!copy.is_null());
            // SAFETY: both keys are live.
            assert_eq!(unsafe { matches(key, copy, selection) } == 1, public);
            if selection == PUBLIC_KEY {
                assert_eq!(
                    self.export(copy, KEYPAIR).and_then(|copy| copy.private),
                    None
                );
            }
            self.free(copy);
        }
        public
    }
}

fn sign(
    provider: &Provider,
    seed: &[u8; 32],
    mdname: Option<Vec<u8>>,
    args: &[Arg],
    size: u8,
    message: &[u8],
) {
    let keymgmt = provider.keymgmt(true);
    let key = keymgmt.import(KEYPAIR, &[Arg::octets(c"priv", seed)]);
    assert!(!key.is_null());
    let ctx = provider.signature_ctx();
    let mdname = mdname.map(|name| {
        CString::new(name.into_iter().filter(|&b| b != 0).collect::<Vec<_>>()).unwrap()
    });
    let plain = mdname.as_ref().is_none_or(|name| name.is_empty()) && args.is_empty();
    let init: DigestInit = provider.signature(DIGEST_SIGN_INIT);
    let params = Params::new(args);
    // SAFETY: the context and key are live, and the parameters end.
    let ok = unsafe {
        init(
            ctx,
            mdname.as_ref().map_or(null(), |name| name.as_ptr()),
            key,
            params.as_ptr(),
        )
    };
    assert!(ok == 1 || !plain);
    if ok == 1 {
        let sign: DigestSign = provider.signature(DIGEST_SIGN);
        let mut signature = vec![0u8; size.into()];
        let mut len = 0;
        // SAFETY: each buffer is valid for its length.
        let ok = unsafe {
            sign(
                ctx,
                signature.as_mut_ptr(),
                &mut len,
                signature.len(),
                message.as_ptr(),
                message.len(),
            )
        };
        if plain && signature.len() >= 64 {
            assert_eq!(ok, 1);
        }
        if ok == 1 {
            let expected = KeyPair::from_seed(seed).unwrap().sign(message);
            assert_eq!(&signature[..len], expected.as_ref());
            // A null buffer asks only the length.
            // SAFETY: the context is live, and the message valid.
            assert_eq!(
                unsafe {
                    sign(
                        ctx,
                        null_mut(),
                        &mut len,
                        0,
                        message.as_ptr(),
                        message.len(),
                    )
                },
                1
            );
            assert_eq!(len, 64);
        }
    }
    provider.free_signature_ctx(ctx);
    keymgmt.free(key);
}

fn derive(provider: &Provider, private: &[u8; 32], peer: &[u8], encoded: bool, size: u8) {
    let keymgmt = provider.keymgmt(false);
    let key = keymgmt.import(KEYPAIR, &[Arg::octets(c"priv", private)]);
    assert!(!key.is_null());
    let peer_key = if encoded {
        let peer_key = keymgmt.generate(0, &[]);
        assert!(!peer_key.is_null());
        let set: SetParams = keymgmt.get(KEYMGMT_SET_PARAMS);
        let params = Params::new(&[Arg::octets(c"encoded-pub-key", peer)]);
        // SAFETY: the key is live, and the parameters end.
        if unsafe { set(peer_key, params.as_ptr()) } != 1 {
            keymgmt.free(peer_key);
            null_mut()
        } else {
            peer_key
        }
    } else {
        keymgmt.import(PUBLIC_KEY, &[Arg::octets(c"pub", peer)])
    };
    if peer_key.is_null() {
        assert_ne!(peer.len(), 32);
        keymgmt.free(key);
        return;
    }
    let new: ExchangeNewCtx = lookup(provider.keyexch, KEYEXCH_NEWCTX);
    let init: ExchangeInit = lookup(provider.keyexch, KEYEXCH_INIT);
    let set_peer: SetPeer = lookup(provider.keyexch, KEYEXCH_SET_PEER);
    let derive: Derive = lookup(provider.keyexch, KEYEXCH_DERIVE);
    let free: Free = lookup(provider.keyexch, KEYEXCH_FREECTX);
    // SAFETY: the provider's context, the keys, and the buffer are live.
    unsafe {
        let ctx = new(provider.provctx);
        assert_eq!(init(ctx, key, null()), 1);
        assert_eq!(set_peer(ctx, peer_key), 1);
        let mut secret = vec![0u8; size.into()];
        let mut len = 0;
        let ok = derive(ctx, secret.as_mut_ptr(), &mut len, secret.len()) == 1;
        let expected = PrivateKey::from_scalar(&X25519, private)
            .unwrap()
            .agree(peer);
        match expected {
            Ok(expected) if secret.len() >= 32 => {
                assert!(ok);
                assert_eq!(&secret[..len], expected.as_ref());
            }
            _ => assert!(!ok),
        }
        free(ctx);
    }
    keymgmt.free(peer_key);
    keymgmt.free(key);
}

/// The parameters of an EC private key of the curve, as OpenSSL imports one.
fn ec_private(curve: EcCurve, scalar: &[u8]) -> Vec<Arg> {
    vec![
        Arg::text(c"group", curve.group()),
        Arg::bignum(c"priv", scalar),
    ]
}

/// The public point of the curve's key for `scalar`, by rind's own API.
fn ec_point(curve: EcCurve, scalar: &[u8]) -> Vec<u8> {
    PrivateKey::from_scalar(curve.agreement(), scalar)
        .unwrap()
        .public_key()
        .as_ref()
        .to_vec()
}

/// What an EC key holds must agree with itself, however it is read.
fn ec_check(provider: &Provider, key: *mut c_void) {
    let keymgmt = provider.ec_keymgmt;
    let has: Has = keymgmt.get(KEYMGMT_HAS);
    // SAFETY: the key is live.
    let (public, private) = unsafe { (has(key, PUBLIC_KEY) == 1, has(key, PRIVATE_KEY) == 1) };
    assert!(public || !private, "a private key without its public half");
    let exported = keymgmt.export_with(key, KEYPAIR, ec_collect);
    if let Some(exported) = exported {
        assert_eq!(exported.public.is_some(), public);
        assert_eq!(exported.private.is_some(), private);
    }
    let dup: Dup = keymgmt.get(KEYMGMT_DUP);
    for selection in [PUBLIC_KEY, KEYPAIR] {
        // SAFETY: the key is live.
        let copy = unsafe { dup(key, selection) };
        if !copy.is_null() {
            keymgmt.free(copy);
        }
    }
}

fn ec_import(provider: &Provider, selection: c_int, args: &[Arg]) {
    let key = provider.ec_keymgmt.import(selection, args);
    if !key.is_null() {
        ec_check(provider, key);
        provider.ec_keymgmt.free(key);
    }
}

fn ec_sign(
    provider: &Provider,
    curve: EcCurve,
    scalar: &[u8],
    mdname: Option<Vec<u8>>,
    args: &[Arg],
    size: u8,
    message: &[u8],
) {
    let Some(scalar) = curve.scalar(scalar) else {
        return;
    };
    let keymgmt = provider.ec_keymgmt;
    let key = keymgmt.import(KEYPAIR, &ec_private(curve, &scalar));
    assert!(!key.is_null());
    let new: NewCtx = lookup(provider.ec_signature, SIGNATURE_NEWCTX);
    let init: DigestInit = lookup(provider.ec_signature, DIGEST_SIGN_INIT);
    let sign: DigestSign = lookup(provider.ec_signature, DIGEST_SIGN);
    let free: Free = lookup(provider.ec_signature, SIGNATURE_FREECTX);
    let mdname = mdname.map(|name| {
        CString::new(name.into_iter().filter(|&b| b != 0).collect::<Vec<_>>()).unwrap()
    });
    let plain = mdname.as_ref().is_none_or(|name| name.is_empty()) && args.is_empty();
    let params = Params::new(args);
    // SAFETY: the provider's context and the key are live, and the parameters
    // end.
    unsafe {
        let ctx = new(provider.provctx, null());
        assert!(!ctx.is_null());
        let ok = init(
            ctx,
            mdname.as_ref().map_or(null(), |name| name.as_ptr()),
            key,
            params.as_ptr(),
        );
        // The curve's own digest must always begin.
        assert!(ok == 1 || !plain);
        if ok == 1 {
            let mut signature = vec![0u8; size.into()];
            let mut len = 0;
            let ok = sign(
                ctx,
                signature.as_mut_ptr(),
                &mut len,
                signature.len(),
                message.as_ptr(),
                message.len(),
            );
            if ok == 1 && plain {
                let public = ecdsa::PublicKey::new(
                    match curve {
                        EcCurve::P256 => &ecdsa::verify::P256_SHA256_ASN1,
                        EcCurve::P384 => &ecdsa::verify::P384_SHA384_ASN1,
                        EcCurve::P521 => &ecdsa::verify::P521_SHA512_ASN1,
                    },
                    &ec_point(curve, &scalar),
                )
                .unwrap();
                public.verify(message, &signature[..len]).unwrap();
            }
        }
        free(ctx);
    }
    keymgmt.free(key);
}

fn ec_verify(
    provider: &Provider,
    curve: EcCurve,
    scalar: &[u8],
    hash: u8,
    sign_it: bool,
    mut signature: Vec<u8>,
    message: &[u8],
) {
    let Some(scalar) = curve.scalar(scalar) else {
        return;
    };
    let point = ec_point(curve, &scalar);
    let own = match curve {
        EcCurve::P256 => &ecdsa::verify::P256_SHA256_ASN1,
        EcCurve::P384 => &ecdsa::verify::P384_SHA384_ASN1,
        EcCurve::P521 => &ecdsa::verify::P521_SHA512_ASN1,
    };
    if sign_it {
        let pair =
            ecdsa::KeyPair::from_scalar_and_public_key(curve.signing(), &scalar, &point).unwrap();
        signature = pair.sign(message).unwrap().as_ref().to_vec();
    }
    let keymgmt = provider.ec_keymgmt;
    let key = keymgmt.import(
        PUBLIC_KEY,
        &[
            Arg::text(c"group", curve.group()),
            Arg::octets(c"pub", &point),
        ],
    );
    assert!(!key.is_null());
    let new: NewCtx = lookup(provider.ec_signature, SIGNATURE_NEWCTX);
    let init: DigestInit = lookup(provider.ec_signature, DIGEST_VERIFY_INIT);
    let verify: DigestVerify = lookup(provider.ec_signature, DIGEST_VERIFY);
    let free: Free = lookup(provider.ec_signature, SIGNATURE_FREECTX);
    let mdname = [c"SHA2-256", c"SHA2-384", c"SHA2-512"][usize::from(hash) % 3];
    // SAFETY: the provider's context and the key are live, and the parameters
    // end.
    unsafe {
        let ctx = new(provider.provctx, null());
        assert!(!ctx.is_null());
        let ok = init(ctx, mdname.as_ptr(), key, Params::new(&[]).as_ptr());
        assert_eq!(ok, 1, "a verification digest of the family must begin");
        let ok = verify(
            ctx,
            signature.as_ptr(),
            signature.len(),
            message.as_ptr(),
            message.len(),
        ) == 1;
        if usize::from(hash) % 3
            == usize::from(matches!(curve, EcCurve::P384))
                + 2 * usize::from(matches!(curve, EcCurve::P521))
        {
            // The curve's own digest agrees with rind's verifier.
            let expected = ecdsa::PublicKey::new(own, &point)
                .and_then(|key| key.verify(message, &signature))
                .is_ok();
            assert_eq!(ok, expected);
        }
        if sign_it
            && usize::from(hash) % 3
                == usize::from(matches!(curve, EcCurve::P384))
                    + 2 * usize::from(matches!(curve, EcCurve::P521))
        {
            assert!(ok, "a signature of the key must verify");
        }
        free(ctx);
    }
    keymgmt.free(key);
}

fn ec_derive(
    provider: &Provider,
    curve: EcCurve,
    scalar: &[u8],
    peer: &[u8],
    peer_scalar: Option<Vec<u8>>,
    encoded: bool,
    size: u8,
) {
    let Some(scalar) = curve.scalar(scalar) else {
        return;
    };
    let peer = match peer_scalar.and_then(|bytes| curve.scalar(&bytes)) {
        Some(peer_scalar) => ec_point(curve, &peer_scalar),
        None => peer.to_vec(),
    };
    let keymgmt = provider.ec_keymgmt;
    let key = keymgmt.import(KEYPAIR, &ec_private(curve, &scalar));
    assert!(!key.is_null());
    let peer_key = if encoded {
        let peer_key = keymgmt.generate(0, &[Arg::text(c"group", curve.group())]);
        if peer_key.is_null() {
            keymgmt.free(key);
            return;
        }
        let set: SetParams = keymgmt.get(KEYMGMT_SET_PARAMS);
        let params = Params::new(&[Arg::octets(c"encoded-pub-key", &peer)]);
        // SAFETY: the key is live, and the parameters end.
        if unsafe { set(peer_key, params.as_ptr()) } != 1 {
            keymgmt.free(peer_key);
            null_mut()
        } else {
            peer_key
        }
    } else {
        keymgmt.import(
            PUBLIC_KEY,
            &[
                Arg::text(c"group", curve.group()),
                Arg::octets(c"pub", &peer),
            ],
        )
    };
    if peer_key.is_null() {
        keymgmt.free(key);
        return;
    }
    let new: ExchangeNewCtx = lookup(provider.ec_keyexch, KEYEXCH_NEWCTX);
    let init: ExchangeInit = lookup(provider.ec_keyexch, KEYEXCH_INIT);
    let set_peer: SetPeer = lookup(provider.ec_keyexch, KEYEXCH_SET_PEER);
    let derive: Derive = lookup(provider.ec_keyexch, KEYEXCH_DERIVE);
    let free: Free = lookup(provider.ec_keyexch, KEYEXCH_FREECTX);
    // SAFETY: the provider's context, the keys, and the buffer are live.
    unsafe {
        let ctx = new(provider.provctx);
        assert_eq!(init(ctx, key, null()), 1);
        if set_peer(ctx, peer_key) == 1 {
            let mut secret = vec![0u8; size.into()];
            let mut len = 0;
            let ok = derive(ctx, secret.as_mut_ptr(), &mut len, secret.len()) == 1;
            let expected = PrivateKey::from_scalar(curve.agreement(), &scalar)
                .unwrap()
                .agree(&peer);
            if ok {
                assert_eq!(len, secret.len().min(curve.len()));
                if let Ok(expected) = &expected {
                    assert_eq!(&secret[..len], &expected.as_ref()[..len]);
                }
            }
            // The provider also takes the compressed and hybrid points OpenSSL does,
            // which rind's one-shot `agree` refuses, so only an uncompressed
            // peer must be refused alike.
            if secret.is_empty() || peer.first() == Some(&4) {
                assert_eq!(ok, !secret.is_empty() && expected.is_ok());
            }
        }
        free(ctx);
    }
    keymgmt.free(peer_key);
    keymgmt.free(key);
}
