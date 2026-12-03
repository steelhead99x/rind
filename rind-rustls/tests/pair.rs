use std::io::{Read, Write};
use std::sync::Arc;

use rustls::crypto::{CryptoProvider, SupportedKxGroup};
#[cfg(not(target_family = "wasm"))]
use rustls::crypto::{aws_lc_rs as aws_lc_rs_provider, ring};
use rustls::pki_types::pem::PemObject;
use rustls::pki_types::{CertificateDer, PrivateKeyDer};
use rustls::sign::CertifiedKey;
use rustls::{
    ClientConfig, ClientConnection, HandshakeKind, NamedGroup, RootCertStore, ServerConfig,
    ServerConnection,
};
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use wasm_bindgen_test::wasm_bindgen_test as test;

/// Every cipher suite and group rind-rustls supports, which these interop tests
/// drive: under `fips` the default provider leaves out ChaCha20-Poly1305 and
/// X25519, which peers such as ring offer first.
fn all_provider() -> CryptoProvider {
    CryptoProvider {
        cipher_suites: rind_rustls::ALL_CIPHER_SUITES.to_vec(),
        kx_groups: rind_rustls::ALL_KX_GROUPS.to_vec(),
        ..rind_rustls::default_provider()
    }
}

#[test]
fn all_suites() {
    let _ = env_logger::try_init();

    for key_type in KeyType::ALL {
        test_suite(
            rind_rustls::cipher_suite::TLS13_AES_256_GCM_SHA384,
            *key_type,
        );
        test_suite(
            rind_rustls::cipher_suite::TLS13_AES_128_GCM_SHA256,
            *key_type,
        );
        test_suite(
            rind_rustls::cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
            *key_type,
        );
        test_keys_match(&rind_rustls::default_provider(), *key_type);
    }

    #[cfg(feature = "tls12")]
    for key_type in KeyType::RSA {
        test_suite(
            rind_rustls::cipher_suite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
            *key_type,
        );
        test_suite(
            rind_rustls::cipher_suite::TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384,
            *key_type,
        );
        test_suite(
            rind_rustls::cipher_suite::TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256,
            *key_type,
        );
    }

    #[cfg(feature = "tls12")]
    for key_type in KeyType::ECDSA {
        test_suite(
            rind_rustls::cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256,
            *key_type,
        );
        test_suite(
            rind_rustls::cipher_suite::TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384,
            *key_type,
        );
        test_suite(
            rind_rustls::cipher_suite::TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256,
            *key_type,
        );
    }
}

#[test]
fn all_key_exchanges() {
    let tls13 = rind_rustls::cipher_suite::TLS13_AES_128_GCM_SHA256;
    let suites = [
        tls13,
        #[cfg(feature = "tls12")]
        rind_rustls::cipher_suite::TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256,
    ];

    // Not supported by *ring*, and TLS 1.3 only.
    for group in [
        rind_rustls::kx_group::X25519MLKEM768,
        rind_rustls::kx_group::SECP256R1MLKEM768,
        rind_rustls::kx_group::MLKEM768,
        rind_rustls::kx_group::MLKEM1024,
    ] {
        for other in OtherProvider::NOT_RING {
            test_key_exchange(group, tls13, *other);
        }
    }

    for other in OtherProvider::OTHERS {
        for suite in suites {
            test_key_exchange(rind_rustls::kx_group::X25519, suite, *other);
            test_key_exchange(rind_rustls::kx_group::SECP256R1, suite, *other);
            test_key_exchange(rind_rustls::kx_group::SECP384R1, suite, *other);
        }
    }
}

/// Runs a handshake each way between `kx` and `other` offering only its own
/// group of the same name.
fn test_key_exchange(
    kx: &'static dyn SupportedKxGroup,
    suite: rustls::SupportedCipherSuite,
    other: OtherProvider,
) {
    let key_type = KeyType::Rsa2048;
    let provider: Arc<_> = CryptoProvider {
        cipher_suites: vec![suite],
        kx_groups: vec![kx],
        ..all_provider()
    }
    .into();
    let other: Arc<_> = CryptoProvider {
        kx_groups: vec![other.kx_group(kx.name())],
        ..Arc::unwrap_or_clone(other.into_provider())
    }
    .into();
    test_client(provider.clone(), other.clone(), key_type);
    test_server(provider, other, key_type);
}

fn test_suite(suite: rustls::SupportedCipherSuite, key_type: KeyType) {
    let provider: Arc<_> = CryptoProvider {
        cipher_suites: vec![suite],
        ..all_provider()
    }
    .into();
    for other in key_type.others() {
        test_client(provider.clone(), other.into_provider(), key_type);
        test_server(provider.clone(), other.into_provider(), key_type);
    }
}

fn test_client(provider: Arc<CryptoProvider>, other: Arc<CryptoProvider>, key_type: KeyType) {
    let server_config = server_config(other, key_type);
    let client_config = client_config(provider.clone(), key_type);

    assert!(matches!(
        exercise(client_config.clone(), server_config.clone()),
        HandshakeKind::Full | HandshakeKind::FullWithHelloRetryRequest
    ));
    println!("FULL: client with {provider:?} {key_type:?} OK");

    assert_eq!(
        exercise(client_config.clone(), server_config.clone()),
        HandshakeKind::Resumed
    );
    println!("RESUMED: client with {provider:?} {key_type:?} OK");
}

fn test_server(provider: Arc<CryptoProvider>, other: Arc<CryptoProvider>, key_type: KeyType) {
    let server_config = server_config(provider.clone(), key_type);
    let client_config = client_config(other, key_type);

    assert!(matches!(
        exercise(client_config.clone(), server_config.clone()),
        HandshakeKind::Full | HandshakeKind::FullWithHelloRetryRequest
    ));
    println!("FULL: server with {provider:?} {key_type:?} OK");

    assert_eq!(
        exercise(client_config, server_config),
        HandshakeKind::Resumed
    );
    println!("RESUMED: server with {provider:?} {key_type:?} OK");
}

fn server_config(provider: Arc<CryptoProvider>, key_type: KeyType) -> Arc<ServerConfig> {
    ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(key_type.cert_chain(), key_type.key())
        .unwrap()
        .into()
}

fn client_config(provider: Arc<CryptoProvider>, key_type: KeyType) -> Arc<ClientConfig> {
    ClientConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .unwrap()
        .with_root_certificates(key_type.ca_certs())
        .with_no_client_auth()
        .into()
}

/// Moves one `write_tls` to the peer. A short `read_tls` is not a complete
/// delivery: rustls reads once into its deframer, and the unread tail would
/// otherwise be overwritten on the next write.
macro_rules! transfer {
    ($from:expr, $to:expr, $buf:expr) => {{
        let wr = $from.write_tls(&mut &mut $buf[..]).unwrap();
        let mut off = 0;
        while off < wr {
            let n = $to.read_tls(&mut &$buf[off..wr]).unwrap();
            assert!(
                n > 0,
                "TLS peer read none of the {} bytes still queued",
                wr - off
            );
            off += n;
            // An incomplete record stays buffered. Process after each read so a
            // full deframer cannot refuse the rest of this write.
            $to.process_new_packets().unwrap();
        }
    }};
}

/// Drains both directions. A confidentiality limit of zero keeps `wants_write`
/// set, and this fails at the cap instead of spinning.
fn drain(client: &mut ClientConnection, server: &mut ServerConnection, what: &str) {
    let mut rounds = 0;
    while client.wants_write() || server.wants_write() {
        rounds += 1;
        assert!(rounds <= 64, "{what} did not finish");
        let mut buf = [0u8; 1024];
        transfer!(client, server, buf);
        transfer!(server, client, buf);
    }
}

fn exercise(client_config: Arc<ClientConfig>, server_config: Arc<ServerConfig>) -> HandshakeKind {
    let mut client = ClientConnection::new(client_config, "localhost".try_into().unwrap()).unwrap();
    let mut server = ServerConnection::new(server_config).unwrap();

    // A confidentiality limit of zero never leaves the handshake: each record
    // asks for a key update. Shuttle until both sides have finished and neither
    // still wants to write, so a one-sided stall stays inside the cap. One
    // 1024-byte write cannot carry an RSA-4096 chain plus an ML-KEM share; 64
    // rounds is past that flight and still rejects a handshake that never goes idle.
    let mut rounds = 0;
    while client.is_handshaking()
        || server.is_handshaking()
        || client.wants_write()
        || server.wants_write()
    {
        rounds += 1;
        assert!(rounds <= 64, "handshake did not finish");
        let mut buf = [0u8; 1024];
        transfer!(client, server, buf);
        transfer!(server, client, buf);
    }

    client.writer().write_all(b"hello world").unwrap();
    client.send_close_notify();
    drain(&mut client, &mut server, "application exchange");

    let mut out = vec![];
    server.reader().read_to_end(&mut out).unwrap();
    assert_eq!(out, b"hello world");

    server.writer().write_all(b"goodbye").unwrap();
    drain(&mut client, &mut server, "server reply");
    let mut got = Vec::new();
    while got.len() < b"goodbye".len() {
        let mut buf = [0u8; 16];
        // `WouldBlock` is what a reply that never arrives looks like. `unwrap`
        // would panic with that error and hide the assertion below.
        let n = client
            .reader()
            .read(&mut buf)
            .expect("client read none of the server reply");
        assert!(n > 0, "client read none of the server reply");
        got.extend_from_slice(&buf[..n]);
    }
    assert_eq!(got, b"goodbye");

    server.handshake_kind().unwrap()
}

fn test_keys_match(provider: &CryptoProvider, key_type: KeyType) {
    CertifiedKey::from_der(key_type.cert_chain(), key_type.key(), provider)
        .unwrap()
        .keys_match()
        .unwrap();
}

#[derive(Clone, Copy, Debug)]
enum KeyType {
    Rsa2048,
    Rsa3072,
    Rsa4096,
    EcdsaP256,
    EcdsaP384,
    EcdsaP521,
    Ed25519,
    MlDsa44,
    MlDsa65,
    MlDsa87,
}

impl KeyType {
    const ALL: &[Self] = &[
        Self::Rsa2048,
        Self::Rsa3072,
        Self::Rsa4096,
        Self::EcdsaP256,
        Self::EcdsaP384,
        Self::EcdsaP521,
        Self::Ed25519,
        Self::MlDsa44,
        Self::MlDsa65,
        Self::MlDsa87,
    ];
    #[cfg(feature = "tls12")]
    const RSA: &[Self] = &[Self::Rsa2048, Self::Rsa3072, Self::Rsa4096];
    // TLS 1.2's ECDHE_ECDSA suites also carry Ed25519 (RFC 8422).
    #[cfg(feature = "tls12")]
    const ECDSA: &[Self] = &[
        Self::EcdsaP256,
        Self::EcdsaP384,
        Self::EcdsaP521,
        Self::Ed25519,
    ];

    /// The providers that can sign and verify with this key: *ring* has no
    /// P-521 or ML-DSA.
    fn others(self) -> &'static [OtherProvider] {
        match self {
            Self::EcdsaP521 | Self::MlDsa44 | Self::MlDsa65 | Self::MlDsa87 => {
                OtherProvider::NOT_RING
            }
            _ => OtherProvider::OTHERS,
        }
    }

    /// This key's `ca.cert`, `end.fullchain`, and `end.key`, compiled in,
    /// since the browser's target has no file system.
    fn files(self) -> [&'static [u8]; 3] {
        macro_rules! files {
            ($slug:literal) => {
                [
                    include_bytes!(concat!("keys/", $slug, "/ca.cert")),
                    include_bytes!(concat!("keys/", $slug, "/end.fullchain")),
                    include_bytes!(concat!("keys/", $slug, "/end.key")),
                ]
            };
        }
        match self {
            Self::Rsa2048 => files!("rsa-2048"),
            Self::Rsa3072 => files!("rsa-3072"),
            Self::Rsa4096 => files!("rsa-4096"),
            Self::EcdsaP256 => files!("ecdsa-p256"),
            Self::EcdsaP384 => files!("ecdsa-p384"),
            Self::EcdsaP521 => files!("ecdsa-p521"),
            Self::Ed25519 => files!("ed25519"),
            Self::MlDsa44 => files!("ml-dsa-44"),
            Self::MlDsa65 => files!("ml-dsa-65"),
            Self::MlDsa87 => files!("ml-dsa-87"),
        }
    }

    fn cert_chain(self) -> Vec<CertificateDer<'static>> {
        CertificateDer::pem_slice_iter(self.files()[1])
            .collect::<Result<Vec<_>, _>>()
            .unwrap()
    }

    fn key(self) -> PrivateKeyDer<'static> {
        PrivateKeyDer::from_pem_slice(self.files()[2]).unwrap()
    }

    fn ca_certs(self) -> Arc<RootCertStore> {
        let mut roots = RootCertStore::empty();
        roots
            .add(CertificateDer::from_pem_slice(self.files()[0]).unwrap())
            .unwrap();
        roots.into()
    }
}

#[derive(Copy, Clone, Debug)]
enum OtherProvider {
    #[cfg(not(target_family = "wasm"))]
    BaselineRing,
    #[cfg(not(target_family = "wasm"))]
    BaselineAwsLcRs,
    SelfTest,
}

impl OtherProvider {
    fn into_provider(self) -> Arc<CryptoProvider> {
        match self {
            #[cfg(not(target_family = "wasm"))]
            Self::BaselineRing => ring::default_provider().into(),
            #[cfg(not(target_family = "wasm"))]
            Self::BaselineAwsLcRs => aws_lc_rs_provider::default_provider().into(),
            Self::SelfTest => all_provider().into(),
        }
    }

    #[cfg(not(target_family = "wasm"))]
    const OTHERS: &[Self] = &[Self::BaselineRing, Self::BaselineAwsLcRs];
    /// Those with P-521, ML-KEM, and ML-DSA, which *ring* lacks.
    #[cfg(not(target_family = "wasm"))]
    const NOT_RING: &[Self] = &[Self::BaselineAwsLcRs, Self::SelfTest];

    // rustls's own providers build for neither wasm target, so there rind
    // runs against itself.
    #[cfg(target_family = "wasm")]
    const OTHERS: &[Self] = &[Self::SelfTest];
    #[cfg(target_family = "wasm")]
    const NOT_RING: &[Self] = Self::OTHERS;

    /// This provider's own key exchange group named `name`.
    fn kx_group(self, name: NamedGroup) -> &'static dyn SupportedKxGroup {
        let all = match self {
            #[cfg(not(target_family = "wasm"))]
            Self::BaselineRing => ring::ALL_KX_GROUPS,
            #[cfg(not(target_family = "wasm"))]
            Self::BaselineAwsLcRs => aws_lc_rs_provider::ALL_KX_GROUPS,
            Self::SelfTest => rind_rustls::ALL_KX_GROUPS,
        };
        *all.iter().find(|group| group.name() == name).unwrap()
    }
}
