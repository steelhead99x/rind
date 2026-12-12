//! QUIC handshakes between rind and other providers, checking that each side's
//! packet and header protection keys open what the other side seals.

use std::sync::Arc;

use rustls::crypto::CryptoProvider;
#[cfg(not(target_family = "wasm"))]
use rustls::crypto::aws_lc_rs;
use rustls::pki_types::pem::PemObject;
use rustls::pki_types::{CertificateDer, PrivateKeyDer};
use rustls::quic::{self, Connection, DirectionalKeys, KeyChange, PacketKey, Space, Version};
use rustls::{CipherSuite, ClientConfig, RootCertStore, ServerConfig, Side, SupportedCipherSuite};
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use wasm_bindgen_test::wasm_bindgen_test as test;

/// The providers rind runs against.
#[cfg(not(target_family = "wasm"))]
fn others() -> [CryptoProvider; 2] {
    [aws_lc_rs::default_provider(), super::ring_provider()]
}

/// rustls's own providers build for neither wasm target, so there rind runs
/// against itself.
#[cfg(target_family = "wasm")]
fn others() -> [CryptoProvider; 1] {
    [rind_rustls::default_provider()]
}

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
fn initial_keys() {
    // Initial keys always use AES-128-GCM, derived from the client's first destination CID.
    let dcid = b"initial dcid";
    let rind = rind_rustls::default_provider();
    for other in others() {
        check_keys(
            &initial(&rind, dcid, Side::Client),
            &initial(&other, dcid, Side::Server),
        );
        check_keys(
            &initial(&other, dcid, Side::Client),
            &initial(&rind, dcid, Side::Server),
        );
    }
}

#[test]
fn all_suites() {
    for suite in [
        rind_rustls::cipher_suite::TLS13_AES_128_GCM_SHA256,
        rind_rustls::cipher_suite::TLS13_AES_256_GCM_SHA384,
        rind_rustls::cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
    ] {
        for other in others() {
            handshake(suite, all_provider(), other.clone(), Side::Client);
            handshake(suite, other, all_provider(), Side::Server);
        }
    }
}

/// Multipath QUIC's per-path packet protection seals the same bytes as the
/// other providers' for each path ID and packet number, and each side opens
/// what the other sealed.
#[test]
fn per_path_packets() {
    const PATH_IDS: [u32; 5] = [0, 1, 2, 0xaead, u32::MAX];
    const PACKET_NUMBERS: [u64; 4] = [0, 1, 12345, (1 << 62) - 1];
    let (header, payload) = (b"header", b"multipath payload");

    for suite in rind_rustls::ALL_CIPHER_SUITES {
        let Some(ours) = suite.tls13() else {
            continue;
        };
        // Under `fips` the module seals the AES-GCM suites, and only path 0.
        let only_path_0 = ours.quic.unwrap().fips();
        for other in others() {
            let theirs = other
                .cipher_suites
                .iter()
                .find(|theirs| theirs.suite() == suite.suite())
                .and_then(SupportedCipherSuite::tls13)
                .unwrap();
            for path_id in PATH_IDS {
                for packet_number in PACKET_NUMBERS {
                    let context = format!("{:?} path {path_id} pn {packet_number}", suite.suite());
                    // A fresh key each time, since the module refuses a
                    // packet number below one it sealed.
                    let key = |suite: &'static rustls::Tls13CipherSuite| {
                        let keys = quic::Keys::initial(
                            Version::V1,
                            suite,
                            suite.quic.unwrap(),
                            b"per-path dcid",
                            Side::Client,
                        );
                        keys.local.packet
                    };
                    let (here, there) = (key(ours), key(theirs));

                    let mut expected = payload.to_vec();
                    let tag = there
                        .encrypt_in_place_for_path(path_id, packet_number, header, &mut expected)
                        .unwrap();
                    expected.extend_from_slice(tag.as_ref());
                    if path_id == 0 {
                        // Path 0's nonce is the single-path one.
                        let mut single = payload.to_vec();
                        let tag = there
                            .encrypt_in_place(packet_number, header, &mut single)
                            .unwrap();
                        single.extend_from_slice(tag.as_ref());
                        assert_eq!(single, expected, "{context}");
                    }

                    let mut sealed = payload.to_vec();
                    match here.encrypt_in_place_for_path(
                        path_id,
                        packet_number,
                        header,
                        &mut sealed,
                    ) {
                        Ok(tag) => {
                            sealed.extend_from_slice(tag.as_ref());
                            assert_eq!(sealed, expected, "{context}");
                            let plain = there
                                .decrypt_in_place_for_path(
                                    path_id,
                                    packet_number,
                                    header,
                                    &mut sealed,
                                )
                                .unwrap();
                            assert_eq!(plain, payload, "{context}");
                        }
                        Err(error) => {
                            assert!(only_path_0 && path_id != 0, "{context}: {error:?}");
                            assert_eq!(error, rustls::Error::EncryptError, "{context}");
                        }
                    }

                    let open = |path_id, packet_number| {
                        let mut sealed = expected.clone();
                        let plain = here.decrypt_in_place_for_path(
                            path_id,
                            packet_number,
                            header,
                            &mut sealed,
                        );
                        plain.map(<[u8]>::to_vec)
                    };
                    assert_eq!(open(path_id, packet_number).unwrap(), payload, "{context}");
                    assert!(open(path_id ^ 1, packet_number).is_err(), "{context}");
                    assert!(open(path_id, packet_number ^ 1).is_err(), "{context}");
                }
            }
        }
    }
}

fn handshake(
    suite: SupportedCipherSuite,
    mut client_provider: CryptoProvider,
    server_provider: CryptoProvider,
    rind: Side,
) {
    // Both peers need AES-128-GCM for Initial packets. Negotiate the suite
    // under test by preferring the client's own implementation of it.
    client_provider
        .cipher_suites
        .sort_by_key(|candidate| candidate.suite() != suite.suite());
    println!("{:?}: client {client_provider:?}", suite.suite());

    let mut client = Connection::Client(
        quic::ClientConnection::new(
            client_config(client_provider.into()),
            Version::V1,
            "localhost".try_into().unwrap(),
            b"client params".to_vec(),
        )
        .unwrap(),
    );
    let mut server = Connection::Server(
        quic::ServerConnection::new(
            server_config(server_provider.into()),
            Version::V1,
            b"server params".to_vec(),
        )
        .unwrap(),
    );

    assert!(step(&mut client, &mut server, Space::Initial).is_none());
    let server_hs = step(&mut server, &mut client, Space::Initial).unwrap_or_else(|| {
        // A ring server requests P-384 when the client sent only hybrid
        // and X25519 shares. TLS 1.3 permits one HelloRetryRequest.
        assert!(step(&mut client, &mut server, Space::Initial).is_none());
        step(&mut server, &mut client, Space::Initial).unwrap()
    });
    let client_hs = step(&mut client, &mut server, Space::Initial).unwrap();
    let (KeyChange::Handshake { keys: server_hs }, KeyChange::Handshake { keys: client_hs }) =
        (server_hs, client_hs)
    else {
        panic!("expected handshake keys");
    };
    check_keys(&client_hs, &server_hs);

    let server_1rtt = step(&mut server, &mut client, Space::Handshake).unwrap();
    let client_1rtt = step(&mut client, &mut server, Space::Handshake).unwrap();
    assert!(!client.is_handshaking() && !server.is_handshaking());
    assert_eq!(client.negotiated_cipher_suite(), Some(suite));
    assert_eq!(server.negotiated_cipher_suite(), Some(suite));
    assert_eq!(
        server.quic_transport_parameters(),
        Some(&b"client params"[..])
    );
    assert_eq!(
        client.quic_transport_parameters(),
        Some(&b"server params"[..])
    );

    let (
        KeyChange::OneRtt {
            keys: server_1rtt,
            next: mut server_next,
        },
        KeyChange::OneRtt {
            keys: client_1rtt,
            next: mut client_next,
        },
    ) = (server_1rtt, client_1rtt)
    else {
        panic!("expected 1-RTT keys");
    };
    check_keys(&client_1rtt, &server_1rtt);

    // Key updates derive new packet keys but keep the header protection keys.
    for _ in 0..2 {
        let client_next = client_next.next_packet_keys();
        let server_next = server_next.next_packet_keys();
        seal_open(&*client_next.local, &*server_next.remote);
        seal_open(&*server_next.local, &*client_next.remote);
    }

    // Multipath nonces (draft-ietf-quic-multipath-11), which noq uses for every packet.
    // Under `fips` rind seals the AES-GCM suites in the module, on path 0 only.
    let module =
        cfg!(feature = "fips") && suite.suite() != CipherSuite::TLS13_CHACHA20_POLY1305_SHA256;
    seal_open_for_path(
        &*client_1rtt.local.packet,
        &*server_1rtt.remote.packet,
        module && rind == Side::Client,
    );
    seal_open_for_path(
        &*server_1rtt.local.packet,
        &*client_1rtt.remote.packet,
        module && rind == Side::Server,
    );
}

/// Drives `send` until it changes keys or runs dry, and feeds its output to `recv`.
fn step(send: &mut Connection, recv: &mut Connection, space: Space) -> Option<KeyChange> {
    let mut buf = Vec::new();
    let change = loop {
        let prev = buf.len();
        if let Some(change) = send.write_hs(&mut buf) {
            break Some(change);
        }
        if prev == buf.len() {
            break None;
        }
    };
    recv.read_hs_in_space(&buf, space).unwrap();
    assert_eq!(recv.alert(), None);
    change
}

fn initial(provider: &CryptoProvider, dcid: &[u8], side: Side) -> quic::Keys {
    let suite = provider
        .cipher_suites
        .iter()
        .find(|suite| suite.suite() == CipherSuite::TLS13_AES_128_GCM_SHA256)
        .and_then(SupportedCipherSuite::tls13)
        .unwrap();
    suite.quic_suite().unwrap().keys(dcid, side, Version::V1)
}

fn check_keys(client: &quic::Keys, server: &quic::Keys) {
    protect_unprotect(&client.local, &server.remote);
    protect_unprotect(&server.local, &client.remote);
}

/// Seals and header-protects a short-header packet, then removes both on the other side.
fn protect_unprotect(send: &DirectionalKeys, recv: &DirectionalKeys) {
    const PN: u64 = 0x1234_5678;
    // Short header, 4-byte packet number, then the packet number itself.
    let header = [0x43, 0xde, 0xad, 0xbe, 0xef, 0x12, 0x34, 0x56, 0x78];
    let pn_offset = header.len() - 4;
    let payload = b"a payload long enough to sample";

    let mut packet = [&header[..], &payload[..]].concat();
    let (head, body) = packet.split_at_mut(header.len());
    let tag = send.packet.encrypt_in_place(PN, head, body).unwrap();
    packet.extend_from_slice(tag.as_ref());

    let (head, rest) = packet.split_at_mut(pn_offset + 4);
    let sample = &rest[..send.header.sample_len()];
    let (first, pn) = head.split_first_mut().unwrap();
    send.header
        .encrypt_in_place(sample, first, &mut pn[pn_offset - 1..])
        .unwrap();
    assert_ne!(&packet[..header.len()], &header[..]);

    let (head, rest) = packet.split_at_mut(pn_offset + 4);
    let sample = &rest[..recv.header.sample_len()];
    let (first, pn) = head.split_first_mut().unwrap();
    recv.header
        .decrypt_in_place(sample, first, &mut pn[pn_offset - 1..])
        .unwrap();
    let (head, body) = packet.split_at_mut(header.len());
    assert_eq!(head, &header[..]);
    assert_eq!(
        recv.packet.decrypt_in_place(PN, head, body).unwrap(),
        payload
    );
}

fn seal_open(send: &dyn PacketKey, recv: &dyn PacketKey) {
    let mut packet = b"after a key update".to_vec();
    let tag = send.encrypt_in_place(9, b"header", &mut packet).unwrap();
    packet.extend_from_slice(tag.as_ref());
    let plain = recv.decrypt_in_place(9, b"header", &mut packet).unwrap();
    assert_eq!(plain, b"after a key update");
}

/// Seals on paths and opens on the peer. `module_sends` marks a sender that
/// seals in rind-fips's module, which seals on path 0 only.
fn seal_open_for_path(send: &dyn PacketKey, recv: &dyn PacketKey, module_sends: bool) {
    if module_sends {
        // Above the packet number `check_keys` sealed under this key, as the
        // module refuses one at or below it.
        const PN: u64 = 0x1234_5679;
        let mut packet = b"on a path".to_vec();
        assert!(
            send.encrypt_in_place_for_path(1, PN, b"header", &mut packet)
                .is_err()
        );
        let tag = send
            .encrypt_in_place_for_path(0, PN, b"header", &mut packet)
            .unwrap();
        packet.extend_from_slice(tag.as_ref());
        let plain = recv
            .decrypt_in_place_for_path(0, PN, b"header", &mut packet)
            .unwrap();
        assert_eq!(plain, b"on a path");
        return;
    }
    for path_id in [0, 1, 7] {
        let mut packet = b"on a path".to_vec();
        let tag = send
            .encrypt_in_place_for_path(path_id, 9, b"header", &mut packet)
            .unwrap();
        packet.extend_from_slice(tag.as_ref());

        // Path id 0 is the single-path nonce. A nonzero id is not.
        let mut single = b"on a path".to_vec();
        let single_tag = send.encrypt_in_place(9, b"header", &mut single).unwrap();
        single.extend_from_slice(single_tag.as_ref());
        assert_eq!(packet == single, path_id == 0);

        let mut wrong = packet.clone();
        assert!(
            recv.decrypt_in_place_for_path(path_id + 1, 9, b"header", &mut wrong)
                .is_err()
        );
        let plain = recv
            .decrypt_in_place_for_path(path_id, 9, b"header", &mut packet)
            .unwrap();
        assert_eq!(plain, b"on a path");
    }
}

fn server_config(provider: Arc<CryptoProvider>) -> Arc<ServerConfig> {
    // Compiled in, since the browser's target has no file system.
    let cert_chain =
        CertificateDer::pem_slice_iter(include_bytes!("../keys/ecdsa-p256/end.fullchain"))
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
    let key = PrivateKeyDer::from_pem_slice(include_bytes!("../keys/ecdsa-p256/end.key")).unwrap();
    ServerConfig::builder_with_provider(provider)
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_no_client_auth()
        .with_single_cert(cert_chain, key)
        .unwrap()
        .into()
}

fn client_config(provider: Arc<CryptoProvider>) -> Arc<ClientConfig> {
    let mut roots = RootCertStore::empty();
    roots
        .add(CertificateDer::from_pem_slice(include_bytes!("../keys/ecdsa-p256/ca.cert")).unwrap())
        .unwrap();
    ClientConfig::builder_with_provider(provider)
        .with_protocol_versions(&[&rustls::version::TLS13])
        .unwrap()
        .with_root_certificates(roots)
        .with_no_client_auth()
        .into()
}
