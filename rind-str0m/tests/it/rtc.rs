//! A str0m session between a peer on rind and a peer on aws-lc-rs: STUN
//! MESSAGE-INTEGRITY, the DTLS handshake and fingerprint check, then SRTP and
//! SRTCP in both directions.

use std::net::{Ipv4Addr, SocketAddr};
use std::sync::Arc;
use std::time::{Duration, Instant};

use str0m::crypto::CryptoProvider;
use str0m::crypto::dtls::{DtlsInstance, DtlsOutput, DtlsVersion};
use str0m::format::Codec;
use str0m::media::{MediaKind, Mid};
use str0m::net::{Protocol, Receive};
use str0m::rtp::{RawPacket, RtpWrite, Ssrc};
use str0m::{Candidate, Event, Input, Output, Rtc};

struct Peer {
    rtc: Rtc,
    addr: SocketAddr,
    timeout: Instant,
    connected: bool,
    rtp: Vec<Vec<u8>>,
    rtcp: usize,
}

impl Peer {
    fn new(provider: CryptoProvider, version: DtlsVersion, port: u16, now: Instant) -> Self {
        let rtc = Rtc::builder()
            .set_crypto_provider(Arc::new(provider))
            .set_dtls_version(version)
            .set_rtp_mode(true)
            .enable_raw_packets(true)
            .build(now);
        Self {
            rtc,
            addr: (Ipv4Addr::LOCALHOST, port).into(),
            timeout: now,
            connected: false,
            rtp: Vec::new(),
            rtcp: 0,
        }
    }

    /// Runs until the next timeout, queueing the datagrams it sends.
    fn poll(&mut self, sent: &mut Vec<Datagram>) {
        loop {
            match self.rtc.poll_output().unwrap() {
                Output::Timeout(at) => {
                    self.timeout = at;
                    return;
                }
                Output::Transmit(t) => sent.push((t.source, t.destination, t.contents.to_vec())),
                Output::Event(Event::Connected) => self.connected = true,
                Output::Event(Event::RtpPacket(p)) => self.rtp.push(p.payload.to_vec()),
                Output::Event(Event::RawPacket(p)) => {
                    if let RawPacket::RtcpRx(_) = *p {
                        self.rtcp += 1;
                    }
                }
                Output::Event(_) => {}
            }
        }
    }
}

type Datagram = (SocketAddr, SocketAddr, Vec<u8>);

/// Delivers `datagrams` to `to`, queueing its replies.
fn deliver(to: &mut Peer, datagrams: Vec<Datagram>, now: Instant, replies: &mut Vec<Datagram>) {
    for (source, destination, contents) in datagrams {
        let receive = Receive {
            proto: Protocol::Udp,
            source,
            destination,
            contents: contents.as_slice().try_into().unwrap(),
        };
        to.rtc.handle_input(Input::Receive(now, receive)).unwrap();
        to.poll(replies);
    }
}

/// Fires both peers' timers at `now` and exchanges datagrams until both go quiet,
/// then advances `now` to the next timer.
fn step(a: &mut Peer, b: &mut Peer, now: &mut Instant) {
    let (mut from_a, mut from_b) = (Vec::new(), Vec::new());
    a.rtc.handle_input(Input::Timeout(*now)).unwrap();
    a.poll(&mut from_a);
    b.rtc.handle_input(Input::Timeout(*now)).unwrap();
    b.poll(&mut from_b);
    while !from_a.is_empty() || !from_b.is_empty() {
        deliver(b, std::mem::take(&mut from_a), *now, &mut from_b);
        deliver(a, std::mem::take(&mut from_b), *now, &mut from_a);
    }
    *now = (*now + Duration::from_millis(1)).max(a.timeout.min(b.timeout));
}

/// Steps simulated time until `done`, failing after a simulated minute.
fn run(a: &mut Peer, b: &mut Peer, now: &mut Instant, done: impl Fn(&Peer, &Peer) -> bool) {
    let deadline = *now + Duration::from_secs(60);
    while !done(a, b) {
        assert!(*now < deadline, "timed out");
        step(a, b, now);
    }
}

fn connect(rind_active: bool, version: DtlsVersion) {
    let mut now = Instant::now();
    let mut a = Peer::new(rind_str0m::default_provider(), version, 1000, now);
    let mut b = Peer::new(str0m_aws_lc_rs::default_provider(), version, 2000, now);

    let ca = Candidate::host(a.addr, "udp").unwrap();
    let cb = Candidate::host(b.addr, "udp").unwrap();
    let (fa, fb) = (
        a.rtc.direct_api().local_dtls_fingerprint().clone(),
        b.rtc.direct_api().local_dtls_fingerprint().clone(),
    );
    let (ia, ib) = (
        a.rtc.direct_api().local_ice_credentials(),
        b.rtc.direct_api().local_ice_credentials(),
    );
    for (peer, local, remote, finger, creds, controlling) in [
        (&mut a, ca.clone(), cb.clone(), fb, ib, true),
        (&mut b, cb, ca, fa, ia, false),
    ] {
        peer.rtc.add_local_candidate(local);
        peer.rtc.add_remote_candidate(remote);
        let mut api = peer.rtc.direct_api();
        api.set_remote_fingerprint(finger);
        api.set_remote_ice_credentials(creds);
        api.set_ice_controlling(controlling);
        api.start_dtls(controlling == rind_active).unwrap();
    }

    run(&mut a, &mut b, &mut now, |a, b| a.connected && b.connected);

    // Each peer sends a stream the other expects.
    let mid: Mid = "a".into();
    for (peer, tx, rx) in [(&mut a, 1, 2), (&mut b, 2, 1)] {
        let mut api = peer.rtc.direct_api();
        api.declare_media(mid, MediaKind::Audio);
        api.declare_stream_tx(Ssrc::from(tx), None, mid, None);
        api.expect_stream_rx(Ssrc::from(rx), None, mid, None);
    }

    let payloads: Vec<Vec<u8>> = (0..20u8).map(|i| vec![i; 10 + 37 * i as usize]).collect();
    for (i, payload) in payloads.iter().enumerate() {
        for (peer, ssrc) in [(&mut a, 1), (&mut b, 2)] {
            let pt = peer
                .rtc
                .codec_config()
                .find(|p| p.spec().codec == Codec::Opus)
                .unwrap()
                .pt();
            let write = RtpWrite::new(pt, (i as u64).into(), 960 * i as u32, now, payload.clone());
            peer.rtc
                .direct_api()
                .stream_tx(&Ssrc::from(ssrc))
                .unwrap()
                .write_rtp(write);
        }
        step(&mut a, &mut b, &mut now);
    }

    run(&mut a, &mut b, &mut now, |a, b| {
        a.rtp.len() == payloads.len() && b.rtp.len() == payloads.len() && a.rtcp > 0 && b.rtcp > 0
    });
    assert_eq!(a.rtp, payloads);
    assert_eq!(b.rtp, payloads);
}

#[test]
fn dtls12_rind_client() {
    connect(true, DtlsVersion::Dtls12);
}

#[test]
fn dtls12_rind_server() {
    connect(false, DtlsVersion::Dtls12);
}

#[test]
fn dtls13_rind_client() {
    connect(true, DtlsVersion::Dtls13);
}

#[test]
fn dtls13_rind_server() {
    connect(false, DtlsVersion::Dtls13);
}

/// DTLS uses a P-256 key and advertises the certificate's SHA-256 fingerprint.
#[test]
fn generated_certificate() {
    let provider = rind_str0m::default_provider();
    let cert = provider.dtls_provider.generate_certificate().unwrap();
    let again = provider.dtls_provider.generate_certificate().unwrap();
    assert_ne!(cert.certificate, again.certificate);
    assert!(matches!(
        rind::KeyPair::from_pkcs8(&cert.private_key),
        Ok(rind::KeyPair::EcdsaP256(_))
    ));

    let mut rtc = Rtc::builder()
        .set_crypto_provider(Arc::new(provider))
        .set_dtls_cert(cert.clone())
        .build(Instant::now());
    let fingerprint = rtc.direct_api().local_dtls_fingerprint().clone();
    assert_eq!(fingerprint.hash_func, "sha-256");
    assert_eq!(
        fingerprint.bytes,
        str0m_aws_lc_rs::default_provider()
            .sha256_provider
            .sha256(&cert.certificate)
    );
}

/// The provider handed to callers building their own dimpl config builds one,
/// as the one DTLS runs on does.
#[test]
fn dimpl_provider_builds_a_config() {
    let provider = rind_str0m::dimpl_crypto_provider();
    assert!(
        dimpl::Config::builder()
            .with_crypto_provider(provider)
            .build()
            .is_ok()
    );
}

/// A caller's certificate, key, or MTU that dimpl cannot use is an error, not
/// a panic.
#[test]
fn unusable_certificate_is_an_error() {
    let provider = rind_str0m::default_provider();
    let dtls = provider.dtls_provider;
    let cert = dtls.generate_certificate().unwrap();

    let mut empty = cert.clone();
    empty.certificate.clear();
    let mut truncated = cert.clone();
    truncated.private_key.truncate(cert.private_key.len() / 2);
    let mut no_key = cert.clone();
    no_key.private_key.clear();

    for bad in [empty, truncated, no_key] {
        for version in [DtlsVersion::Dtls12, DtlsVersion::Dtls13, DtlsVersion::Auto] {
            assert!(dtls.new_dtls(&bad, Instant::now(), version, None).is_err());
        }
    }
    // dimpl's minimum MTU is 64 bytes.
    assert!(
        dtls.new_dtls(&cert, Instant::now(), DtlsVersion::Auto, Some(63))
            .is_err()
    );
    assert!(
        dtls.new_dtls(&cert, Instant::now(), DtlsVersion::Auto, None)
            .is_ok()
    );
}

/// A fresh connection reports dimpl's state through str0m's trait. This stays
/// out of the crate's unit tests: `admin/ctgrind` runs those under valgrind,
/// and building a dimpl config runs dimpl's own key-exchange self-test, which
/// compares the two throwaway shared secrets with `!=`.
#[test]
fn fresh_connection_reports_dimpl_state() {
    let dtls = rind_str0m::default_provider().dtls_provider;
    let cert = dtls.generate_certificate().unwrap();
    let mut dtls12 = dtls
        .new_dtls(&cert, Instant::now(), DtlsVersion::Dtls12, None)
        .unwrap();
    assert!(!dtls12.is_active());
    assert_eq!(format!("{:?}", dtls12.protocol_version()), "Some(DTLS1_2)");
    let dtls13 = dtls
        .new_dtls(&cert, Instant::now(), DtlsVersion::Dtls13, None)
        .unwrap();
    assert_eq!(format!("{:?}", dtls13.protocol_version()), "Some(DTLS1_3)");
    // str0m requires `Debug`, which names the connection and nothing else.
    assert_eq!(format!("{dtls13:?}"), "Dtls { .. }");
    assert!(!dtls12.is_closing());
    assert!(!dtls12.is_closed());
    dtls12.set_active(true);
    assert!(dtls12.is_active());
    assert_eq!(dtls12.send_application_data(&[0x11; 8]).unwrap(), 8);
    dtls12.close().unwrap();
    assert!(!dtls12.is_closing());
    assert!(dtls12.is_closed());
}

#[derive(Default)]
struct DtlsEvents {
    connected: bool,
    close_notify: bool,
    packets: usize,
    timeout: Option<Instant>,
}

fn transfer_dtls(from: &mut dyn DtlsInstance, to: &mut dyn DtlsInstance) -> DtlsEvents {
    let mut events = DtlsEvents::default();
    // dimpl's default MTU is 1150. A short buffer is a retry, not a failure:
    // `BufferTooSmall` keeps the packet queued until the buffer fits it.
    let mut buffer = vec![0u8; 2048];
    // One poll cycle ends with Timeout. A cycle that never does would spin
    // under the caller's one-minute deadline, which is only checked between
    // transfers.
    for _ in 0..64 {
        match from.poll_output(&mut buffer) {
            DtlsOutput::Packet(packet) => {
                to.handle_packet(packet).unwrap();
                events.packets += 1;
            }
            DtlsOutput::BufferTooSmall { needed } => {
                assert!(
                    needed > buffer.len() && needed <= 65_536,
                    "DTLS output asked for {needed} bytes after a {}-byte buffer",
                    buffer.len()
                );
                buffer.resize(needed, 0);
            }
            DtlsOutput::Connected => events.connected = true,
            DtlsOutput::CloseNotify => events.close_notify = true,
            DtlsOutput::PeerCert(_) | DtlsOutput::KeyingMaterial(_, _) => {}
            // These handshakes send no application data. Swallowing a record
            // here would let the close assertions pass without seeing it.
            DtlsOutput::ApplicationData(data) => {
                panic!(
                    "application data during handshake or close: {} bytes",
                    data.len()
                );
            }
            DtlsOutput::Timeout(at) => {
                events.timeout = Some(at);
                return events;
            }
            other => panic!("unexpected DTLS output: {other:?}"),
        }
    }
    panic!("DTLS poll did not reach Timeout");
}

/// Graceful close must be visible while close_notify still needs polling,
/// through the same provider trait str0m uses for an established connection.
#[test]
fn established_connection_reports_graceful_close() {
    for version in [DtlsVersion::Dtls12, DtlsVersion::Dtls13] {
        for rind_active in [false, true] {
            let mut now = Instant::now();
            let rind = rind_str0m::default_provider().dtls_provider;
            let aws = str0m_aws_lc_rs::default_provider().dtls_provider;
            let mut a = rind
                .new_dtls(&rind.generate_certificate().unwrap(), now, version, None)
                .unwrap();
            let mut b = aws
                .new_dtls(&aws.generate_certificate().unwrap(), now, version, None)
                .unwrap();
            a.set_active(rind_active);
            b.set_active(!rind_active);
            let mut connected = [false; 2];
            // dimpl's first flight retransmit is one second. Follow the Timeout
            // it returns, and fail once simulated time passes a minute.
            let deadline = now + Duration::from_secs(60);
            loop {
                assert!(
                    now < deadline,
                    "{version:?} handshake timed out, rind active={rind_active}"
                );
                a.handle_timeout(now).unwrap();
                b.handle_timeout(now).unwrap();
                // Deliver at one instant until neither side sends, so a flight
                // queued in reply goes out before time advances. The timeouts
                // that count are the ones from that quiet round.
                let mut timeouts = [None; 2];
                for round in 0.. {
                    assert!(round < 64, "{version:?} handshake did not settle");
                    let from_a = transfer_dtls(&mut *a, &mut *b);
                    let from_b = transfer_dtls(&mut *b, &mut *a);
                    connected[0] |= from_a.connected;
                    connected[1] |= from_b.connected;
                    timeouts = [from_a.timeout, from_b.timeout];
                    if from_a.packets + from_b.packets == 0 {
                        break;
                    }
                }
                if connected == [true; 2] {
                    break;
                }
                let next =
                    timeouts.into_iter().flatten().min().unwrap_or_else(|| {
                        panic!("{version:?} handshake stalled without a timeout")
                    });
                // A timeout that is not strictly later still advances, as `step` does,
                // so a stuck instant cannot spin.
                now = (now + Duration::from_millis(1)).max(next);
            }
            assert_eq!(
                connected, [true; 2],
                "{version:?}, rind active={rind_active}"
            );
            assert!(!a.is_closing());
            assert!(!a.is_closed());
            a.close().unwrap();
            assert!(a.is_closing(), "{version:?}, rind active={rind_active}");
            assert!(!a.is_closed());
            assert!(transfer_dtls(&mut *a, &mut *b).packets > 0);
            assert!(transfer_dtls(&mut *b, &mut *a).close_notify);
            b.close().unwrap();
            transfer_dtls(&mut *b, &mut *a);
            transfer_dtls(&mut *a, &mut *b);
            assert!(a.is_closed());
            assert!(!a.is_closing());
            assert!(b.is_closed());
        }
    }
}

/// The generated serial stays a positive INTEGER, and the certificate is valid
/// for exactly 365 days. Branching on a serial from `rind::rand` stays here,
/// out of the crate's unit tests, because `admin/ctgrind adapters` runs those
/// under valgrind.
#[test]
fn certificate_serial_stays_positive_and_the_span_is_a_year() {
    let dtls = rind_str0m::default_provider().dtls_provider;
    let cert = dtls.generate_certificate().unwrap();
    let (rest, cert) = x509_parser::parse_x509_certificate(&cert.certificate).unwrap();
    assert!(rest.is_empty());
    // The INTEGER's content octets: a set top bit is negative, and all zeros is
    // zero, neither of which RFC 5280 allows.
    let serial = cert.tbs_certificate.raw_serial();
    assert!(!serial.is_empty() && serial.len() <= 20, "{serial:?}");
    assert_eq!(serial[0] & 0x80, 0, "{serial:?}");
    assert!(serial.iter().any(|&byte| byte != 0), "{serial:?}");
    let validity = cert.validity();
    assert_eq!(
        validity.not_after.to_datetime() - validity.not_before.to_datetime(),
        time::Duration::days(365),
    );
}
