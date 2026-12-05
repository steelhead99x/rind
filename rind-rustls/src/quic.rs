use alloc::boxed::Box;
#[cfg(feature = "fips")]
use std::sync::Mutex;

use rind::aead::{self, quic::SAMPLE_LEN};
#[cfg(feature = "fips")]
use rind_fips::aead::{self as module, quic as module_quic};
use rustls::Error;
use rustls::crypto::cipher::{AeadKey, Iv, Nonce};
use rustls::quic;

/// QUIC packet and header protection for one cipher suite.
pub(crate) struct Algorithm {
    packet: &'static aead::Algorithm,
    header: &'static aead::quic::Algorithm,
    /// The module's packet and header algorithms, for the AES-GCM suites,
    /// which run there under `fips`.
    #[cfg(feature = "fips")]
    module: Option<(&'static module::Algorithm, &'static module_quic::Algorithm)>,
    // RFC 9001 section 6.6
    confidentiality_limit: u64,
    integrity_limit: u64,
}

/// QUIC protection with AES-128-GCM.
pub(crate) static AES_128_GCM: Algorithm = Algorithm {
    packet: &aead::AES_128_GCM,
    header: &aead::quic::AES_128,
    #[cfg(feature = "fips")]
    module: Some((&module::AES_128_GCM, &module_quic::AES_128)),
    confidentiality_limit: 1 << 23,
    integrity_limit: 1 << 52,
};

/// QUIC protection with AES-256-GCM.
pub(crate) static AES_256_GCM: Algorithm = Algorithm {
    packet: &aead::AES_256_GCM,
    header: &aead::quic::AES_256,
    #[cfg(feature = "fips")]
    module: Some((&module::AES_256_GCM, &module_quic::AES_256)),
    confidentiality_limit: 1 << 23,
    integrity_limit: 1 << 52,
};

/// QUIC protection with ChaCha20-Poly1305.
pub(crate) static CHACHA20_POLY1305: Algorithm = Algorithm {
    packet: &aead::CHACHA20_POLY1305,
    header: &aead::quic::CHACHA20,
    #[cfg(feature = "fips")]
    module: None,
    confidentiality_limit: u64::MAX,
    integrity_limit: 1 << 36,
};

impl quic::Algorithm for Algorithm {
    fn packet_key(&self, key: AeadKey, iv: Iv) -> Box<dyn quic::PacketKey> {
        #[cfg(feature = "fips")]
        if let Some((algorithm, _)) = self.module {
            // rustls derives `key` at the algorithm's key length.
            return Box::new(ModulePacketKey::new(
                algorithm,
                key.as_ref(),
                iv,
                self.confidentiality_limit,
                self.integrity_limit,
            ));
        }
        Box::new(PacketKey {
            key: aead::Key::new(self.packet, key.as_ref())
                .expect("rustls derives the key at aead_key_len"),
            iv,
            confidentiality_limit: self.confidentiality_limit,
            integrity_limit: self.integrity_limit,
        })
    }

    fn header_protection_key(&self, key: AeadKey) -> Box<dyn quic::HeaderProtectionKey> {
        #[cfg(feature = "fips")]
        if let Some((_, header)) = self.module {
            return Box::new(HeaderProtectionKey(Mask::Module(
                module_quic::HeaderProtectionKey::new(header, key.as_ref())
                    .expect("rustls derives the key at aead_key_len, the header key's too"),
            )));
        }
        Box::new(HeaderProtectionKey(Mask::Rind(
            aead::quic::HeaderProtectionKey::new(self.header, key.as_ref())
                .expect("rustls derives the key at aead_key_len, the header key's too"),
        )))
    }

    fn aead_key_len(&self) -> usize {
        self.packet.key_len()
    }

    /// The AES-GCM suites' packet and header protection run in the module
    /// under `fips`.
    fn fips(&self) -> bool {
        #[cfg(feature = "fips")]
        return self.module.is_some();
        #[cfg(not(feature = "fips"))]
        false
    }
}

/// A QUIC packet key held in the module: sealing through its TLS 1.3 IV
/// construction, opening through its AES-GCM key.
///
/// The module takes the first nonce it seals under as sequence number 0 and
/// wants each later sequence number above the last. QUIC's packet numbers
/// start anywhere and carry on across key updates (RFC 9001 section 6.2), so
/// the key first seals an empty message under the nonce of packet number
/// 2^63, which no packet uses (QUIC's are below 2^62), and discards it. The
/// module then counts packet number `n` as sequence `2^63 | n`, above that
/// and increasing with `n`. A packet number at or below one already sealed
/// under the key is refused, as the module refuses a repeated nonce.
#[cfg(feature = "fips")]
struct ModulePacketKey {
    sealer: Mutex<module::TlsRecordSealingKey>,
    opener: module::Key,
    iv: Iv,
    confidentiality_limit: u64,
    integrity_limit: u64,
}

#[cfg(feature = "fips")]
impl ModulePacketKey {
    /// No QUIC packet number reaches this (RFC 9000 section 17.1: below 2^62).
    const UNUSED_PACKET_NUMBER: u64 = 1 << 63;

    fn new(
        algorithm: &'static module::Algorithm,
        key: &[u8],
        iv: Iv,
        confidentiality_limit: u64,
        integrity_limit: u64,
    ) -> Self {
        let mut sealer =
            module::TlsRecordSealingKey::new(algorithm, module::TlsProtocolId::TLS13, key)
                .expect("rustls derives the key at the algorithm's key length");
        let nonce =
            module::Nonce::assume_unique_for_key(Nonce::new(&iv, Self::UNUSED_PACKET_NUMBER).0);
        // The ciphertext of nothing, which is discarded: only its tag is
        // computed, and the nonce is never used for a packet.
        sealer
            .seal_in_place_separate_tag(nonce, &[], &mut [])
            .expect("the first nonce under a fresh key seals");
        Self {
            sealer: Mutex::new(sealer),
            opener: module::Key::new(algorithm, key)
                .expect("rustls derives the key at the algorithm's key length"),
            iv,
            confidentiality_limit,
            integrity_limit,
        }
    }
}

#[cfg(feature = "fips")]
impl quic::PacketKey for ModulePacketKey {
    fn encrypt_in_place(
        &self,
        packet_number: u64,
        header: &[u8],
        payload: &mut [u8],
    ) -> Result<quic::Tag, Error> {
        let nonce = module::Nonce::assume_unique_for_key(Nonce::new(&self.iv, packet_number).0);
        let tag = self
            .sealer
            .lock()
            .map_err(|_| Error::EncryptError)?
            .seal_in_place_separate_tag(nonce, header, payload)
            .map_err(|_| Error::EncryptError)?;
        Ok(quic::Tag::from(tag.as_ref()))
    }

    fn decrypt_in_place<'a>(
        &self,
        packet_number: u64,
        header: &[u8],
        payload: &'a mut [u8],
    ) -> Result<&'a [u8], Error> {
        let nonce = module::Nonce::assume_unique_for_key(Nonce::new(&self.iv, packet_number).0);
        let plain = self
            .opener
            .open_in_place(nonce, header, payload)
            .map_err(|_| Error::DecryptError)?;
        Ok(plain)
    }

    // draft-ietf-quic-multipath-11, whose methods noq calls for every packet.
    // Path 0's nonce is the single-path one, so it seals through the module's
    // TLS 1.3 IV construction as `encrypt_in_place` does. That construction
    // counts a 64-bit sequence under the IV and cannot form another path's
    // nonce, so sealing on any other path is refused rather than done with a
    // nonce built outside the module. Opening takes any path's nonce.
    fn encrypt_in_place_for_path(
        &self,
        path_id: u32,
        packet_number: u64,
        header: &[u8],
        payload: &mut [u8],
    ) -> Result<quic::Tag, Error> {
        if path_id != 0 {
            return Err(Error::EncryptError);
        }
        self.encrypt_in_place(packet_number, header, payload)
    }

    fn decrypt_in_place_for_path<'a>(
        &self,
        path_id: u32,
        packet_number: u64,
        header: &[u8],
        payload: &'a mut [u8],
    ) -> Result<&'a [u8], Error> {
        let nonce = module::Nonce::assume_unique_for_key(
            Nonce::for_path(path_id, &self.iv, packet_number).0,
        );
        let plain = self
            .opener
            .open_in_place(nonce, header, payload)
            .map_err(|_| Error::DecryptError)?;
        Ok(plain)
    }

    fn tag_len(&self) -> usize {
        TAG_LEN
    }

    fn confidentiality_limit(&self) -> u64 {
        self.confidentiality_limit
    }

    fn integrity_limit(&self) -> u64 {
        self.integrity_limit
    }
}

struct PacketKey {
    key: aead::Key,
    iv: Iv,
    confidentiality_limit: u64,
    integrity_limit: u64,
}

impl quic::PacketKey for PacketKey {
    fn encrypt_in_place(
        &self,
        packet_number: u64,
        header: &[u8],
        payload: &mut [u8],
    ) -> Result<quic::Tag, Error> {
        let nonce = aead::Nonce::assume_unique_for_key(Nonce::new(&self.iv, packet_number).0);
        let tag = self
            .key
            .seal_in_place_separate_tag(nonce, header, payload)
            .map_err(|_| Error::EncryptError)?;
        Ok(quic::Tag::from(tag.as_ref()))
    }

    fn decrypt_in_place<'a>(
        &self,
        packet_number: u64,
        header: &[u8],
        payload: &'a mut [u8],
    ) -> Result<&'a [u8], Error> {
        let nonce = aead::Nonce::assume_unique_for_key(Nonce::new(&self.iv, packet_number).0);
        let plain = self
            .key
            .open_in_place(nonce, header, payload)
            .map_err(|_| Error::DecryptError)?;
        Ok(plain)
    }

    // draft-ietf-quic-multipath-11: the nonce is the IV XOR the big-endian
    // path id and packet number. rustls's defaults return an error, and noq
    // calls these on every packet.
    fn encrypt_in_place_for_path(
        &self,
        path_id: u32,
        packet_number: u64,
        header: &[u8],
        payload: &mut [u8],
    ) -> Result<quic::Tag, Error> {
        let nonce =
            aead::Nonce::assume_unique_for_key(Nonce::for_path(path_id, &self.iv, packet_number).0);
        let tag = self
            .key
            .seal_in_place_separate_tag(nonce, header, payload)
            .map_err(|_| Error::EncryptError)?;
        Ok(quic::Tag::from(tag.as_ref()))
    }

    fn decrypt_in_place_for_path<'a>(
        &self,
        path_id: u32,
        packet_number: u64,
        header: &[u8],
        payload: &'a mut [u8],
    ) -> Result<&'a [u8], Error> {
        let nonce =
            aead::Nonce::assume_unique_for_key(Nonce::for_path(path_id, &self.iv, packet_number).0);
        let plain = self
            .key
            .open_in_place(nonce, header, payload)
            .map_err(|_| Error::DecryptError)?;
        Ok(plain)
    }

    fn tag_len(&self) -> usize {
        TAG_LEN
    }

    fn confidentiality_limit(&self) -> u64 {
        self.confidentiality_limit
    }

    fn integrity_limit(&self) -> u64 {
        self.integrity_limit
    }
}

struct HeaderProtectionKey(Mask);

/// A header-protection key held by rind, or in the module under `fips`.
// rind's expanded AES key is the large variant, and one lives per QUIC key
// phase, so boxing it would cost an allocation for a few hundred bytes.
#[cfg_attr(
    feature = "fips",
    allow(
        clippy::large_enum_variant,
        reason = "one key lives per QUIC key phase, so boxing it costs an allocation each"
    )
)]
enum Mask {
    Rind(aead::quic::HeaderProtectionKey),
    #[cfg(feature = "fips")]
    Module(module_quic::HeaderProtectionKey),
}

impl Mask {
    fn mask(&self, sample: &[u8; SAMPLE_LEN]) -> [u8; 5] {
        match self {
            Self::Rind(key) => key.mask(sample),
            #[cfg(feature = "fips")]
            Self::Module(key) => key.mask(sample),
        }
    }
}

impl HeaderProtectionKey {
    /// RFC 9001 section 5.4.1, leaving `first` and `packet_number` unchanged on error.
    fn xor_in_place(
        &self,
        sample: &[u8],
        first: &mut u8,
        packet_number: &mut [u8],
        masked: bool,
    ) -> Result<(), Error> {
        let sample: &[u8; SAMPLE_LEN] = sample
            .try_into()
            .map_err(|_| Error::General("sample of invalid length".into()))?;
        let [first_mask, pn_mask @ ..] = self.0.mask(sample);
        if packet_number.len() > pn_mask.len() {
            return Err(Error::General("packet number too long".into()));
        }

        // Long headers protect 4 bits of the first byte, short headers 5.
        let bits = match *first & 0x80 {
            0 => 0x1f,
            _ => 0x0f,
        };
        // The packet number length is in the unprotected first byte.
        let first_plain = match masked {
            true => *first ^ (first_mask & bits),
            false => *first,
        };
        let pn_len = (first_plain & 0x03) as usize + 1;

        *first ^= first_mask & bits;
        for (pn, mask) in packet_number.iter_mut().zip(pn_mask).take(pn_len) {
            *pn ^= mask;
        }
        Ok(())
    }
}

impl quic::HeaderProtectionKey for HeaderProtectionKey {
    fn encrypt_in_place(
        &self,
        sample: &[u8],
        first: &mut u8,
        packet_number: &mut [u8],
    ) -> Result<(), Error> {
        self.xor_in_place(sample, first, packet_number, false)
    }

    fn decrypt_in_place(
        &self,
        sample: &[u8],
        first: &mut u8,
        packet_number: &mut [u8],
    ) -> Result<(), Error> {
        self.xor_in_place(sample, first, packet_number, true)
    }

    fn sample_len(&self) -> usize {
        SAMPLE_LEN
    }
}

const TAG_LEN: usize = 16;

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use rustls::Side;
    use rustls::SupportedCipherSuite;
    use rustls::quic::{Algorithm as _, DirectionalKeys, Keys, Version};
    #[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
    use wasm_bindgen_test::wasm_bindgen_test as test;

    use super::*;
    use crate::cipher_suite;

    fn initial_keys(suite: SupportedCipherSuite, side: Side) -> Keys {
        // RFC 9001 appendix A.1
        let dcid = hex::decode("8394c8f03e515708").unwrap();
        let suite = suite.tls13().unwrap().quic_suite().unwrap();
        suite.keys(&dcid, side, Version::V1)
    }

    /// Adds or removes header protection on `packet`, whose packet number starts at `pn_offset`.
    fn header_protection(
        key: &dyn quic::HeaderProtectionKey,
        packet: &mut [u8],
        pn_offset: usize,
        protect: bool,
    ) {
        // The sample assumes a 4-byte packet number (RFC 9001 section 5.4.2).
        let (header, rest) = packet.split_at_mut(pn_offset + 4);
        let sample = &rest[..key.sample_len()];
        let (first, rest) = header.split_first_mut().unwrap();
        let packet_number = &mut rest[pn_offset - 1..];
        match protect {
            true => key.encrypt_in_place(sample, first, packet_number),
            false => key.decrypt_in_place(sample, first, packet_number),
        }
        .unwrap();
    }

    /// Protects a packet with `send`, compares it to `expected`, then unprotects it with `recv`.
    fn check_packet(
        send: &DirectionalKeys,
        recv: &DirectionalKeys,
        packet_number: u64,
        header: &str,
        payload: &str,
        expected: &str,
    ) {
        let (header, payload) = (hex::decode(header).unwrap(), hex::decode(payload).unwrap());
        let pn_offset = header.len() - 1 - (header[0] & 0x03) as usize;

        let mut packet = [&header[..], &payload[..]].concat();
        let (head, body) = packet.split_at_mut(header.len());
        let tag = send
            .packet
            .encrypt_in_place(packet_number, head, body)
            .unwrap();
        packet.extend_from_slice(tag.as_ref());
        header_protection(&*send.header, &mut packet, pn_offset, true);
        assert_eq!(hex::encode(&packet), expected);

        header_protection(&*recv.header, &mut packet, pn_offset, false);
        let (head, body) = packet.split_at_mut(header.len());
        assert_eq!(head, &header[..]);
        let plain = recv
            .packet
            .decrypt_in_place(packet_number, head, body)
            .unwrap();
        assert_eq!(plain, &payload[..]);
    }

    #[test]
    fn aes128_limits_match_aes256() {
        // Both AES suites use the same bounds. A change to one suite's shift
        // no longer matches the other, and the public test checks AES-256
        // against rustls's aws-lc-rs provider.
        assert_eq!(
            AES_128_GCM.confidentiality_limit,
            AES_256_GCM.confidentiality_limit
        );
        assert_eq!(AES_128_GCM.integrity_limit, AES_256_GCM.integrity_limit);
    }

    #[test]
    fn rfc9001_client_initial_header() {
        // RFC 9001 appendix A.2, header protection only: the payload is padded to 1162 bytes.
        let keys = initial_keys(cipher_suite::TLS13_AES_128_GCM_SHA256, Side::Client);
        let sample = hex::decode("d1b1c98dd7689fb8ec11d242b123dc9b").unwrap();
        let (mut first, mut packet_number) = (0xc3, [0x00, 0x00, 0x00, 0x02]);

        keys.local
            .header
            .encrypt_in_place(&sample, &mut first, &mut packet_number)
            .unwrap();
        assert_eq!((first, packet_number), (0xc0, [0x7b, 0x9a, 0xec, 0x34]));
    }

    #[test]
    fn rfc9001_server_initial() {
        // RFC 9001 appendix A.3
        check_packet(
            &initial_keys(cipher_suite::TLS13_AES_128_GCM_SHA256, Side::Server).local,
            &initial_keys(cipher_suite::TLS13_AES_128_GCM_SHA256, Side::Client).remote,
            1,
            "c1000000010008f067a5502a4262b50040750001",
            "02000000000600405a020000560303eefce7f7b37ba1d1632e96677825ddf739\
             88cfc79825df566dc5430b9a045a1200130100002e00330024001d00209d3c94\
             0d89690b84d08a60993c144eca684d1081287c834d5311bcf32bb9da1a002b00\
             020304",
            "cf000000010008f067a5502a4262b5004075c0d95a482cd0991cd25b0aac406a\
             5816b6394100f37a1c69797554780bb38cc5a99f5ede4cf73c3ec2493a1839b3\
             dbcba3f6ea46c5b7684df3548e7ddeb9c3bf9c73cc3f3bded74b562bfb19fb84\
             022f8ef4cdd93795d77d06edbb7aaf2f58891850abbdca3d20398c276456cbc4\
             2158407dd074ee",
        );
    }

    #[test]
    fn rfc9001_chacha20_short_header() {
        // RFC 9001 appendix A.5
        let keys = || {
            let key = "c6d98ff3441c3fe1b2182094f69caa2ed4b716b65488960a7a984979fb23e1c8";
            let iv = "e0459b3474bdd0e44a41c144";
            let hp = "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4";
            let key: [u8; 32] = hex::decode(key).unwrap().try_into().unwrap();
            let iv: [u8; 12] = hex::decode(iv).unwrap().try_into().unwrap();
            let hp: [u8; 32] = hex::decode(hp).unwrap().try_into().unwrap();
            DirectionalKeys {
                packet: CHACHA20_POLY1305.packet_key(AeadKey::from(key), Iv::new(iv)),
                header: CHACHA20_POLY1305.header_protection_key(AeadKey::from(hp)),
            }
        };
        check_packet(
            &keys(),
            &keys(),
            654360564,
            "4200bff4",
            "01",
            "4cfe4189655e5cd55c41f69080575d7999c25a5bfb",
        );
    }

    #[test]
    fn rejects_malformed_input() {
        for suite in [
            cipher_suite::TLS13_AES_128_GCM_SHA256,
            cipher_suite::TLS13_AES_256_GCM_SHA384,
            cipher_suite::TLS13_CHACHA20_POLY1305_SHA256,
        ] {
            let keys = initial_keys(suite, Side::Client).local;

            // A bad sample or an overlong packet number changes nothing.
            let (mut first, mut packet_number) = (0xc3, [0u8; 4]);
            let header = &keys.header;
            assert!(
                header
                    .encrypt_in_place(&[0; 15], &mut first, &mut packet_number)
                    .is_err()
            );
            assert!(
                header
                    .decrypt_in_place(&[0; 17], &mut first, &mut packet_number)
                    .is_err()
            );
            assert!(
                header
                    .encrypt_in_place(&[0; 16], &mut first, &mut [0; 5])
                    .is_err()
            );
            assert_eq!((first, packet_number), (0xc3, [0; 4]));

            let mut sealed = b"payload".to_vec();
            let tag = keys
                .packet
                .encrypt_in_place(7, b"header", &mut sealed)
                .unwrap();
            sealed.extend_from_slice(tag.as_ref());
            let open = |packet_number, header: &[u8], sealed: &[u8]| {
                let mut sealed = sealed.to_vec();
                let plain = keys
                    .packet
                    .decrypt_in_place(packet_number, header, &mut sealed);
                plain.map(<[u8]>::to_vec)
            };
            assert_eq!(open(7, b"header", &sealed).unwrap(), b"payload");
            assert!(open(8, b"header", &sealed).is_err());
            assert!(open(7, b"headex", &sealed).is_err());
            assert!(open(7, b"header", &sealed[..TAG_LEN - 1]).is_err());

            // Under `fips` the AES-GCM suites seal in the module, on path 0
            // only, and refuse a packet number already sealed.
            if cfg!(feature = "fips")
                && suite.suite() != rustls::CipherSuite::TLS13_CHACHA20_POLY1305_SHA256
            {
                let mut other_path = b"payload".to_vec();
                assert!(
                    keys.packet
                        .encrypt_in_place_for_path(3, 8, b"header", &mut other_path)
                        .is_err()
                );
                let mut path_zero = b"payload".to_vec();
                let tag = keys
                    .packet
                    .encrypt_in_place_for_path(0, 8, b"header", &mut path_zero)
                    .unwrap();
                path_zero.extend_from_slice(tag.as_ref());
                assert_eq!(open(8, b"header", &path_zero).unwrap(), b"payload");
                continue;
            }

            // Path id 0 is the single-path nonce. Any other id, packet
            // number, header, or a short tag does not open.
            let mut on_path = b"payload".to_vec();
            let path_tag = keys
                .packet
                .encrypt_in_place_for_path(3, 7, b"header", &mut on_path)
                .unwrap();
            on_path.extend_from_slice(path_tag.as_ref());
            let mut single = b"payload".to_vec();
            let single_tag = keys
                .packet
                .encrypt_in_place(7, b"header", &mut single)
                .unwrap();
            single.extend_from_slice(single_tag.as_ref());
            let mut path_zero = b"payload".to_vec();
            let zero_tag = keys
                .packet
                .encrypt_in_place_for_path(0, 7, b"header", &mut path_zero)
                .unwrap();
            path_zero.extend_from_slice(zero_tag.as_ref());
            assert_eq!(path_zero, single);
            assert_ne!(on_path, single);
            let open_path = |path_id, packet_number, header: &[u8], sealed: &[u8]| {
                let mut sealed = sealed.to_vec();
                let plain = keys.packet.decrypt_in_place_for_path(
                    path_id,
                    packet_number,
                    header,
                    &mut sealed,
                );
                plain.map(<[u8]>::to_vec)
            };
            assert_eq!(open_path(3, 7, b"header", &on_path).unwrap(), b"payload");
            let mut empty = Vec::new();
            let empty_tag = keys
                .packet
                .encrypt_in_place_for_path(3, 1, b"header", &mut empty)
                .unwrap();
            empty.extend_from_slice(empty_tag.as_ref());
            assert_eq!(open_path(3, 1, b"header", &empty).unwrap(), b"");
            assert!(open_path(0, 7, b"header", &on_path).is_err());
            assert!(open_path(4, 7, b"header", &on_path).is_err());
            assert!(open_path(3, 8, b"header", &on_path).is_err());
            assert!(open_path(3, 7, b"headex", &on_path).is_err());
            assert!(open_path(3, 7, b"header", &on_path[..TAG_LEN - 1]).is_err());
            assert!(open_path(3, 7, b"header", &[]).is_err());
        }
    }
}
