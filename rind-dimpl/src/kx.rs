use std::fmt;

use dimpl::crypto::{ActiveKeyExchange, Buf, NamedGroup, SupportedKxGroup};
use dimpl::{CryptoError, CryptoOperation};
use rind::agreement::{self, PrivateKey, PublicKey};

use crate::spki::{self, Spki};

#[derive(Debug)]
struct Group {
    name: NamedGroup,
    algorithm: &'static agreement::Algorithm,
    /// How a share wrapped in a `SubjectPublicKeyInfo` names the group.
    spki: Spki,
}

/// Key exchange groups, in order of preference.
pub(crate) static ALL: &[&dyn SupportedKxGroup] = &[
    &Group {
        name: NamedGroup::X25519,
        algorithm: &agreement::X25519,
        spki: Spki::X25519,
    },
    &Group {
        name: NamedGroup::Secp256r1,
        algorithm: &agreement::ECDH_P256,
        spki: Spki::Curve(&spki::P256),
    },
    &Group {
        name: NamedGroup::Secp384r1,
        algorithm: &agreement::ECDH_P384,
        spki: Spki::Curve(&spki::P384),
    },
];

impl SupportedKxGroup for Group {
    fn name(&self) -> NamedGroup {
        self.name
    }

    fn start_exchange(&self, mut pub_key: Buf) -> Result<Box<dyn ActiveKeyExchange>, CryptoError> {
        let key = PrivateKey::generate(self.algorithm).or(Err(CryptoError::OperationFailed(
            CryptoOperation::GenerateEphemeralKey,
        )))?;
        pub_key.clear();
        pub_key.extend_from_slice(key.public_key().as_ref());
        Ok(Box::new(Exchange {
            group: self.name,
            key,
            pub_key,
            spki: self.spki,
        }))
    }
}

struct Exchange {
    group: NamedGroup,
    key: PrivateKey,
    pub_key: Buf,
    spki: Spki,
}

impl fmt::Debug for Exchange {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Exchange")
            .field("group", &self.group())
            .finish_non_exhaustive()
    }
}

impl Exchange {
    /// `share` read as dimpl's aws-lc-rs provider reads it.
    ///
    /// A `SubjectPublicKeyInfo` naming the group gives its key; X25519 reads
    /// the share raw unless that key is 32 bytes. [`PublicKey::new`] then
    /// takes a NIST point uncompressed, compressed, or hybrid, as aws-lc
    /// does.
    fn peer(&self, share: &[u8]) -> Result<PublicKey, rind::Error> {
        let nist = self.group != NamedGroup::X25519;
        let key = match self.spki.key(share) {
            Some(key) if nist || key.len() == 32 => key,
            _ => share,
        };
        PublicKey::new(self.key.algorithm(), key)
    }
}

impl ActiveKeyExchange for Exchange {
    fn pub_key(&self) -> &[u8] {
        &self.pub_key
    }

    fn complete(self: Box<Self>, peer_pub: &[u8], out: &mut Buf) -> Result<(), CryptoError> {
        // Covers a malformed or off-curve point, and X25519's all-zero output
        // from a low-order point (RFC 7748 section 6.1).
        let secret = self
            .peer(peer_pub)
            .and_then(|peer| self.key.agree(peer.as_ref()))
            .map_err(|_| CryptoError::InvalidPublicKey(self.group))?;
        out.clear();
        out.extend_from_slice(secret.as_ref());
        Ok(())
    }

    fn group(&self) -> NamedGroup {
        self.group
    }
}
