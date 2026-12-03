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

/// Uncompressed P-384, the longest point a share is rewritten to.
const MAX_POINT: usize = 97;

impl Exchange {
    /// `share` as [`PrivateKey::agree`] takes it, read as dimpl's aws-lc-rs
    /// provider reads it.
    ///
    /// A `SubjectPublicKeyInfo` naming the group gives its key; X25519 reads
    /// the share raw unless that key is 32 bytes. A NIST point may then be compressed, or hybrid (prefix `0x06`
    /// or `0x07`) if the prefix's low bit is `y`'s, and is rewritten
    /// uncompressed.
    fn peer<'a>(
        &self,
        share: &'a [u8],
        point: &'a mut [u8; MAX_POINT],
    ) -> Result<&'a [u8], rind::Error> {
        let nist = self.group != NamedGroup::X25519;
        let key = match self.spki.key(share) {
            Some(key) if nist || key.len() == 32 => key,
            _ => share,
        };
        match key.split_first() {
            // `PublicKey::new` leaves an X25519 key as it is.
            Some((0x02 | 0x03, _)) => {
                let public = PublicKey::new(self.key.algorithm(), key)?;
                let out = point
                    .get_mut(..public.as_ref().len())
                    .ok_or(rind::Error::WrongLength)?;
                out.copy_from_slice(public.as_ref());
                Ok(out)
            }
            Some((&prefix @ (0x06 | 0x07), xy))
                if nist && xy.last().is_some_and(|y| (y & 1) == (prefix & 1)) =>
            {
                let out = point.get_mut(..key.len()).ok_or(rind::Error::WrongLength)?;
                if let [tag, coordinates @ ..] = &mut *out {
                    *tag = 0x04;
                    coordinates.copy_from_slice(xy);
                }
                Ok(out)
            }
            _ => Ok(key),
        }
    }
}

impl ActiveKeyExchange for Exchange {
    fn pub_key(&self) -> &[u8] {
        &self.pub_key
    }

    fn complete(self: Box<Self>, peer_pub: &[u8], out: &mut Buf) -> Result<(), CryptoError> {
        // Covers a malformed or off-curve point, and X25519's all-zero output
        // from a low-order point (RFC 7748 section 6.1).
        let mut point = [0; MAX_POINT];
        let secret = self
            .peer(peer_pub, &mut point)
            .and_then(|peer| self.key.agree(peer))
            .map_err(|_| CryptoError::InvalidPublicKey(self.group))?;
        out.clear();
        out.extend_from_slice(secret.as_ref());
        Ok(())
    }

    fn group(&self) -> NamedGroup {
        self.group
    }
}
