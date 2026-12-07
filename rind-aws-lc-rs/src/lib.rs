#![doc = include_str!("../README.md")]
#![no_std]
// aws-lc-rs's API has these shapes, which a drop-in keeps.
#![allow(
    clippy::len_without_is_empty,
    clippy::new_without_default,
    reason = "aws-lc-rs's API has these shapes, which a drop-in keeps"
)]
#![warn(missing_docs, unreachable_pub)]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![cfg_attr(coverage_nightly, feature(coverage_attribute))]
// Library code never panics by accident: what can fail returns an error, and
// what cannot states why it holds. Tests may panic (clippy.toml).
#![warn(
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::unwrap_used
)]
#![cfg_attr(not(test), warn(clippy::arithmetic_side_effects))]

use core::fmt;

extern crate alloc;
#[cfg(test)]
extern crate std;

pub mod aead;
pub mod agreement;
pub mod cipher;
pub mod constant_time;
pub mod digest;
pub mod encoding;
pub mod error;
pub mod hkdf;
pub mod hmac;
#[cfg(feature = "ring-io")]
pub mod io;
pub mod iv;
pub mod kem;
pub mod key_wrap;
pub mod pbkdf2;
pub mod pkcs8;
pub mod rand;
pub mod rsa;
pub mod signature;
pub mod tls_prf;

mod buffer;
mod der;
mod evp;
mod pqdsa;
mod rsa_check;
mod spki;
mod wipe;

/// Does nothing: rind needs no initialization. aws-lc-rs initializes AWS-LC here.
pub fn init() {}

// rind-fips builds its module only for glibc Linux on x86_64 and aarch64. A
// build that succeeded elsewhere would run nothing in a module.
#[cfg(all(
    feature = "fips",
    not(all(
        target_os = "linux",
        target_env = "gnu",
        target_endian = "little",
        target_pointer_width = "64",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ))
))]
compile_error!(
    "rind-aws-lc-rs's `fips` feature needs glibc Linux on little-endian x86_64 or aarch64, where rind-fips builds its module"
);

/// Answers `Ok` under the `fips` feature, as aws-lc-rs's FIPS build does. Every
/// service the module approves runs in rind-fips's module. The AES-GCM
/// `UnboundKey`, `LessSafeKey`, `SealingKey`, and `OpeningKey` stay in rind and
/// stay callable, opens included, since the module seals only under IVs it
/// generates and aws-lc-rs lets these seal under a caller's nonce (an
/// unapproved use there too). No approval is claimed for them:
/// `RandomizedNonceKey` and the TLS record keys are the approved path.
#[cfg(feature = "fips")]
pub fn try_fips_mode() -> Result<(), &'static str> {
    // Calls into the module, so a startup check loads it, and a linker that
    // drops unreferenced shared libraries keeps it.
    let _ = rind_fips::version();
    Ok(())
}

/// Returns, as aws-lc-rs's does where its FIPS build runs: it panics only
/// where the implementation is not FIPS, and `fips` is the feature that makes
/// it one. Like [`try_fips_mode`], it loads the module.
#[cfg(feature = "fips")]
pub fn fips_mode() {
    // `try_fips_mode` is always `Ok` here.
    let _ = try_fips_mode();
}

/// Fails without the `fips` feature, since rind is then not FIPS validated.
#[cfg(not(feature = "fips"))]
pub fn try_fips_mode() -> Result<(), &'static str> {
    Err("FIPS mode not enabled!")
}

/// Always `None`: rind-fips's module has no AWS-LC module number to return.
pub fn fips_version() -> Option<u32> {
    None
}

/// Always fails: the module takes OS entropy, not AWS-LC's CPU Jitter Entropy.
pub fn try_fips_cpu_jitter_entropy() -> Result<(), &'static str> {
    Err("FIPS CPU Jitter Entropy not enabled!")
}

mod sealed {
    /// Implemented only inside rind-aws-lc-rs.
    pub trait Sealed {}
}

/// Writes bytes as lowercase hex, as aws-lc-rs's `Debug` output does.
fn write_hex(f: &mut fmt::Formatter<'_>, bytes: &[u8]) -> fmt::Result {
    bytes.iter().try_for_each(|byte| write!(f, "{byte:02x}"))
}

/// Debugs as quoted hex.
struct Hex<'a>(&'a [u8]);

impl fmt::Debug for Hex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("\"")?;
        write_hex(f, self.0)?;
        f.write_str("\"")
    }
}
