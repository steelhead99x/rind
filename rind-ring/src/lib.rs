#![doc = include_str!("../README.md")]
// ring's API has these shapes, which a drop-in keeps.
#![allow(
    clippy::len_without_is_empty,
    clippy::new_without_default,
    reason = "ring's API has these shapes, which a drop-in keeps"
)]
#![warn(missing_docs, unreachable_pub)]
// Library code never panics by accident: what can fail returns an error, and
// what cannot states why it holds. Tests may panic (clippy.toml).
#![warn(
    clippy::allow_attributes,
    clippy::allow_attributes_without_reason,
    clippy::expect_used,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::todo,
    clippy::unimplemented,
    clippy::unwrap_used
)]
#![cfg_attr(
    not(test),
    warn(
        clippy::arithmetic_side_effects,
        clippy::string_slice,
        clippy::unreachable
    )
)]
#![cfg_attr(docsrs, feature(doc_cfg))]
// Unit tests keep std's prelude; `sh/dispatch.sh`'s nostd module builds the
// library on a target without std.
#![cfg_attr(not(test), no_std)]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(all(feature = "std", not(test)))]
extern crate std;

use core::fmt;

pub mod aead;
pub mod agreement;
#[doc(hidden)]
#[deprecated(note = "ring deprecates it too; compare with `hmac::verify` or a constant-time crate")]
pub mod deprecated_constant_time;
mod der;
pub mod digest;
pub mod error;
pub mod hkdf;
pub mod hmac;
pub mod io;
pub mod pbkdf2;
pub mod pkcs8;
pub mod rand;
#[cfg(feature = "alloc")]
pub mod rsa;
pub mod signature;

#[doc(hidden)]
#[expect(deprecated, reason = "re-exports ring's other name for the module")]
#[deprecated(
    note = "ring deprecates it too; compare with `hmac::verify` or a constant-time crate"
)]
pub use deprecated_constant_time as constant_time;

mod sealed {
    /// Implemented only inside rind-ring.
    pub trait Sealed {}
}

/// Writes bytes as lowercase hex, as ring's `Debug` output does.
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
