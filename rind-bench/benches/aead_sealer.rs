//! `aead::Sealer` sealing one 16 KiB message, a full TLS record, in pieces of
//! each size. `aes_gcm.rs`'s and `chacha20poly1305.rs`'s `16KB` rows time the
//! one-shot seals of the same message, which the sealer's separate
//! counter-mode and MAC passes trail.

#[cfg(target_arch = "xtensa")]
fn main() {}

#[cfg(not(target_arch = "xtensa"))]
mod common;

#[cfg(not(target_arch = "xtensa"))]
use common::{AAD, Buf, Dit, NONCE, Size};

/// The message every row seals.
#[cfg(not(target_arch = "xtensa"))]
const LEN: usize = 16384;

/// The sizes of the pieces the sealer takes the message in.
#[cfg(not(target_arch = "xtensa"))]
const PIECES: [Size; 5] = [
    Size::new(16, "16B"),
    Size::new(64, "64B"),
    Size::new(256, "256B"),
    Size::new(1350, "1350B"),
    Size::new(16384, "16KB"),
];

/// A key, the message it seals in place, and the piece size.
#[cfg(not(target_arch = "xtensa"))]
struct Seal {
    key: rind::aead::Key,
    buf: Buf,
    piece: usize,
}

#[cfg(not(target_arch = "xtensa"))]
macro_rules! sealer {
    ($module:ident, $alg:ident, $len:literal) => {
        mod $module {
            use swole::bench;

            use super::*;

            const KEY: [u8; $len] = [0; $len];

            fn rind_seal(piece: Size) -> Dit<Seal> {
                let key = rind::aead::Key::new(&rind::aead::$alg, &KEY).unwrap();
                Dit::hold(Seal {
                    key,
                    buf: Buf::zeros(LEN),
                    piece: piece.len,
                })
            }

            #[bench(args = PIECES, setup = rind_seal)]
            fn rind(s: &mut Dit<Seal>) -> rind::aead::Tag {
                let s = &mut **s;
                let nonce = rind::aead::Nonce::assume_unique_for_key(NONCE);
                let mut sealer = rind::aead::Sealer::new(&s.key, nonce, AAD).unwrap();
                for piece in s.buf.chunks_mut(s.piece) {
                    sealer.update(piece).unwrap();
                }
                sealer.finish()
            }
        }
    };
}

// `_sealer`, since the one-shot rows hold the plain names' IDs.
#[cfg(not(target_arch = "xtensa"))]
sealer!(aes128_gcm_sealer, AES_128_GCM, 16);
#[cfg(not(target_arch = "xtensa"))]
sealer!(aes256_gcm_sealer, AES_256_GCM, 32);
#[cfg(not(target_arch = "xtensa"))]
sealer!(chacha20poly1305_sealer, CHACHA20_POLY1305, 32);

#[cfg(not(target_arch = "xtensa"))]
fn main() {
    swole::main();
}
