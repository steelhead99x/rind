// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::{HaveAvx2, HaveIfmaForVgPoly1305, Unbounded, VG_FROM, update_avx2, update_ifma};
use crate::low::generic::{poly1305_32::Poly1305, splitmix::Rng};
use crate::low::{ct, x86_64::ct_sde};
use crate::test::file_test;

type Kernel = Box<dyn Fn([u64; 3], [u64; 2], u64, &[[u8; 16]]) -> [u64; 3]>;

/// Each VG update this CPU runs, for `mac` to run as `Unbounded`
/// would where the CPU has only that one, and `Unbounded` itself.
fn kernels() -> Vec<(&'static str, Option<Kernel>)> {
    let mut kernels: Vec<(&str, Option<Kernel>)> = vec![("dispatch", None)];
    if let Some(t) = HaveIfmaForVgPoly1305::check() {
        kernels.push((
            "ifma",
            Some(Box::new(move |h, r, c, b| update_ifma(t, h, r, c, b))),
        ));
    }
    if let Some(t) = HaveAvx2::check() {
        kernels.push((
            "avx2",
            Some(Box::new(move |h, r, c, b| update_avx2(t, h, r, c, b))),
        ));
    }
    kernels
}

/// `input` added in pieces of `piece` bytes, as `Unbounded::add_bytes` does
/// with `kernel` for every long piece, or by `Unbounded` itself.
fn mac(key: &[u8; 32], input: &[u8], piece: usize, kernel: &Option<Kernel>) -> [u8; 16] {
    let mut stream = Unbounded::new(key);
    for chunk in input.chunks(piece.max(1)) {
        match kernel {
            Some(kernel) if chunk.len() >= VG_FROM => {
                let whole = stream.count.wrapping_add(15) & !15;
                stream.count = stream.count.wrapping_add(chunk.len() as u64);
                stream
                    .poly
                    .add_bytes_by(chunk, |h, r, blocks| kernel(h, r, whole, blocks));
            }
            _ => stream.add_bytes(chunk),
        }
    }
    ct::into_public(stream.finish())
}

fn reference(key: &[u8; 32], input: &[u8]) -> [u8; 16] {
    let mut reference = Poly1305::new(key);
    reference.add_bytes(input);
    ct::into_public(reference.finish())
}

#[test]
fn aws_lc() {
    for test in file_test::tests("aws-lc/crypto/poly1305/poly1305_tests.txt") {
        let key: [u8; 32] = test.bytes("Key").try_into().unwrap();
        let input = test.bytes("Input");
        let expected = test.bytes("MAC");
        for (name, kernel) in kernels() {
            for piece in [input.len(), input.len() / 3 + 1] {
                assert_eq!(
                    mac(&key, &input, piece, &kernel),
                    &expected[..],
                    "{name} {piece} {test}"
                );
            }
        }
    }
}

// Key and message are secret so that `admin/ctgrind` checks that every
// path runs in constant time.
#[test]
fn stream_matches_26_bit_limbs_across_splits() {
    let mut key = core::array::from_fn(|i| (i as u8).wrapping_mul(37).wrapping_add(11));
    let mut message: Vec<u8> = (0..16384u32)
        .map(|i| (i.wrapping_mul(0x9e37_79b9) >> 23) as u8)
        .collect();
    ct::secret_slice(&mut key);
    ct::secret_slice(&mut message);

    for (name, kernel) in kernels() {
        for len in [
            0, 1, 15, 16, 17, 63, 64, 511, 512, 513, 527, 1023, 1350, 4096, 16384,
        ] {
            let input = &message[..len];
            let expected = reference(&key, input);
            for piece in [len, 1, 7, 16, 31, 127, 511, 512, 513, 1350] {
                if len > 1024 && piece < 127 {
                    continue;
                }
                assert_eq!(
                    mac(&key, input, piece, &kernel),
                    expected,
                    "{name}: {len} bytes in pieces of {piece}"
                );
            }
        }

        // A buffered prefix of every length before a long piece, then a tail.
        for prefix in 0..=33 {
            let input = &message[..1500];
            let mut stream = Unbounded::new(&key);
            for chunk in [
                &input[..prefix],
                &input[prefix..prefix + 1100],
                &input[prefix + 1100..],
            ] {
                match &kernel {
                    Some(kernel) if chunk.len() >= VG_FROM => {
                        let whole = stream.count.wrapping_add(15) & !15;
                        stream.count = stream.count.wrapping_add(chunk.len() as u64);
                        stream
                            .poly
                            .add_bytes_by(chunk, |h, r, b| kernel(h, r, whole, b));
                    }
                    _ => stream.add_bytes(chunk),
                }
            }
            assert_eq!(
                ct::into_public(stream.finish()),
                reference(&key, input),
                "{name}: prefix {prefix}"
            );
        }
    }
}

// All-ones keys and messages keep the accumulator near its bound, so the
// reduction before each VG call and after it carries the furthest.
#[test]
fn ones_carry_far() {
    let mut key = [0xff; 32];
    let mut message = [0xff; 4128];
    ct::secret_slice(&mut key);
    ct::secret_slice(&mut message);
    for (name, kernel) in kernels() {
        for len in [512, 1023, 1024, 2063, 4128] {
            let expected = reference(&key, &message[..len]);
            for piece in [len, 35, 515] {
                assert_eq!(
                    mac(&key, &message[..len], piece, &kernel),
                    expected,
                    "{name}: {len} in {piece}"
                );
            }
        }
    }
}

// VG's AVX-512 IFMA update, which valgrind cannot run, through `Unbounded`
// with a secret key and message, for `admin/ct-sde`: a buffered prefix, a
// long piece that it hands to VG after topping up the block, and a tail.
#[test]
#[ignore = "admin/ct-sde runs it under Intel SDE"]
fn ct_sde_poly1305() {
    let mut rng = Rng(ct_sde::seed());
    HaveIfmaForVgPoly1305::check().expect("AVX-512 IFMA");
    let key: [u8; 32] = core::array::from_fn(|_| rng.next() as u8);
    let msg: Vec<u8> = (0..3 + 1100 + 9).map(|_| rng.next() as u8).collect();
    ct_sde::traced(|| {
        let mut stream = Unbounded::new(&key);
        for piece in [&msg[..3], &msg[3..1103], &msg[1103..]] {
            stream.add_bytes(piece);
        }
        stream.finish()
    });
}

// The Rust around both VG updates, each stubbed by its contract
// (`proofs/Rind/X86_64/VgPoly1305Ct.lean`), under a secret key and message:
// a buffered prefix, then a long piece of every length over two blocks,
// whose tail `finish` hashes. The dispatch, forced, picks the IFMA update;
// `test::binsec::ct_binsec_chacha20_poly1305_sealer` reaches the AVX2 one
// through it, unstubbed.
#[test]
#[ignore = "admin/ct-binsec runs it under BINSEC"]
fn ct_binsec_poly1305_vg() {
    use crate::low::ct_binsec::{checked, length};

    crate::low::force_vg_contracts();
    let avx2 = HaveAvx2::check().unwrap();
    checked(|| {
        let key = ct::into_secret([1; 32]);
        let msg = ct::into_secret([2; 3 + VG_FROM + 31]);
        let (prefix, piece) = msg.split_at(3);
        let piece = &piece[..VG_FROM + length(31)];

        let mut stream = Unbounded::new(&key);
        stream.add_bytes(prefix);
        stream.add_bytes(piece);
        core::hint::black_box(stream.finish());

        let mut stream = Unbounded::new(&key);
        stream.add_bytes(prefix);
        stream
            .poly
            .add_bytes_by(piece, |h, r, blocks| update_avx2(avx2, h, r, 16, blocks));
        core::hint::black_box(stream.finish());
    });
}
