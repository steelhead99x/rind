// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::mid::sha3::RC;

/// SHAKE256's first 32 bytes of `input`, one state at a time.
#[cfg(feature = "slh-dsa")]
fn one_state(input: &[&[u8]; 3]) -> [u8; 32] {
    let mut block = [0u8; 136];
    let mut at = 0;
    for part in input {
        block[at..at + part.len()].copy_from_slice(part);
        at += part.len();
    }
    block[at] = 0x1F;
    block[135] |= 0x80;
    let mut state = [0u64; 25];
    for (word, bytes) in state.iter_mut().zip(block.as_chunks::<8>().0) {
        *word = u64::from_le_bytes(*bytes);
    }
    super::super::sha3_keccak_f1600::sha3_keccak_f1600(&mut state, &RC);
    core::array::from_fn(|i| state[i / 8].to_le_bytes()[i % 8])
}

/// Eight inputs of `parts` (byte lengths) from `bytes`, each lane its own.
#[cfg(feature = "slh-dsa")]
fn inputs(bytes: &[u8], parts: [usize; 3]) -> [[&[u8]; 3]; 8] {
    core::array::from_fn(|j| {
        let mut at = j * 140;
        parts.map(|len| {
            at += len;
            &bytes[at - len..at]
        })
    })
}

// Eight inputs against eight one-state permutations, at SLH-DSA's part
// sizes and the edges of a block.
#[cfg(feature = "slh-dsa")]
#[test]
fn shake256_matches_one_state_at_a_time() {
    let Some(vl) = HaveAvx512Vl::check() else {
        return;
    };
    let bytes: [u8; 1200] = core::array::from_fn(|i| {
        (i as u64).wrapping_mul(0x9e3779b97f4a7c15) as u8 ^ (i >> 8) as u8
    });
    for parts in [
        [16, 32, 16],
        [24, 32, 48],
        [32, 32, 64],
        [0, 0, 0],
        [8, 0, 0],
        [0, 0, 128],
        [64, 32, 32],
    ] {
        let inputs = inputs(&bytes, parts);
        let want = inputs.each_ref().map(one_state);
        let mut got = [[0u8; 32]; 8];
        sha3_keccak8x_shake256(&inputs, &mut got, vl);
        assert_eq!(got, want, "{parts:?}");
    }
}

// What valgrind hides: SLH-DSA's eight-way hashes take SK.seed, so
// `admin/ct-sde` compares their traces for two seeds.
#[cfg(feature = "slh-dsa")]
#[test]
#[ignore = "admin/ct-sde runs it under Intel SDE"]
fn ct_sde_keccak8x() {
    let vl = HaveAvx512Vl::check().expect("AVX-512 VL");
    let mut x = super::super::ct_sde::seed();
    let bytes: [u8; 1200] = core::array::from_fn(|_| {
        x = x.wrapping_mul(0x9e3779b97f4a7c15).wrapping_add(1);
        (x >> 56) as u8
    });
    let inputs = inputs(&bytes, [16, 32, 16]);
    // Returned, so `traced`'s `black_box` keeps the digests' stores and
    // the permutation feeding them between its marks.
    super::super::ct_sde::traced(|| {
        let mut out = [[0u8; 32]; 8];
        sha3_keccak8x_shake256(&inputs, &mut out, vl);
        out
    });
}

// Every count of states, each against the one-state routine, with
// AVX-512 and, as `generic::keccak8` runs it, without.
#[test]
fn matches_one_at_a_time() {
    let states: [[u64; 25]; 8] = core::array::from_fn(|j| {
        core::array::from_fn(|i| ((j * 25 + i) as u64).wrapping_mul(0xbf58476d1ce4e5b9))
    });
    let mut want = states;
    for a in want.iter_mut() {
        super::super::sha3_keccak_f1600::sha3_keccak_f1600(a, &RC);
    }
    for n in 1..=8 {
        let mut got = states;
        sha3_keccak_nof8_f1600(&mut got, n, &RC);
        assert_eq!(got[..n], want[..n], "{n} states");
        let mut got = states;
        crate::low::generic::keccak8::sha3_keccak_nof8_f1600(&mut got, n, &RC);
        assert_eq!(got[..n], want[..n], "{n} states, four at a time");
    }
}
