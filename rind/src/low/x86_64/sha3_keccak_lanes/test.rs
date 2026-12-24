// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::super::cpu::HaveAvx512Vl;
use super::*;

/// Eight distinct states, no two lanes alike.
fn states() -> [[u64; 25]; 8] {
    core::array::from_fn(|j| {
        core::array::from_fn(|i| ((j * 25 + i + 1) as u64).wrapping_mul(0xbf58476d1ce4e5b9))
    })
}

fn rows<const N: usize>(a: &[[u64; 25]; 8]) -> [[u64; N]; 25] {
    core::array::from_fn(|i| core::array::from_fn(|j| a[j][i]))
}

/// Each state permuted alone.
fn permuted(mut a: [[u64; 25]; 8]) -> [[u64; 25]; 8] {
    for state in &mut a {
        super::super::sha3_keccak_f1600::sha3_keccak_f1600(state, &crate::mid::sha3::RC);
    }
    a
}

#[test]
fn permutes_each_state() {
    if HaveAvx512Vl::check().is_none() {
        return;
    }
    let want = permuted(states());
    let mut eight = rows::<8>(&states());
    // SAFETY: AVX-512 F was checked above.
    unsafe { permute8(&mut eight, &CONSTANTS) };
    assert_eq!(eight, rows::<8>(&want));
    #[cfg(feature = "slh-dsa")]
    {
        let mut four = rows::<4>(&states());
        // SAFETY: AVX-512 F and VL were checked above.
        unsafe { permute4(&mut four, &CONSTANTS) };
        assert_eq!(four, rows::<4>(&want));

        let mut block = states();
        for state in &mut block {
            state[17..].fill(0);
        }
        let before = rows::<8>(&block);
        let after = rows::<8>(&permuted(block));
        let mut got = *before.first_chunk::<17>().unwrap();
        // SAFETY: AVX-512 F was checked above.
        unsafe { absorb8(&mut got, &CONSTANTS) };
        assert_eq!(got[..4], after[..4]);
        assert_eq!(got[4..], before[4..17]);
    }
}

#[test]
fn transposes() {
    if HaveAvx512Vl::check().is_none() {
        return;
    }
    let (mut inner, mut outer) = ([[0; 8]; 25], [[0; 25]; 8]);
    // SAFETY: AVX-512 F was checked above.
    unsafe { interleave(&mut inner, &states()) };
    assert_eq!(inner, rows(&states()));
    // SAFETY: AVX-512 F was checked above.
    unsafe { deinterleave(&mut outer, &inner) };
    assert_eq!(outer, states());
}

#[cfg(feature = "slh-dsa")]
#[test]
fn writes_digests() {
    if super::super::cpu::HaveAvx2::check().is_none() {
        return;
    }
    let want: [[u8; 32]; 8] =
        states().map(|a| core::array::from_fn(|i| a[i / 8].to_le_bytes()[i % 8]));
    let (mut four, mut eight) = ([[0; 32]; 4], [[0; 32]; 8]);
    // SAFETY: AVX2 was checked above.
    unsafe {
        digests4(&mut four, &rows::<4>(&states()));
        digests8(&mut eight, rows::<8>(&states()).first_chunk().unwrap());
    }
    assert_eq!(four, want[..4]);
    assert_eq!(eight, want);
}
