// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

/// Four inputs of `parts` (byte lengths) from `bytes`, each lane its own.
fn inputs(bytes: &[u8], parts: [usize; 3]) -> [[&[u8]; 3]; 4] {
    core::array::from_fn(|j| {
        let mut at = j * 200;
        parts.map(|len| {
            at += len;
            &bytes[at - len..at]
        })
    })
}

/// `inputs` with lane 0's first and last parts in every lane, as PRF
/// passes the same `PK.seed` and `SK.seed` to each.
fn shared(mut inputs: [[&[u8]; 3]; 4]) -> [[&[u8]; 3]; 4] {
    let [first, _, last] = inputs[0];
    for lane in &mut inputs {
        lane[0] = first;
        lane[2] = last;
    }
    inputs
}

/// SHAKE256's first 32 bytes of `input`, one state at a time.
fn want(input: &[&[u8]; 3]) -> [u8; 32] {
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
    super::super::sha3_keccak_f1600::sha3_keccak_f1600(&mut state, &crate::mid::sha3::RC);
    core::array::from_fn(|i| state[i / 8].to_le_bytes()[i % 8])
}

// Each copy against four one-state permutations, directly, since a CPU
// with AVX-512 VL runs only its own, at SLH-DSA's part sizes and the
// edges of a block.
#[test]
fn matches_one_state_at_a_time() {
    if HaveAvx2::check().is_none() {
        return;
    }
    let vl = HaveAvx512Vl::check().is_some();
    let bytes: [u8; 800] = core::array::from_fn(|i| {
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
        for inputs in [inputs(&bytes, parts), shared(inputs(&bytes, parts))] {
            let want = inputs.each_ref().map(want);
            let mut got = [[0u8; 32]; 4];
            // SAFETY: AVX2 was checked above.
            unsafe { shake256(&inputs, &mut got) };
            assert_eq!(got, want, "{parts:?}");
            if vl {
                // Starts as the complement of each digest, so a lane the
                // VL copy leaves unwritten fails.
                let mut got = want.map(|d| d.map(|b| !b));
                // SAFETY: AVX-512 F and VL were checked above.
                unsafe { shake256_vl(&inputs, &mut got) };
                assert_eq!(got, want, "{parts:?} VL");
            }
        }
    }
}

// The digest arrays have byte alignment. Put the first store one byte past
// a 32-byte boundary, with a guard at each end of the complete output.
#[test]
fn unaligned_digests() {
    #[repr(C, align(32))]
    struct Guarded<const N: usize>(u8, [[u8; 32]; N], u8);

    let Some(avx2) = HaveAvx2::check() else {
        return;
    };
    let words: [[u8; 8]; 8] = core::array::from_fn(|i| [i as u8; 8]);
    let lanes = words.each_ref().map(|word| [word.as_slice(), &[], &[]]);
    let expected = lanes.each_ref().map(want);
    let mut four = Guarded(0xAB, [[0; 32]; 4], 0xCD);
    sha3_keccak4x_shake256(avx2, lanes.first_chunk().unwrap(), &mut four.1);
    assert_eq!(four.1, expected[..4]);
    assert_eq!((four.0, four.2), (0xAB, 0xCD));

    if let Some(vl) = HaveAvx512Vl::check() {
        let mut eight = Guarded(0xAB, [[0; 32]; 8], 0xCD);
        super::super::sha3_keccak8_f1600::sha3_keccak8x_shake256(&lanes, &mut eight.1, vl);
        assert_eq!(eight.1, expected);
        assert_eq!((eight.0, eight.2), (0xAB, 0xCD));
    }
}

// What valgrind hides: the AVX-512 VL copy runs on secret blocks
// (`shake256_xn` hashes SK.seed), so `admin/ct-sde` compares its traces
// for two seeds. The AVX2 copy runs under ctgrind.
#[test]
#[ignore = "admin/ct-sde runs it under Intel SDE"]
fn ct_sde_keccak4x_vl() {
    use super::super::ct_sde;
    assert!(HaveAvx512Vl::check().is_some(), "AVX-512 VL");
    let mut x = ct_sde::seed();
    let bytes: [u8; 800] = core::array::from_fn(|_| {
        x = x.wrapping_mul(0x9e3779b97f4a7c15).wrapping_add(1);
        (x >> 56) as u8
    });
    // F's and H's own lanes, and PRF's shared seeds.
    let inputs = [
        inputs(&bytes, [16, 32, 16]),
        shared(inputs(&bytes, [16, 32, 16])),
    ];
    // Returned, so `traced`'s `black_box` keeps every digest's stores
    // and the permutations feeding them between its marks.
    ct_sde::traced(|| {
        inputs.each_ref().map(|inputs| {
            let mut out = [[0u8; 32]; 4];
            // SAFETY: AVX-512 F and VL were checked above.
            unsafe { shake256_vl(inputs, &mut out) };
            out
        })
    });
}
