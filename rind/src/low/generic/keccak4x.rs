// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// SHAKE256 of four one-block inputs, each `inputs[j]`'s parts in turn, its
/// first 32 bytes to `out[j]`, with AVX2; otherwise `false`, leaving `out`
/// alone. Each part is a whole number of 64-bit words, the inputs' parts
/// agree in length, and they total under the rate.
pub(crate) fn sha3_keccak4x_shake256<const P: usize>(
    inputs: &[[&[u8]; P]; 4],
    rc: &[u64; 24],
    out: &mut [[u8; 32]; 4],
) -> bool {
    #[cfg(rind_backend = "x86_64")]
    if let Some(avx2) = super::super::x86_64::cpu::HaveAvx2::check() {
        super::super::x86_64::sha3_keccak4x_avx2::sha3_keccak4x_shake256(avx2, inputs, rc, out);
        return true;
    }
    let _ = (inputs, rc, out);
    false
}

/// [`sha3_keccak4x_shake256`] of eight inputs, with AVX-512, whose eight-way
/// Keccak-f takes them at once; otherwise `false`.
pub(crate) fn sha3_keccak8x_shake256<const P: usize>(
    inputs: &[[&[u8]; P]; 8],
    rc: &[u64; 24],
    out: &mut [[u8; 32]; 8],
) -> bool {
    #[cfg(rind_backend = "x86_64")]
    if let Some(vl) = super::super::x86_64::cpu::HaveAvx512Vl::check() {
        super::super::x86_64::sha3_keccak8_f1600::sha3_keccak8x_shake256(inputs, rc, out, vl);
        return true;
    }
    let _ = (inputs, rc, out);
    false
}

/// Whether [`sha3_keccak8x_shake256`] runs, so SLH-DSA hashes eight lanes at
/// once.
pub(crate) fn sha3_keccak8x_available() -> bool {
    #[cfg(rind_backend = "x86_64")]
    return super::super::x86_64::cpu::HaveAvx512Vl::check().is_some();
    #[cfg(not(rind_backend = "x86_64"))]
    false
}
