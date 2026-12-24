// Ported from XKCP's KeccakP-1600-times4-SIMD256.c, by the Keccak team
// (Guido Bertoni, Joan Daemen, Michaël Peeters, Gilles Van Assche, and Ronny
// Van Keer), under CC0-1.0.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SLH-DSA's one-block SHAKE256 hashes, four at once.
//!
//! The inputs' words go straight into four interleaved states. `permute` runs
//! the rounds with AVX2, a port of XKCP's
//! `KeccakP1600times4_PermuteAll_24rounds`, which the SPHINCS+ team's AVX2 build
//! runs. `permute4` runs them with AVX-512 VL, which rotates in one instruction
//! and holds a whole state in registers.
//!
//! `proofs/Rind/X86_64/Shake4xAvx2.lean` proves both compute FIPS 202's
//! SHAKE256, and neither takes time that depends on the inputs.

use super::cpu::{HaveAvx2, HaveAvx512Vl};
use super::sha3_keccak_lanes::{CONSTANTS, digests4, permute4};

/// SHAKE256 of four one-block inputs, each `inputs[j]`'s parts in turn, its
/// first 32 bytes to `out[j]`. Each part is a whole number of 64-bit words,
/// the four inputs' parts agree in length, and they total under the rate.
pub(crate) fn sha3_keccak4x_shake256<const P: usize>(
    _: HaveAvx2,
    inputs: &[[&[u8]; P]; 4],
    out: &mut [[u8; 32]; 4],
) {
    match HaveAvx512Vl::check() {
        // SAFETY: the token proves AVX-512 F and VL, with AVX2.
        Some(_) => unsafe { shake256_vl(inputs, out) },
        // SAFETY: the token proves AVX2.
        None => unsafe { shake256(inputs, out) },
    }
}

/// `sha3_keccak4x_shake256` with AVX2.
#[target_feature(enable = "avx2")]
fn shake256<const P: usize>(inputs: &[[&[u8]; P]; 4], out: &mut [[u8; 32]; 4]) {
    let mut a = load(inputs);
    permute(&mut a.0, &CONSTANTS);
    digests4(out, &a.0);
}

/// `sha3_keccak4x_shake256` with AVX-512 VL.
#[target_feature(enable = "avx2,avx512f,avx512vl")]
fn shake256_vl<const P: usize>(inputs: &[[&[u8]; P]; 4], out: &mut [[u8; 32]; 4]) {
    let mut a = load(inputs);
    permute4(&mut a.0, &CONSTANTS);
    digests4(out, &a.0);
}

/// Four interleaved states, aligned so that no vector crosses a cache line.
#[repr(C, align(64))]
struct Lanes([[u64; 4]; 25]);

/// The four states after absorbing the inputs and SHAKE's padding.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    reason = "the four inputs' parts total under the rate, so w < RATE_WORDS"
)]
fn load<const P: usize>(inputs: &[[&[u8]; P]; 4]) -> Lanes {
    let mut a = Lanes([[0; 4]; 25]);
    let w = absorb(inputs, 0, &mut a.0, 0);
    // SHAKE's padding: its domain bits and first 1 after the input,
    // and the last bit of the rate.
    a.0[w] = [0x1F; 4];
    let [l0, l1, l2, l3] = a.0[RATE_WORDS - 1];
    a.0[RATE_WORDS - 1] = [l0 ^ LAST, l1 ^ LAST, l2 ^ LAST, l3 ^ LAST];
    a
}

/// The 24 rounds on four interleaved states, after which `a`'s first five rows
/// are those of the permuted states; the rest are left as they were two rounds
/// before. `k` is `CONSTANTS`.
///
/// XKCP's rounds, in which round `r` reads the state at RDI and writes the
/// next at RSI, two buffers that alternate: `a` and 800 bytes of the stack,
/// so the 24th writes `a` again. YMM0–YMM4 hold θ's column parities
/// (`c`), YMM5–YMM9 its mixes (`d`), and YMM10–YMM14 a row's five lanes
/// after ρ and π (`b`). A round writes its first row while computing the
/// parities of the next, after which EAX counts the rounds left: the 24th
/// stops after its first row, which is all the digests read.
//
// `proofs/verified-garbage/RindIsa/X86_64/KeccakPermute.lean` builds the same
// instructions, `admin/prove lean` checks their bytes, and
// `proofs/Rind/X86_64/KeccakPermuteProof.lean` proves them.
#[target_feature(enable = "avx2")]
#[inline(never)]
fn permute(a: &mut [[u64; 4]; 25], k: &[u64; 104]) {
    // SAFETY: AVX2 is enabled. The block reads the 800 bytes of `a`, the 832
    // of `k`, and writes `a` and the 800 it reserves below the stack pointer,
    // which it restores.
    unsafe {
        core::arch::asm!(
            "mov r11, rsp",
            "and rsp, -32",
            "sub rsp, 800",
            "mov rsi, rsp",
            "lea rdx, [r8 + 64]",
            "mov eax, 24",
            "vmovdqu ymm0, [rdi]",
            "vpxor ymm0, ymm0, [rdi + 160]",
            "vpxor ymm0, ymm0, [rdi + 320]",
            "vpxor ymm0, ymm0, [rdi + 480]",
            "vpxor ymm0, ymm0, [rdi + 640]",
            "vmovdqu ymm1, [rdi + 32]",
            "vpxor ymm1, ymm1, [rdi + 192]",
            "vpxor ymm1, ymm1, [rdi + 352]",
            "vpxor ymm1, ymm1, [rdi + 512]",
            "vpxor ymm1, ymm1, [rdi + 672]",
            "vmovdqu ymm2, [rdi + 64]",
            "vpxor ymm2, ymm2, [rdi + 224]",
            "vpxor ymm2, ymm2, [rdi + 384]",
            "vpxor ymm2, ymm2, [rdi + 544]",
            "vpxor ymm2, ymm2, [rdi + 704]",
            "vmovdqu ymm3, [rdi + 96]",
            "vpxor ymm3, ymm3, [rdi + 256]",
            "vpxor ymm3, ymm3, [rdi + 416]",
            "vpxor ymm3, ymm3, [rdi + 576]",
            "vpxor ymm3, ymm3, [rdi + 736]",
            "vmovdqu ymm4, [rdi + 128]",
            "vpxor ymm4, ymm4, [rdi + 288]",
            "vpxor ymm4, ymm4, [rdi + 448]",
            "vpxor ymm4, ymm4, [rdi + 608]",
            "vpxor ymm4, ymm4, [rdi + 768]",
            "jmp 3f",
            "2:",
            "vpxor ymm10, ymm8, [rdi + 96]",
            "vpsrlq ymm15, ymm10, 36",
            "vpsllq ymm10, ymm10, 28",
            "vpor ymm10, ymm10, ymm15",
            "vpxor ymm11, ymm9, [rdi + 288]",
            "vpsrlq ymm15, ymm11, 44",
            "vpsllq ymm11, ymm11, 20",
            "vpor ymm11, ymm11, ymm15",
            "vpxor ymm12, ymm5, [rdi + 320]",
            "vpsrlq ymm15, ymm12, 61",
            "vpsllq ymm12, ymm12, 3",
            "vpor ymm12, ymm12, ymm15",
            "vpxor ymm13, ymm6, [rdi + 512]",
            "vpsrlq ymm15, ymm13, 19",
            "vpsllq ymm13, ymm13, 45",
            "vpor ymm13, ymm13, ymm15",
            "vpxor ymm14, ymm7, [rdi + 704]",
            "vpsrlq ymm15, ymm14, 3",
            "vpsllq ymm14, ymm14, 61",
            "vpor ymm14, ymm14, ymm15",
            "vpandn ymm15, ymm11, ymm12",
            "vpxor ymm15, ymm15, ymm10",
            "vpxor ymm0, ymm0, ymm15",
            "vmovdqu [rsi + 160], ymm15",
            "vpandn ymm15, ymm12, ymm13",
            "vpxor ymm15, ymm15, ymm11",
            "vpxor ymm1, ymm1, ymm15",
            "vmovdqu [rsi + 192], ymm15",
            "vpandn ymm15, ymm13, ymm14",
            "vpxor ymm15, ymm15, ymm12",
            "vpxor ymm2, ymm2, ymm15",
            "vmovdqu [rsi + 224], ymm15",
            "vpandn ymm15, ymm14, ymm10",
            "vpxor ymm15, ymm15, ymm13",
            "vpxor ymm3, ymm3, ymm15",
            "vmovdqu [rsi + 256], ymm15",
            "vpandn ymm15, ymm10, ymm11",
            "vpxor ymm15, ymm15, ymm14",
            "vpxor ymm4, ymm4, ymm15",
            "vmovdqu [rsi + 288], ymm15",
            "vpxor ymm10, ymm6, [rdi + 32]",
            "vpsrlq ymm15, ymm10, 63",
            "vpsllq ymm10, ymm10, 1",
            "vpor ymm10, ymm10, ymm15",
            "vpxor ymm11, ymm7, [rdi + 224]",
            "vpsrlq ymm15, ymm11, 58",
            "vpsllq ymm11, ymm11, 6",
            "vpor ymm11, ymm11, ymm15",
            "vpxor ymm12, ymm8, [rdi + 416]",
            "vpsrlq ymm15, ymm12, 39",
            "vpsllq ymm12, ymm12, 25",
            "vpor ymm12, ymm12, ymm15",
            "vpxor ymm13, ymm9, [rdi + 608]",
            "vpshufb ymm13, ymm13, [r8]",
            "vpxor ymm14, ymm5, [rdi + 640]",
            "vpsrlq ymm15, ymm14, 46",
            "vpsllq ymm14, ymm14, 18",
            "vpor ymm14, ymm14, ymm15",
            "vpandn ymm15, ymm11, ymm12",
            "vpxor ymm15, ymm15, ymm10",
            "vpxor ymm0, ymm0, ymm15",
            "vmovdqu [rsi + 320], ymm15",
            "vpandn ymm15, ymm12, ymm13",
            "vpxor ymm15, ymm15, ymm11",
            "vpxor ymm1, ymm1, ymm15",
            "vmovdqu [rsi + 352], ymm15",
            "vpandn ymm15, ymm13, ymm14",
            "vpxor ymm15, ymm15, ymm12",
            "vpxor ymm2, ymm2, ymm15",
            "vmovdqu [rsi + 384], ymm15",
            "vpandn ymm15, ymm14, ymm10",
            "vpxor ymm15, ymm15, ymm13",
            "vpxor ymm3, ymm3, ymm15",
            "vmovdqu [rsi + 416], ymm15",
            "vpandn ymm15, ymm10, ymm11",
            "vpxor ymm15, ymm15, ymm14",
            "vpxor ymm4, ymm4, ymm15",
            "vmovdqu [rsi + 448], ymm15",
            "vpxor ymm10, ymm9, [rdi + 128]",
            "vpsrlq ymm15, ymm10, 37",
            "vpsllq ymm10, ymm10, 27",
            "vpor ymm10, ymm10, ymm15",
            "vpxor ymm11, ymm5, [rdi + 160]",
            "vpsrlq ymm15, ymm11, 28",
            "vpsllq ymm11, ymm11, 36",
            "vpor ymm11, ymm11, ymm15",
            "vpxor ymm12, ymm6, [rdi + 352]",
            "vpsrlq ymm15, ymm12, 54",
            "vpsllq ymm12, ymm12, 10",
            "vpor ymm12, ymm12, ymm15",
            "vpxor ymm13, ymm7, [rdi + 544]",
            "vpsrlq ymm15, ymm13, 49",
            "vpsllq ymm13, ymm13, 15",
            "vpor ymm13, ymm13, ymm15",
            "vpxor ymm14, ymm8, [rdi + 736]",
            "vpshufb ymm14, ymm14, [r8 + 32]",
            "vpandn ymm15, ymm11, ymm12",
            "vpxor ymm15, ymm15, ymm10",
            "vpxor ymm0, ymm0, ymm15",
            "vmovdqu [rsi + 480], ymm15",
            "vpandn ymm15, ymm12, ymm13",
            "vpxor ymm15, ymm15, ymm11",
            "vpxor ymm1, ymm1, ymm15",
            "vmovdqu [rsi + 512], ymm15",
            "vpandn ymm15, ymm13, ymm14",
            "vpxor ymm15, ymm15, ymm12",
            "vpxor ymm2, ymm2, ymm15",
            "vmovdqu [rsi + 544], ymm15",
            "vpandn ymm15, ymm14, ymm10",
            "vpxor ymm15, ymm15, ymm13",
            "vpxor ymm3, ymm3, ymm15",
            "vmovdqu [rsi + 576], ymm15",
            "vpandn ymm15, ymm10, ymm11",
            "vpxor ymm15, ymm15, ymm14",
            "vpxor ymm4, ymm4, ymm15",
            "vmovdqu [rsi + 608], ymm15",
            "vpxor ymm10, ymm7, [rdi + 64]",
            "vpsrlq ymm15, ymm10, 2",
            "vpsllq ymm10, ymm10, 62",
            "vpor ymm10, ymm10, ymm15",
            "vpxor ymm11, ymm8, [rdi + 256]",
            "vpsrlq ymm15, ymm11, 9",
            "vpsllq ymm11, ymm11, 55",
            "vpor ymm11, ymm11, ymm15",
            "vpxor ymm12, ymm9, [rdi + 448]",
            "vpsrlq ymm15, ymm12, 25",
            "vpsllq ymm12, ymm12, 39",
            "vpor ymm12, ymm12, ymm15",
            "vpxor ymm13, ymm5, [rdi + 480]",
            "vpsrlq ymm15, ymm13, 23",
            "vpsllq ymm13, ymm13, 41",
            "vpor ymm13, ymm13, ymm15",
            "vpxor ymm14, ymm6, [rdi + 672]",
            "vpsrlq ymm15, ymm14, 62",
            "vpsllq ymm14, ymm14, 2",
            "vpor ymm14, ymm14, ymm15",
            "vpandn ymm15, ymm11, ymm12",
            "vpxor ymm15, ymm15, ymm10",
            "vpxor ymm0, ymm0, ymm15",
            "vmovdqu [rsi + 640], ymm15",
            "vpandn ymm15, ymm12, ymm13",
            "vpxor ymm15, ymm15, ymm11",
            "vpxor ymm1, ymm1, ymm15",
            "vmovdqu [rsi + 672], ymm15",
            "vpandn ymm15, ymm13, ymm14",
            "vpxor ymm15, ymm15, ymm12",
            "vpxor ymm2, ymm2, ymm15",
            "vmovdqu [rsi + 704], ymm15",
            "vpandn ymm15, ymm14, ymm10",
            "vpxor ymm15, ymm15, ymm13",
            "vpxor ymm3, ymm3, ymm15",
            "vmovdqu [rsi + 736], ymm15",
            "vpandn ymm15, ymm10, ymm11",
            "vpxor ymm15, ymm15, ymm14",
            "vpxor ymm4, ymm4, ymm15",
            "vmovdqu [rsi + 768], ymm15",
            "xchg rdi, rsi",
            "add rdx, 32",
            "3:",
            "vpsrlq ymm15, ymm1, 63",
            "vpaddq ymm5, ymm1, ymm1",
            "vpor ymm5, ymm5, ymm15",
            "vpxor ymm5, ymm5, ymm4",
            "vpsrlq ymm15, ymm2, 63",
            "vpaddq ymm6, ymm2, ymm2",
            "vpor ymm6, ymm6, ymm15",
            "vpxor ymm6, ymm6, ymm0",
            "vpsrlq ymm15, ymm3, 63",
            "vpaddq ymm7, ymm3, ymm3",
            "vpor ymm7, ymm7, ymm15",
            "vpxor ymm7, ymm7, ymm1",
            "vpsrlq ymm15, ymm4, 63",
            "vpaddq ymm8, ymm4, ymm4",
            "vpor ymm8, ymm8, ymm15",
            "vpxor ymm8, ymm8, ymm2",
            "vpsrlq ymm15, ymm0, 63",
            "vpaddq ymm9, ymm0, ymm0",
            "vpor ymm9, ymm9, ymm15",
            "vpxor ymm9, ymm9, ymm3",
            "vpxor ymm10, ymm5, [rdi]",
            "vpxor ymm11, ymm6, [rdi + 192]",
            "vpsrlq ymm15, ymm11, 20",
            "vpsllq ymm11, ymm11, 44",
            "vpor ymm11, ymm11, ymm15",
            "vpxor ymm12, ymm7, [rdi + 384]",
            "vpsrlq ymm15, ymm12, 21",
            "vpsllq ymm12, ymm12, 43",
            "vpor ymm12, ymm12, ymm15",
            "vpxor ymm13, ymm8, [rdi + 576]",
            "vpsrlq ymm15, ymm13, 43",
            "vpsllq ymm13, ymm13, 21",
            "vpor ymm13, ymm13, ymm15",
            "vpxor ymm14, ymm9, [rdi + 768]",
            "vpsrlq ymm15, ymm14, 50",
            "vpsllq ymm14, ymm14, 14",
            "vpor ymm14, ymm14, ymm15",
            "vpandn ymm0, ymm11, ymm12",
            "vpxor ymm0, ymm0, ymm10",
            "vpxor ymm0, ymm0, [rdx]",
            "vmovdqu [rsi], ymm0",
            "vpandn ymm1, ymm12, ymm13",
            "vpxor ymm1, ymm1, ymm11",
            "vmovdqu [rsi + 32], ymm1",
            "vpandn ymm2, ymm13, ymm14",
            "vpxor ymm2, ymm2, ymm12",
            "vmovdqu [rsi + 64], ymm2",
            "vpandn ymm3, ymm14, ymm10",
            "vpxor ymm3, ymm3, ymm13",
            "vmovdqu [rsi + 96], ymm3",
            "vpandn ymm4, ymm10, ymm11",
            "vpxor ymm4, ymm4, ymm14",
            "vmovdqu [rsi + 128], ymm4",
            "sub eax, 1",
            "jnz 2b",
            "mov rsp, r11",
            inout("rdi") a.as_mut_ptr() => _,
            in("r8") k.as_ptr(),
            out("rax") _,
            out("rdx") _,
            out("rsi") _,
            out("r11") _,
            out("ymm0") _,
            out("ymm1") _,
            out("ymm2") _,
            out("ymm3") _,
            out("ymm4") _,
            out("ymm5") _,
            out("ymm6") _,
            out("ymm7") _,
            out("ymm8") _,
            out("ymm9") _,
            out("ymm10") _,
            out("ymm11") _,
            out("ymm12") _,
            out("ymm13") _,
            out("ymm14") _,
            out("ymm15") _,
        );
    }
}

/// Absorbs parts `p` onward of the four inputs into `a` from word `w`, and
/// returns the word after them.
//
// Recursive rather than a loop, which the translation `proofs/` reads takes
// in no function holding the inputs' borrowed slices; LLVM makes it a loop.
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "p < P, and p + 1 <= P"
)]
fn absorb<const P: usize>(
    inputs: &[[&[u8]; P]; 4],
    p: usize,
    a: &mut [[u64; 4]; 25],
    w: usize,
) -> usize {
    if p < P {
        let w = part(a, w, inputs[0][p], inputs[1][p], inputs[2][p], inputs[3][p]);
        absorb(inputs, p + 1, a, w)
    } else {
        w
    }
}

/// Writes one part of each of the four inputs to `a` from word `w`, and
/// returns the word after it.
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "the four parts agree in length, and with those before them total under the rate, so w + k < RATE_WORDS"
)]
fn part(a: &mut [[u64; 4]; 25], w: usize, p0: &[u8], p1: &[u8], p2: &[u8], p3: &[u8]) -> usize {
    let n = p0.len() / 8;
    let l0 = &p0.as_chunks::<8>().0[..n];
    let l1 = &p1.as_chunks::<8>().0[..n];
    let l2 = &p2.as_chunks::<8>().0[..n];
    let l3 = &p3.as_chunks::<8>().0[..n];
    let mut k = 0;
    while k < n {
        a[w + k] = [
            u64::from_le_bytes(l0[k]),
            u64::from_le_bytes(l1[k]),
            u64::from_le_bytes(l2[k]),
            u64::from_le_bytes(l3[k]),
        ];
        k += 1;
    }
    w + n
}

/// SHAKE256's rate, in 64-bit words: 136 bytes.
const RATE_WORDS: usize = 17;

/// The last bit of the rate, in its last word.
const LAST: u64 = 1 << 63;

#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {
    if HaveAvx2::check().is_some() {
        // SAFETY: AVX2 was checked above.
        unsafe { crate::low::abi::call!(unsafe permute, &mut [[0; 4]; 25], &CONSTANTS) };
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod test;
