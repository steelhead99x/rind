// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
// AVX2 kernel inspired by YuriMyakotin/ChaCha20-SIMD

//! ChaCha20. Where the CPU has AVX2: from 256 bytes, pyca/verified-garbage's
//! AVX2 routine, or its AVX-512 VL one where the CPU has that too, imported
//! by `admin/import-vg`; below that, rind's two-block AVX2 kernel from two
//! blocks, and HACL*'s verified rounds in general-purpose registers for one.
//! VG's AVX2 routine runs what follows its eight-block loop on four-, two-,
//! and one-block paths, which lost to the kernel, so on either routine a
//! remainder of 65 to 255 bytes after the last whole 512-byte group runs on
//! the kernel. Where the CPU has SSSE3 but not AVX2, aws-lc's `chacha-x86_64`
//! SSSE3 routine, four blocks at a time, above 128 bytes, as aws-lc runs it,
//! imported by `admin/import-aws-lc`; otherwise HACL*'s rounds, where aws-lc
//! runs integer code.
//!
//! verified-garbage proves its routines correct and constant time in Lean,
//! over its own models of the instructions, which `admin/prove vg`
//! cosimulates. `proofs/Rind/X86_64/VgChaCha20.lean` restates VG's theorems
//! as axioms and proves the glue around them, `proofs/Rind/X86_64/ChaCha20Avx2.lean`
//! proves the kernel against RFC 8439 over Lean models of its intrinsics,
//! which `admin/prove` tests against the CPU, and
//! `proofs/Rind/X86_64/ChaCha20Cipher.lean` proves the bytes `cipher` writes
//! at every length the block counter covers on those, HACL*'s rounds, and the
//! aws-lc SSSE3 routine, whose object code
//! `proofs/hol-light/x86_64/chacha20_ctr32_ssse3_4x.ml` proves against RFC
//! 8439 in HOL Light, of the `x86_64-unknown-linux-gnu` build, in place on a nonempty buffer.

use core::arch::x86_64::*;
use core::mem::MaybeUninit;

use super::cpu::{HaveAvx2, HaveAvx512Vl, HaveSsse3};
use super::vg;
use crate::low::generic::chacha20;

pub(crate) struct ChaCha20 {
    /// As little-endian words, which on x86_64 are also the bytes VG reads.
    key: [u32; 8],
    /// The block counter, then the 96-bit nonce.
    counter_nonce: [u32; 4],
    vg: Option<Vg>,
    ssse3: Option<HaveSsse3>,
}

/// Which of verified-garbage's routines the CPU runs.
#[derive(Clone, Copy)]
enum Vg {
    Avx2(HaveAvx2),
    Avx512Vl(HaveAvx512Vl),
}

impl ChaCha20 {
    /// `nonce` is the little-endian block counter followed by the 96-bit nonce.
    pub(crate) fn new(key: &[u8; 32], nonce: &[u8; 16]) -> Self {
        Self {
            key: words(key),
            counter_nonce: words(nonce),
            vg: match (HaveAvx512Vl::check(), HaveAvx2::check()) {
                (Some(t), _) => Some(Vg::Avx512Vl(t)),
                (None, Some(t)) => Some(Vg::Avx2(t)),
                (None, None) => None,
            },
            ssse3: HaveSsse3::check(),
        }
    }

    /// XORs the keystream into `buffer`, starting at the current block, then
    /// moves the counter past every block it touched.
    ///
    /// The 32-bit counter must not pass 2^32 - 1, which callers rule out
    /// with `mid::chacha20::check_counter`.
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "tail is len % 512 or 0, at most len"
    )]
    pub(crate) fn cipher(&mut self, buffer: &mut [u8]) {
        match (self.vg, self.ssse3, buffer.len()) {
            (Some(vg), _, len @ VG_MIN_LEN..) => {
                // VG's AVX2 routine runs what follows its eight-block loop
                // on narrower paths, which lose to the kernel for two to
                // four blocks.
                let tail = match len % 512 {
                    tail @ 65..VG_MIN_LEN => tail,
                    _ => 0,
                };
                let (whole, rest) = buffer.split_at_mut(len - tail);
                cipher_vg(vg, &self.key, &self.counter_nonce, whole);
                if !rest.is_empty() {
                    let mut counter_nonce = self.counter_nonce;
                    counter_nonce[0] = counter_nonce[0].wrapping_add((whole.len() / 64) as u32);
                    // SAFETY: either of VG's tokens proves the `avx2` cpu feature.
                    unsafe { cipher_avx2(&self.key, &counter_nonce, rest) };
                }
            }
            // SAFETY: either of VG's tokens proves the `avx2` cpu feature.
            (Some(_), _, 65..) => unsafe { cipher_avx2(&self.key, &self.counter_nonce, buffer) },
            // SAFETY: the buffer is at least `SSSE3_4X_MIN_LEN` bytes.
            (None, Some(t), SSSE3_4X_MIN_LEN..) => unsafe {
                cipher_ssse3_4x(t, &self.key, &self.counter_nonce, buffer)
            },
            // As in aws-lc, which runs integer code here. The kernel computes
            // one block as a single serial chain, which Zen 5's two-cycle
            // vector latency makes slower than this.
            _ => chacha20::cipher(&self.key, &self.counter_nonce, buffer),
        }
        self.counter_nonce[0] =
            self.counter_nonce[0].wrapping_add(buffer.len().div_ceil(64) as u32);
    }
}

/// verified-garbage's streaming state, which only its routines read or
/// write, and which they read only where they have written: 768 bytes,
/// aligned to a cache line as VG's own wrapper aligns it.
#[repr(C, align(64))]
struct VgState(MaybeUninit<[u64; 96]>);

// One wrapper per routine, each a single call, so that a proof can state
// each routine's contract about its own wrapper.
impl VgState {
    /// A state for `init` to start.
    #[inline(always)]
    fn uninit() -> Self {
        Self(MaybeUninit::uninit())
    }

    /// verified-garbage's `vg_chacha20_init`: starts the keystream for `key`
    /// at the block counter and nonce `counter_nonce`.
    #[inline(always)]
    fn init(&mut self, key: &[u32; 8], counter_nonce: &[u32; 4]) {
        // Little-endian words are the bytes VG reads.
        let (key, counter_nonce) = (
            key.as_ptr().cast::<[u8; 32]>(),
            counter_nonce.as_ptr().cast::<[u8; 16]>(),
        );
        // SAFETY: `self` is 768 writable bytes, `key` 32 readable bytes, and
        // `counter_nonce` 16. `self` is exclusively borrowed, so it overlaps
        // neither input, which VG lets overlap each other; and none overlaps
        // the return address or wraps the address space, as no object does.
        unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_chacha20_init::vg_chacha20_init)(self.0.as_mut_ptr(), key, counter_nonce))
        }
    }

    /// verified-garbage's `vg_chacha20_apply_avx2`: XORs the next
    /// `buffer.len()` bytes of the keystream into `buffer` and returns 1, or
    /// returns 0 and changes nothing if fewer are left.
    ///
    /// # Safety
    ///
    /// `init` must have started the state: the routine branches on the count
    /// of keystream left that `init` writes.
    #[inline(always)]
    unsafe fn apply_avx2(&mut self, _: HaveAvx2, buffer: &mut [u8]) -> u32 {
        // SAFETY: `self` is 768 readable and writable bytes, of which the
        // routine reads only those `init`, which the caller ensures has run,
        // or the routine itself wrote, and `buffer` is `len`; they are
        // distinct objects, so neither overlaps the other, the return
        // address, or the stack below it, or wraps the address space. The
        // token proves the `avx` and `avx2` cpu features.
        unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_chacha20_apply_avx2::vg_chacha20_apply_avx2)(self.0.as_mut_ptr(), buffer.as_mut_ptr(), buffer.len()))
        }
    }

    /// verified-garbage's `vg_chacha20_apply_avx512vl`, as `apply_avx2`.
    ///
    /// # Safety
    ///
    /// As `apply_avx2`'s.
    #[inline(always)]
    unsafe fn apply_avx512vl(&mut self, _: HaveAvx512Vl, buffer: &mut [u8]) -> u32 {
        // SAFETY: as `apply_avx2`'s; the token proves the routine's cpu
        // features.
        unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_chacha20_apply_avx512vl::vg_chacha20_apply_avx512vl)(self.0.as_mut_ptr(), buffer.as_mut_ptr(), buffer.len()))
        }
    }
}

/// XORs the keystream for `key` and `counter_nonce` into `buffer` on
/// verified-garbage's routines: `init` starts the keystream at the block
/// counter, and `apply` XORs it in. Out of line, so the paths that don't
/// run it don't set up its 768-byte, cache-aligned frame.
#[inline(never)]
fn cipher_vg(vg: Vg, key: &[u32; 8], counter_nonce: &[u32; 4], buffer: &mut [u8]) {
    let mut state = VgState::uninit();
    state.init(key, counter_nonce);
    let ok = match vg {
        // SAFETY: `init` has started the state.
        Vg::Avx2(t) => unsafe { state.apply_avx2(t, buffer) },
        // SAFETY: `init` has started the state.
        Vg::Avx512Vl(t) => unsafe { state.apply_avx512vl(t, buffer) },
    };
    // `apply` refuses, leaving `buffer` as it was, only a keystream past
    // block 2^32 - 1, which the callers rule out: never pass on plaintext.
    assert_eq!(ok, 1, "ChaCha20 block counter would overflow");
}

/// aws-lc's SSSE3 routine, four blocks at a time.
///
/// # Safety
///
/// `buffer` must not be empty: given no bytes, the routine's byte loop
/// counts its length down past zero, out of the buffer.
unsafe fn cipher_ssse3_4x(
    _: HaveSsse3,
    key: &[u32; 8],
    counter_nonce: &[u32; 4],
    buffer: &mut [u8],
) {
    let (ptr, len) = (buffer.as_mut_ptr(), buffer.len());
    // SAFETY: `buffer` is `len` readable and writable bytes, at least one as
    // the caller ensures, which the routine allows to alias exactly, and
    // `key` and `counter_nonce` are 8 and 4 words. The token proves the
    // `ssse3` cpu feature. Its 32-bit counter adds the block index mod 2^32,
    // so it wraps once the counter plus the blocks passes 2^32, which can be
    // before 2^32 blocks. Callers rule that out with `check_counter`, apart
    // from the nonempty check above. That bounds the blocks that supply
    // output, not the ones computed: the routine's fourth lane may wrap past
    // the last block, whose keystream nothing reads.
    unsafe {
        asm_call!(unsafe extern "sysv64" chacha20_ctr32_ssse3_4x(ptr, ptr, len, key, counter_nonce))
    }
}

/// `bytes` as little-endian words.
//
// Indexes rather than splitting into chunks, which Aeneas cannot translate,
// so `proofs/` can prove `cipher`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "B == 4 * W, asserted at compile time, so 4 * i + 3 < B for i < W"
)]
fn words<const B: usize, const W: usize>(bytes: &[u8; B]) -> [u32; W] {
    const { assert!(B == 4 * W) };
    let mut words = [0; W];
    for i in 0..W {
        words[i] = u32::from_le_bytes([
            bytes[4 * i],
            bytes[4 * i + 1],
            bytes[4 * i + 2],
            bytes[4 * i + 3],
        ]);
    }
    words
}

/// From this length verified-garbage's routines run, and from it on, a
/// remainder of 65 to 255 bytes after the last whole 512-byte group runs on
/// the two-block kernel instead: VG's AVX2 routine runs them on narrower paths
/// than its eight-block loop, which lost to the kernel by up to 1.73x on
/// Arrow Lake.
const VG_MIN_LEN: usize = 256;

/// From this length aws-lc runs its SSSE3 routine, which computes four
/// blocks at a time, rather than its integer one.
const SSSE3_4X_MIN_LEN: usize = 129;

/// Counters, a counter increment, and four of them, as the routine loads
/// them.
#[repr(C, align(64))]
struct Words([u32; 32]);

/// The rotate-by-16 and -24 shuffle masks, then the ChaCha20 constant, as
/// the routine loads them.
#[repr(C, align(64))]
struct Bytes([u8; 49]);

// On Linux both tables share one section, so the routine's object, as
// `admin/prove` extracts it for its HOL Light proof, reads one read-only
// section, the one s2n-bignum's ELF reader takes.
// SAFETY: the attribute only names the output section, which the linker
// places with the other `.rodata.*` sections. The bytes are these tables.
#[cfg_attr(
    target_os = "linux",
    unsafe(link_section = ".rodata.rind_chacha20_ssse3_4x")
)]
static ZERO: Words = Words(include!("aws_lc/chacha-x86_64.zero.rs"));
// SAFETY: as `ZERO`'s.
#[cfg_attr(
    target_os = "linux",
    unsafe(link_section = ".rodata.rind_chacha20_ssse3_4x")
)]
static ROT16: Bytes = Bytes(include!("aws_lc/chacha-x86_64.rot16.rs"));

// The routine takes the System V ABI on every OS, since its text is aws-lc's
// ELF and Mach-O flavors, which read their arguments from its registers.

#[unsafe(naked)]
unsafe extern "sysv64" fn chacha20_ctr32_ssse3_4x(
    out: *mut u8,
    input: *const u8,
    len: usize,
    key: *const [u32; 8],
    counter_nonce: *const [u32; 4],
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        include_str!("aws_lc/ChaCha20_ctr32_ssse3_4x.linux.s"),
        zero = sym ZERO,
        rot16 = sym ROT16,
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        include_str!("aws_lc/ChaCha20_ctr32_ssse3_4x.apple.s"),
        zero = sym ZERO,
        rot16 = sym ROT16,
        options(att_syntax),
    );
}

macro_rules! rotate_left {
    ($reg:expr, 8) => {
        // this is a byte shuffle leftwards, except little-endian
        _mm256_shuffle_epi8(
            $reg,
            _mm256_set_epi8(
                14, 13, 12, 15, 10, 9, 8, 11, 6, 5, 4, 7, 2, 1, 0, 3, 14, 13, 12, 15, 10, 9, 8, 11,
                6, 5, 4, 7, 2, 1, 0, 3,
            ),
        )
    };
    ($reg:expr, 16) => {
        // this is a two-byte shuffle leftwards, except little-endian
        _mm256_shuffle_epi8(
            $reg,
            _mm256_set_epi8(
                13, 12, 15, 14, 9, 8, 11, 10, 5, 4, 7, 6, 1, 0, 3, 2, 13, 12, 15, 14, 9, 8, 11, 10,
                5, 4, 7, 6, 1, 0, 3, 2,
            ),
        )
    };
    ($reg:expr, $rot:literal) => {
        _mm256_or_si256(
            _mm256_slli_epi32($reg, $rot),
            _mm256_srli_epi32($reg, 32 - $rot),
        )
    };
}

/// The kernel, two blocks at a time, for the lengths below verified-garbage's
/// routines and their short tails.
//
// Indexes and loads values rather than splitting into chunks and loading
// through pointers, which Aeneas cannot translate, so `proofs/` can prove it.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "done < buffer.len() in the loop and n <= buffer.len() - done, so done + n <= buffer.len()"
)]
#[target_feature(enable = "avx2")]
fn cipher_avx2(key: &[u32; 8], counter_nonce: &[u32; 4], buffer: &mut [u8]) {
    let mut counter = counter_nonce[0];
    let mut done = 0;
    while done < buffer.len() {
        let n = if buffer.len() - done < 128 {
            buffer.len() - done
        } else {
            128
        };
        core_2x(key, counter_nonce, counter, &mut buffer[done..done + n]);
        counter = counter.wrapping_add(2);
        done += n;
    }
}

/// XORs the two keystream blocks from block `counter` into `xor_out`, of up
/// to 128 bytes: the first block's state in each vector's low 128-bit lane,
/// the second's in its high lane, a row of the state each.
#[expect(
    clippy::indexing_slicing,
    reason = "callers pass xor_out of at most 128 bytes = ks.len(), and i < ks.len()"
)]
#[target_feature(enable = "avx2")]
#[inline]
fn core_2x(key: &[u32; 8], counter_nonce: &[u32; 4], counter: u32, xor_out: &mut [u8]) {
    let save_a = _mm256_setr_epi32(
        0x6170_7865,
        0x3320_646e,
        0x7962_2d32,
        0x6b20_6574,
        0x6170_7865,
        0x3320_646e,
        0x7962_2d32,
        0x6b20_6574,
    );
    let save_b = _mm256_setr_epi32(
        key[0] as i32,
        key[1] as i32,
        key[2] as i32,
        key[3] as i32,
        key[0] as i32,
        key[1] as i32,
        key[2] as i32,
        key[3] as i32,
    );
    let save_c = _mm256_setr_epi32(
        key[4] as i32,
        key[5] as i32,
        key[6] as i32,
        key[7] as i32,
        key[4] as i32,
        key[5] as i32,
        key[6] as i32,
        key[7] as i32,
    );
    let save_d = _mm256_setr_epi32(
        counter as i32,
        counter_nonce[1] as i32,
        counter_nonce[2] as i32,
        counter_nonce[3] as i32,
        counter.wrapping_add(1) as i32,
        counter_nonce[1] as i32,
        counter_nonce[2] as i32,
        counter_nonce[3] as i32,
    );
    let mut a = save_a;
    let mut b = save_b;
    let mut c = save_c;
    let mut d = save_d;

    for _ in 0..10usize {
        a = _mm256_add_epi32(a, b);
        d = _mm256_xor_si256(d, a);
        d = rotate_left!(d, 16);

        c = _mm256_add_epi32(c, d);
        b = _mm256_xor_si256(b, c);
        b = rotate_left!(b, 12);

        a = _mm256_add_epi32(a, b);
        d = _mm256_xor_si256(d, a);
        d = rotate_left!(d, 8);

        c = _mm256_add_epi32(c, d);
        b = _mm256_xor_si256(b, c);
        b = rotate_left!(b, 7);

        // Turn the diagonals into columns.
        b = _mm256_shuffle_epi32(b, 0b00_11_10_01);
        c = _mm256_shuffle_epi32(c, 0b01_00_11_10);
        d = _mm256_shuffle_epi32(d, 0b10_01_00_11);

        a = _mm256_add_epi32(a, b);
        d = _mm256_xor_si256(d, a);
        d = rotate_left!(d, 16);

        c = _mm256_add_epi32(c, d);
        b = _mm256_xor_si256(b, c);
        b = rotate_left!(b, 12);

        a = _mm256_add_epi32(a, b);
        d = _mm256_xor_si256(d, a);
        d = rotate_left!(d, 8);

        c = _mm256_add_epi32(c, d);
        b = _mm256_xor_si256(b, c);
        b = rotate_left!(b, 7);

        // And back.
        b = _mm256_shuffle_epi32(b, 0b10_01_00_11);
        c = _mm256_shuffle_epi32(c, 0b01_00_11_10);
        d = _mm256_shuffle_epi32(d, 0b00_11_10_01);
    }

    let a = _mm256_add_epi32(a, save_a);
    let b = _mm256_add_epi32(b, save_b);
    let c = _mm256_add_epi32(c, save_c);
    let d = _mm256_add_epi32(d, save_d);

    // The keystream in order: the first block's rows, then the second's.
    let k0 = _mm256_permute2x128_si256(a, b, 0x20);
    let k1 = _mm256_permute2x128_si256(c, d, 0x20);
    let k2 = _mm256_permute2x128_si256(a, b, 0x31);
    let k3 = _mm256_permute2x128_si256(c, d, 0x31);

    let mut ks = [0u8; 128];
    ks[0..32].copy_from_slice(&store_256(k0));
    ks[32..64].copy_from_slice(&store_256(k1));
    ks[64..96].copy_from_slice(&store_256(k2));
    ks[96..128].copy_from_slice(&store_256(k3));
    let ks = &ks[..xor_out.len()];
    for i in 0..ks.len() {
        xor_out[i] ^= ks[i];
    }
}

/// `v`'s bytes, the lowest first, as `_mm256_storeu_si256` stores them.
#[target_feature(enable = "avx2")]
#[inline]
fn store_256(v: __m256i) -> [u8; 32] {
    let mut bytes = [0u8; 32];
    bytes[0..4].copy_from_slice(&(_mm256_extract_epi32(v, 0) as u32).to_le_bytes());
    bytes[4..8].copy_from_slice(&(_mm256_extract_epi32(v, 1) as u32).to_le_bytes());
    bytes[8..12].copy_from_slice(&(_mm256_extract_epi32(v, 2) as u32).to_le_bytes());
    bytes[12..16].copy_from_slice(&(_mm256_extract_epi32(v, 3) as u32).to_le_bytes());
    bytes[16..20].copy_from_slice(&(_mm256_extract_epi32(v, 4) as u32).to_le_bytes());
    bytes[20..24].copy_from_slice(&(_mm256_extract_epi32(v, 5) as u32).to_le_bytes());
    bytes[24..28].copy_from_slice(&(_mm256_extract_epi32(v, 6) as u32).to_le_bytes());
    bytes[28..32].copy_from_slice(&(_mm256_extract_epi32(v, 7) as u32).to_le_bytes());
    bytes
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::ct;
    use crate::low::x86_64::adx_mux::tests::Rng;
    use crate::low::x86_64::ct_sde;

    // The CPU's fastest path hides the others from every other test, so
    // each path the CPU can run is checked against HACL*'s rounds directly,
    // under a key `admin/ctgrind` keeps secret: the dispatch for each of
    // verified-garbage's routines, SSSE3, and none, and VG's routines and
    // the two-block kernel alone, at every length through the paths'
    // boundaries and past VG's eight- and sixteen-block loops and the
    // kernel's tails, each continued by a second call, which a whole number
    // of blocks leaves contiguous.
    #[test]
    fn paths_match() {
        let mut key = core::array::from_fn(|i| i as u8);
        ct::secret_slice(&mut key);
        let nonce = core::array::from_fn(|i| (i * 7) as u8);
        let base = ChaCha20::new(&key, &nonce);
        let vgs = [
            HaveAvx512Vl::check().map(Vg::Avx512Vl),
            HaveAvx2::check().map(Vg::Avx2),
        ];
        let mut paths = vec![ChaCha20 {
            vg: None,
            ssse3: None,
            ..base
        }];
        if let Some(t) = HaveSsse3::check() {
            paths.push(ChaCha20 {
                vg: None,
                ssse3: Some(t),
                ..base
            });
        }
        for vg in vgs.into_iter().flatten() {
            paths.push(ChaCha20 {
                vg: Some(vg),
                ..base
            });
        }
        type Alone = fn(&ChaCha20, &mut [u8]);
        let mut alone: Vec<(&str, Alone)> = Vec::new();
        if HaveAvx512Vl::check().is_some() {
            alone.push(("VG AVX-512 VL", |c, b| {
                cipher_vg(
                    Vg::Avx512Vl(HaveAvx512Vl::check().unwrap()),
                    &c.key,
                    &c.counter_nonce,
                    b,
                )
            }));
        }
        if HaveAvx2::check().is_some() {
            alone.push(("VG AVX2", |c, b| {
                cipher_vg(
                    Vg::Avx2(HaveAvx2::check().unwrap()),
                    &c.key,
                    &c.counter_nonce,
                    b,
                )
            }));
            // SAFETY: the check proves the `avx2` cpu feature.
            alone.push(("kernel", |c, b| unsafe {
                cipher_avx2(&c.key, &c.counter_nonce, b)
            }));
        }

        for len in 0..=1700 {
            let mut want = vec![0x5a; len + 200];
            let (first, second) = want.split_at_mut(len);
            let mut counter_nonce = base.counter_nonce;
            chacha20::cipher(&base.key, &counter_nonce, first);
            counter_nonce[0] += len.div_ceil(64) as u32;
            chacha20::cipher(&base.key, &counter_nonce, second);
            ct::public_slice(&mut want);

            for (i, path) in paths.iter().enumerate() {
                let mut c = ChaCha20 { ..*path };
                let mut got = vec![0x5a; len + 200];
                let (first, second) = got.split_at_mut(len);
                c.cipher(first);
                c.cipher(second);
                ct::public_slice(&mut got);
                assert_eq!(got, want, "path {i}, {len} bytes, then 200");

                if len % 64 == 0 {
                    let mut whole = vec![0x5a; len + 200];
                    ChaCha20 { ..*path }.cipher(&mut whole);
                    ct::public_slice(&mut whole);
                    assert_eq!(whole, want, "path {i}, {len} bytes, then 200, at once");
                }
            }
            for (name, f) in &alone {
                let mut got = vec![0x5a; len];
                f(&base, &mut got);
                ct::public_slice(&mut got);
                assert_eq!(got, want[..len], "{name}, {len} bytes");
            }
        }
    }

    /// verified-garbage's routines refuse a keystream past block 2^32 - 1,
    /// which rind's callers never ask for, so the call panics rather than
    /// return the buffer unencrypted; the last block itself is allowed.
    #[test]
    fn vg_counter_limit() {
        let Some(t) = HaveAvx2::check() else {
            crate::test::skipped("needs HaveAvx2");
            return;
        };
        let nonce = [u32::MAX, 0, 0, 0];
        let mut last = [0u8; 64];
        cipher_vg(Vg::Avx2(t), &[0; 8], &nonce, &mut last);
        assert_ne!(last, [0; 64]);
        let mut past = [0u8; 65];
        let refused = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            cipher_vg(Vg::Avx2(t), &[0; 8], &nonce, &mut past)
        }));
        assert!(refused.is_err());
        assert_eq!(past, [0; 65]);
    }

    // verified-garbage's AVX-512 VL routine, which valgrind cannot run, with
    // a secret key, nonce, and message, for `admin/ct-sde`: its wide loop
    // and a tail of single blocks and a partial one. The block counter is
    // public, and VG's contract lets the time depend on it.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_chacha20() {
        let mut rng = Rng(ct_sde::seed());
        let t = HaveAvx512Vl::check().expect("AVX-512 VL");
        let key: [u32; 8] = core::array::from_fn(|_| rng.next() as u32);
        let mut nonce: [u32; 4] = core::array::from_fn(|_| rng.next() as u32);
        nonce[0] = 1;
        let mut msg: Vec<u8> = (0..1024 + 512 + 3 * 64 + 9)
            .map(|_| rng.next() as u8)
            .collect();
        ct_sde::traced(|| cipher_vg(Vg::Avx512Vl(t), &key, &nonce, &mut msg));
    }
}
