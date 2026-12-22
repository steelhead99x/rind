// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ChaCha20. CPUs with AVX2 or AVX-512 VL use the existing
//! pyca/verified-garbage assembly imported by `admin/import-vg`. CPUs with
//! SSSE3 use aws-lc's `chacha-x86_64` four-block routine above 128 bytes.
//! Short calls and CPUs without those features use HACL*'s verified rounds.
//!
//! verified-garbage proves its routines correct and constant time in Lean,
//! over its own models of the instructions, which `admin/prove vg`
//! cosimulates. `proofs/Rind/X86_64/VgChaCha20.lean` carries VG's theorems
//! to these wrappers through `sysv_x86_64_call.vgchacha20`, and
//! `proofs/Rind/X86_64/ChaCha20Cipher.lean` proves the bytes `cipher` writes
//! at every length the block counter covers on those, HACL*'s rounds, and the
//! aws-lc SSSE3 routine. `proofs/Rind/X86_64/ChaCha20Ssse3Proof.lean`
//! proves the Linux x86_64 GNU object's in-place RFC 8439 encryption
//! and secret-independent branch and address trace. The SSSE3 wrapper
//! uses `sysv_x86_64_call.chacha20`.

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
    pub(crate) fn cipher(&mut self, buffer: &mut [u8]) {
        match (self.vg, self.ssse3, buffer.len()) {
            (Some(vg), _, 65..) => cipher_vg(vg, &self.key, &self.counter_nonce, buffer),
            // SAFETY: the buffer is at least `SSSE3_4X_MIN_LEN` bytes.
            (None, Some(t), SSSE3_4X_MIN_LEN..) => unsafe {
                cipher_ssse3_4x(t, &self.key, &self.counter_nonce, buffer)
            },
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
    let io = buffer.as_mut_ptr();
    // SAFETY: `buffer` is `buffer.len()` readable and writable bytes, at least one as
    // the caller ensures, which the routine allows to alias exactly, and
    // `key` and `counter_nonce` are 8 and 4 words. The token proves the
    // `ssse3` cpu feature. Its 32-bit counter adds the block index mod 2^32,
    // so it wraps once the counter plus the blocks passes 2^32, which can be
    // before 2^32 blocks. Callers rule that out with `check_counter`, apart
    // from the nonempty check above. That bounds the blocks that supply
    // output, not the ones computed: the routine's fourth lane may wrap past
    // the last block, whose keystream nothing reads.
    unsafe {
        asm_call!(unsafe extern "sysv64" chacha20_ctr32_ssse3_4x(io, io, buffer.len(), key, counter_nonce))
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

// Linux places both tables in one section. The object check resolves
// each relocation relative to its own table's offset in that section.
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

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    /// A length past the 65-byte cutoff from which AVX2 and AVX-512 VL buffers
    /// use verified-garbage's routines, for the BINSEC check of those routines.
    const VG_MIN_LEN: usize = 256;

    use super::*;
    use crate::low::ct;
    use crate::low::x86_64::adx_mux::tests::Rng;
    use crate::low::x86_64::ct_sde;

    // The CPU's fastest path hides the others from every other test, so
    // each path the CPU can run is checked against HACL*'s rounds directly,
    // under a key `admin/ctgrind` keeps secret: the dispatch for each of
    // verified-garbage's routines, SSSE3, and none, at every length through
    // the paths' boundaries and past VG's eight- and sixteen-block loops,
    // each continued by a second call, which a whole number of blocks leaves
    // contiguous.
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
        let Some(t) = HaveAvx2::check() else { return };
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

    // Both routines take the whole message. Only the initial counter
    // is public, since apply may observe the remaining keystream length.
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_chacha20_vg() {
        let wide = crate::low::force_vg_contracts().chacha20;
        let avx2 = HaveAvx2::check().unwrap();
        crate::low::ct_binsec::checked(|| {
            let mut nonce = ct::into_secret([2; 16]);
            nonce[..4].copy_from_slice(&3u32.to_le_bytes());
            let mut cipher = ChaCha20::new(&ct::into_secret([1; 32]), &nonce);
            for vg in [Vg::Avx2(avx2), Vg::Avx512Vl(wide)] {
                cipher.vg = Some(vg);
                let mut msg = ct::into_secret([4; VG_MIN_LEN + 1]);
                cipher.cipher(&mut msg);
                core::hint::black_box(msg);
            }
        });
    }
}
