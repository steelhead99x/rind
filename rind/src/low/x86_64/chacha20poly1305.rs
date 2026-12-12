// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ChaCha20-Poly1305 in one pass: pyca/verified-garbage's AVX-512 IFMA
//! routines, imported by `admin/import-vg`, where the CPU has AVX512_IFMA,
//! at every length, since they matched or beat aws-lc's at every size
//! measured on Zen 5 and Granite Rapids; on Zen 4, only from 800 bytes
//! sealing and 512 opening, below which aws-lc's were faster. On Arrow Lake,
//! Intel's one measured core with AVX2 but no AVX-512, VG's AVX2 routines,
//! from the lengths `cpu::INTEL_AVX2_SEAL_FROM` and `INTEL_AVX2_OPEN_FROM`
//! name (see `HaveVgChaCha20Poly1305::check_seal`). Otherwise rind's
//! structured copies of aws-lc's `chacha20_poly1305_x86_64`, which
//! interleaves ChaCha20 with Poly1305, written by
//! `admin/chacha20poly1305-x86/generate`: its AVX2 halves, `seal_avx2` and
//! `open_avx2`, where the CPU has AVX2, and its SSE4.1 halves, `seal_sse` and
//! `open_sse`, otherwise; CPUs with AVX-512 but no IFMA, which no measurement
//! covered, keep the AVX2 ones too. Without SSE4.1, ChaCha20 and Poly1305 run
//! in separate passes, Poly1305's long runs in `poly1305_sse2`'s lanes.
//!
//! VG proves in Lean that its routines meet RFC 8439 and take the same
//! branches and memory addresses whatever the key, nonce, and data, but for
//! whether open authenticated, which its contract lets it reveal. Those
//! proofs are over its models of the instructions, which `admin/prove vg`
//! cosimulates. `proofs/Rind/X86_64/VgChaCha20Poly1305.lean` takes those
//! theorems as axioms about `seal_vg` and `open_vg`, and
//! `proofs/Rind/X86_64/ChaCha20Poly1305.lean` proves `seal` and `open`, and
//! the AEAD API above them, from them where VG's routines run.
//! `proofs/Rind/X86_64/ChaCha20Poly1305Asm.lean` proves on rind's extension
//! of VG's model that the four copies take the same branches and addresses
//! whatever the key, nonce, and data, but not yet that they compute RFC
//! 8439's seal and open. Their correctness rests on aws-lc's use and testing
//! in BoringSSL and aws-lc, and on keeping aws-lc's instructions but for the
//! deliberate changes ALGORITHMS.md lists, which `paths_match` checks
//! against separate ChaCha20 and Poly1305 passes at every length to 1472
//! bytes. The AAD hash each inlines is rind's restructured copy of aws-lc's
//! `poly_hash_ad_internal`, which `proofs/Rind/X86_64/PolyHashAdProof.lean`
//! proves on that model hashes the AAD as RFC 8439 does, in constant time.
//! rind tests every path against RFC 8439, Wycheproof, aws-lc-rs, and
//! separate ChaCha20 and Poly1305 passes.
//!
//! VG's routines zero their stack scratch before returning, which AGENTS.md
//! allows an imported proven routine: VG defines each routine with that
//! wipe, offers none without it, and its proofs are of the instructions as
//! emitted. Where they run, they outrun aws-lc's code with that cost included.

use super::cpu::{HaveAvx2, HaveSse41, HaveVgChaCha20Poly1305, VgChaCha20Poly1305};
use super::vg::vg_chacha20_poly1305_open_avx2::vg_chacha20_poly1305_open_avx2;
use super::vg::vg_chacha20_poly1305_open_ifma::vg_chacha20_poly1305_open_ifma;
use super::vg::vg_chacha20_poly1305_seal_avx2::vg_chacha20_poly1305_seal_avx2;
use super::vg::vg_chacha20_poly1305_seal_ifma::vg_chacha20_poly1305_seal_ifma;
use crate::low::generic::chacha20poly1305 as separate;
use crate::low::{Mcdt, ct_equal};

/// Encrypts `inout` in place, returning the tag over `aad` and the ciphertext.
pub(crate) fn seal(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
    match (
        HaveVgChaCha20Poly1305::check_seal(inout.len()),
        HaveSse41::check(),
    ) {
        (Some(vg), _) => seal_vg(vg, key, nonce, aad, inout),
        (None, Some(sse41)) => one_pass(sse41, HaveAvx2::check(), key, nonce, aad, inout, true),
        (None, None) => separate::seal(key, nonce, aad, inout),
    }
}

/// Decrypts `inout` in place, and returns whether `tag` is its tag over
/// `aad` and the ciphertext, a secret.
pub(crate) fn open(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
    tag: &[u8; 16],
) -> bool {
    match (
        HaveVgChaCha20Poly1305::check_open(inout.len()),
        HaveSse41::check(),
    ) {
        (Some(vg), _) => open_vg(vg, key, nonce, aad, inout, tag),
        (None, Some(sse41)) => ct_equal(
            &one_pass(sse41, HaveAvx2::check(), key, nonce, aad, inout, false),
            tag,
        ),
        (None, None) => separate::open(key, nonce, aad, inout, tag),
    }
}

// VG's routines hash with `vpmadd52luq` or `vpmuludq`, which Intel's MXCSR
// mitigation covers. They enter it themselves where they run those, and
// leave MXCSR as they set it, so each wrapper holds a restoring `Mcdt`:
// never inlined, holding it throughout, as `low::mcdt` requires. Both of
// VG's pairs meet the same contracts, so one wrapper calls either.

#[inline(never)]
fn seal_vg(
    vg: HaveVgChaCha20Poly1305,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
) -> [u8; 16] {
    let _mcdt = Mcdt::enter_restoring();
    let mut tag = [0u8; 16];
    let (data, len) = (inout.as_mut_ptr(), inout.len());
    // SAFETY: each pointer is to a distinct Rust object of the length the
    // routine reads or writes, none of which overlaps the stack below the
    // return address or wraps the address space, as no object does, and the
    // token proves what the routine it names needs: AVX, AVX2, AVX-512 F and
    // VL, and AVX512_IFMA for the IFMA one, AVX and AVX2 for the AVX2 one.
    unsafe {
        match vg.routine() {
            VgChaCha20Poly1305::Ifma => {
                asm_call!(unsafe extern "sysv64" vg_chacha20_poly1305_seal_ifma(key, nonce, aad.as_ptr(), aad.len(), data, len, &mut tag))
            }
            VgChaCha20Poly1305::Avx2 => {
                asm_call!(unsafe extern "sysv64" vg_chacha20_poly1305_seal_avx2(key, nonce, aad.as_ptr(), aad.len(), data, len, &mut tag))
            }
        }
    };
    tag
}

/// As `open`, and zeroes `inout` when `tag` is not its tag.
#[inline(never)]
fn open_vg(
    vg: HaveVgChaCha20Poly1305,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
    tag: &[u8; 16],
) -> bool {
    let _mcdt = Mcdt::enter_restoring();
    let (data, len) = (inout.as_mut_ptr(), inout.len());
    // SAFETY: as in `seal_vg`.
    let valid = unsafe {
        match vg.routine() {
            VgChaCha20Poly1305::Ifma => {
                asm_call!(unsafe extern "sysv64" vg_chacha20_poly1305_open_ifma(key, nonce, aad.as_ptr(), aad.len(), data, len, tag))
            }
            VgChaCha20Poly1305::Avx2 => {
                asm_call!(unsafe extern "sysv64" vg_chacha20_poly1305_open_avx2(key, nonce, aad.as_ptr(), aad.len(), data, len, tag))
            }
        }
    };
    valid == 1
}

/// The copies' argument block, which they only read: aws-lc's
/// `chacha20_poly1305_open_data`, the first 48 bytes of its seal's, whose
/// `extra_in` the copies drop.
#[repr(C, align(16))]
struct Data {
    key: [u8; 32],
    counter: u32,
    nonce: [u8; 12],
}

fn one_pass(
    _: HaveSse41,
    avx2: Option<HaveAvx2>,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
    seal: bool,
) -> [u8; 16] {
    let data = Data {
        key: *key,
        // Block 0 keys Poly1305.
        counter: 0,
        nonce: *nonce,
    };
    let ptr = inout.as_mut_ptr();
    // SAFETY: `inout` is `inout.len()` readable and writable bytes, which the
    // routines allow to alias exactly, `aad` is `aad.len()` readable bytes,
    // and `data` is the block they read. The tokens prove SSSE3 and SSE4.1,
    // and AVX2 and BMI2 for the AVX2 halves.
    let tag: u128 = unsafe {
        match (seal, avx2) {
            (true, Some(_)) => {
                asm_call!(unsafe extern "sysv64" seal_avx2(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
            (false, Some(_)) => {
                asm_call!(unsafe extern "sysv64" open_avx2(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
            (true, None) => {
                asm_call!(unsafe extern "sysv64" seal_sse(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
            (false, None) => {
                asm_call!(unsafe extern "sysv64" open_sse(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
        }
    };
    tag.to_le_bytes()
}

/// The ChaCha20 constant, rotation masks, counter increments, and Poly1305
/// clamp, which the routines load across, then the masks keeping the first
/// 1 to 16 bytes of a block, which the seal routines load, at
/// `{chacha20_consts}+192`, as
/// `proofs/verified-garbage/RindIsa/X86_64/ChaCha20Poly1305.lean` lays them
/// out.
#[repr(C, align(64))]
struct Consts {
    chacha20: [u8; 192],
    and_masks: [u8; 256],
}

static CONSTS: Consts = Consts {
    chacha20: include!("aws_lc/chacha20_poly1305_x86_64.chacha20_consts.rs"),
    and_masks: include!("aws_lc/chacha20_poly1305_x86_64.and_masks.rs"),
};

// The routines take the System V ABI on every OS, since their text is
// aws-lc's, in ELF and Mach-O flavors, which read their arguments from its
// registers.

/// Defines a naked function running rind's structured copy of a half of
/// aws-lc's `chacha20_poly1305_seal` or `_open`,
/// `chacha20poly1305/<file>.<os>.s`, which
/// `proofs/verified-garbage/RindIsa/X86_64/ChaCha20Poly1305.lean` lays out
/// and `proofs/Rind/X86_64/ChaCha20Poly1305Asm.lean` proves constant-time.
/// It encrypts or decrypts `len` bytes from `input` to `out` under `data`'s
/// key, counter, and nonce, the counter 0, and returns the tag over the AAD
/// and the ciphertext, its first eight bytes in the low half. It returns the
/// tag in `rax` and `rdx` where aws-lc writes it to `data`, which spares it
/// reloading `data`'s address from its frame.
macro_rules! routine {
    ($(#[$doc:meta])* $name:ident, $file:literal $(, $section:literal, $align:literal)?) => {
        $(#[$doc])*
        #[unsafe(naked)]
        $(#[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))])?
        unsafe extern "sysv64" fn $name(
            out: *mut u8,
            input: *const u8,
            len: usize,
            aad: *const u8,
            aad_len: usize,
            data: *const Data,
        ) -> u128 {
            // Only the seal routines align loops. Give them the ELF entry
            // alignment on Mach-O too, in a section each so it pads nothing.
            #[cfg(not(target_vendor = "apple"))]
            core::arch::naked_asm!(
                ".align 64",
                ".cfi_startproc",
                ".cfi_def_cfa rsp, 8",
                include_str!(concat!("chacha20poly1305/", $file, ".linux.s")),
                ".cfi_endproc",
                chacha20_consts = sym CONSTS,
                options(att_syntax),
            );
            #[cfg(target_vendor = "apple")]
            core::arch::naked_asm!(
                $($align,)?
                include_str!(concat!("chacha20poly1305/", $file, ".apple.s")),
                chacha20_consts = sym CONSTS,
                options(att_syntax),
            );
        }
    };
}

routine!(
    /// Seals with the AVX2 half, `sealAvx2` in Lean.
    seal_avx2,
    "seal_avx2",
    "__TEXT,__text_seal_avx2",
    ".p2align 6"
);
routine!(
    /// Opens with the AVX2 half, `openAvx2` in Lean.
    open_avx2,
    "open_avx2"
);
routine!(
    /// Seals with the SSE4.1 half, `sealSse` in Lean.
    seal_sse,
    "seal_sse",
    "__TEXT,__text_seal_sse",
    ".p2align 6"
);
routine!(
    /// Opens with the SSE4.1 half, `openSse` in Lean.
    open_sse,
    "open_sse"
);

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::ct;
    use crate::low::x86_64::adx_mux::tests::Rng;
    use crate::low::x86_64::ct_sde;

    type Seal = fn(&[u8; 32], &[u8; 12], &[u8], &mut [u8]) -> [u8; 16];
    type Open = fn(&[u8; 32], &[u8; 12], &[u8], &mut [u8], &[u8; 16]) -> bool;

    /// Each one-pass path the CPU can run, by name, and whether its open
    /// branches on whether the tag matched, as VG's do.
    fn paths() -> Vec<(&'static str, Seal, Open, bool)> {
        let mut paths: Vec<(&'static str, Seal, Open, bool)> = Vec::new();
        if HaveVgChaCha20Poly1305::ifma().is_some() {
            paths.push((
                "vg ifma",
                |key, nonce, aad, inout| {
                    let t = HaveVgChaCha20Poly1305::ifma().unwrap();
                    seal_vg(t, key, nonce, aad, inout)
                },
                |key, nonce, aad, inout, tag| {
                    let t = HaveVgChaCha20Poly1305::ifma().unwrap();
                    open_vg(t, key, nonce, aad, inout, tag)
                },
                true,
            ));
        }
        if HaveVgChaCha20Poly1305::avx2().is_some() {
            paths.push((
                "vg avx2",
                |key, nonce, aad, inout| {
                    let t = HaveVgChaCha20Poly1305::avx2().unwrap();
                    seal_vg(t, key, nonce, aad, inout)
                },
                |key, nonce, aad, inout, tag| {
                    let t = HaveVgChaCha20Poly1305::avx2().unwrap();
                    open_vg(t, key, nonce, aad, inout, tag)
                },
                true,
            ));
        }
        if HaveSse41::check().is_some() && HaveAvx2::check().is_some() {
            paths.push((
                "avx2",
                |key, nonce, aad, inout| {
                    let (sse41, avx2) = (HaveSse41::check().unwrap(), HaveAvx2::check());
                    one_pass(sse41, avx2, key, nonce, aad, inout, true)
                },
                |key, nonce, aad, inout, tag| {
                    let (sse41, avx2) = (HaveSse41::check().unwrap(), HaveAvx2::check());
                    ct_equal(&one_pass(sse41, avx2, key, nonce, aad, inout, false), tag)
                },
                false,
            ));
        }
        if HaveSse41::check().is_some() {
            paths.push((
                "sse4.1",
                |key, nonce, aad, inout| {
                    one_pass(
                        HaveSse41::check().unwrap(),
                        None,
                        key,
                        nonce,
                        aad,
                        inout,
                        true,
                    )
                },
                |key, nonce, aad, inout, tag| {
                    let sse41 = HaveSse41::check().unwrap();
                    ct_equal(&one_pass(sse41, None, key, nonce, aad, inout, false), tag)
                },
                false,
            ));
        }
        paths
    }

    // The CPU's fastest path hides the others from every other test, so each
    // path the CPU runs is checked against separate passes directly, under a
    // key `admin/ctgrind` keeps secret: every message length through the
    // AVX2 halves' first 512-byte loops and each of their four tails after
    // them (lengths 961 to 1472 sealing, 577 to 1087 opening), which takes
    // the SSE4.1 halves' 256-byte loops through each of their tails, AAD
    // lengths around aws-lc's 13-byte TLS case and its 16-byte blocks, on the
    // short paths (100 bytes) and the long ones (300 bytes for SSE4.1, 400
    // for AVX2), each inlining its own copy of the AAD hash, and longer
    // messages through VG's wider loops, and opening under a tag one bit off,
    // which VG's routine answers by zeroing the message. Valgrind hides
    // AVX-512, so ctgrind checks only the AVX2 and SSE4.1 routines, and
    // `ct_sde_chacha20poly1305` VG's IFMA pair. VG's open branches on whether
    // the tag matched, which its contract allows and valgrind cannot tell
    // from a leak, so a path that runs VG's AVX2 open uses a public copy of
    // the key: ctgrind checks VG's AVX2 seal, and
    // `ct_sde_chacha20poly1305_vg_avx2` its open.
    #[test]
    fn paths_match() {
        let public_key: [u8; 32] = core::array::from_fn(|i| i as u8);
        let mut key = public_key;
        ct::secret_slice(&mut key);
        let nonce = core::array::from_fn(|i| (i * 7) as u8);
        let input: Vec<u8> = (0..16384 + 15).map(|i| (i * 13 + 5) as u8).collect();
        let lens = (0..=1472)
            .map(|len| (len, 13))
            .chain((0..=48).flat_map(|aad| [(100, aad), (300, aad), (400, aad)]))
            .chain([2047, 4097, 8191, 16384 + 15].map(|len| (len, 13)));
        let before = crate::low::mcdt::mxcsr();
        for (len, aad_len) in lens {
            let aad = &input[..aad_len];
            let mut sealed = input[..len].to_vec();
            let tag = ct::into_public(separate::seal(&key, &nonce, aad, &mut sealed));
            ct::public_slice(&mut sealed);
            for (path, seal, open, open_branches) in paths() {
                let open_key = if open_branches { &public_key } else { &key };
                let mut ours = input[..len].to_vec();
                let ours_tag = ct::into_public(seal(&key, &nonce, aad, &mut ours));
                ct::public_slice(&mut ours);
                assert_eq!(
                    ours_tag, tag,
                    "{path} seal tag, {len} bytes, {aad_len} of AAD"
                );
                assert_eq!(ours, sealed, "{path} seal, {len} bytes, {aad_len} of AAD");
                let valid = ct::into_public(open(open_key, &nonce, aad, &mut ours, &tag));
                ct::public_slice(&mut ours);
                assert!(valid, "{path} open, {len} bytes, {aad_len} of AAD");
                assert_eq!(
                    ours,
                    input[..len],
                    "{path} open, {len} bytes, {aad_len} of AAD"
                );

                let mut wrong = tag;
                wrong[len % 16] ^= 1 << (len % 8);
                let mut forged = sealed.clone();
                let valid = ct::into_public(open(open_key, &nonce, aad, &mut forged, &wrong));
                assert!(!valid, "{path} forged, {len} bytes, {aad_len} of AAD");
            }
        }
        // VG's routines set MXCSR's status flags where they hash with
        // vectors, which their wrappers undo.
        assert_eq!(crate::low::mcdt::mxcsr(), before);
    }

    // The dispatch picks a path by length on Zen 4 and on Arrow Lake, so
    // every length around where it switches takes it, as
    // well as the paths above.
    #[test]
    fn dispatch_matches() {
        use crate::low::x86_64::cpu::{INTEL_AVX2_OPEN_FROM, INTEL_AVX2_SEAL_FROM};
        let key = [7u8; 32];
        let nonce = [9u8; 12];
        let max = 1100
            .max(INTEL_AVX2_SEAL_FROM + 10)
            .max(INTEL_AVX2_OPEN_FROM + 10);
        let input: Vec<u8> = (0..max).map(|i| (i * 13 + 5) as u8).collect();
        let near = |len: usize, from: usize| len.abs_diff(from) <= 10;
        for len in (0..=max).filter(|&len| {
            len % 7 == 0
                || near(len, 510)
                || near(len, 800)
                || near(len, INTEL_AVX2_SEAL_FROM)
                || near(len, INTEL_AVX2_OPEN_FROM)
        }) {
            let mut sealed = input[..len].to_vec();
            let tag = separate::seal(&key, &nonce, b"aad", &mut sealed);
            let mut ours = input[..len].to_vec();
            assert_eq!(seal(&key, &nonce, b"aad", &mut ours), tag, "{len} bytes");
            assert_eq!(ours, sealed, "{len} bytes");
            assert!(open(&key, &nonce, b"aad", &mut ours, &tag), "{len} bytes");
            assert_eq!(ours, input[..len], "{len} bytes");
        }
    }

    // Intel SDE runs VG's routines under `admin/ct-sde`, with a secret key,
    // nonce, AAD, message, and tag, sealing, then opening under the right tag
    // and a wrong one, which only the result may tell apart: the IFMA pair,
    // which valgrind cannot run, and the AVX2 open, whose branch on the
    // result valgrind cannot tell from a leak. The routines branch on the
    // lengths, which are public, so these take the short and long AAD paths
    // and each message path: a partial block, the one-block-group and the
    // four-group loops with tails, a run long enough for the widest loop,
    // and the IFMA open's AVX-512 VL body for 449 to 639 bytes, whole blocks
    // and with a tail.
    fn ct_sde_vg(t: HaveVgChaCha20Poly1305) {
        let mut rng = Rng(ct_sde::seed());
        let mut bytes = |n| (0..n).map(|_| rng.next() as u8).collect::<Vec<u8>>();
        let key = bytes(32).try_into().unwrap();
        let nonce = bytes(12).try_into().unwrap();
        let wrong = bytes(16).try_into().unwrap();
        for (aad_len, msg_len) in [
            (0, 0),
            (13, 9),
            (5, 64),
            (29, 300),
            (13, 512),
            (7, 601),
            (13, 1350),
            (77, 4097),
        ] {
            let aad = bytes(aad_len);
            let mut msg = bytes(msg_len);
            let tag = ct_sde::traced(|| seal_vg(t, &key, &nonce, &aad, &mut msg));
            let mut forged = msg.clone();
            assert!(ct_sde::traced(|| open_vg(
                t, &key, &nonce, &aad, &mut msg, &tag
            )));
            assert!(!ct_sde::traced(|| open_vg(
                t,
                &key,
                &nonce,
                &aad,
                &mut forged,
                &wrong
            )));
        }
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_chacha20poly1305() {
        ct_sde_vg(HaveVgChaCha20Poly1305::ifma().expect("AVX512_IFMA"));
    }

    // Under SDE's Arrow Lake, whose AVX2 and no AVX-512 the dispatch also
    // takes this pair on.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_chacha20poly1305_vg_avx2() {
        assert_eq!(
            HaveVgChaCha20Poly1305::check_open(4097).map(HaveVgChaCha20Poly1305::routine),
            Some(VgChaCha20Poly1305::Avx2)
        );
        ct_sde_vg(HaveVgChaCha20Poly1305::avx2().unwrap());
    }
}
