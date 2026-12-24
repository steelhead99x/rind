// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ChaCha20-Poly1305 in one pass: pyca/verified-garbage's SVE2 routines
//! where the CPU has SVE2; otherwise VG's NEON routines at the lengths
//! `seal_runs_vg` and `open_runs_vg` name, both imported by
//! `admin/import-vg`, and at the rest rind's copy of aws-lc's
//! `chacha20_poly1305_armv8`, which interleaves NEON ChaCha20 with scalar
//! Poly1305. The copy keeps aws-lc's instructions but inlines its AAD helper
//! and lays each routine's control flow out as the `ite` and `loop` of rind's
//! Lean model of AArch64, where `RindIsa/AArch64/ChaCha20Poly1305.lean` holds
//! each routine as one program; `admin/prove lean` checks that rind's Linux
//! build emits that program's bytes. The `.apple.s` bodies hold the same
//! instructions in Apple's syntax, which `admin/apple-bytes` checks Apple's
//! build assembles to the same bytes.
//!
//! VG proves in Lean that its routines meet RFC 8439 and take the same
//! branches and memory addresses whatever the key, nonce, and data, but for
//! whether open authenticated, which its contract lets it reveal.
//! `proofs/Rind/Aarch64/VgCallSail.lean` carries those proofs to Arm's Sail
//! model. `proofs/Rind/Aarch64/ChaCha20Poly1305Audit.lean` supplies the
//! resulting SVE2 and NEON runs to the wrapper proofs using
//! `aapcs64_call.vgchacha20poly1305`. rind proves in Lean, and carries to the same
//! model in `ChaCha20Poly1305Sail.lean`, that its copy of aws-lc's meets RFC 8439
//! (`proofs/Rind/Aarch64/ChaCha20Poly1305Seal.lean` and
//! `ChaCha20Poly1305Open.lean`) and runs in constant time
//! (`ChaCha20Poly1305Asm.lean`);
//! `proofs/Rind/Aarch64/ChaCha20Poly1305.lean` uses
//! `aapcs64_call.chacha20poly1305` for `seal_aws_lc` and `open_aws_lc`
//! at the other lengths.
//! rind tests every path against RFC 8439,
//! Wycheproof, aws-lc-rs, and separate ChaCha20 and Poly1305 passes.
//!
//! VG's routines zero their stack scratch before returning, which AGENTS.md
//! allows an imported proven routine: VG defines each routine with that
//! wipe, offers none without it, and its proofs are of the instructions as
//! emitted. The NEON cutoffs include that cost. The SVE2 routines run
//! at every length, as aws-lc's leads there are within 3% at scattered lengths.

use super::cpu::HaveSve2;
use super::vg::vg_chacha20_poly1305_open_neon::vg_chacha20_poly1305_open_neon;
use super::vg::vg_chacha20_poly1305_open_sve2::vg_chacha20_poly1305_open_sve2;
use super::vg::vg_chacha20_poly1305_seal_neon::vg_chacha20_poly1305_seal_neon;
use super::vg::vg_chacha20_poly1305_seal_sve2::vg_chacha20_poly1305_seal_sve2;
use crate::low::ct_equal;

/// Encrypts `inout` in place, returning the tag over `aad` and the ciphertext.
pub(crate) fn seal(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
    match HaveSve2::check() {
        Some(sve2) => seal_sve2(sve2, key, nonce, aad, inout),
        None => {
            if seal_runs_vg(inout.len()) {
                seal_neon(key, nonce, aad, inout)
            } else {
                seal_aws_lc(key, nonce, aad, inout)
            }
        }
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
    match HaveSve2::check() {
        Some(sve2) => open_sve2(sve2, key, nonce, aad, inout, tag),
        None => {
            if open_runs_vg(inout.len()) {
                open_neon(key, nonce, aad, inout, tag)
            } else {
                ct_equal(&open_aws_lc(key, nonce, aad, inout), tag)
            }
        }
    }
}

// The two implementations step at different 64-byte blocks. On Apple
// M5 Pro and Neoverse N2, aws-lc led by up to 38% sealing at 769..=896
// and by up to 14% opening at 257..=448. At 1025..=1216 the N2's seal
// advantage was only 0.5–1.1%, so keep VG throughout the second range.
// Keep the open gaps at 577..=640 and 832..=960: VG won on M5 Pro but
// lost by up to 4% and 13% respectively on N2.

/// Whether a seal of `len` bytes runs VG's NEON routine.
fn seal_runs_vg(len: usize) -> bool {
    matches!(len, 577..=768 | 897..)
}

/// Whether an open of `len` bytes runs VG's NEON routine. Never in a
/// ctgrind build: VG's open branches on whether the tag matched, which its
/// contract allows and valgrind cannot tell from a leak, so ctgrind checks
/// aws-lc's open at every length, `ct_qemu_chacha20poly1305` both of VG's,
/// and BINSEC the Rust around both VG opens in
/// `ct_binsec_chacha20_poly1305_neon` and `ct_binsec_chacha20_poly1305_vg`.
fn open_runs_vg(len: usize) -> bool {
    !cfg!(feature = "__ctgrind") && matches!(len, 129..=256 | 449..=576 | 641..=831 | 961..)
}

fn seal_sve2(
    _: HaveSve2,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
) -> [u8; 16] {
    let mut tag = [0u8; 16];
    let (data, len) = (inout.as_mut_ptr(), inout.len());
    // SAFETY: each pointer is to a distinct Rust object of the length the
    // routine reads or writes, and the token proves SVE2.
    unsafe {
        asm_call!(unsafe extern "C" vg_chacha20_poly1305_seal_sve2(key, nonce, aad.as_ptr(), aad.len(), data, len, &mut tag))
    };
    tag
}

/// As `open`, and zeroes `inout` when `tag` is not its tag.
fn open_sve2(
    _: HaveSve2,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
    tag: &[u8; 16],
) -> bool {
    let (data, len) = (inout.as_mut_ptr(), inout.len());
    // SAFETY: as in `seal_sve2`.
    let valid = unsafe {
        asm_call!(unsafe extern "C" vg_chacha20_poly1305_open_sve2(key, nonce, aad.as_ptr(), aad.len(), data, len, tag))
    };
    valid == 1
}

fn seal_neon(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
    let mut tag = [0u8; 16];
    let (data, len) = (inout.as_mut_ptr(), inout.len());
    // SAFETY: each pointer is to a distinct Rust object of the length the
    // routine reads or writes. rind requires NEON.
    unsafe {
        asm_call!(unsafe extern "C" vg_chacha20_poly1305_seal_neon(key, nonce, aad.as_ptr(), aad.len(), data, len, &mut tag))
    };
    tag
}

/// As `open`, and zeroes `inout` when `tag` is not its tag.
fn open_neon(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
    tag: &[u8; 16],
) -> bool {
    let (data, len) = (inout.as_mut_ptr(), inout.len());
    // SAFETY: as in `seal_neon`.
    let valid = unsafe {
        asm_call!(unsafe extern "C" vg_chacha20_poly1305_open_neon(key, nonce, aad.as_ptr(), aad.len(), data, len, tag))
    };
    valid == 1
}

fn seal_aws_lc(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
    let mut data = Data::new(key, nonce);
    let ptr = inout.as_mut_ptr();
    // SAFETY: `inout` is `inout.len()` readable and writable bytes, which the
    // routine allows to alias exactly, `aad` is `aad.len()` readable bytes,
    // and `data` is the block it reads and writes. rind requires NEON.
    unsafe {
        asm_call!(unsafe extern "C" chacha20_poly1305_seal(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &mut data))
    };
    data.tag()
}

/// Decrypts `inout` in place, returning the tag over `aad` and the
/// ciphertext.
fn open_aws_lc(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
    let mut data = Data::new(key, nonce);
    let ptr = inout.as_mut_ptr();
    // SAFETY: as in `seal_aws_lc`.
    unsafe {
        asm_call!(unsafe extern "C" chacha20_poly1305_open(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &mut data))
    };
    data.tag()
}

/// The routines' argument block: the key and the nonce, after the counter
/// they start from. On return, the tag overwrites the start of the key.
#[repr(C, align(16))]
struct Data {
    key: [u8; 32],
    counter: u32,
    nonce: [u8; 12],
}

impl Data {
    fn new(key: &[u8; 32], nonce: &[u8; 12]) -> Self {
        Self {
            key: *key,
            // Block 0 keys Poly1305.
            counter: 0,
            nonce: *nonce,
        }
    }

    fn tag(&self) -> [u8; 16] {
        let mut tag = [0u8; 16];
        tag.copy_from_slice(&self.key[..16]);
        tag
    }
}

/// The ChaCha20 constant, the counter increments, a rotation mask, and the
/// Poly1305 clamp, which the routines load at once.
#[repr(C, align(128))]
struct Consts([u8; 64]);

static CHACHA20_CONSTS: Consts = Consts(include!(
    "aws_lc/chacha20_poly1305_armv8.chacha20_consts.rs"
));

/// Defines a naked function running rind's structured copy of an aws-lc
/// routine, `chacha20poly1305/<file>.<os>.s`, which reads `CHACHA20_CONSTS`.
///
/// The routine aligns its entry to 64 bytes and its loops to 32, so its
/// bytes, which the proofs are of, hold only if its entry lands 64-byte
/// aligned. On Linux each function has a section of its own, which the
/// routine's alignment aligns. Mach-O puts every function in one `__text`
/// and aligns an entry only to 4 bytes, so on Apple targets the routine
/// takes a section of its own, `$section`, which its `.align 6` aligns as
/// the linker places it, and `admin/apple-bytes` checks the bytes match.
macro_rules! routine {
    ($name:ident, $file:literal, $section:literal) => {
        #[unsafe(naked)]
        #[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))]
        unsafe extern "C" fn $name(
            out: *mut u8,
            input: *const u8,
            len: usize,
            aad: *const u8,
            aad_len: usize,
            data: *mut Data,
        ) {
            #[cfg(not(target_vendor = "apple"))]
            core::arch::naked_asm!(
                include_str!(concat!("chacha20poly1305/", $file, ".linux.s")),
                chacha20_consts = sym CHACHA20_CONSTS,
            );
            #[cfg(target_vendor = "apple")]
            core::arch::naked_asm!(
                include_str!(concat!("chacha20poly1305/", $file, ".apple.s")),
                chacha20_consts = sym CHACHA20_CONSTS,
            );
        }
    };
}

routine!(chacha20_poly1305_seal, "seal", "__TEXT,__text_cc20_seal");
routine!(chacha20_poly1305_open, "open", "__TEXT,__text_cc20_open");

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::ct;
    use crate::low::generic::chacha20poly1305 as separate;

    type Seal = fn(&[u8; 32], &[u8; 12], &[u8], &mut [u8]) -> [u8; 16];
    type Open = fn(&[u8; 32], &[u8; 12], &[u8], &mut [u8], &[u8; 16]) -> bool;

    /// Each one-pass path the CPU can run, by name, and whether its open
    /// runs VG's under ctgrind, which branches on whether the tag matched.
    fn paths() -> Vec<(&'static str, Seal, Open, bool)> {
        let mut paths: Vec<(&'static str, Seal, Open, bool)> = vec![
            (
                "aws-lc",
                seal_aws_lc,
                |key, nonce, aad, inout, tag| ct_equal(&open_aws_lc(key, nonce, aad, inout), tag),
                false,
            ),
            ("neon", seal_neon, open_neon, true),
            ("dispatch", seal, open, false),
        ];
        if HaveSve2::check().is_some() {
            paths.push((
                "sve2",
                |key, nonce, aad, inout| {
                    seal_sve2(HaveSve2::check().unwrap(), key, nonce, aad, inout)
                },
                |key, nonce, aad, inout, tag| {
                    open_sve2(HaveSve2::check().unwrap(), key, nonce, aad, inout, tag)
                },
                true,
            ));
        }
        paths
    }

    // Every message length through the routines' blocks and the tails after
    // them, AAD lengths around their 16-byte blocks, and a long message, on
    // each path, against separate ChaCha20 and Poly1305 passes, under a key
    // `admin/ctgrind` keeps secret, and opening under a tag one bit off.
    // VG's open branches on whether the tag matched, which its contract
    // allows and valgrind cannot tell from a leak, so a path that runs it
    // opens under a public copy of the key. See `open_runs_vg`.
    #[test]
    fn matches_separate_passes() {
        let public_key: [u8; 32] = core::array::from_fn(|i| i as u8);
        let mut key = public_key;
        ct::secret_slice(&mut key);
        let nonce = core::array::from_fn(|i| (i * 7) as u8);
        let input: Vec<u8> = (0..16384 + 15).map(|i| (i * 13 + 5) as u8).collect();
        let lens = (0..=1300)
            .map(|len| (len, 13))
            .chain((0..=48).map(|aad| (300, aad)));
        for (len, aad_len) in lens.chain([(16384 + 15, 13)]) {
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
    }

    // Valgrind hides SVE2, and cannot tell VG's open's branch on whether the
    // tag matched from a leak, so `admin/ct-qemu` traces VG's routines here
    // instead, under qemu-aarch64's `max` CPU, with a secret key, nonce, AAD,
    // message, and tag, opening under the right tag and a wrong one, which
    // only the result may tell apart. The routines branch on the lengths into
    // size-specialized kernels and tails, and these reach every instruction
    // of them and their callees that any of 8,800 other pairs did, sealed,
    // opened, and forged: each message length to 1,600 bytes with 0, 13, 64,
    // 200, and 600 bytes of AAD, and 800 random pairs to 5,000 bytes. What
    // none ran is general code for lengths these routines never pass it, such
    // as the loops of `vg_chacha20_xor_sve2` for less than 512 bytes, which
    // `ct_qemu_chacha20` traces. The NEON
    // open takes one more route for a message of 192 bytes with 64 of AAD,
    // and (63, 192) is its control.
    #[test]
    #[ignore = "admin/ct-qemu runs it under qemu"]
    fn ct_qemu_chacha20poly1305() {
        use crate::low::ct_qemu;

        let sve2 = HaveSve2::check().expect("SVE2");
        let seed = ct_qemu::seed().to_le_bytes();
        let bytes = |n| seed.iter().cycle().take(n).copied().collect::<Vec<u8>>();
        let key = bytes(32).try_into().unwrap();
        let nonce = bytes(12).try_into().unwrap();
        let wrong = bytes(16).try_into().unwrap();
        for (aad_len, msg_len) in [
            (29, 43),
            (4, 262),
            (13, 322),
            (64, 192),
            (63, 192),
            (2, 459),
            (3, 520),
            (13, 768),
            (13, 769),
            (13, 896),
            (13, 960),
            (9, 1028),
            (13, 1088),
            (13, 1090),
            (3, 1351),
            (179, 578),
            (58, 66),
            (16, 961),
            (550, 386),
            (586, 1282),
        ] {
            let aad = bytes(aad_len);
            let mut msg = bytes(msg_len);
            let tag = ct_qemu::traced(|| seal_sve2(sve2, &key, &nonce, &aad, &mut msg));
            assert!(ct_qemu::traced(|| open_sve2(
                sve2, &key, &nonce, &aad, &mut msg, &tag
            )));
            assert!(!ct_qemu::traced(|| open_sve2(
                sve2, &key, &nonce, &aad, &mut msg, &wrong
            )));
            let mut msg = bytes(msg_len);
            let tag = ct_qemu::traced(|| seal_neon(&key, &nonce, &aad, &mut msg));
            assert!(ct_qemu::traced(|| open_neon(
                &key, &nonce, &aad, &mut msg, &tag
            )));
            assert!(!ct_qemu::traced(|| open_neon(
                &key, &nonce, &aad, &mut msg, &wrong
            )));
        }
    }
}
