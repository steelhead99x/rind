// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ML-KEM-768 on pyca/verified-garbage's proven routines (`super::vg`).
//!
//! Each routine is a whole FIPS 203 operation, its hashing included. They
//! measured faster than rind's arithmetic at encapsulation to a parsed key
//! with AVX2, and at key generation and decapsulation with AVX-512, so those
//! are what rind takes. Without AVX2, VG's encapsulation measured under a tenth
//! faster, too little to keep its proofs for. A key pair VG generated holds no
//! decoded form of its public key, so VG encapsulates to it too, given its
//! hash. One rind generated does, and rind's arithmetic encapsulates from that
//! in about half the time VG's takes. Each picks the widest variant the CPU
//! runs, as VG's own dispatcher does. A routine returns 0 only if a `SampleNTT`
//! reached VG's bound on its loop (FIPS 203 Appendix B), with probability
//! below 2^-261; these return `None` then, and the caller runs rind's
//! arithmetic instead.

use core::mem::MaybeUninit;

use super::cpu::{HaveAvx2, HaveAvx512ForVgMlKem};
use super::vg;

/// The 32 KiB of working space each routine takes, aligned to a cache line
/// as VG's own API aligns it. The routines accept any initial contents, and
/// leave each byte unchanged or zero: each zeroes the scratch it wrote, and
/// clears its registers and the stack below its caller's. VG proves no
/// variant without that wipe, so rind keeps it, as AGENTS.md's exception for
/// imported routines allows; the measured speed includes its cost.
///
/// It is made as a `MaybeUninit<Scratch>`: wrapping an uninitialised array in
/// a value of this type would copy the 32 KiB in an unoptimised build.
#[repr(C, align(64))]
struct Scratch([u64; 4096]);

/// Proof that VG's encapsulation runs here: with AVX2.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Encaps(HaveAvx2);

impl Encaps {
    pub(crate) fn check() -> Option<Self> {
        HaveAvx2::check().map(Self)
    }

    /// FIPS 203's encapsulation key check (section 7.2): whether every
    /// coefficient `ek` encodes is below q.
    pub(crate) fn check_ek(self, ek: &[u8; 1184]) -> bool {
        // SAFETY: `ek` is valid for reads of its size, and a Rust object, so it
        // neither overlaps the stack nor wraps around the address space;
        // `self` proves the CPU has AVX and AVX2.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_mlkem768_check_ek_avx2::vg_mlkem768_check_ek_avx2)(ek))
        };
        ok == 1
    }

    /// `ML-KEM.Encaps_internal(ek, m)` (FIPS 203 Algorithm 17): the shared
    /// secret and ciphertext.
    ///
    /// `ek` must have passed [`Self::check_ek`].
    pub(crate) fn encaps(self, ek: &[u8; 1184], m: &[u8; 32]) -> Option<([u8; 32], [u8; 1088])> {
        encaps(self.width(), ek, m)
    }

    /// The widest variant the CPU runs, as VG's dispatcher picks.
    fn width(self) -> Width {
        match HaveAvx512ForVgMlKem::check() {
            Some(avx512) => Width::Avx512(avx512),
            None => Width::Avx2(self.0),
        }
    }
}

/// The variants of VG's encapsulation, each with proof that the CPU has its
/// features.
#[derive(Clone, Copy, Debug)]
enum Width {
    Avx2(HaveAvx2),
    Avx512(HaveAvx512ForVgMlKem),
}

/// Identifies the ML-KEM-768 arithmetic and Keccak paths exercised by CCTV.
#[cfg(test)]
pub(crate) fn cctv_tier() -> &'static str {
    use super::cpu::HaveAvx512Vl;

    match Encaps::check().map(Encaps::width) {
        // All three operations use VG here. Denying SSSE3 can still change
        // rind's wipe, which the short vector and zeroing tests exercise.
        Some(Width::Avx512(_)) => "avx512",
        // Rind does keygen and decapsulation with AVX2 arithmetic. Its Keccak
        // can use AVX-512 F and VL even if VG lacks AVX-512 BW.
        Some(Width::Avx2(_)) if HaveAvx512Vl::check().is_some() => "avx2-vl",
        Some(Width::Avx2(_)) => "avx2",
        // Rind does all three, unless an AVX-512 CPU lacks a feature that only
        // [`Encaps`] asks for, such as SSSE3: VG then keeps the other two.
        None => "base",
    }
}

/// [`Encaps::encaps`], on the variant `width`.
fn encaps(width: Width, ek: &[u8; 1184], m: &[u8; 32]) -> Option<([u8; 32], [u8; 1088])> {
    use vg::*;
    let mut key = [0u8; 32];
    let mut ct = [0u8; 1088];
    let mut scratch = MaybeUninit::<Scratch>::uninit();
    let (k, c, s) = (&mut key, &mut ct, scratch.as_mut_ptr().cast());
    // SAFETY: every pointer is to a distinct Rust object valid for its size,
    // so none overlaps another, the stack, or the end of the address space.
    // The caller checked `ek`. `width` proves the CPU has its variant's
    // features: AVX-512 F, BW, and VL with AVX2 for the AVX-512 one, and AVX
    // and AVX2 for the AVX2 one.
    let ok = unsafe {
        match width {
            Width::Avx2(_) => {
                asm_call!(unsafe extern "sysv64" (vg_mlkem768_encaps_avx2::vg_mlkem768_encaps_avx2)(ek, m, k, c, s))
            }
            Width::Avx512(_) => {
                asm_call!(unsafe extern "sysv64" (vg_mlkem768_encaps_avx512::vg_mlkem768_encaps_avx512)(ek, m, k, c, s))
            }
        }
    };
    (ok == 1).then_some((key, ct))
}

/// Proof that VG's key generation and decapsulation run here, and its
/// encapsulation to the keys it generates: with AVX-512, where the first two
/// measured faster than rind's.
#[derive(Clone, Copy, Debug)]
pub(crate) struct KeyPair(HaveAvx512ForVgMlKem);

/// Proof that VG's encapsulation given the key's hash runs here.
pub(crate) type EncapsHashed = KeyPair;

impl KeyPair {
    pub(crate) fn check() -> Option<Self> {
        HaveAvx512ForVgMlKem::check().map(Self)
    }

    /// `ML-KEM.KeyGen_internal(d, z)` (FIPS 203 Algorithm 16), from the
    /// seed `d || z`: the decapsulation key, which holds the encapsulation
    /// key.
    pub(crate) fn keygen(self, seed: &[u8; 64]) -> Option<[u8; 2400]> {
        let mut ek = [0u8; 1184];
        let mut dk = [0u8; 2400];
        let mut scratch = MaybeUninit::<Scratch>::uninit();
        // SAFETY: every pointer is to a distinct Rust object valid for its
        // size, so none overlaps another, the stack, or the end of the
        // address space; `self` proves the CPU has the routine's features.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_mlkem768_keygen_avx512::vg_mlkem768_keygen_avx512)(
                seed,
                &mut ek,
                &mut dk,
                scratch.as_mut_ptr().cast(),
            ))
        };
        (ok == 1).then_some(dk)
    }

    /// `ML-KEM.Decaps_internal(dk, c)` (FIPS 203 Algorithm 18): the shared
    /// secret, or the implicit rejection key for a ciphertext that does not
    /// re-encrypt to itself.
    ///
    /// `dk` must be [`Self::keygen`]'s output, which VG's contract asks for.
    pub(crate) fn decaps(self, dk: &[u8; 2400], ct: &[u8; 1088]) -> Option<[u8; 32]> {
        let mut key = [0u8; 32];
        let mut scratch = MaybeUninit::<Scratch>::uninit();
        // SAFETY: as for `keygen`, and `keygen` wrote `dk`.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_mlkem768_decaps_avx512::vg_mlkem768_decaps_avx512)(
                dk,
                ct,
                &mut key,
                scratch.as_mut_ptr().cast(),
            ))
        };
        (ok == 1).then_some(key)
    }

    /// [`Encaps::encaps`], given `H(ek)` as `h`.
    ///
    /// `ek` must have passed [`Encaps::check_ek`], and `h` be its hash.
    pub(crate) fn encaps_hashed(
        self,
        ek: &[u8; 1184],
        h: &[u8; 32],
        m: &[u8; 32],
    ) -> Option<([u8; 32], [u8; 1088])> {
        let mut key = [0u8; 32];
        let mut ct = [0u8; 1088];
        let mut scratch = MaybeUninit::<Scratch>::uninit();
        // SAFETY: as for `keygen`, and the caller checked `ek` and that `h`
        // is its hash.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (vg::vg_mlkem768_encaps_h_avx512::vg_mlkem768_encaps_h_avx512)(
                ek,
                h,
                m,
                &mut key,
                &mut ct,
                scratch.as_mut_ptr().cast(),
            ))
        };
        (ok == 1).then_some((key, ct))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::ct;
    use crate::low::x86_64::ct_sde;
    use crate::mid::sha3::Sha3_256Context;
    use crate::test::{Acvp, acvp};

    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_mlkem768_avx2() {
        use crate::mid::mlkem::{DecapKey, MlKem768};
        let ek = *DecapKey::<MlKem768>::keygen_internal(&[1; 64]).1.as_bytes();
        let vg = Encaps::check().unwrap();
        crate::low::ct_binsec::checked(|| {
            let m = ct::into_secret([2; 32]);
            core::hint::black_box(vg.check_ek(&ek));
            core::hint::black_box(encaps(Width::Avx2(vg.0), &ek, &m));
        });
    }

    /// The public `ρ` of [`fixed_rho`]'s keys.
    const RHO: [u8; 32] = [0x5a; 32];

    /// VG's AVX-512 key generation with [`RHO`] for the `ρ` it derives. Its
    /// timing may depend on `ρ`, which `SHA3-512(d || 3)` yields beside the
    /// noise secret `σ`, so no two secrets `d` trace alike through the
    /// routine itself. This assembles the text of the routine and its body
    /// again, unedited, and links their calls to the Keccak squeeze to
    /// one that overwrites `ρ`; everything else they call is what the routine
    /// calls.
    mod fixed_rho {
        // The text names each routine it calls as a neighbour.
        use crate::low::x86_64::vg::*;

        #[rustfmt::skip]
        pub(super) mod vg_mlkem768_keygen_avx512 {
            include!("vg/vg_mlkem768_keygen_avx512.rs");
        }

        #[rustfmt::skip]
        mod vg_mlkem768_keygen_body_avx512 {
            include!("vg/vg_mlkem768_keygen_body_avx512.rs");
        }

        mod vg_keccak_squeeze_scratch_avx512 {
            /// VG's squeeze of `r8` bytes to `rcx`, then [`super::super::RHO`]
            /// over the first 32 of them if there are 64: `ρ || σ`, where the
            /// body's other squeeze, `H(ek)`, takes 32.
            #[unsafe(naked)]
            pub(super) unsafe extern "sysv64" fn vg_keccak_squeeze_scratch_avx512() {
                core::arch::naked_asm!(
                    "push rcx",
                    "push r8",
                    "call {squeeze}",
                    "pop r8",
                    "pop rcx",
                    "cmp r8, 64",
                    "jne 2f",
                    "vmovdqu ymm0, ymmword ptr [rip + {rho}]",
                    "vmovdqu ymmword ptr [rcx], ymm0",
                    "2: ret",
                    squeeze = sym crate::low::x86_64::vg::vg_keccak_squeeze_scratch_avx512::vg_keccak_squeeze_scratch_avx512,
                    rho = sym RHO,
                )
            }

            static RHO: [u8; 32] = super::super::RHO;
        }
    }

    /// [`KeyPair::keygen`], but on [`fixed_rho`]'s routine.
    fn keygen_fixed_rho(_: KeyPair, seed: &[u8; 64]) -> [u8; 2400] {
        let mut ek = [0u8; 1184];
        let mut dk = [0u8; 2400];
        let mut scratch = MaybeUninit::<Scratch>::uninit();
        // SAFETY: as for `KeyPair::keygen`, whose code this is but for the
        // squeeze, which writes only where VG's does.
        let ok = unsafe {
            asm_call!(unsafe extern "sysv64" (fixed_rho::vg_mlkem768_keygen_avx512::vg_mlkem768_keygen_avx512)(
                seed,
                &mut ek,
                &mut dk,
                scratch.as_mut_ptr().cast(),
            ))
        };
        assert_eq!(ok, 1);
        dk
    }

    /// `N` bytes from the seed `admin/ct-sde` sets.
    fn seeded<const N: usize>() -> [u8; N] {
        let mut rng = crate::low::x86_64::adx_mux::tests::Rng(ct_sde::seed());
        core::array::from_fn(|_| rng.next() as u8)
    }

    // Valgrind and BINSEC run no AVX-512, so `admin/ct-sde` traces VG's
    // AVX-512 routines here. Each one's time may depend on the public `ρ`, so
    // every key a run traces has the same one.
    //
    // Encapsulation, with the key's hash and without, of a secret message to
    // a fixed key.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_mlkem768_encaps() {
        let vg = KeyPair::check().expect("AVX-512 F, BW, and VL");
        let dk = vg.keygen(&[0x5a; 64]).unwrap();
        let (ek, h) = public(&dk);
        let m = seeded();
        assert!(ct_sde::traced(|| encaps(Width::Avx512(vg.0), &ek, &m)).is_some());
        assert!(ct_sde::traced(|| vg.encaps_hashed(&ek, &h, &m)).is_some());
    }

    // Key generation: the routine itself from a fixed `d` and a secret `z`,
    // then, with `ρ` fixed, from a secret `d` too.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_mlkem768_keygen() {
        let vg = KeyPair::check().expect("AVX-512 F, BW, and VL");
        let seed = seeded();
        let mut fixed_d = seed;
        fixed_d[..32].fill(0x5a);
        assert!(ct_sde::traced(|| vg.keygen(&fixed_d)).is_some());
        let dk = ct_sde::traced(|| keygen_fixed_rho(vg, &seed));
        assert_eq!(dk[2304..2336], RHO);
    }

    // Decapsulation with a wholly secret key but for its `ρ`, of a ciphertext
    // it accepts in one run and implicitly rejects in the other, both ways
    // around, as the routine may not reveal which it did.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_mlkem768_decaps() {
        let vg = KeyPair::check().expect("AVX-512 F, BW, and VL");
        let dk = keygen_fixed_rho(vg, &seeded());
        let (ek, h) = public(&dk);
        let (k, ct) = vg.encaps_hashed(&ek, &h, &[0xa5; 32]).unwrap();
        for tamper in [ct_sde::extreme(), !ct_sde::extreme()] {
            let mut ct = ct;
            ct[0] ^= u8::from(tamper);
            let got = ct_sde::traced(|| vg.decaps(&dk, &ct)).unwrap();
            assert_eq!(got == k, !tamper);
        }
    }

    /// The encapsulation key in `dk` and its hash.
    fn public(dk: &[u8; 2400]) -> ([u8; 1184], [u8; 32]) {
        (
            dk[1152..2336].try_into().unwrap(),
            dk[2336..2368].try_into().unwrap(),
        )
    }

    // The CPU's widest variant hides the other from every other test, so
    // each variant it runs, and the one that takes the key's hash, is checked
    // against ACVP's ML-KEM-768 encapsulations here, with a message
    // `admin/ctgrind` keeps secret; and the key check against its
    // encapsulation key checks.
    #[test]
    fn widths_match_acvp() {
        let Some(vg) = Encaps::check() else {
            return;
        };
        let widths = [
            Some(Width::Avx2(vg.0)),
            HaveAvx512ForVgMlKem::check().map(Width::Avx512),
        ];
        let mut ran = 0;
        for group in acvp("ML-KEM-encapDecap-FIPS203-tr1") {
            if group.str("parameterSet") != "ML-KEM-768" {
                continue;
            }
            for test in group.tests() {
                let ek: [u8; 1184] = test.hex("ek").try_into().unwrap();
                match group.str("function") {
                    "encapsulation" => {
                        let mut m: [u8; 32] = test.hex("m").try_into().unwrap();
                        ct::secret_slice(&mut m);
                        let mut h = Sha3_256Context::new();
                        h.update(&ek);
                        let h = h.finish();
                        let plain = widths
                            .into_iter()
                            .flatten()
                            .map(|width| encaps(width, &ek, &m));
                        let hashed = KeyPair::check().map(|vg| vg.encaps_hashed(&ek, &h, &m));
                        for (i, got) in plain.chain(hashed).enumerate() {
                            let (k, c) = ct::into_public(got.unwrap());
                            assert_eq!(k, &test.hex("k")[..], "variant {i}");
                            assert_eq!(c, &test.hex("c")[..], "variant {i}");
                            ran += 1;
                        }
                    }
                    "encapsulationKeyCheck" => {
                        assert_eq!(vg.check_ek(&ek), test.flag("testPassed"));
                    }
                    _ => {}
                }
            }
        }
        assert!(ran > 0);
    }
}
