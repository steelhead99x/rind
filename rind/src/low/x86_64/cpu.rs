// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::arch::x86_64::*;
use core::sync::atomic::{AtomicU32, Ordering};

use super::cpuid::{
    self, ADX, AES, AVX, AVX_IFMA, AVX2, AVX512BW, AVX512DQ, AVX512F, AVX512FP16, AVX512IFMA,
    AVX512VBMI, AVX512VBMI2, AVX512VL, BMI1, BMI2, FAMILY_1AH, FAMILY_19H, INTEL, MOVBE, NAMED,
    PCLMULQDQ, POPCNT, Registers, SHA, SSE41, SSSE3, VAES, VPCLMULQDQ, registers,
};

pub(crate) fn enter_cpu_state() -> u32 {
    // DOIT: "Data Operand Independent Timing" -- turning this on
    // is under kernel control, because MSRs are privileged.
    // <https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/data-operand-independent-timing-isa-guidance.html>
    0
}

/// Nothing to restore, since `enter_cpu_state` changed nothing. Vector
/// registers hold scratch, not owned secrets, so like aws-lc we leave them.
pub(crate) fn leave_cpu_state(_old: u32) {}

/// Effectively memset(ptr, 0, len), but not visible to optimiser
///
/// # Safety
/// The caller must ensure that there are `len` bytes writable at `ptr`,
/// and that the pointed-to object has a safe all-zeroes representation.
/// (see `low::generic::zeroise` which expresses this within the type system).
pub(in crate::low) unsafe fn zero_bytes(ptr: *mut u8, len: usize) {
    match HaveAvx2::check() {
        // SAFETY: the caller's guarantee, and the token proves AVX2
        Some(_) => unsafe { zero_bytes_avx2(ptr, len) },
        // SAFETY: the caller's guarantee, and every x86_64 CPU has SSE2
        None => unsafe { zero_bytes_sse2(ptr, len) },
    }
}

#[target_feature(enable = "avx,avx2")]
#[inline(never)]
unsafe fn zero_bytes_avx2(ptr: *mut u8, len: usize) {
    // A typed output tells rustc to emit vzeroupper before returning.
    let _zero: __m256i;
    // SAFETY: each unsigned guard admits only a full store in the caller's
    // writable range. Fixed registers bind the whole routine to RindIsa.
    unsafe {
        core::arch::asm!(
            "vpxor ymm0, ymm0, ymm0",
            "xor eax, eax",
            "cmp rsi, 32",
            "jb 3f",
            "2: vmovdqu [rdi], ymm0",
            "add rdi, 32",
            "sub rsi, 32",
            "cmp rsi, 32",
            "jae 2b",
            "3:",
            "cmp rsi, 8",
            "jb 5f",
            "4: mov [rdi], rax",
            "add rdi, 8",
            "sub rsi, 8",
            "cmp rsi, 8",
            "jae 4b",
            "5:",
            "cmp rsi, 1",
            "jb 7f",
            "6: mov [rdi], al",
            "add rdi, 1",
            "sub rsi, 1",
            "cmp rsi, 1",
            "jae 6b",
            "7:",
            inout("rdi") ptr => _,
            inout("rsi") len => _,
            out("rax") _,
            out("ymm0") _zero,
            options(nostack),
        );
    }
}

#[inline(never)]
unsafe fn zero_bytes_sse2(ptr: *mut u8, len: usize) {
    // SAFETY: each unsigned guard admits only a full store in the caller's
    // writable range. Fixed registers bind the whole routine to RindIsa.
    unsafe {
        core::arch::asm!(
            "pxor xmm0, xmm0",
            "xor eax, eax",
            "cmp rsi, 16",
            "jb 3f",
            "2: movdqu [rdi], xmm0",
            "add rdi, 16",
            "sub rsi, 16",
            "cmp rsi, 16",
            "jae 2b",
            "3:",
            "cmp rsi, 8",
            "jb 5f",
            "4: mov [rdi], rax",
            "add rdi, 8",
            "sub rsi, 8",
            "cmp rsi, 8",
            "jae 4b",
            "5:",
            "cmp rsi, 1",
            "jb 7f",
            "6: mov [rdi], al",
            "add rdi, 1",
            "sub rsi, 1",
            "cmp rsi, 1",
            "jae 6b",
            "7:",
            inout("rdi") ptr => _,
            inout("rsi") len => _,
            out("rax") _,
            out("xmm0") _,
            options(nostack),
        );
    }
}

/// Compares the first `min(a.len(), b.len())` bytes of `a` and `b`, reading
/// every one of them whatever their values.
///
/// Returns zero if they are equal, otherwise non-zero.
#[inline(never)]
pub(in crate::low) fn ct_compare_bytes(a: &[u8], b: &[u8]) -> u8 {
    let (len, a, b) = (a.len().min(b.len()), a.as_ptr(), b.as_ptr());
    // The Lean precondition fixes all 64 bits, including on the empty path.
    let acc: u64;
    // SAFETY: reads `len` bytes from `a` and `b`, which both hold.
    // Its registers are fixed, and it is never inlined, so its proof in
    // `proofs/Rind/X86_64/CompareAsm.lean` is of one copy.
    unsafe {
        core::arch::asm!(
            "   2: cmp   rdx, 0",
            "      je    3f",
            "      movzx ecx, byte ptr [rdi]",
            "      movzx r8d, byte ptr [rsi]",
            "      xor   ecx, r8d",
            "      or    eax, ecx",
            "      add   rdi, 1",
            "      add   rsi, 1",
            "      sub   rdx, 1",
            "      jmp   2b",
            "   3:  ",
            inout("rdi") a => _,
            inout("rsi") b => _,
            inout("rdx") len => _,
            inout("rax") 0u64 => acc,
            out("ecx") _,
            out("r8d") _,
            options(nostack, readonly),
        );
    }
    acc as u8
}

/// Compares two 16-byte blocks, such as AEAD tags, in constant time.
///
/// Returns zero if `a == b`, otherwise non-zero. The words are combined in
/// assembly so the compiler cannot split the test into early exits.
#[inline(never)]
pub(in crate::low) fn ct_compare_16(a: &[u8; 16], b: &[u8; 16]) -> usize {
    let (a, b) = (u128::from_ne_bytes(*a), u128::from_ne_bytes(*b));
    let diff: u64;
    // SAFETY: register-only arithmetic, proven in
    // `proofs/Rind/X86_64/CompareAsm.lean`.
    unsafe {
        core::arch::asm!(
            "xor rax, rdx",
            "xor rcx, r8",
            "or  rax, rcx",
            inout("rax") a as u64 => diff,
            inout("rcx") (a >> 64) as u64 => _,
            in("rdx") b as u64,
            in("r8") (b >> 64) as u64,
            options(pure, nomem, nostack),
        );
    }
    diff as usize
}

/// Token type reflecting the check for CPU features needed for AVX512-AES-GCM
///
/// A value of this type is proof that the CPU dynamic feature check has happened.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvx512ForAesGcm(());

/// What the AVX-512 AES-GCM kernels run: the base, AVX-512 F, BW, and VL,
/// VPCLMULQDQ, VAES, and BMI2 for the structured update kernels' `bzhiq`.
const AVX512_AES_GCM: u32 = AES_GCM_BASE | AVX512F | AVX512BW | AVX512VL | VPCLMULQDQ | VAES | BMI2;

impl HaveAvx512ForAesGcm {
    pub(crate) fn check() -> Option<Self> {
        match has(AVX512_AES_GCM) {
            true => Some(Self(())),
            false => None,
        }
    }

    /// AMD's family 1Ah (Zen 5), where the AVX-512 kernels cross over sooner.
    pub(crate) fn is_zen5(self) -> bool {
        has(FAMILY_1AH)
    }

    /// pyca/verified-garbage's AVX-512 AES-GCM, which runs on every CPU this
    /// token is for, whether or not it is faster there.
    pub(crate) fn vg_anywhere(self) -> HaveAvx512ForVgAesGcm {
        const { assert!(AVX512_AES_GCM & VG_AES_GCM == VG_AES_GCM) };
        HaveAvx512ForVgAesGcm(())
    }
}

/// Proof that the CPU has what pyca/verified-garbage's AVX-512 AES-GCM runs:
/// SSSE3, PCLMULQDQ, AVX, AVX2, AVX-512 F and BW, VAES, VPCLMULQDQ, and
/// AES-NI, its `_FEATURES` for seal and open, of which its key preparation
/// needs a subset.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvx512ForVgAesGcm(());

const VG_AES_GCM: u32 =
    SSSE3 | PCLMULQDQ | AVX | AVX2 | AVX512F | AVX512BW | VAES | VPCLMULQDQ | AES;

/// Token type reflecting the check for CPU features needed for VAES-AES-GCM
/// on 256-bit vectors.
///
/// A value of this type is proof that the CPU dynamic feature check has happened.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveVaesAvx2ForAesGcm(());

/// What the 256-bit VAES AES-GCM kernel runs: the base, VPCLMULQDQ, and VAES.
const VAES_AVX2_AES_GCM: u32 = AES_GCM_BASE | VPCLMULQDQ | VAES;

impl HaveVaesAvx2ForAesGcm {
    pub(crate) fn check() -> Option<Self> {
        match has(VAES_AVX2_AES_GCM) {
            true => Some(Self(())),
            false => None,
        }
    }

    /// Vale's AES-GCM, for short messages, runs here too.
    pub(crate) fn avx_movbe(self) -> HaveAvxMovbeForAesGcm {
        HaveAvxMovbeForAesGcm(())
    }
}

/// Proof that the CPU has AVX, SSSE3, AES-NI, AVX2, and VAES, which
/// pyca/verified-garbage's AES-CTR on 256-bit vectors needs.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveVaesForVgAesCtr(());

impl HaveVaesForVgAesCtr {
    pub(crate) fn check() -> Option<Self> {
        has(AVX | SSSE3 | AES | AVX2 | VAES).then_some(Self(()))
    }
}

/// Proof that the CPU has AVX, AES-NI, AVX2, and VAES, which rind's AES-CBC
/// decryption on 256-bit vectors needs.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveVaesForAesCbc(());

impl HaveVaesForAesCbc {
    pub(crate) fn check() -> Option<Self> {
        has(AVX | AES | AVX2 | VAES).then_some(Self(()))
    }
}

/// Proof that the CPU has AVX and MOVBE, with AES-NI and PCLMULQDQ, which
/// Vale's AES-GCM uses.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvxMovbeForAesGcm(());

impl HaveAvxMovbeForAesGcm {
    pub(crate) fn check() -> Option<Self> {
        has(AES | PCLMULQDQ | SSSE3 | SSE41 | AVX | MOVBE).then_some(Self(()))
    }
}

/// Token type reflecting the check for CPU features needed for AVX512-ML-KEM
///
/// A value of this type is proof that the CPU dynamic feature check has happened.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvx512ForMlKem(());

impl HaveAvx512ForMlKem {
    pub(crate) fn check() -> Option<Self> {
        // It runs inside rind's AVX2 ML-KEM. It needs no VL, which every CPU
        // with VBMI2 has, but asking for it keeps ML-KEM-768 off this sampler
        // wherever VG's AVX-512 key generation does not run.
        match has(AVX2_KERNELS | AVX512F | AVX512BW | AVX512VL | AVX512VBMI | AVX512VBMI2) {
            true => Some(Self(())),
            false => None,
        }
    }
}

/// Proof that the CPU has what pyca/verified-garbage's AVX-512 ML-KEM-768
/// runs: AVX-512 F, BW, and VL, with AVX and AVX2.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvx512ForVgMlKem(());

impl HaveAvx512ForVgMlKem {
    pub(crate) fn check() -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        has(AVX | AVX2 | AVX512F | AVX512BW | AVX512VL).then_some(Self(()))
    }
}

#[cfg(test)]
std::thread_local! {
    /// Whether [`force_vg_contracts`] enabled VG's AVX-512 dispatch on this thread.
    static FORCE_VG_CONTRACTS: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// Tokens for VG's routines whose checks other code shares, which
/// [`force_vg_contracts`] therefore leaves alone.
#[cfg(test)]
pub(crate) struct VgContracts {
    pub(crate) aes: HaveAesHardware,
    pub(crate) aes_ctr: HaveVaesForVgAesCtr,
    pub(crate) aes_gcm: HaveAvx512ForVgAesGcm,
    pub(crate) chacha20: HaveAvx512Vl,
}

/// Forces VG's AVX-512 dispatch on this thread and returns tokens for
/// ChaCha20 and AES, whose feature checks other code shares.
///
/// `admin/ct-binsec` stubs only the routines listed for this test in
/// `CONTRACTS`. The test must reach no other forced routine, even during
/// setup, because gdb runs the rest of the code on the host CPU.
#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
pub(crate) fn force_vg_contracts() -> VgContracts {
    assert!(
        std::env::var_os("RIND_CT_BINSEC").is_some(),
        "only admin/ct-binsec, which stubs VG's AVX-512 routines, may force them"
    );
    // `aes`, all of `AES_HARDWARE`, for the AES-NI key schedule, which
    // `admin/ct-binsec` denies only because BINSEC cannot decode it, and stubs
    // instead. The ChaCha20 region checks the AVX2 path too.
    for (feature, present) in [
        ("aes", is_x86_feature_detected!("aes")),
        ("pclmulqdq", is_x86_feature_detected!("pclmulqdq")),
        ("ssse3", is_x86_feature_detected!("ssse3")),
        ("sse4.1", is_x86_feature_detected!("sse4.1")),
        ("avx2", is_x86_feature_detected!("avx2")),
    ] {
        assert!(present, "{feature}");
    }
    FORCE_VG_CONTRACTS.set(true);
    VgContracts {
        aes: HaveAesHardware(()),
        aes_ctr: HaveVaesForVgAesCtr(()),
        aes_gcm: HaveAvx512ForVgAesGcm(()),
        chacha20: HaveAvx512Vl(()),
    }
}

/// Proof that the CPU has what RSA with AVX-512 IFMA runs: AVX-512 F, VL,
/// and IFMA, AVX, BMI2, and ADX, pyca/verified-garbage's `_FEATURES`, and the
/// DQ and BW that aws-lc's `CRYPTO_is_AVX512IFMA_capable` also asks for.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvx512ForRsa(());

impl HaveAvx512ForRsa {
    pub(crate) fn check() -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        has(AVX | AVX512F | AVX512DQ | AVX512BW | AVX512VL | AVX512IFMA | BMI2 | ADX)
            .then_some(Self(()))
    }

    /// Whether the CPU has AVX-512 FP16 too, as Intel's cores with two
    /// 512-bit multipliers do and AMD's Zen 4 and 5 do not. VG's own dispatch
    /// picks its CRT's form for two 512-bit multipliers by it; rind's
    /// `IfmaCrt::takes_512` does too, at every width, and also by
    /// [`HaveAvx512ForRsa::is_desktop_zen5`] at 2048 bits.
    pub(crate) fn fp16(self) -> bool {
        #[cfg(test)]
        if let Some(forced) = FORCE_RSA_FORM512.get() {
            return forced;
        }
        has(AVX512FP16)
    }

    /// AMD's family 1Ah model 44h, Zen 5's Granite Ridge die, which Ryzen
    /// 9000 desktops, Fire Range laptops (such as the Ryzen 9 9955HX), and
    /// EPYC 4005 share. It lacks AVX-512 FP16 but, on a Ryzen 9 9950X, ran
    /// VG's CRT form for two 512-bit multipliers faster at 2048 bits. The
    /// Strix Point and Gorgon Point mobile die (a Ryzen AI 9 HX 470, model
    /// 24h) ran it about 21% slower, on both its core types, so it and the
    /// models nobody has timed get `false`, as does a VM that hides the model.
    pub(crate) fn is_desktop_zen5(self) -> bool {
        #[cfg(test)]
        if let Some(forced) = FORCE_RSA_FORM512.get() {
            return forced;
        }
        has(DESKTOP_ZEN5)
    }
}

#[cfg(test)]
std::thread_local! {
    /// What [`HaveAvx512ForRsa::fp16`] and
    /// [`HaveAvx512ForRsa::is_desktop_zen5`] return on this thread whatever
    /// the CPU, or `None` to ask it. Set only by [`force_rsa_form512`].
    static FORCE_RSA_FORM512: core::cell::Cell<Option<bool>> =
        const { core::cell::Cell::new(None) };
}

/// Makes both checks that pick VG's CRT form for two 512-bit multipliers
/// return `form512` on this thread from now on, so that a test takes that form,
/// or the other, at every width on any CPU. Which routine runs changes, but not
/// what the CPU must have, as each runs on every CPU [`HaveAvx512ForRsa`] is
/// for.
#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
pub(crate) fn force_rsa_form512(form512: bool) {
    FORCE_RSA_FORM512.set(Some(form512));
}

/// Proof that the CPU has what pyca/verified-garbage's X25519 and Ed25519
/// for AVX-512 IFMA run: AVX-512 F, VL, and IFMA, with AVX, AVX2, BMI1,
/// BMI2, and ADX, the union of their `_FEATURES`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveIfmaForCurve25519(());

impl HaveIfmaForCurve25519 {
    pub(crate) fn check() -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        has(AVX | AVX2 | BMI1 | BMI2 | ADX | AVX512F | AVX512VL | AVX512IFMA).then_some(Self(()))
    }
}

/// Proof that the CPU has what rind's 4-lane AVX-512 IFMA Ed448 kernels run:
/// AVX, AVX2, AVX-512 F, DQ, VL, and IFMA.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveIfmaForCurve448(());

impl HaveIfmaForCurve448 {
    pub(crate) fn check() -> Option<Self> {
        has(AVX | AVX2 | AVX512F | AVX512DQ | AVX512VL | AVX512IFMA).then_some(Self(()))
    }
}

/// Token type reflecting the check for CPU features needed for SHA1 using SHA-NI,
/// and the SSSE3 and SSE4.1 its rounds also use
///
/// A value of this type is proof that the CPU dynamic feature check has happened.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveSha1(());

impl HaveSha1 {
    pub(crate) fn check() -> Option<Self> {
        match has(SHA | SSSE3 | SSE41) {
            true => Some(Self(())),
            false => None,
        }
    }
}

/// Token type reflecting the check for CPU features needed for SHA256 using SHA-NI,
/// and the SSSE3 and SSE4.1 its rounds also use
///
/// A value of this type is proof that the CPU dynamic feature check has happened.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveSha256(());

impl HaveSha256 {
    pub(crate) fn check() -> Option<Self> {
        match has(SHA | SSSE3 | SSE41) {
            true => Some(Self(())),
            false => None,
        }
    }
}

/// Proof that the CPU has AVX-512F, all Argon2's AVX-512 fill uses, and what
/// `HaveAvx2` proves, which every such CPU has, so that denying AVX2 or SSSE3
/// denies it too, as it does rind's other AVX-512 paths.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvx512ForArgon2(());

impl HaveAvx512ForArgon2 {
    pub(crate) fn check() -> Option<Self> {
        has(AVX2_KERNELS | AVX512F).then_some(Self(()))
    }
}

/// Proof that the CPU has AVX2, and the BMI1, BMI2, POPCNT, and SSSE3 that
/// rind's AVX2 kernels also use: ChaCha20, SHA-1, SHA-2, ML-KEM, the 4-way
/// Keccak-f, and the constant-time table selects.
///
/// Without it, aws-lc's SSSE3, AVX, or scalar routines, a portable port of
/// mlkem-native's ML-KEM arithmetic, scalar Keccak-f, and SSE2 selects run
/// instead.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvx2(());

impl HaveAvx2 {
    pub(crate) fn check() -> Option<Self> {
        has(AVX2_KERNELS).then_some(Self(()))
    }
}

/// Proof that the CPU has AVX-512 F and VL, with what `HaveAvx2` proves:
/// what pyca/verified-garbage's "AVX-512 VL" ChaCha20 needs, on zmm vectors.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvx512Vl(());

impl HaveAvx512Vl {
    pub(crate) fn check() -> Option<Self> {
        has(AVX2_KERNELS | AVX512F | AVX512VL).then_some(Self(()))
    }
}

/// Proof that the CPU has what pyca/verified-garbage's AVX-512 IFMA
/// Poly1305 update runs: AVX, AVX2, AVX-512 F, and AVX512_IFMA. AVX2 is
/// required by the verified wrapper's feature contract even for the IFMA block path.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveIfmaForVgPoly1305(());

impl HaveIfmaForVgPoly1305 {
    pub(crate) fn check() -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        has(AVX | AVX2 | AVX512F | AVX512IFMA).then_some(Self(()))
    }
}

/// Proof that the CPU has what pyca/verified-garbage's AVX-512 IFMA
/// ChaCha20-Poly1305 runs: AVX-512 F and IFMA, with AVX, for its seal, and
/// AVX2 and AVX-512 VL too for its open, whose AVX-512 VL body takes 449 to
/// 639 bytes.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveIfmaForVgChaCha20Poly1305(());

impl HaveIfmaForVgChaCha20Poly1305 {
    const IFMA: u32 = AVX | AVX2 | AVX512F | AVX512VL | AVX512IFMA;

    #[cfg(test)]
    pub(crate) fn check() -> Option<Self> {
        has(Self::IFMA).then_some(Self(()))
    }

    /// Select the IFMA seal where it is faster than the AVX2 seal.
    pub(crate) fn check_seal(len: usize) -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        runs_vg(features(), len, true).then_some(Self(()))
    }

    /// Select the IFMA open where it is faster than the AVX2 open.
    pub(crate) fn check_open(len: usize) -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        runs_vg(features(), len, false).then_some(Self(()))
    }
}

/// Select VG at the short-message crossovers in kixel-ai/rind#1526.
/// Share the shorter cutoff across the two measured Intel generations.
/// Keep VG if the CPU family is unknown or the AVX2 one pass cannot run.
fn runs_vg(features: u32, len: usize, seal: bool) -> bool {
    const IFMA: u32 = HaveIfmaForVgChaCha20Poly1305::IFMA;
    if features & IFMA != IFMA {
        return false;
    }
    const ONE_PASS_AVX2: u32 = AVX2_KERNELS | SSE41;
    if features & ONE_PASS_AVX2 != ONE_PASS_AVX2 {
        return true;
    }
    let (seal_from, open_from) = match features & (INTEL | FAMILY_19H | FAMILY_1AH) {
        INTEL => (705, 449),
        FAMILY_19H => (865, 577),
        FAMILY_1AH => (321, 321),
        _ => return true,
    };
    len >= if seal { seal_from } else { open_from }
}

/// Proof that the CPU has AES-NI and PCLMULQDQ, and the SSSE3 and SSE4.1
/// their kernels also use: rind's AES-GCM and GHASH intrinsics, and aws-lc's
/// AES-CTR.
///
/// Without it, aws-lc's vpaes and SSSE3 GHASH, or ports of its SSE2 AES and
/// integer GHASH where the CPU also lacks SSSE3, run instead, and
/// `has_aes_hardware()` is false, as aws-lc's `EVP_has_aes_hardware` is.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAesHardware(());

impl HaveAesHardware {
    pub(crate) fn check() -> Option<Self> {
        has(AES_HARDWARE).then_some(Self(()))
    }
}

/// What [`HaveAesHardware`] proves.
const AES_HARDWARE: u32 = AES | PCLMULQDQ | SSSE3 | SSE41;

/// Proof that the CPU has AVX, which aws-lc's AVX SHA routines use, and the
/// SSSE3 they also use.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvx(());

impl HaveAvx {
    pub(crate) fn check() -> Option<Self> {
        has(AVX | SSSE3).then_some(Self(()))
    }
}

/// Proof that the CPU has SSSE3, which aws-lc's vpaes, GHASH, ChaCha20,
/// SHA-1, and SHA-256 routines for CPUs without AES-NI or AVX2 use.
///
/// Without it, aws-lc's integer SHA-1 and SHA-256 routines, ports of its
/// constant-time AES and GHASH in SSE2 and integer code, and HACL*'s ChaCha20
/// rounds run instead.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveSsse3(());

impl HaveSsse3 {
    pub(crate) fn check() -> Option<Self> {
        has(SSSE3).then_some(Self(()))
    }
}

/// Proof that the CPU has SSE4.1, and the SSSE3 it implies, which rind's
/// copies of aws-lc's one-pass ChaCha20-Poly1305 use.
///
/// Without it, ChaCha20 and Poly1305 run in separate passes.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveSse41(());

impl HaveSse41 {
    pub(crate) fn check() -> Option<Self> {
        has(SSSE3 | SSE41).then_some(Self(()))
    }
}

/// Proof that the CPU has BMI2 and ADX, which s2n-bignum's fastest x86_64
/// routines use (`mulx`, `adcx`, and `adox`).
///
/// Without them, each routine's `_alt` twin runs instead.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveBmi2Adx(());

impl HaveBmi2Adx {
    pub(crate) fn check() -> Option<Self> {
        has(BMI2 | ADX).then_some(Self(()))
    }
}

/// Proof that the CPU has what aws-lc's `bn_powerx5` runs: BMI2 and ADX for
/// its products, and BMI1 for the `andn` its postprocessing masks with.
///
/// Without it, `bn_power5` runs instead.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveBmi1Bmi2Adx(());

impl HaveBmi1Bmi2Adx {
    pub(crate) fn check() -> Option<Self> {
        has(BMI1 | BMI2 | ADX).then_some(Self(()))
    }
}

/// Proof that the CPU has what pyca/verified-garbage's BMI2 and ADX P-256
/// and P-384 routines run: BMI2, ADX, AVX, and AVX2.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAdxForVg(());

impl HaveAdxForVg {
    pub(crate) fn check() -> Option<Self> {
        has(BMI2 | ADX | AVX | AVX2).then_some(Self(()))
    }
}

/// Proof that the CPU has what X25519 and Ed25519 verification run for AVX-IFMA,
/// the VEX encoding of IFMA, which Arrow Lake, Lunar Lake, and Sierra Forest
/// have without AVX-512: AVX-IFMA, AVX, AVX2, BMI1, BMI2, and ADX. A CPU with
/// AVX-512 IFMA runs [`HaveIfmaForCurve25519`]'s routines instead.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveAvxIfmaForCurve25519(());

impl HaveAvxIfmaForCurve25519 {
    pub(crate) fn check() -> Option<Self> {
        has(AVX | AVX2 | BMI1 | BMI2 | ADX | AVX_IFMA).then_some(Self(()))
    }
}

/// Proof that the CPU has what pyca/verified-garbage's AVX-512 IFMA P-256
/// ECDH and ECDSA verification run: AVX-512 F, VL, and IFMA, with what
/// [`HaveAdxForVg`] proves.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveIfmaForVgP256(());

impl HaveIfmaForVgP256 {
    pub(crate) fn check() -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        has(BMI2 | ADX | AVX | AVX2 | AVX512F | AVX512VL | AVX512IFMA).then_some(Self(()))
    }
}

/// Proof that the CPU has what pyca/verified-garbage's HMAC-SHA-384 and
/// HMAC-SHA-512 key setup with AVX-512 runs: AVX, AVX2, BMI1, BMI2, AVX-512 F
/// and VL, its `_FEATURES`, and AVX-512 FP16, which VG's dispatcher asks for
/// too, so that Intel's cores from Sapphire Rapids on run it and AMD's Zen 4
/// and 5, which lack FP16, keep rind's one-block calls.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveFp16ForVgHmac(());

impl HaveFp16ForVgHmac {
    pub(crate) fn check() -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        has(AVX | AVX2 | BMI1 | BMI2 | AVX512F | AVX512VL | AVX512FP16).then_some(Self(()))
    }
}

/// Whether the CPU is Intel's, for code that is fastest on one vendor's cores.
pub(crate) fn is_intel() -> bool {
    has(INTEL)
}

/// AMD's Zen 5 Granite Ridge die (family 1Ah model 44h: Ryzen 9000
/// desktops, Fire Range laptops, and EPYC 4005), by CPUID leaf 1 and vendor.
const DESKTOP_ZEN5: u32 = 1 << 26;
/// What rind's AVX2 kernels use, for [`HaveAvx2`].
const AVX2_KERNELS: u32 = AVX | AVX2 | BMI1 | BMI2 | POPCNT | SSSE3;
/// What the AES-GCM kernels for wider vectors build on: the AVX2 ISA, AES-NI
/// and PCLMULQDQ for their key schedule and tail, and SSE4.1 and MOVBE for
/// Vale's AES-GCM, which short messages run without AVX-512. Every VAES CPU
/// has them all.
const AES_GCM_BASE: u32 = AES_HARDWARE | AVX | AVX2 | MOVBE;
const DETECTED: u32 = 1 << 31;

/// Whether the CPU has every feature in `wanted`.
///
/// True at compile time for features the target enables (`cpu_enabled`): a
/// build for a CPU with BMI2 and ADX carries no `_alt` routine. A build that
/// can deny a feature still asks.
#[inline]
fn has(wanted: u32) -> bool {
    use super::super::cpu_enabled;
    cpu_enabled(ENABLED, wanted) || features() & wanted == wanted
}

static FEATURES: AtomicU32 = AtomicU32::new(0);

/// The detected features, read once: `cpuid` is slow, and traps to the
/// hypervisor in a VM. Inlined, so a check is a load and a test, with the
/// first call's detection out of line.
#[inline]
fn features() -> u32 {
    match FEATURES.load(Ordering::Relaxed) {
        0 => detect_once(),
        features => features,
    }
}

#[cold]
#[inline(never)]
fn detect_once() -> u32 {
    let features = detect() | DETECTED;
    FEATURES.store(features, Ordering::Relaxed);
    features
}

/// The features rind tests for, with `std`'s name for each, which
/// `RIND_CPU_DISABLE_<name>` takes without its dots.
macro_rules! named {
    ($($bit:ident: $name:tt),+ $(,)?) => {
        /// Those the target enables at compile time, which every CPU that
        /// runs the binary has, as `is_x86_feature_detected!` also reports.
        const ENABLED: u32 = 0 $(| if cfg!(target_feature = $name) { $bit } else { 0 })+;

        /// What `std` detects, which `detect` must match.
        #[cfg(test)]
        fn std_detected() -> u32 {
            0 $(| if is_x86_feature_detected!($name) { $bit } else { 0 })+
        }
    };
}

cpuid::for_each_named_feature!(named);

fn detect() -> u32 {
    // Valgrind runs ADX instructions but hides them from `cpuid`
    // (https://bugs.kde.org/show_bug.cgi?id=494162), so `admin/ctgrind` builds
    // with this switch to check the ADX routines rather than their `_alt`
    // twins.
    // See UPSTREAM.md, "Valgrind hides ADX from `cpuid`".
    let valgrind = if option_env!("VALGRIND_BUG_494162").is_some() {
        ADX
    } else {
        0
    };
    let found = decode(registers()) | ENABLED | valgrind;
    let vendor = [
        (INTEL, "intel"),
        (FAMILY_19H, "family19h"),
        (FAMILY_1AH, "family1ah"),
        (DESKTOP_ZEN5, "desktop_zen5"),
    ]
    .into_iter()
    .filter(|&(bit, name)| found & bit != 0 && !super::super::cpu_denied(name))
    .fold(0, |features, (bit, _)| features | bit);
    NAMED
        .iter()
        .filter(|&&(bit, name)| found & bit != 0 && !super::super::cpu_denied(name))
        .fold(vendor, |features, &(bit, _)| features | bit)
}

/// Decodes the architectural features from `cpuid::decode` and adds rind's
/// model/stepping gates, kept outside `cpuid` so they can be pruned cleanly.
fn decode(r: Registers) -> u32 {
    let mut features = cpuid::decode(r);
    // Family 1Ah, model 44h, at any stepping.
    if r.amd && r.eax1 & 0x0fff_0ff0 == 0x00b4_0f40 {
        features |= DESKTOP_ZEN5;
    }
    features
}

// --- Safe abstractions over common intrinsics operations ---

/// Prefetch both `table` and `table[stride]`
///
/// `table[stride]` may lie outside `table`: its address is computed with
/// wrapping arithmetic, and prefetching doesn't need a valid pointer.
#[target_feature(enable = "sse")]
#[inline]
pub(crate) fn prefetch<T>(table: &[T], stride: usize) {
    #[allow(
        unused_unsafe,
        reason = "`_mm_prefetch` is safe on newer Rust but `unsafe` on the 1.90 MSRV"
    )]
    // SAFETY: a prefetch never faults and is not architecturally visible.
    unsafe {
        _mm_prefetch(table.as_ptr().cast(), _MM_HINT_T0);
        _mm_prefetch(table.as_ptr().wrapping_add(stride).cast(), _MM_HINT_T0);
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    #[cfg(all(rind_abi_check, rind_std))]
    use crate::low::abi::call;

    #[test]
    fn chacha20poly1305_dispatch_cutoffs() {
        let both = HaveIfmaForVgChaCha20Poly1305::IFMA | AVX2_KERNELS | SSE41;
        for (family, seal_from, open_from) in [
            (INTEL, 705, 449),
            (FAMILY_19H, 865, 577),
            (FAMILY_1AH, 321, 321),
        ] {
            let features = family | both;
            assert!(!runs_vg(features, seal_from - 1, true));
            assert!(runs_vg(features, seal_from, true));
            assert!(!runs_vg(features, open_from - 1, false));
            assert!(runs_vg(features, open_from, false));
            assert!(!runs_vg(features & !AVX512IFMA, usize::MAX, true));
            assert!(runs_vg(features & !BMI2, 0, false));
        }
        assert!(runs_vg(both, 0, true));
    }

    #[cfg(all(rind_abi_check, rind_std))]
    #[test]
    fn abi() {
        let mut bytes = [0xffu8; 100];
        // SAFETY: `bytes` is 100 writable bytes, and every x86_64 CPU has
        // SSE2; AVX2 is checked.
        unsafe {
            call!(unsafe zero_bytes_sse2, bytes.as_mut_ptr(), 100);
            if is_x86_feature_detected!("avx2") {
                call!(unsafe zero_bytes_avx2, bytes.as_mut_ptr(), 100);
            }
        }
        assert_eq!(bytes, [0; 100]);
        let (a, b) = ([1u8; 37], [2u8; 37]);
        assert_ne!(call!(ct_compare_bytes, &a, &b), 0);
        assert_ne!(call!(ct_compare_16, &[1; 16], &[2; 16]), 0);
    }

    /// The AVX-512 AES-GCM kernels run `bzhiq`, so a CPU lacking BMI2, such
    /// as a VM that hides it, is refused them, while pyca/verified-garbage's,
    /// which never use BMI2, keep their own mask.
    #[test]
    fn avx512_aes_gcm_requires_bmi2() {
        assert_eq!(AVX512_AES_GCM & BMI2, BMI2);
        assert_eq!(VG_AES_GCM & BMI2, 0);
    }

    /// The registers decode as `std` reads them on this host.
    #[test]
    fn detects_what_std_does() {
        assert_eq!(
            (decode(registers()) | ENABLED) & !(INTEL | FAMILY_19H | FAMILY_1AH | DESKTOP_ZEN5),
            std_detected()
        );
    }

    /// Where each feature's bit is, and the registers `decode` needs before
    /// it reads any bit that hangs on AVX-512 support: the OS saving every
    /// vector state, and FMA and F16C.
    const FMA_F16C: u32 = 1 << 12 | 1 << 29;
    /// The registers `BITS` names.
    #[derive(Clone, Copy)]
    enum Leaf {
        Ecx1,
        Ebx7,
        Ecx7,
        Edx7,
        Eax7Sub1,
    }

    impl Leaf {
        fn of(self, r: &mut Registers) -> &mut u32 {
            match self {
                Self::Ecx1 => &mut r.ecx1,
                Self::Ebx7 => &mut r.ebx7,
                Self::Ecx7 => &mut r.ecx7,
                Self::Edx7 => &mut r.edx7,
                Self::Eax7Sub1 => &mut r.eax7_1,
            }
        }
    }

    const BITS: &[(Leaf, u32, u32)] = &[
        (Leaf::Ecx1, 1, PCLMULQDQ),
        (Leaf::Ecx1, 9, SSSE3),
        (Leaf::Ecx1, 19, SSE41),
        (Leaf::Ecx1, 22, MOVBE),
        (Leaf::Ecx1, 23, POPCNT),
        (Leaf::Ecx1, 25, AES),
        (Leaf::Ecx1, 28, AVX),
        (Leaf::Ebx7, 3, BMI1),
        (Leaf::Ebx7, 5, AVX2),
        (Leaf::Ebx7, 8, BMI2),
        (Leaf::Ebx7, 16, AVX512F),
        (Leaf::Ebx7, 17, AVX512DQ),
        (Leaf::Ebx7, 19, ADX),
        (Leaf::Ebx7, 21, AVX512IFMA),
        (Leaf::Ebx7, 29, SHA),
        (Leaf::Ebx7, 30, AVX512BW),
        (Leaf::Ebx7, 31, AVX512VL),
        (Leaf::Ecx7, 1, AVX512VBMI),
        (Leaf::Ecx7, 6, AVX512VBMI2),
        (Leaf::Ecx7, 9, VAES),
        (Leaf::Ecx7, 10, VPCLMULQDQ),
        (Leaf::Edx7, 23, AVX512FP16),
        (Leaf::Eax7Sub1, 23, AVX_IFMA),
    ];

    /// Each feature is read from its own bit, and from no other.
    #[test]
    fn decodes_each_bit() {
        let base = Registers {
            ecx1: FMA_F16C,
            xcr0: Some(u64::MAX),
            ..Registers::default()
        };
        assert_eq!(decode(base), 0);
        for &(leaf, at, feature) in BITS {
            let mut r = base;
            *leaf.of(&mut r) |= 1 << at;
            assert_eq!(decode(r), feature, "bit {at}");
        }
        assert_eq!(BITS.len(), NAMED.len());
    }

    /// The AVX features need the OS to save the AVX state, and the AVX-512
    /// ones its AVX-512 state, FMA, and F16C, as `std` requires.
    #[test]
    fn decodes_vector_features_only_where_the_os_saves_them() {
        let all = Registers {
            intel: false,
            amd: false,
            eax1: 0,
            ecx1: u32::MAX,
            ebx7: u32::MAX,
            ecx7: u32::MAX,
            edx7: u32::MAX,
            eax7_1: u32::MAX,
            xcr0: Some(u64::MAX),
        };
        let named = NAMED.iter().fold(0, |all, &(bit, _)| all | bit);
        assert_eq!(decode(all), named);
        assert_eq!(decode(Registers { intel: true, ..all }), named | INTEL);

        let avx512 = AVX512F
            | AVX512DQ
            | AVX512IFMA
            | AVX512BW
            | AVX512VL
            | AVX512VBMI
            | AVX512VBMI2
            | AVX512FP16;
        let avx = AVX | AVX2 | AVX_IFMA | avx512;
        for xcr0 in [None, Some(0), Some(0b010), Some(0b100), Some(!0b110)] {
            assert_eq!(decode(Registers { xcr0, ..all }), named & !avx, "{xcr0:?}");
        }
        for xcr0 in [0b110, 0b0110_0110, 0b1010_0110, 0b1100_0110] {
            let r = Registers {
                xcr0: Some(xcr0),
                ..all
            };
            assert_eq!(decode(r), named & !avx512, "{xcr0:#x}");
        }
        for missing in [1 << 12, 1 << 29] {
            let r = Registers {
                ecx1: !missing,
                ..all
            };
            assert_eq!(decode(r), named & !avx512);
        }
    }

    /// AMD's family 19h is leaf 1's family 0xf plus extended family 0xa, as on
    /// Zen 4's models 0x11 and 0x61, and Zen 3's 0x21, and family 1Ah plus
    /// 0xb, as on Zen 5; no other vendor's, and no other family, such as Zen
    /// 2's 0x17.
    #[test]
    fn decodes_amd_families() {
        let zen4 = Registers {
            amd: true,
            eax1: 0x00a1_0f11,
            ..Registers::default()
        };
        assert_eq!(decode(zen4), FAMILY_19H);
        assert_eq!(
            decode(Registers {
                eax1: 0x00a2_0f10,
                ..zen4
            }),
            FAMILY_19H
        );
        assert_eq!(decode(Registers { amd: false, ..zen4 }), 0);
        assert_eq!(
            decode(Registers {
                intel: true,
                amd: false,
                ..zen4
            }),
            INTEL
        );
        // Zen 5's desktop model 0x44 is family 1Ah.
        assert_eq!(
            decode(Registers {
                eax1: 0x00b4_0f41,
                ..zen4
            }),
            FAMILY_1AH | DESKTOP_ZEN5
        );
        // Mobile Zen 5's model 0x24, on which RSA-2048 must keep VG's form for
        // one 512-bit multiplier, its server model 0x02, and 0x40 and 0x54,
        // next to the desktop's, are family 1Ah alone.
        for eax1 in [0x00b2_0f40, 0x00b0_0f21, 0x00b4_0f01, 0x00b5_0f41] {
            let zen5 = Registers { eax1, ..zen4 };
            assert_eq!(decode(zen5), FAMILY_1AH, "{eax1:#x}");
        }
        assert_eq!(
            decode(Registers {
                amd: false,
                eax1: 0x00b4_0f41,
                ..zen4
            }),
            0
        );
        for eax1 in [0x0086_0f01, 0x0000_0f11, 0x0000_1911, 0x0010_0f11] {
            assert_eq!(decode(Registers { eax1, ..zen4 }), 0, "{eax1:#x}");
        }
    }

    /// Intel's CPUs without AVX lose BMI1 and BMI2 (erratum SKL052); other
    /// vendors' keep them.
    #[test]
    fn drops_bmi_on_intel_without_avx() {
        let r = Registers {
            ebx7: 1 << 3 | 1 << 8,
            ..Registers::default()
        };
        assert_eq!(decode(r), BMI1 | BMI2);
        assert_eq!(decode(Registers { intel: true, ..r }), INTEL);
        let avx = Registers {
            intel: true,
            ecx1: 1 << 28,
            xcr0: Some(0b110),
            ..r
        };
        assert_eq!(decode(avx), INTEL | AVX | BMI1 | BMI2);
    }

    #[test]
    fn detects_intel() {
        #[allow(
            unused_unsafe,
            reason = "`__cpuid` is safe from Rust 1.94 but `unsafe` on the 1.90 MSRV"
        )]
        // SAFETY: every x86_64 CPU has `cpuid`.
        let id = unsafe { __cpuid(0) };
        let vendor = [id.ebx, id.edx, id.ecx].map(u32::to_le_bytes);
        assert_eq!(
            is_intel(),
            vendor.as_flattened() == b"GenuineIntel" && !crate::low::cpu_denied("intel")
        );
    }

    // CI runs the suite again with features denied, and names the path each
    // run expects, so no run silently tests only the fastest one.
    #[test]
    fn detects_the_expected_cpu() {
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_BMI2_ADX") {
            assert_eq!(HaveBmi2Adx::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_AVX2") {
            assert_eq!(HaveAvx2::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_AVX") {
            assert_eq!(HaveAvx::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_AES_HARDWARE") {
            assert_eq!(HaveAesHardware::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_SSSE3") {
            assert_eq!(HaveSsse3::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_SSE41") {
            assert_eq!(HaveSse41::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_SHA") {
            assert_eq!(HaveSha256::check().is_some(), expected == "1");
            assert_eq!(HaveSha1::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_VAES_AES_GCM") {
            assert_eq!(HaveVaesAvx2ForAesGcm::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_AVX_MOVBE_AES_GCM") {
            assert_eq!(HaveAvxMovbeForAesGcm::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_AVX512_AES_GCM") {
            assert_eq!(HaveAvx512ForAesGcm::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_AVX512_ML_KEM") {
            assert_eq!(HaveAvx512ForMlKem::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_AVX512_RSA") {
            assert_eq!(HaveAvx512ForRsa::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_FP16_VG_HMAC") {
            assert_eq!(HaveFp16ForVgHmac::check().is_some(), expected == "1");
        }
        // The AVX-IFMA tier runs only where the AVX-512 IFMA one does not.
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_AVX_IFMA_CURVE25519") {
            assert_eq!(
                HaveAvxIfmaForCurve25519::check().is_some()
                    && HaveIfmaForCurve25519::check().is_none(),
                expected == "1"
            );
        }
        // Every CPU and SDE model with AVX-512 IFMA has the rest of what
        // each needs, so RSA's tiers name X25519's and Ed25519's, and
        // ChaCha20-Poly1305's, too.
        if let Some(expected) = std::env::var_os("RIND_TEST_X86_AVX512_RSA") {
            assert_eq!(HaveIfmaForCurve25519::check().is_some(), expected == "1");
            assert_eq!(
                HaveIfmaForVgChaCha20Poly1305::check().is_some(),
                expected == "1"
            );
            assert_eq!(HaveIfmaForVgPoly1305::check().is_some(), expected == "1");
        }
    }
}
