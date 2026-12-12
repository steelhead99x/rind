// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::sync::atomic::{AtomicU8, Ordering};

pub(crate) fn enter_cpu_state() -> u32 {
    dit::maybe_enable()
}

pub(crate) fn leave_cpu_state(old: u32) {
    dit::maybe_disable(old);
}

/// Effectively memset(ptr, 0, len), but not visible to optimiser
///
/// # Safety:
/// There must be `len` writable bytes at `ptr`; with no alignment
/// requirement.
pub(in crate::low) unsafe fn zero_bytes(ptr: *mut u8, len: usize) {
    // SAFETY: inline assembly.
    unsafe {
        core::arch::asm!(
            "       eor {zero}.16b, {zero}.16b, {zero}.16b",
            // by-16 loop
            "   2:  cmp {len}, #16",
            "       blt 3f",
            "       st1 {{{zero}.16b}}, [{ptr}]",
            "       add {ptr}, {ptr}, #16",
            "       sub {len}, {len}, #16",
            "       b 2b",
            // by-8 loop
            "   3:  cmp {len}, #8",
            "       blt 4f",
            "       str xzr, [{ptr}], #8",
            "       sub {len}, {len}, #8",
            "       b 3b",
            // by-1 loop
            "   4:  subs {len}, {len}, #1",
            "       blt 5f",
            "       strb wzr, [{ptr}], #1",
            "       b 4b",
            "   5:  ",

            ptr = inout(reg) ptr => _,
            len = inout(reg) len => _,

            // clobbers
            zero = out(vreg) _,
        )
    }
}

/// Compares the first `min(a.len(), b.len())` bytes of `a` and `b`, reading
/// every one of them whatever their values.
///
/// Returns zero if they are equal, otherwise non-zero.
#[inline(never)]
pub(in crate::low) fn ct_compare_bytes(a: &[u8], b: &[u8]) -> u8 {
    let (len, a, b) = (a.len().min(b.len()), a.as_ptr(), b.as_ptr());
    let acc: u64;
    // SAFETY: reads `len` bytes from `a` and `b`, which both hold.
    // Its registers are fixed, and it is never inlined, so its proof in
    // `proofs/hol-light/aarch64/ct_compare_bytes.ml` is of one copy.
    unsafe {
        core::arch::asm!(
            "   2: cmp  x2, 0",
            "      beq  3f",
            "      ldrb w4, [x0]",
            "      ldrb w5, [x1]",
            "      eor  w4, w4, w5",
            "      orr  w3, w3, w4",
            "      add  x0, x0, 1",
            "      add  x1, x1, 1",
            "      sub  x2, x2, 1",
            "      b    2b",
            "   3:  ",
            inout("x0") a => _,
            inout("x1") b => _,
            inout("x2") len => _,
            inout("x3") 0u64 => acc,
            out("x4") _,
            out("x5") _,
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
    // `proofs/hol-light/aarch64/ct_compare_16.ml`.
    unsafe {
        core::arch::asm!(
            "eor x0, x0, x2",
            "eor x1, x1, x3",
            "orr x0, x0, x1",
            inout("x0") a as u64 => diff,
            inout("x1") (a >> 64) as u64 => _,
            in("x2") b as u64,
            in("x3") (b >> 64) as u64,
            options(pure, nomem, nostack, preserves_flags),
        );
    }
    diff as usize
}

/// Proof that the CPU has the crypto extension: AES, PMULL, SHA-1, and
/// SHA-256.
///
/// Cores without it (such as the Raspberry Pi 4's Cortex-A72) lack all of it,
/// so one token covers it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveCryptoExt(());

impl HaveCryptoExt {
    /// Detects the extension once, then answers from the cached result.
    pub(crate) fn check() -> Option<Self> {
        has(CRYPTO_EXT).then_some(Self(()))
    }
}

/// Token type reflecting the check for the SHA3 CPU feature
///
/// A value of this type is proof that the CPU dynamic feature check has happened.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveSha3(());

impl HaveSha3 {
    pub(crate) fn check() -> Option<Self> {
        has(SHA3).then_some(Self(()))
    }

    /// The token where Keccak-f and Argon2 run on the SHA3 instructions: only
    /// on Apple targets, whose cores run them on every SIMD unit. Other cores,
    /// such as Neoverse N2, run them on fewer, so scalar Keccak-f measured
    /// twice as fast there, and Argon2's plain NEON fill 1.10x and 1.19x its
    /// SHA3 one; mlkem-native and verified-garbage choose the same way, by
    /// target, so Linux on Apple's cores runs scalar code too.
    pub(crate) fn check_fast() -> Option<Self> {
        if cfg!(target_vendor = "apple") {
            Self::check()
        } else {
            None
        }
    }
}

/// Proof that the CPU has SVE2, which pyca/verified-garbage's fastest
/// ChaCha20-Poly1305 uses, as Armv9 cores such as Neoverse N2 and V2 and the
/// Cortex-A710 and X2 on have, and Apple's do not.
#[derive(Clone, Copy, Debug)]
pub(crate) struct HaveSve2(());

impl HaveSve2 {
    /// Passes on a thread [`force_vg_contracts`] forced, whatever the CPU
    /// has, so that `admin/ct-binsec` checks the Rust around VG's stubbed
    /// SVE2 ChaCha20-Poly1305.
    pub(crate) fn check() -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        has(SVE2).then_some(Self(()))
    }
}

#[cfg(test)]
std::thread_local! {
    /// Whether [`HaveSve2::check`] passes on this thread whatever the CPU
    /// has: for `admin/ct-binsec`, which stubs the VG
    /// routines it picks by their contracts (its `CONTRACTS`), natively too,
    /// so that BINSEC checks the Rust around them with SVE2 denied. Set only
    /// by [`force_vg_contracts`].
    static FORCE_VG_CONTRACTS: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// Makes [`HaveSve2::check`] pass on this thread from now on, in a test
/// `admin/ct-binsec` runs: it sets `RIND_CT_BINSEC` and stubs VG's SVE2
/// ChaCha20-Poly1305 seal and open, so neither runs on a CPU without SVE2.
/// The forcing test must reach no other SVE2 routine, such as VG's ChaCha20,
/// which it does not stub.
#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
pub(crate) fn force_vg_contracts() {
    assert!(
        std::env::var_os("RIND_CT_BINSEC").is_some(),
        "only admin/ct-binsec, which stubs VG's SVE2 routines, may force them"
    );
    FORCE_VG_CONTRACTS.set(true);
}

const CRYPTO_EXT: u8 = 1 << 1;
const SHA3: u8 = 1 << 2;
const DIT: u8 = 1 << 3;
const SB: u8 = 1 << 4;
const SVE2: u8 = 1 << 5;
const DETECTED: u8 = 1 << 7;

/// Whether this core should run s2n-bignum's `_alt` schedules.
///
/// Those are written for cores that issue `umulh` widely. The narrow
/// schedules run only for a core whose `MIDR_EL1` names Cortex-A72,
/// Cortex-A76, or Neoverse N1. Every other core keeps `_alt`, including one
/// this crate does not recognise, which is what aarch64 ran before the
/// dispatch. Both schedules are correct on every core.
///
/// The part is read here, on the first call, and not from
/// [`HaveCryptoExt`], [`HaveSha3`], or [`HaveSve2`]. None of those reads
/// opens a file.
#[inline]
pub(crate) fn wide_multiplier() -> bool {
    match WIDE.load(Ordering::Relaxed) {
        WIDE_UNSET => detect_wide_once(),
        WIDE_ALT => true,
        _ => false,
    }
}

/// Whether this core is one where rind's own narrow P-256 routines were
/// measured faster than verified-garbage's: a Cortex-A72 (the Pi 4's core)
/// or a Cortex-A76 (the Pi 5's), on the narrow schedules. Neoverse N1 is
/// narrow too, but no timing of it exists, so P-256 keeps VG's routines
/// there.
///
/// Cached apart from [`wide_multiplier`], because on Linux the first call
/// reads every CPU's `midr_el1` from sysfs (see [`homogeneous_p256_host`]):
/// that file access happens only on the first P-256 ECDH, agreement or
/// ECDSA key generation or loading, public key derivation, or ECDSA signing
/// (the callers of `p256_vg::P256::check_public_key` and `check_ecdh`, which
/// the FIPS module's ECDSA and ECDH self-tests reach on any curve), never in
/// the detection X25519, Ed25519, or P-384 share.
#[inline]
pub(crate) fn narrow_p256_core() -> bool {
    match P256.load(Ordering::Relaxed) {
        PICK_UNSET => detect_p256_once(),
        PICK_ON => true,
        _ => false,
    }
}

/// Whether single-state Keccak-f runs s2n-bignum's `sha3_keccak_f1600_alt2`
/// rather than `sha3_keccak_f1600`, on a core without the SHA3 Keccak path.
///
/// `_alt2` is scalar base Armv8, compiled for Cortex-A72, and holds the
/// state in registers. It runs only for a core whose `MIDR_EL1` names
/// Cortex-A72. On the Pi 4 it takes 0.67x the time of `sha3_keccak_f1600`,
/// and on Cortex-A76 and Cortex-A78AE 1.24x and 1.14x, so no feature or
/// multiplier class picks it. Both are correct and constant time on every
/// core. The part is read on the first call, as [`wide_multiplier`] does.
#[inline]
pub(crate) fn keccak_alt2() -> bool {
    match KECCAK.load(Ordering::Relaxed) {
        PICK_UNSET => detect_keccak_once(),
        PICK_ON => true,
        _ => false,
    }
}

/// Those the target enables at compile time, which every CPU that runs the
/// binary has. Rust's `aes` covers PMULL, and its `sha2` SHA-1.
const ENABLED: u8 = (if cfg!(all(target_feature = "aes", target_feature = "sha2")) {
    CRYPTO_EXT
} else {
    0
}) | (if cfg!(target_feature = "sha3") {
    SHA3
} else {
    0
}) | (if cfg!(target_feature = "sve2") {
    SVE2
} else {
    0
});

/// Whether the CPU has the feature `wanted`.
///
/// True at compile time for a feature the target enables (`cpu_enabled`):
/// Apple's targets, which enable the crypto extension and SHA3, carry no
/// table-free AES. A build that can deny a feature still asks.
#[inline]
fn has(wanted: u8) -> bool {
    use super::super::cpu_enabled;
    cpu_enabled(u32::from(ENABLED), u32::from(wanted)) || features() & wanted == wanted
}

static FEATURES: AtomicU8 = AtomicU8::new(0);
/// Separate from [`FEATURES`], so an AES or SHA check does not read the
/// part. `0` means the choice has not been made.
static WIDE: AtomicU8 = AtomicU8::new(WIDE_UNSET);
const WIDE_UNSET: u8 = 0;
const WIDE_NARROW: u8 = 1;
const WIDE_ALT: u8 = 2;
/// [`narrow_p256_core`]'s choice, cached as [`KECCAK`] is.
static P256: AtomicU8 = AtomicU8::new(PICK_UNSET);
/// [`keccak_alt2`]'s choice, cached as [`WIDE`] is.
static KECCAK: AtomicU8 = AtomicU8::new(PICK_UNSET);
const PICK_UNSET: u8 = 0;
const PICK_OFF: u8 = 1;
const PICK_ON: u8 = 2;

/// The detected features, read once. Inlined, so a check is a load and a
/// test, with the first call's detection out of line.
#[inline]
fn features() -> u8 {
    match FEATURES.load(Ordering::Relaxed) {
        0 => detect_once(),
        features => features,
    }
}

#[cold]
#[inline(never)]
fn detect_once() -> u8 {
    let features = detect() | DETECTED;
    FEATURES.store(features, Ordering::Relaxed);
    features
}

fn detect() -> u8 {
    // `std` asks the OS, which alone may read the CPU's ID registers. Without
    // one there is no portable way to ask, so a target with no OS runs what
    // it enables at compile time, as `std` does on an OS it cannot ask.
    #[cfg(rind_std)]
    use std::arch::is_aarch64_feature_detected as detected;
    #[cfg(not(rind_std))]
    macro_rules! detected {
        // Rust's `aes` target feature covers PMULL too.
        ("pmull") => {
            cfg!(target_feature = "aes")
        };
        ($feature:tt) => {
            cfg!(target_feature = $feature)
        };
    }

    // Hardware features only. `wide_multiplier` reads `MIDR_EL1` on its own
    // first call, so an AES, SHA, NEON, or SVE2 check never reads the part.
    let crypto_ext = test_toggle("aes", detected!("aes"))
        && test_toggle("pmull", detected!("pmull"))
        // Rust's `sha2` covers the SHA-1 instructions too.
        && test_toggle("sha2", detected!("sha2"));
    let sha3 = test_toggle("sha3", detected!("sha3"));
    let sve2 = test_toggle("sve2", detected!("sve2"));
    let dit = test_toggle("dit", detected!("dit"));
    let features = (if crypto_ext { CRYPTO_EXT } else { 0 })
        | (if sha3 { SHA3 } else { 0 })
        | (if sve2 { SVE2 } else { 0 })
        | (if dit { DIT } else { 0 });
    // Apple's barrier after setting DIT, and a `rind_dit_barrier="apple"`
    // build anywhere, use `sb` where the core has it.
    features
        | if test_toggle("sb", detected!("sb")) {
            SB
        } else {
            0
        }
}

/// `RIND_CPU_DISABLE_wide_mul` selects the narrow schedules, and
/// `RIND_CPU_FORCE_wide_mul` the `_alt` ones, in a debug build or a release
/// build with `--cfg rind_cpu_disable`. A release build without that cfg
/// compiles both reads out, and the FIPS module compiles out the force.
/// Disable wins.
///
/// `_alt` is scalar base Armv8 and runs on every core rind supports, so
/// forcing it cannot fault. [`test_toggle`] does not take a force flag:
/// forcing NEON or AES on a core that lacks the instructions faults.
fn wide_toggle(detected: bool) -> bool {
    !crate::low::cpu_denied("wide_mul") && (detected || cpu_forced("wide_mul"))
}

#[cold]
#[inline(never)]
fn detect_wide_once() -> bool {
    let wide = wide_toggle(detect_wide_multiplier());
    WIDE.store(if wide { WIDE_ALT } else { WIDE_NARROW }, Ordering::Relaxed);
    wide
}

/// The narrow P-256 routines need the narrow schedules (so a forced `_alt`
/// keeps VG) and a Cortex-A72 or A76 on every CPU.
#[cold]
#[inline(never)]
fn detect_p256_once() -> bool {
    let narrow = !wide_multiplier() && detect_p256_narrow();
    P256.store(if narrow { PICK_ON } else { PICK_OFF }, Ordering::Relaxed);
    narrow
}

/// Whether `MIDR_EL1` names a Cortex-A72 or A76 and every CPU sysfs lists
/// names the same part. Unlike [`detect_wide_multiplier`], this opens files
/// on Linux; only [`narrow_p256_core`] calls it.
fn detect_p256_narrow() -> bool {
    #[cfg(all(rind_std, target_os = "linux"))]
    {
        #[cfg(all(any(debug_assertions, rind_cpu_disable), not(rind_fips)))]
        if let Some(midr) = midr_fixture() {
            return midr.is_some_and(p256_narrow_from_midr);
        }
        read_midr().is_some_and(|midr| p256_narrow_from_midr(midr) && homogeneous_p256_host(midr))
    }
    #[cfg(not(all(rind_std, target_os = "linux")))]
    false
}

/// `RIND_CPU_DISABLE_keccak_alt2` and `RIND_CPU_FORCE_keccak_alt2`, read as
/// [`wide_toggle`] reads its pair. `_alt2` is scalar base Armv8, so forcing
/// it cannot fault.
fn keccak_toggle(detected: bool) -> bool {
    !crate::low::cpu_denied("keccak_alt2") && (detected || cpu_forced("keccak_alt2"))
}

#[cold]
#[inline(never)]
fn detect_keccak_once() -> bool {
    let alt2 = keccak_toggle(detect_keccak_alt2());
    KECCAK.store(if alt2 { PICK_ON } else { PICK_OFF }, Ordering::Relaxed);
    alt2
}

/// Whether `MIDR_EL1` names Cortex-A72, read as [`detect_wide_multiplier`]
/// reads it. A core with no part to read runs `sha3_keccak_f1600`, as it did
/// before, and so does valgrind, which hides `HWCAP_CPUID`; `admin/ctgrind`
/// forces `_alt2` in its narrow pass.
fn detect_keccak_alt2() -> bool {
    #[cfg(all(rind_std, target_os = "linux"))]
    {
        #[cfg(all(any(debug_assertions, rind_cpu_disable), not(rind_fips)))]
        if let Some(midr) = midr_fixture() {
            return midr.is_some_and(cortex_a72);
        }
        read_midr().is_some_and(cortex_a72)
    }
    #[cfg(not(all(rind_std, target_os = "linux")))]
    false
}

/// Whether `midr` names Cortex-A72 (implementer `0x41`, part `0xd08`), the
/// Pi 4's core, of any variant or revision.
#[cfg(any(all(rind_std, target_os = "linux"), test))]
fn cortex_a72(midr: u64) -> bool {
    (midr >> 24) & 0xff == 0x41 && (midr >> 4) & 0xfff == 0xd08
}

/// Apple's cores are wide. On Linux, so is every part except the known
/// narrow ones.
///
/// Called only from [`wide_multiplier`], never from an AES, SHA, NEON, or
/// SVE2 check. Linux reads `MIDR_EL1` with `mrs` when `AT_HWCAP` has
/// `HWCAP_CPUID`; the kernel emulates that read, so detection makes no
/// system call and opens no file, and a seccomp filter that kills `open`
/// cannot fire here. A kernel without `HWCAP_CPUID` (before Linux 4.11),
/// Android (`target_os` is not `linux`), Windows on ARM, FreeBSD, and a
/// build without `std` (`rind_std` unset, which has no `getauxval`) never
/// see a part, so they stay on `_alt` rather than guessing a narrow core.
///
/// This is the read aws-lc makes (`crypto/fipsmodule/cpucap/cpu_aarch64_linux.c`
/// lines 19-23 and 74-75 at `5ed12cce`), gated on the same bit, which says
/// the kernel emulates the read. Valgrind clears that bit, so under valgrind
/// this sees no part and picks `_alt`; `admin/ctgrind` forces each schedule
/// instead (UPSTREAM.md, "Valgrind hides HWCAP_CPUID from aarch64
/// programs"). Like aws-lc, it sees the
/// core the first call ran on. On a chip that mixes core types, the choice
/// follows that core and is then cached; both schedules are correct and
/// constant time on every core, so only speed depends on it.
fn detect_wide_multiplier() -> bool {
    #[cfg(all(rind_std, target_os = "linux"))]
    {
        // A debug build, or a release one with `--cfg rind_cpu_disable`, can
        // name a fixture instead of the host's register. Release builds and
        // the FIPS module, which builds with that cfg, compile this out.
        #[cfg(all(any(debug_assertions, rind_cpu_disable), not(rind_fips)))]
        if let Some(midr) = midr_fixture() {
            return midr.is_none_or(wide_from_midr);
        }
        read_midr().is_none_or(wide_from_midr)
    }
    #[cfg(not(all(rind_std, target_os = "linux")))]
    true
}

/// Check every CPU the kernel exposes, including CPUs outside this thread's
/// current affinity. A missing MIDR leaves the process-wide dispatch on VG.
#[cfg(all(rind_std, target_os = "linux"))]
fn homogeneous_p256_host(midr: u64) -> bool {
    const IMPLEMENTER_AND_PART: u64 = 0xff00_fff0;
    let Ok(cpus) = std::fs::read_dir("/sys/devices/system/cpu") else {
        return false;
    };
    let mut found = false;
    for entry in cpus {
        let Ok(entry) = entry else { return false };
        let name = entry.file_name();
        let Some(index) = name.to_str().and_then(|name| name.strip_prefix("cpu")) else {
            continue;
        };
        if index.is_empty() || !index.bytes().all(|byte| byte.is_ascii_digit()) {
            continue;
        }
        let Ok(value) = std::fs::read_to_string(entry.path().join("regs/identification/midr_el1"))
        else {
            return false;
        };
        let Ok(candidate) = u64::from_str_radix(value.trim().trim_start_matches("0x"), 16) else {
            return false;
        };
        if candidate & IMPLEMENTER_AND_PART != midr & IMPLEMENTER_AND_PART {
            return false;
        }
        found = true;
    }
    found
}

/// `RIND_TEST_MIDR=a72|narrow|wide|none` stands in for `MIDR_EL1`: a
/// Cortex-A72 r0p3, a Cortex-A76 r4p1, a Neoverse V1 r1p1, or a kernel
/// without `HWCAP_CPUID`.
/// Not in the FIPS module, where no variable names the part.
#[cfg(all(
    rind_std,
    target_os = "linux",
    any(debug_assertions, rind_cpu_disable),
    not(rind_fips)
))]
fn midr_fixture() -> Option<Option<u64>> {
    let midr = match std::env::var("RIND_TEST_MIDR").ok().as_deref() {
        Some("a72") => Some(0x410f_d083),
        Some("narrow") => Some(0x414f_d0b1),
        Some("wide") => Some(0x411f_d401),
        Some("none") => None,
        _ => return None,
    };
    Some(midr)
}

/// `MIDR_EL1`, or `None` when the kernel does not emulate EL0 reads of the
/// ID registers.
#[cfg(all(rind_std, target_os = "linux"))]
fn read_midr() -> Option<u64> {
    // SAFETY: `getauxval` reads the auxiliary vector the kernel passed at
    // exec. It makes no system call.
    let hwcap = unsafe { libc::getauxval(libc::AT_HWCAP) };
    if hwcap & libc::HWCAP_CPUID == 0 {
        return None;
    }
    let midr: u64;
    // SAFETY: with `HWCAP_CPUID` set, Linux traps and emulates an EL0 read
    // of `MIDR_EL1` (Documentation/arch/arm64/cpu-feature-registers.rst),
    // so this does not fault.
    unsafe {
        core::arch::asm!(
            "mrs {}, midr_el1",
            out(reg) midr,
            options(nomem, nostack, preserves_flags)
        );
    }
    Some(midr)
}

/// Whether `midr` names a Cortex-A72 or Cortex-A76.
#[cfg(any(all(rind_std, target_os = "linux"), test))]
fn p256_narrow_from_midr(midr: u64) -> bool {
    (midr >> 24) & 0xff == 0x41 && matches!((midr >> 4) & 0xfff, 0xd08 | 0xd0b)
}

/// Whether the core `midr` names should run the `_alt` schedules.
///
/// The implementer is bits 31:24 and the part number bits 15:4. Variant,
/// architecture, and revision do not change the multiplier, so they are
/// ignored.
#[cfg(any(all(rind_std, target_os = "linux"), test))]
fn wide_from_midr(midr: u64) -> bool {
    !narrow_part((midr >> 24) & 0xff, (midr >> 4) & 0xfff)
}

/// `MIDR_EL1` implementer and part.
///
/// Cortex-A72 (`0xd08`), Cortex-A76 (`0xd0b`), and Neoverse N1 (`0xd0c`)
/// are the narrow parts. A76 is the Pi 5's core. N1 is the same multiplier
/// class, and SUPERCOP measured the narrow schedules faster there. A72 is
/// the same lightly pipelined `umulh`. Anything else, including Neoverse
/// V1 (`0xd40`), N2 (`0xd49`), V2 (`0xd4f`), V3 (`0xd84`), Apple (`0x61`),
/// and Microsoft Cobalt 100 (`0x6d` / `0xd49`), is not narrow.
///
/// aws-lc's `CRYPTO_is_ARMv8_wide_multiplier_capable` allowlists only V1,
/// V2, V3, and Apple, and defaults to the narrow schedules. This crate
/// defaults to `_alt`, and keeps N2 and Cobalt there because `_alt` was
/// measured faster on N2.
#[cfg(any(all(rind_std, target_os = "linux"), test))]
fn narrow_part(implementer: u64, part: u64) -> bool {
    implementer == 0x41 && matches!(part, 0xd08 | 0xd0b | 0xd0c)
}

// Set on every core whose OS reports it, which a hypervisor, Windows, or a
// BSD may not (PLATFORMS.md): Arm says some cores with DIT, such as
// Neoverse V1, may run the instructions it covers in data-dependent time
// without it, and strongly recommends that software set it (KA005181,
// https://developer.arm.com/documentation/ka005181/1-0/). On
// Apple's cores from the M3 it also turns off the data memory-dependent
// prefetcher that GoFetch reads secrets through.
mod dit {
    pub(super) fn maybe_enable() -> u32 {
        if super::features() & super::DIT != 0 {
            // SAFETY: in this branch, we verified `dit` cpu feature is supported
            match unsafe { read() } {
                0 => {
                    // SAFETY: in this branch, we verified `dit` cpu feature is supported
                    unsafe {
                        write(1);
                    };
                    1
                }
                _ => 0,
            }
        } else {
            0
        }
    }

    pub(super) fn maybe_disable(we_enabled: u32) {
        if we_enabled > 0 {
            // SAFETY: `we_enabled > 0` implies `dit` cpu feature was supported earlier
            unsafe { write(0) }
        }
    }

    #[target_feature(enable = "dit")]
    pub(super) fn read() -> u32 {
        let mut out: u64;
        // SAFETY: `mrs _, DIT` is defined only if `dit` cpu feature is supported
        unsafe {
            core::arch::asm!(
                "mrs {r}, DIT",
                r = out(reg) out,
            );
        }

        const DIT: u64 = 0x01000000;
        (out & DIT == DIT) as u32
    }

    #[target_feature(enable = "dit")]
    pub(super) fn write(on: u32) {
        if on > 0 {
            // SAFETY: `msr DIT, _` is defined only if `dit` cpu feature is supported
            unsafe { core::arch::asm!("msr DIT, #1") }
            barrier_after_set();
        } else {
            // SAFETY: `msr DIT, _` is defined only if `dit` cpu feature is supported
            unsafe { core::arch::asm!("msr DIT, #0") }
        }
    }

    /// The barrier after `msr DIT, #1`: Apple's sequence on Apple's targets
    /// (and in the FIPS module's code), none on any other aarch64 target.
    ///
    /// The Arm architecture needs none. "Writes to PSTATE occur in program
    /// order without the need for additional synchronization" (Arm ARM DDI
    /// 0487 M.d, C5.1.3.3), and "Instructions speculatively executed between
    /// the change of PSTATE.DIT from 0 to 1 and the change of PSTATE.DIT from
    /// 1 to 0 are considered part of the data-independent-time sequence of
    /// code" (B1.5.6). So on a core that is not Apple's, rind relies on that
    /// architectural rule alone. No core other than Apple's has been tested
    /// for it here. The sources are in benchmarks/apple-dit-barrier.md.
    ///
    /// Apple asks for a speculation barrier after setting DIT: "To ensure
    /// that subsequent instruction timing reflects the updated DIT processor
    /// state, add a speculation barrier after turning on DIT" (Writing ARM64
    /// code for Apple platforms, "Enable DIT for constant-time cryptographic
    /// operations"). That page gives `sb` where the core has FEAT_SB, and
    /// `dsb nsh; isb sy` where not, which is what `apple_barrier` runs.
    /// Apple's own libplatform (`src/timingsafe/arm64/timingsafe.c`) and
    /// corecrypto (`cc/src/cc_timing_safe.c`) fall back to `dsb sy; isb sy`
    /// instead; rind follows the developer page, as Go, aws-lc, and BoringSSL
    /// do.
    ///
    /// The others agree on the split: Go's runtime (go.dev/issue/77776),
    /// aws-lc's `armv8_set_dit` (aws-lc #3751, 2026-11-17), and BoringSSL's
    /// `ConstTimeGuard` add the barrier on Apple only, and set DIT bare
    /// elsewhere, as graviola and the Linux kernel (`SET_PSTATE_DIT` at
    /// `kernel_entry`, Linux 6.2) do everywhere.
    ///
    /// The FIPS module's code keeps Apple's sequence on every target, so on
    /// its glibc Linux cores too, and refuses the measuring cfgs below.
    ///
    /// `--cfg rind_dit_barrier="apple"` runs Apple's sequence on any target,
    /// `--cfg rind_dit_barrier="isb"` runs `isb sy` alone, and
    /// `--cfg rind_dit_barrier="none"` no barrier. All three are measuring
    /// prototypes, for the cost of the barrier on Apple silicon, not
    /// supported configurations.
    #[inline(always)]
    pub(super) fn barrier_after_set() {
        #[cfg(any(
            rind_dit_barrier = "apple",
            all(
                not(any(rind_dit_barrier = "isb", rind_dit_barrier = "none")),
                any(target_vendor = "apple", rind_fips)
            )
        ))]
        apple_barrier();
        // SAFETY: an Armv8.0 barrier.
        #[cfg(rind_dit_barrier = "isb")]
        unsafe {
            core::arch::asm!("isb sy", options(nostack, preserves_flags))
        }
    }

    /// Apple's barrier after setting DIT: `sb` where the core has FEAT_SB,
    /// else `dsb nsh; isb sy`.
    // Only the tests run it where `barrier_after_set` does not.
    #[cfg_attr(
        not(any(
            rind_dit_barrier = "apple",
            all(
                not(any(rind_dit_barrier = "isb", rind_dit_barrier = "none")),
                any(target_vendor = "apple", rind_fips)
            )
        )),
        allow(
            dead_code,
            reason = "only the tests call it where barrier_after_set does not"
        )
    )]
    #[inline(always)]
    pub(super) fn apple_barrier() {
        if super::features() & super::SB != 0 {
            // SAFETY: in this branch, we verified `sb` cpu feature is supported
            unsafe { speculation_barrier() }
        } else {
            // SAFETY: Armv8.0 barriers, Apple's choice for cores without `sb`.
            unsafe { core::arch::asm!("dsb nsh", "isb sy", options(nostack, preserves_flags)) }
        }
    }

    /// Whether PSTATE.DIT is set, or `None` on a CPU where rind sets none.
    #[cfg(all(rind_dit, debug_assertions))]
    pub(super) fn is_on() -> Option<bool> {
        // SAFETY: in this branch, we verified `dit` cpu feature is supported
        (super::features() & super::DIT != 0).then(|| unsafe { read() } == 1)
    }

    /// Runs nothing after it speculatively until everything before it completes.
    // Only the tests run it where `apple_barrier` does not.
    #[cfg_attr(
        not(any(
            rind_dit_barrier = "apple",
            all(
                not(any(rind_dit_barrier = "isb", rind_dit_barrier = "none")),
                any(target_vendor = "apple", rind_fips)
            )
        )),
        allow(
            dead_code,
            reason = "only the tests call it where apple_barrier does not"
        )
    )]
    #[target_feature(enable = "sb")]
    pub(super) fn speculation_barrier() {
        // SAFETY: `sb` is defined only if `sb` cpu feature is supported
        unsafe { core::arch::asm!("sb", options(nostack, preserves_flags)) }
    }
}

// `--cfg rind_dit_barrier` is for measuring only (`dit::barrier_after_set`),
// so the FIPS module, whose code keeps Apple's barrier on every target,
// refuses the values that run less than it.
#[cfg(all(rind_fips, any(rind_dit_barrier = "isb", rind_dit_barrier = "none")))]
compile_error!("rind_dit_barrier is a measuring prototype; the FIPS module keeps Apple's barrier");

/// Whether PSTATE.DIT is set, or `None` on a CPU where rind sets none, for
/// the debug checks in `low::entry`.
#[cfg(all(rind_dit, debug_assertions))]
pub(crate) fn dit_on() -> Option<bool> {
    dit::is_on()
}

/// `detected`, unless `RIND_CPU_DISABLE_<id>` denies it, so a CPU with the
/// crypto extension also tests the code for one without.
fn test_toggle(id: &str, detected: bool) -> bool {
    detected && !crate::low::cpu_denied(id)
}

/// Whether `RIND_CPU_FORCE_<id>` is set, in a debug build or a release one
/// with `--cfg rind_cpu_disable`, outside the FIPS module, where no variable
/// forces a feature on inside its boundary. Silent, like
/// [`crate::low::cpu_denied`], since detection runs inside any call.
#[cfg(all(rind_std, any(debug_assertions, rind_cpu_disable), not(rind_fips)))]
fn cpu_forced(id: &str) -> bool {
    std::env::var_os(std::format!("RIND_CPU_FORCE_{id}")).is_some()
}

/// Forces nothing, in a release build, without an OS, or in the FIPS module.
#[cfg(not(all(rind_std, any(debug_assertions, rind_cpu_disable), not(rind_fips))))]
#[inline(always)]
fn cpu_forced(_id: &str) -> bool {
    false
}

/// Read-only prefetch hint.
pub(in crate::low) fn prefetch_ro<T>(ptr: *const T) {
    // SAFETY: inline assembly
    unsafe {
        core::arch::asm!(
            "prfm pldl1strm, [{ptr}]",
            ptr = in(reg) ptr,
            options(readonly, nostack)
        );
    }
}

/// Re-exec this test binary. qemu-user is cargo's runner, not a kernel
/// binfmt handler, so a child of a cross test needs that runner too. A
/// native run leaves the variable unset and execs the binary itself.
#[cfg(all(test, any(debug_assertions, rind_cpu_disable, unix)))]
pub(super) fn reexec() -> std::process::Command {
    let exe = std::env::current_exe().expect("the test binary's path");
    let Ok(runner) = std::env::var("CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER") else {
        return std::process::Command::new(exe);
    };
    let mut parts = runner.split_whitespace();
    let mut cmd = std::process::Command::new(
        parts
            .next()
            .expect("CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_RUNNER names a program"),
    );
    cmd.args(parts);
    cmd.arg(exe);
    cmd
}

/// The first CPU feature the FIPS module requires that this CPU lacks.
///
/// The module requires the crypto extension, which every core it is tested
/// on has, so its vpaes and NEON GHASH paths, which no tested core runs,
/// need no ACVP run of their own.
#[cfg(rind_fips)]
pub(crate) fn missing_cpu_feature() -> Option<&'static str> {
    (features() & CRYPTO_EXT == 0).then_some("aes, pmull, and sha2")
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::abi::call;

    #[test]
    fn abi() {
        let mut bytes = [0xffu8; 100];
        // SAFETY: `bytes` is 100 writable bytes.
        unsafe { call!(unsafe zero_bytes, bytes.as_mut_ptr(), 100) };
        assert_eq!(bytes, [0; 100]);
        call!(prefetch_ro::<u8>, bytes.as_ptr());
        if std::arch::is_aarch64_feature_detected!("dit") {
            // SAFETY: the CPU has DIT, which this leaves as it found it.
            unsafe {
                let on = call!(unsafe dit::read);
                call!(unsafe dit::write, on);
            }
        }
        if std::arch::is_aarch64_feature_detected!("sb") {
            // SAFETY: the CPU has SB.
            unsafe { call!(unsafe dit::speculation_barrier) };
        }
        // Barriers only: the speculation barrier where `features` has SB.
        call!(dit::barrier_after_set);
        call!(dit::apple_barrier);
        let (a, b) = ([1u8; 37], [2u8; 37]);
        assert_ne!(call!(ct_compare_bytes, &a, &b), 0);
        assert_ne!(call!(ct_compare_16, &[1; 16], &[2; 16]), 0);
    }

    /// Whether std detects every feature named, less those `RIND_CPU_DISABLE_<id>`
    /// denies.
    macro_rules! available {
        ($($name:tt),+) => {
            true $(&& std::arch::is_aarch64_feature_detected!($name) && !crate::low::cpu_denied($name))+
        };
    }

    // Each check names the features its kernels need, which the OS reports
    // independently of the bits `detect` packs them into.
    #[test]
    fn checks_need_their_features() {
        assert_eq!(
            HaveCryptoExt::check().is_some(),
            available!("aes", "pmull", "sha2")
        );
        assert_eq!(HaveSha3::check().is_some(), available!("sha3"));
        assert_eq!(
            HaveSha3::check_fast().is_some(),
            cfg!(target_vendor = "apple") && available!("sha3")
        );
        assert_eq!(HaveSve2::check().is_some(), available!("sve2"));
        assert_eq!(features() & SB != 0, available!("sb"));
        #[cfg(rind_cpu_disable)]
        assert_eq!(
            crate::cpu::routines(),
            crate::cpu::Routines {
                sha3: available!("sha3"),
                keccak_sha3: cfg!(target_vendor = "apple") && available!("sha3"),
            }
        );
    }

    // CI runs the aarch64 suite on a CPU with the crypto extension, then
    // again with it denied, and names which, so neither run silently tests
    // only one path. Under valgrind, which hides SHA3, it names that too.
    #[test]
    fn detects_the_expected_cpu() {
        if let Some(expected) = std::env::var_os("RIND_TEST_ARM_CRYPTO_EXT") {
            assert_eq!(HaveCryptoExt::check().is_some(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_ARM_SHA3") {
            assert_eq!(HaveSha3::check().is_some(), expected == "1");
            #[cfg(rind_cpu_disable)]
            assert_eq!(crate::cpu::routines().sha3, expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_ARM_WIDE_MUL") {
            assert_eq!(wide_multiplier(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_ARM_NARROW_P256") {
            assert_eq!(narrow_p256_core(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_ARM_KECCAK_ALT2") {
            assert_eq!(keccak_alt2(), expected == "1");
        }
        if let Some(expected) = std::env::var_os("RIND_TEST_ARM_SVE2") {
            assert_eq!(HaveSve2::check().is_some(), expected == "1");
        }
    }

    #[test]
    fn only_a72_and_a76_are_the_p256_narrow_cores() {
        // Cortex-A76 r4p1 (the Pi 5) and Cortex-A72 r0p3 (the Pi 4).
        assert!(p256_narrow_from_midr(0x414f_d0b1));
        assert!(p256_narrow_from_midr(0x410f_d083));
        // Neoverse N1, Neoverse V1, and another implementer's parts
        // `0xd08` and `0xd0b`.
        for midr in [0x413f_d0c1, 0x411f_d401, 0x510f_d0b0, 0x510f_d080] {
            assert!(!p256_narrow_from_midr(midr), "{midr:#x}");
        }
    }

    #[test]
    fn midr_selects_known_narrow_cores() {
        // Cortex-A72 r0p3, Cortex-A76 r4p1 (the Pi 5), and Neoverse N1 r3p1.
        for midr in [0x410f_d083, 0x414f_d0b1, 0x413f_d0c1] {
            assert!(!wide_from_midr(midr), "{midr:#x}");
        }
        // Variant and revision do not matter, and the upper 32 bits are
        // reserved.
        for variant in 0..16u64 {
            for revision in 0..16u64 {
                let midr = 0x410f_d0b0 | (variant << 20) | revision;
                assert!(!wide_from_midr(midr), "{midr:#x}");
                assert!(!wide_from_midr(midr | (u64::MAX << 32)), "{midr:#x}");
            }
        }
        // Measured wide cores, and parts this crate has not measured
        // (Cortex-A55 `0xd05`, Cortex-A78 `0xd41`).
        for part in [0xd40, 0xd49, 0xd4f, 0xd84, 0xd05, 0xd41] {
            let midr = 0x410f_0000 | (part << 4);
            assert!(wide_from_midr(midr), "{part:#x}");
        }
        // Apple M1, Cobalt 100, a Qualcomm part, and the narrow part numbers
        // from implementers other than Arm, which are other cores.
        assert!(wide_from_midr(0x610f_0230));
        assert!(wide_from_midr(0x6d0f_d490));
        assert!(wide_from_midr(0x510f_0010));
        for implementer in [0x00, 0x42, 0x51, 0x61, 0xc0] {
            for part in [0xd08u64, 0xd0b, 0xd0c] {
                let midr = (implementer << 24) | 0x000f_0000 | (part << 4);
                assert!(wide_from_midr(midr), "{midr:#x}");
            }
        }
        // An empty register, and a narrow part number shifted into the
        // revision or variant field, name no narrow core.
        assert!(wide_from_midr(0));
        assert!(wide_from_midr(0x4100_000b));
        assert!(wide_from_midr(0x41d0_b000));
    }

    #[test]
    fn midr_selects_cortex_a72_for_keccak() {
        // Cortex-A72 of any variant and revision, with the reserved upper
        // bits set or not.
        for variant in 0..16u64 {
            for revision in 0..16u64 {
                let midr = 0x410f_d080 | (variant << 20) | revision;
                assert!(cortex_a72(midr), "{midr:#x}");
                assert!(cortex_a72(midr | (u64::MAX << 32)), "{midr:#x}");
            }
        }
        // Cortex-A76, Neoverse N1, Cortex-A78AE (the Jetson Orin), N2, V1,
        // and Apple M1, which `_alt2` does not speed up or was not measured
        // on.
        for midr in [
            0x414f_d0b1,
            0x413f_d0c1,
            0x410f_d421,
            0x410f_d490,
            0x411f_d401,
            0x610f_0230,
        ] {
            assert!(!cortex_a72(midr), "{midr:#x}");
        }
        // Part `0xd08` from other implementers, and shifted out of the part
        // field.
        for implementer in [0x00, 0x42, 0x51, 0x61, 0xc0] {
            assert!(!cortex_a72((implementer << 24) | 0x000f_d080));
        }
        assert!(!cortex_a72(0));
        assert!(!cortex_a72(0x4100_0d08));
        assert!(!cortex_a72(0x41d0_8000));
    }

    // Disable wins over force, as for `wide_mul`.
    #[cfg(any(debug_assertions, rind_cpu_disable))]
    #[test]
    fn keccak_alt2_env_overrides() {
        const CHILD: &str = "RIND_TEST_KECCAK_TOGGLE";
        if let Some(mode) = std::env::var_os(CHILD) {
            assert_eq!(keccak_alt2(), mode == "alt2");
            println!("{CHILD} done");
            return;
        }
        let cases: &[(&str, bool, bool)] = if cfg!(rind_fips) {
            &[("scalar", true, true), ("scalar", true, false)]
        } else {
            &[
                ("scalar", true, true),
                ("alt2", false, true),
                ("scalar", true, false),
            ]
        };
        for &(mode, disable, force) in cases {
            let mut cmd = reexec();
            let test = concat!(module_path!(), "::keccak_alt2_env_overrides");
            let test = test.split_once("::").unwrap().1;
            cmd.args([test, "--exact", "--nocapture"])
                .env(CHILD, mode)
                .env_remove("RIND_CPU_DISABLE_keccak_alt2")
                .env_remove("RIND_CPU_FORCE_keccak_alt2");
            if disable {
                cmd.env("RIND_CPU_DISABLE_keccak_alt2", "1");
            }
            if force {
                cmd.env("RIND_CPU_FORCE_keccak_alt2", "1");
            }
            let output = cmd.output().unwrap();
            let stdout = String::from_utf8_lossy(&output.stdout);
            assert!(
                output.status.success() && stdout.contains(&format!("{CHILD} done")),
                "{mode} (disable {disable}, force {force}):\n{stdout}{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }

    // The override is process-wide, so each case is a child. Disable wins
    // over force. A release build without `--cfg rind_cpu_disable` compiles
    // the read out, and this test with it. The FIPS module reads no force.
    #[cfg(any(debug_assertions, rind_cpu_disable))]
    #[test]
    fn wide_mul_env_overrides() {
        const CHILD: &str = "RIND_TEST_WIDE_TOGGLE";
        if let Some(mode) = std::env::var_os(CHILD) {
            assert_eq!(wide_multiplier(), mode == "wide");
            println!("{CHILD} done");
            return;
        }
        let cases: &[(&str, bool, bool)] = if cfg!(rind_fips) {
            &[("narrow", true, true), ("narrow", true, false)]
        } else {
            &[
                ("narrow", true, true),
                ("wide", false, true),
                ("narrow", true, false),
            ]
        };
        for &(mode, disable, force) in cases {
            let mut cmd = reexec();
            // `--exact` matches the harness name, not the function's last
            // component. `module_path!` includes the crate, which libtest drops.
            let test = concat!(module_path!(), "::wide_mul_env_overrides");
            let test = test.split_once("::").unwrap().1;
            cmd.args([test, "--exact", "--nocapture"])
                .env(CHILD, mode)
                .env_remove("RIND_CPU_DISABLE_wide_mul")
                .env_remove("RIND_CPU_FORCE_wide_mul");
            if disable {
                cmd.env("RIND_CPU_DISABLE_wide_mul", "1");
            }
            if force {
                cmd.env("RIND_CPU_FORCE_wide_mul", "1");
            }
            let output = cmd.output().unwrap();
            let stdout = String::from_utf8_lossy(&output.stdout);
            // Detection is silent, so the marker proves the child ran, and the
            // child's own assertion that the multiplier is `mode` proves which
            // override won: disable over force.
            assert!(
                output.status.success() && stdout.contains(&format!("{CHILD} done")),
                "{mode} (disable {disable}, force {force}):\n{stdout}{}",
                String::from_utf8_lossy(&output.stderr)
            );
        }
    }

    /// AES, SHA, NEON, and SVE2 checks do not read the part. A child that
    /// only runs those checks leaves the multiplier unread.
    #[cfg(any(debug_assertions, rind_cpu_disable))]
    #[test]
    fn hw_checks_leave_the_multiplier_unread() {
        const CHILD: &str = "RIND_TEST_HW_LEAVES_WIDE";
        if std::env::var_os(CHILD).is_some() {
            let _ = HaveCryptoExt::check();
            let _ = HaveSha3::check();
            let _ = HaveSve2::check();
            #[cfg(rind_fips)]
            let _ = missing_cpu_feature();
            assert_eq!(WIDE.load(Ordering::Relaxed), WIDE_UNSET);
            assert_eq!(KECCAK.load(Ordering::Relaxed), PICK_UNSET);
            assert_eq!(P256.load(Ordering::Relaxed), PICK_UNSET);
            println!("{CHILD} done");
            return;
        }
        let mut cmd = reexec();
        let test = concat!(module_path!(), "::hw_checks_leave_the_multiplier_unread");
        let test = test.split_once("::").unwrap().1;
        cmd.args([test, "--exact", "--nocapture"]).env(CHILD, "1");
        let output = cmd.output().unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        assert!(
            output.status.success() && stdout.contains(&format!("{CHILD} done")),
            "{stdout}{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }

    // A core that runs `mrs DIT` has DIT, whatever the OS reports, so a child
    // process runs it, on a Unix OS, which reports the illegal instruction
    // as a signal. A hypervisor may hide DIT, as GitHub's arm64 runners'
    // does, but no OS reports it on a core without it, and macOS reports it
    // on every core with it.
    #[cfg(unix)]
    #[test]
    #[cfg_attr(
        feature = "__ctgrind",
        ignore = "valgrind hides DIT from the test but not from its child"
    )]
    fn enables_dit_whenever_the_os_reports_it() {
        let has_dit = child_reads_dit();
        let reported = std::arch::is_aarch64_feature_detected!("dit");
        assert!(has_dit || !reported, "the OS reports DIT the core lacks");
        #[cfg(target_vendor = "apple")]
        assert_eq!(reported, has_dit);

        let expected = test_toggle("dit", reported);
        assert_eq!(features() & DIT != 0, expected);
        // A DIT the OS hides or the caller denies is left alone.
        if has_dit && !expected {
            // SAFETY: this core has DIT, though rind may not set it.
            unsafe { dit::write(0) };
            drop(crate::low::Entry::new_secret());
            let _held = crate::cpu::Dit::hold();
            // SAFETY: as above.
            assert_eq!(unsafe { dit::read() }, 0);
        }
        if expected {
            // SAFETY: this core has DIT. Cleared, so only an `Entry` can set
            // it.
            unsafe { dit::write(0) };
            let outer = crate::low::Entry::new_secret();
            // SAFETY: as above.
            assert_eq!(unsafe { dit::read() }, expected as u32);
            // A nested `Entry` leaves DIT to the outer one.
            drop(crate::low::Entry::new_secret());
            // SAFETY: as above.
            assert_eq!(unsafe { dit::read() }, expected as u32);
            drop(outer);
            // SAFETY: as above.
            let after = unsafe { dit::read() };
            assert_eq!(
                after,
                u32::from(cfg!(any(rind_dit_sticky, rind_dit_autohold)))
            );
        }
    }

    #[test]
    fn dit_hold_keeps_dit_on_across_calls() {
        if features() & DIT == 0 {
            // Nothing to hold, and nothing to read DIT with.
            drop(crate::cpu::Dit::hold());
            crate::test::skipped("needs DIT");
            return;
        }
        // SAFETY: this core has DIT. Cleared, so only the guard can set it.
        unsafe { dit::write(0) };
        let first = crate::cpu::Dit::hold();
        // A call under the guard, and a nested guard, leave DIT to it.
        drop(crate::low::Entry::new_secret());
        drop(crate::cpu::Dit::hold());
        // SAFETY: as above.
        assert_eq!(unsafe { dit::read() }, 1);
        // Guards may drop out of order: DIT waits for the last.
        let second = crate::cpu::Dit::hold();
        drop(first);
        // SAFETY: as above.
        assert_eq!(unsafe { dit::read() }, 1);
        drop(second);
        // SAFETY: as above.
        assert_eq!(unsafe { dit::read() }, u32::from(cfg!(rind_dit_sticky)));
    }

    #[cfg(unix)]
    fn child_reads_dit() -> bool {
        let test = concat!(module_path!(), "::reads_dit");
        let test = test.split_once("::").unwrap().1;
        let out = reexec()
            .args([test, "--exact", "--nocapture"])
            .env("RIND_TEST_READ_DIT", "1")
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        if out.status.success() {
            assert!(stdout.contains("read DIT"), "{test} did not run:\n{stdout}");
            return true;
        }
        let illegal = std::os::unix::process::ExitStatusExt::signal(&out.status) == Some(4);
        assert!(illegal, "{test} failed with {}:\n{stdout}", out.status);
        false
    }

    /// Runs `mrs DIT` for `child_reads_dit`, which an illegal instruction
    /// kills on a core without DIT.
    #[cfg(unix)]
    #[test]
    fn reads_dit() {
        if std::env::var_os("RIND_TEST_READ_DIT").is_some() {
            let pstate: u64;
            // SAFETY: on a core without DIT this raises an illegal
            // instruction, which is the answer the parent wants.
            unsafe { core::arch::asm!("mrs {}, S3_3_C4_C2_5", out(reg) pstate) };
            println!("read DIT: {pstate:#x}");
        }
    }

    /// The register and `detect_wide_multiplier` name the same schedule,
    /// `detect_keccak_alt2` the same Keccak-f kernel, and the register is one
    /// of the cores Linux lists. A detector that returns a constant passes
    /// on a host with that answer; [`midr_fixture_selects_the_schedule`] has
    /// both answers.
    #[cfg(target_os = "linux")]
    #[test]
    fn detected_value_matches_midr() {
        // On a big.LITTLE host the thread can move between cores, and each
        // core reads its own MIDR_EL1. Compare only when both reads around
        // the detection agree.
        //
        // `RIND_TEST_MIDR` replaces the register, as `admin/ctgrind`'s narrow
        // pass sets it under valgrind (which hides the register), so there is
        // nothing native to compare.
        let midr = read_midr();
        let detected = detect_wide_multiplier();
        let alt2 = detect_keccak_alt2();
        if std::env::var_os("RIND_TEST_MIDR").is_none() && read_midr() == midr {
            assert_eq!(detected, midr.is_none_or(wide_from_midr));
            assert_eq!(alt2, midr.is_some_and(cortex_a72));
        }
        // qemu-user shows the host's sysfs, which has no aarch64 registers,
        // so this part runs only on an aarch64 kernel that lists them.
        let listed: Vec<u64> = (0..4096)
            .map_while(|cpu| {
                let dir = format!("/sys/devices/system/cpu/cpu{cpu}");
                std::path::Path::new(&dir).exists().then_some(dir)
            })
            .filter_map(|dir| {
                let path = format!("{dir}/regs/identification/midr_el1");
                let text = std::fs::read_to_string(path).ok()?;
                u64::from_str_radix(text.trim().trim_start_matches("0x"), 16).ok()
            })
            .collect();
        if let (Some(midr), false) = (midr, listed.is_empty()) {
            assert!(listed.contains(&midr), "{midr:#x} not in {listed:x?}");
        }
    }

    /// `a72` is Cortex-A72, `narrow` is Cortex-A76, `wide` is Neoverse V1,
    /// `none` has no `HWCAP_CPUID`. Only `a72` runs `_alt2`.
    #[cfg(all(
        target_os = "linux",
        any(debug_assertions, rind_cpu_disable),
        not(rind_fips)
    ))]
    #[test]
    fn midr_fixture_selects_the_schedule() {
        const CHILD: &str = "RIND_TEST_MIDR_CHILD";
        if std::env::var_os(CHILD).is_some() {
            let mode = std::env::var("RIND_TEST_MIDR").unwrap();
            let (wide, p256) = (detect_wide_multiplier(), detect_p256_narrow());
            assert_eq!(wide, mode != "narrow" && mode != "a72", "{mode}");
            assert_eq!(p256, mode == "narrow" || mode == "a72", "{mode}");
            assert_eq!(detect_keccak_alt2(), mode == "a72", "{mode}");
            println!("{CHILD} {mode}");
            return;
        }
        for mode in ["a72", "narrow", "wide", "none"] {
            let stdout = run_child(
                concat!(module_path!(), "::midr_fixture_selects_the_schedule"),
                &[(CHILD, "1"), ("RIND_TEST_MIDR", mode)],
            );
            assert!(stdout.contains(&format!("{CHILD} {mode}")), "{stdout}");
        }
    }

    /// The first schedule choice, and the first X25519 after it, survive a
    /// filter that kills the process on `openat` or `openat2`, and one that
    /// sends `SIGSYS` with no handler installed. Either would end the child
    /// if detection opened a file.
    #[cfg(all(target_os = "linux", any(debug_assertions, rind_cpu_disable)))]
    #[test]
    fn detection_opens_no_file() {
        const CHILD: &str = "RIND_TEST_NO_OPEN";
        if let Some(action) = std::env::var_os(CHILD) {
            let action = if action == "kill" {
                libc::SECCOMP_RET_KILL_PROCESS
            } else {
                libc::SECCOMP_RET_TRAP
            };
            assert_eq!(WIDE.load(Ordering::Relaxed), WIDE_UNSET);
            // Detection reads `RIND_TEST_MIDR` when it is set, as
            // `admin/ctgrind`'s narrow pass sets it, so expect the same part.
            #[cfg(not(rind_fips))]
            let midr = midr_fixture().unwrap_or_else(read_midr);
            #[cfg(rind_fips)]
            let midr = read_midr();
            let expected = midr.is_none_or(wide_from_midr);
            let expected_alt2 = midr.is_some_and(cortex_a72);
            match install_openat_filter(action) {
                Ok(()) => {
                    let wide = wide_multiplier();
                    let alt2 = keccak_alt2();
                    let _ = HaveCryptoExt::check();
                    let mut out = [0; 4];
                    super::super::wide_mux::curve25519_x25519(
                        &mut out,
                        &[1, 0, 0, 0],
                        &[9, 0, 0, 0],
                    );
                    assert_ne!(out, [0; 4]);
                    // Disable and force still apply on top of detection.
                    assert_eq!(wide, wide_toggle(expected));
                    assert_eq!(alt2, keccak_toggle(expected_alt2));
                    // The P-256 core check, which reads sysfs, stays unread.
                    assert_eq!(P256.load(Ordering::Relaxed), PICK_UNSET);
                    println!("{CHILD} done");
                }
                Err(err) if seccomp_unavailable(&err) => {
                    // qemu-user rejects `PR_SET_SECCOMP` (`ENOSYS` or
                    // `EINVAL`) for a filter the kernel would accept. A
                    // native kernel that rejects only this filter still
                    // fails the test.
                    println!("{CHILD} skipped");
                }
                Err(err) => panic!("seccomp: {err}"),
            }
            return;
        }
        for action in ["kill", "trap"] {
            let stdout = run_child(
                concat!(module_path!(), "::detection_opens_no_file"),
                &[(CHILD, action)],
            );
            assert!(
                stdout.contains(&format!("{CHILD} done"))
                    || stdout.contains(&format!("{CHILD} skipped")),
                "{action}: {stdout}"
            );
        }
    }

    #[cfg(all(target_os = "linux", any(debug_assertions, rind_cpu_disable)))]
    fn run_child(test: &str, env: &[(&str, &str)]) -> String {
        let mut cmd = reexec();
        let name = test.split_once("::").unwrap().1;
        cmd.args([name, "--exact", "--nocapture"]);
        for (key, value) in env {
            cmd.env(key, value);
        }
        let output = cmd.output().unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        assert!(
            output.status.success(),
            "{test}\n{stdout}{}",
            String::from_utf8_lossy(&output.stderr)
        );
        stdout
    }

    /// `true` when this kernel will not install any seccomp filter.
    ///
    /// An allow-all filter is valid, so `EINVAL` or `ENOSYS` from it means
    /// the platform (qemu-user, here) has no seccomp, rather than that the
    /// trap filter above is malformed.
    #[cfg(all(target_os = "linux", any(debug_assertions, rind_cpu_disable)))]
    fn seccomp_unavailable(err: &std::io::Error) -> bool {
        if !matches!(err.raw_os_error(), Some(libc::ENOSYS | libc::EINVAL)) {
            return false;
        }
        let mut allow = [libc::sock_filter {
            code: 0x06, // BPF_RET | BPF_K
            jt: 0,
            jf: 0,
            k: libc::SECCOMP_RET_ALLOW,
        }];
        matches!(
            install_filter(&mut allow).map_err(|err| err.raw_os_error()),
            Err(Some(libc::ENOSYS | libc::EINVAL))
        )
    }

    /// Answers `openat` and `openat2` with `action`. Other calls are
    /// allowed, so the test can still print.
    #[cfg(all(target_os = "linux", any(debug_assertions, rind_cpu_disable)))]
    fn install_openat_filter(action: u32) -> std::io::Result<()> {
        // BPF_LD | BPF_W | BPF_ABS, BPF_JMP | BPF_JEQ | BPF_K, BPF_RET | BPF_K.
        let mut filter = [
            libc::sock_filter {
                code: 0x20,
                jt: 0,
                jf: 0,
                k: 0,
            },
            libc::sock_filter {
                code: 0x15,
                jt: 2,
                jf: 0,
                k: 56,
            },
            libc::sock_filter {
                code: 0x15,
                jt: 1,
                jf: 0,
                k: 437,
            },
            libc::sock_filter {
                code: 0x06,
                jt: 0,
                jf: 0,
                k: libc::SECCOMP_RET_ALLOW,
            },
            libc::sock_filter {
                code: 0x06,
                jt: 0,
                jf: 0,
                k: action,
            },
        ];
        install_filter(&mut filter)
    }

    #[cfg(all(target_os = "linux", any(debug_assertions, rind_cpu_disable)))]
    fn install_filter(filter: &mut [libc::sock_filter]) -> std::io::Result<()> {
        let prog = libc::sock_fprog {
            len: filter.len() as libc::c_ushort,
            filter: filter.as_mut_ptr(),
        };
        // SAFETY: `prog` points at `filter` for the duration of the call.
        // `PR_SET_NO_NEW_PRIVS` is required before a seccomp filter.
        unsafe {
            if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            if libc::prctl(libc::PR_SET_SECCOMP, libc::SECCOMP_MODE_FILTER, &prog, 0, 0) != 0 {
                return Err(std::io::Error::last_os_error());
            }
        }
        Ok(())
    }
}
