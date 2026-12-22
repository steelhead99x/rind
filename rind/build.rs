// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Picks the one backend `rind::low` compiles, as `rind_backend`.
//!
//! The assembly backends assume a little-endian target, so a big-endian
//! aarch64 or 32-bit ARM target gets the portable backend, as does every
//! other architecture. A backend requires only what its target enables at
//! compile time, so no CPU that runs the binary lacks a feature it needs:
//! the aarch64 backend needs NEON, which only the `no_std`
//! `*-none-softfloat` targets disable, and the x86_64 backend SSE2, so a
//! build without it, such as one for the kernel and firmware targets
//! `x86_64-unknown-none` and `x86_64-unknown-uefi`, gets the portable backend.
//! The 32-bit ARM assembly is cut for ARMv7, so a target
//! for an earlier core, such as ARMv6's `arm-unknown-linux-gnueabihf` or
//! ARMv5TE's `arm-linux-androideabi`, gets the portable backend too, and so
//! does a microcontroller (M-profile) target such as `thumbv7em-none-eabihf`,
//! which has no ARM state or NEON for that assembly to run in.
//! `--cfg rind_portable` forces it anywhere, so CI tests it on x86_64 without
//! emulation; it is for testing, not for shipping.
//!
//! Cargo.toml's portable dependencies repeat this choice, since a manifest
//! cannot read a build script's cfgs.
//!
//! It also picks `rind_limb`, the width in bits of the limbs the portable
//! backend's public-key arithmetic runs on: 64 where a 64-bit product is
//! one or two instructions, on 64-bit targets and on wasm32 with the
//! `wide-arithmetic` feature, and 32 elsewhere, where it would be a library
//! call. `--cfg rind_limb="32"` forces 32-bit limbs on a 64-bit target, so
//! CI checks both widths on x86_64; like `rind_portable`, it is for testing.
//!
//! It sets `rind_asm_powerpc` on PowerPC where the compiler takes inline
//! assembly there, which stable Rust does from 1.95, so `low::ct::opaque`
//! can hide a value in its register rather than through memory.
//! It sets `rind_sha256_iram` on ESP-IDF Xtensa, whose portable backend runs
//! SHA-256 from internal RAM (`low/portable/sha256_iram.rs`). `admin/prove`
//! forces it on a 32-bit host target, whose Charon build then translates the
//! same selection, with the module's Rust in place of its Xtensa `asm!`; it
//! is for proofs, not for shipping.
//!
//! It sets `rind_poly1305_32` where the portable backend's Poly1305 runs
//! 26-bit limbs in `u32`s (`low::generic::poly1305_32`): on each 32-bit core
//! a board has timed it faster than HACL*'s there, the ESP32-S3 so far, and
//! on a 64-bit target given `--cfg rind_limb="32"`, so ctgrind's 32-bit limb
//! run checks it on x86_64. `--cfg rind_poly1305_32` forces it on another
//! portable target, so `admin/ct-vartime` can scan a core that has not been
//! timed; it is for testing, and refused on another backend. A core joins
//! the timed list only once a scan covers its own target, as
//! `admin/esp32s3-poly1305` does the ESP32-S3's: `admin/ct-vartime` scans
//! `thumbv6m`'s and `riscv32i`'s code as `armv7` and `riscv32imac` rows
//! until rind builds without atomic compare-and-swap
//! (https://github.com/kixel-ai/rind/issues/1578).
//!
//! `rind_poly1305_split` selects Xtensa's split sums and aligned loads.
//! Charon cannot target Xtensa, so `admin/prove` forces the same selection
//! on its little-endian 32-bit portable build.
//!
//! Where that Poly1305's 32x32->64-bit multiply ends early, is missing, or is
//! a library call, it sets `rind_mul16`, so each limb product is built from
//! 16-bit halves (`low::generic::mul16`): on `thumbv6m`, which has no
//! `umull`, each half is one 32-bit `mul`, which its cores do in fixed time.
//! ARMv4T and ARMv5TE end that `mul` early too, so `rind_mul16_top` also sets
//! bit 31 of each half and the early-out takes its long path; so does a
//! 32-bit ARM target whose triple names no version this script knows, such
//! as a custom specification's, since the core behind it is unknown. On
//! 32-bit RISC-V without the M extension or Zmmul, `rind_mul16_soft` builds
//! each half with shifts and adds instead of a `__mulsi3` call. A RISC-V
//! target with Zmmul but not `m` counts as having no multiplier, since
//! stable `cfg(target_feature)` hides Zmmul (UPSTREAM.md, "Build scripts
//! cannot see Zmmul or ARMv4T and ARMv5TE"): slower, never variable-time.
//! `--cfg rind_mul16` forces the halves, so CI scans them on armv7; the top
//! and soft cfgs follow the target even then.
//!
//! And it sets `rind_std` where the target has an operating system and
//! `std`, the only places rind may use `std`: every target but those for
//! bare metal (`target_os = "none"`), UEFI, and Linux without a libc, such
//! as `x86_64-unknown-linux-none`, all of which run `no_std` code.
//!
//! And it sets `rind_lazy_der` where an RSA public key encodes its PKCS#1
//! DER on first use, in a `low::WaitOnce`: Unix and Windows targets with
//! `std` and compare-and-swap, but not ESP-IDF or another real-time OS.
//! Everywhere else the key encodes it at load.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!(
        r#"cargo::rustc-check-cfg=cfg(rind_backend, values("x86_64", "aarch64", "arm", "portable"))"#
    );

    println!(r#"cargo::rustc-check-cfg=cfg(rind_limb, values("32", "64"))"#);
    println!("cargo::rustc-check-cfg=cfg(rind_esp32s3)");
    println!("cargo::rustc-check-cfg=cfg(rind_esp32s3_sha512_hardware)");
    // The SHA-512 layout probe sets this so it can link `sha512_load_probe`.
    println!("cargo::rustc-check-cfg=cfg(rind_sha512_load_probe)");
    println!("cargo::rustc-check-cfg=cfg(rind_std)");
    println!("cargo::rustc-check-cfg=cfg(rind_asm_powerpc)");
    println!("cargo::rustc-check-cfg=cfg(rind_lazy_der)");
    println!("cargo::rustc-check-cfg=cfg(rind_no_cas_cache)");
    println!("cargo::rustc-check-cfg=cfg(rind_sha256_iram)");
    println!("cargo::rustc-check-cfg=cfg(rind_poly1305_32)");
    println!("cargo::rustc-check-cfg=cfg(rind_poly1305_split)");
    println!("cargo::rustc-check-cfg=cfg(rind_mul16)");
    println!("cargo::rustc-check-cfg=cfg(rind_mul16_top)");
    println!("cargo::rustc-check-cfg=cfg(rind_mul16_soft)");
    // The cache costs every ECDSA public key's memory whether or not the key
    // is reused, so the program opts in with `no-cas-ecdsa-cache`. It takes
    // effect on every target without compare-and-swap whose 32-bit atomic
    // loads and stores, which the table is built of, are confirmed; a target
    // with compare-and-swap always caches through `low::ReuseCache` instead.
    if env::var_os("CARGO_FEATURE_NO_CAS_ECDSA_CACHE").is_some() {
        if !target_has_cas() && target_has_atomic_u32() {
            println!("cargo::rustc-cfg=rind_no_cas_cache");
        } else if !target_has_cas() {
            println!(
                "cargo::warning=no-cas-ecdsa-cache has no effect on {}, which has no confirmed 32-bit atomic loads and stores",
                env::var("TARGET").unwrap_or_default()
            );
        }
    }

    let os = env::var("CARGO_CFG_TARGET_OS").expect("cargo sets the target os");
    let libc = env::var("CARGO_CFG_TARGET_ENV").is_ok_and(|e| !e.is_empty());
    let has_std = !(os == "none" || os == "uefi" || (os == "linux" && !libc));
    if has_std {
        println!("cargo::rustc-cfg=rind_std");
    }

    // A use that finds another building the RSA public key's encoding waits
    // for it, which is safe only where the builder always runs again: a
    // general-purpose OS's threads. Bare metal, whose interrupt handler
    // would wait on the code it interrupted, ESP-IDF, QNX and the other real-time
    // OSes, whose higher-priority task would wait on a lower one forever,
    // encode at load instead.
    let family = env::var("CARGO_CFG_TARGET_FAMILY").unwrap_or_default();
    let general_os = family.split(',').any(|f| f == "unix" || f == "windows")
        && !matches!(
            os.as_str(),
            "espidf" | "nuttx" | "nto" | "vxworks" | "rtems" | "horizon" | "vita"
        );
    if has_std && general_os && target_has_cas() {
        println!("cargo::rustc-cfg=rind_lazy_der");
    }

    let arch = env::var("CARGO_CFG_TARGET_ARCH").expect("cargo sets the target arch");
    if matches!(arch.as_str(), "powerpc" | "powerpc64") && rustc_minor() >= 95 {
        println!("cargo::rustc-cfg=rind_asm_powerpc");
    }

    let little = env::var("CARGO_CFG_TARGET_ENDIAN").is_ok_and(|e| e == "little");
    let forced = env::var_os("CARGO_CFG_RIND_PORTABLE").is_some();
    let enabled = |feature: &str| {
        env::var("CARGO_CFG_TARGET_FEATURE").is_ok_and(|f| f.split(',').any(|f| f == feature))
    };
    let backend = match arch.as_str() {
        "x86_64" if little && !forced && enabled("sse2") => "x86_64",
        "aarch64" if little && !forced && enabled("neon") => "aarch64",
        // M-profile is Thumb-only and has no NEON, so the arm assembly
        // cannot run there.
        "arm" if little && !forced && armv7_or_later() && !m_profile() => "arm",
        _ => "portable",
    };
    println!(r#"cargo::rustc-cfg=rind_backend="{backend}""#);

    // `rind_sse2`: an x86 or x86_64 target that enables SSE2 at compile time,
    // where the bitsliced AES in `low/generic/aes_nohw.rs` takes eight blocks
    // a pass in SSE2 words whatever the backend. `--cfg rind_no_sse2` keeps
    // the integer words instead, so the forced-portable CI jobs on x86_64
    // check what the other portable architectures ship; it is for testing.
    println!("cargo::rustc-check-cfg=cfg(rind_sse2)");
    println!("cargo::rustc-check-cfg=cfg(rind_no_sse2)");
    let no_sse2 = env::var_os("CARGO_CFG_RIND_NO_SSE2").is_some();
    if matches!(arch.as_str(), "x86" | "x86_64") && enabled("sse2") && !no_sse2 {
        println!("cargo::rustc-cfg=rind_sse2");
    }

    // `rind_neon_words`: the same AES in NEON words, where little-endian
    // aarch64 runs the portable backend with NEON enabled at compile time.
    // The aarch64 backend has vpaes instead. `--cfg rind_no_neon_words` keeps
    // the 64-bit words, to test and time the two on one host.
    println!("cargo::rustc-check-cfg=cfg(rind_neon_words)");
    println!("cargo::rustc-check-cfg=cfg(rind_no_neon_words)");
    let no_neon_words = env::var_os("CARGO_CFG_RIND_NO_NEON_WORDS").is_some();
    if backend == "portable" && arch == "aarch64" && little && enabled("neon") && !no_neon_words {
        println!("cargo::rustc-cfg=rind_neon_words");
    }

    // `rind_dit`: an aarch64 target with an OS, where `rind::cpu::Dit`
    // counts guards per thread and a debug build checks PSTATE.DIT under
    // every secret computation (`src/low/entry.rs`). Every aarch64 call that
    // handles a secret sets DIT where the CPU has it, without an OS too.
    println!("cargo::rustc-check-cfg=cfg(rind_dit)");
    if backend == "aarch64" && has_std {
        println!("cargo::rustc-cfg=rind_dit");
    }

    if arch == "xtensa" && os == "espidf" {
        println!("cargo::rustc-cfg=rind_sha256_iram");
    }

    let wide = env::var("CARGO_CFG_TARGET_POINTER_WIDTH").is_ok_and(|w| w == "64")
        || (arch == "wasm32"
            && env::var("CARGO_CFG_TARGET_FEATURE")
                .is_ok_and(|f| f.split(',').any(|f| f == "wide-arithmetic")));
    if env::var_os("CARGO_CFG_RIND_LIMB").is_none() {
        let limb = if wide { 64 } else { 32 };
        println!(r#"cargo::rustc-cfg=rind_limb="{limb}""#);
    }

    // The ESP32-S3, from its triple: esp rustc 1.97.0.0 reports an
    // `esp32s3ops` target feature and 1.98.1.0 does not, so the feature
    // cannot pick the S3's SHA-512 placement.
    if env::var("TARGET").is_ok_and(|t| t.starts_with("xtensa-esp32s3-")) {
        println!("cargo::rustc-cfg=rind_esp32s3");
        if env::var("CARGO_CFG_TARGET_OS").is_ok_and(|os| os == "espidf")
            && env::var_os("CARGO_FEATURE_ESP32S3_SHA512_HARDWARE").is_some()
        {
            println!("cargo::rustc-cfg=rind_esp32s3_sha512_hardware");
        }
    }

    let target = env::var("TARGET").expect("cargo sets the target");
    let forced_poly1305_32 = env::var_os("CARGO_CFG_RIND_POLY1305_32").is_some();
    assert!(
        !forced_poly1305_32 || backend == "portable",
        "--cfg rind_poly1305_32 is for the portable backend, not {backend}"
    );
    let width = env::var("CARGO_CFG_TARGET_POINTER_WIDTH").unwrap_or_default();
    let limb32_forced = width == "64" && env::var("CARGO_CFG_RIND_LIMB").is_ok_and(|l| l == "32");
    let timed = target.starts_with("xtensa-esp32s3-");
    if backend == "portable" && !forced_poly1305_32 && (timed || limb32_forced) {
        println!("cargo::rustc-cfg=rind_poly1305_32");
    }

    if arch == "xtensa" {
        println!("cargo::rustc-cfg=rind_poly1305_split");
    }

    let half = poly1305_half(&arch, &target, &os, &enabled);
    if half.is_some() && env::var_os("CARGO_CFG_RIND_MUL16").is_none() {
        println!("cargo::rustc-cfg=rind_mul16");
    }
    if half == Some(Half::Top) {
        println!("cargo::rustc-cfg=rind_mul16_top");
    }
    if half == Some(Half::Soft) {
        println!("cargo::rustc-cfg=rind_mul16_soft");
    }
}

/// How the 26-bit Poly1305 multiplies a 16-bit half, where it must not use a
/// 32x32->64-bit product.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Half {
    /// One 32-bit `mul`, which takes the same time for every operand.
    Plain,
    /// That `mul` with bit 31 set on both operands, so ARMv4T's and XScale's
    /// early-out takes its long path.
    Top,
    /// Sixteen shifts and adds: the target has no multiply instruction.
    Soft,
}

/// Which half the target needs, or none where a 32x32->64-bit product is one
/// instruction that takes the same time for every operand.
///
/// ARMv7-M's Cortex-M3 ends `umull` early and ARMv8-M Baseline has none,
/// but their triples take the `arm` backend (`armv7_or_later`), which this
/// Poly1305 is not part of.
fn poly1305_half(
    arch: &str,
    target: &str,
    os: &str,
    enabled: &dyn Fn(&str) -> bool,
) -> Option<Half> {
    match arch {
        "riscv32" if !enabled("m") => Some(Half::Soft),
        "arm" => {
            let name = target.split('-').next().unwrap_or_default();
            let version = name
                .strip_prefix("arm")
                .or_else(|| name.strip_prefix("thumb"))
                .map(|v| v.strip_prefix("eb").unwrap_or(v))
                .unwrap_or_default();
            match version {
                "v6m" => Some(Half::Plain),
                "v4t" | "v5te" => Some(Half::Top),
                // `arm-linux-androideabi` is ARMv5TE, and Rust's other
                // unversioned 32-bit ARM triples are Linux's, for ARMv6.
                "" if os == "android" => Some(Half::Top),
                "" if os == "linux" => None,
                // A later version takes the same time for every operand.
                // ARMv6's ARM1176 does (PLATFORMS.md).
                v if v.strip_prefix('v').is_some_and(|v| {
                    v.bytes().next().is_some_and(|d| (b'6'..=b'9').contains(&d))
                }) =>
                {
                    None
                }
                // Anything else, such as a custom specification's file name,
                // could be an ARMv4T or ARMv5TE core.
                _ => Some(Half::Top),
            }
        }
        _ => None,
    }
}

/// Whether the target Cargo builds for is confirmed to have 8- and 32-bit
/// atomics (`AtomicBool` and `AtomicU32`), which the table is built of.
///
/// Stable Cargo passes no `target_has_atomic_load_store` cfg (it is
/// unstable). From Rust 1.97, rustc reports
/// `target_has_atomic_primitive_alignment` for a width only when the target
/// has atomics of that width at their primitive's alignment, read from the
/// specification it actually compiles for, built-in or custom; that cfg
/// decides, and its absence means the target has none. An older rustc
/// reports no such cfg, so a built-in target is taken from the list of those
/// rustc 1.100 reports widths 8 and 32 for without compare-and-swap, and a
/// custom specification is unconfirmed. Either way this fails closed: an
/// unconfirmed target keeps the uncached path, and the build warns.
fn target_has_atomic_u32() -> bool {
    if rustc_minor() >= 97 {
        return env::var("CARGO_CFG_TARGET_HAS_ATOMIC_PRIMITIVE_ALIGNMENT").is_ok_and(|widths| {
            let widths: Vec<&str> = widths.split(',').collect();
            widths.contains(&"8") && widths.contains(&"32")
        });
    }
    let confirmed = [
        "thumbv6m-none-eabi",
        "riscv32e-unknown-none-elf",
        "riscv32em-unknown-none-elf",
        "riscv32emc-unknown-none-elf",
        "riscv32i-unknown-none-elf",
        "riscv32im-unknown-none-elf",
        "riscv32imc-unknown-none-elf",
        "riscv32imfc-unknown-none-elf",
        "xtensa-esp32s2-none-elf",
    ];
    target_json_text().is_none()
        && !custom_target_unlocated()
        && env::var("TARGET").is_ok_and(|target| confirmed.contains(&target.as_str()))
}

/// The compiler's minor version, as 95 for `rustc 1.95.0`.
fn rustc_minor() -> u32 {
    let rustc = env::var_os("RUSTC").expect("cargo sets the compiler");
    let out = std::process::Command::new(rustc)
        .arg("--version")
        .output()
        .expect("the compiler runs");
    let version = String::from_utf8(out.stdout).expect("the version is UTF-8");
    version
        .split(['.', ' '])
        .nth(2)
        .and_then(|minor| minor.parse().ok())
        .unwrap_or_else(|| panic!("unrecognised compiler version {version:?}"))
}

/// Whether the 32-bit ARM target's triple names ARMv7 or later, as in
/// `armv7-unknown-linux-gnueabihf` or `thumbv7neon-linux-androideabi`.
/// Stable Rust hides the `v7` target feature from build scripts, so the
/// triple is all there is. A triple naming no version, such as
/// `arm-unknown-linux-gnueabi`, is for an earlier core.
/// See UPSTREAM.md, "Build scripts cannot see ARM's `v7` target feature".
fn armv7_or_later() -> bool {
    let target = env::var("TARGET").expect("cargo sets the target");
    let arch = target.split('-').next().unwrap_or_default();
    let version = arch
        .strip_prefix("arm")
        .or_else(|| arch.strip_prefix("thumb"))
        .and_then(|rest| rest.strip_prefix('v'))
        .unwrap_or_default();
    let digits = version.bytes().take_while(u8::is_ascii_digit).count();
    version[..digits].parse::<u32>().is_ok_and(|v| v >= 7)
}

/// Whether the 32-bit ARM target is for a microcontroller (M-profile) core,
/// as in `thumbv7m-none-eabi`, `thumbv7em-none-eabihf`,
/// `thumbv8m.main-none-eabihf` or `thumbv8.1m.main-none-eabihf`: Thumb only,
/// without NEON. Read from the triple, as [`armv7_or_later`] reads it.
fn m_profile() -> bool {
    let target = env::var("TARGET").expect("cargo sets the target");
    let arch = target.split('-').next().unwrap_or_default();
    let Some(version) = arch.strip_prefix("thumbv") else {
        return false;
    };
    fn skip_digits(s: &str) -> &str {
        s.trim_start_matches(|c: char| c.is_ascii_digit())
    }
    // The major version, then an optional minor one, as in v8.1m.
    let rest = skip_digits(version);
    let rest = rest.strip_prefix('.').map_or(rest, skip_digits);
    rest.starts_with('m') || rest.starts_with("em")
}

/// Whether the target has compare-and-swap on a byte, which `WaitOnce` needs.
fn target_has_cas() -> bool {
    env::var("CARGO_CFG_TARGET_HAS_ATOMIC").is_ok_and(|widths| widths.split(',').any(|w| w == "8"))
}

fn target_file_stem(target: &str) -> &str {
    let file = target.rsplit(['/', '\\']).next().unwrap_or(target);
    file.strip_suffix(".json").unwrap_or(file)
}

fn target_json_text() -> Option<String> {
    let target = env::var("TARGET").ok()?;
    let path = Path::new(&target);
    if path.is_file() {
        return fs::read_to_string(path).ok();
    }
    let json = Path::new(&target).with_extension("json");
    if json.is_file() {
        return fs::read_to_string(json).ok();
    }
    // Cargo sets `TARGET` to the file stem of `--target /path/board.json`
    // and runs this script in the package directory, so look where a
    // specification is usually kept: `RUST_TARGET_PATH`, which rustc also
    // searches, and the package directory and each parent up to the
    // workspace root. A specification kept anywhere else stays unseen, and
    // `custom_target_unlocated` makes that case fail closed.
    let name = format!("{}.json", target_file_stem(&target));
    let mut dirs: Vec<PathBuf> = Vec::new();
    if let Some(list) = env::var_os("RUST_TARGET_PATH") {
        dirs.extend(env::split_paths(&list));
    }
    if let Some(manifest) = env::var_os("CARGO_MANIFEST_DIR") {
        dirs.extend(Path::new(&manifest).ancestors().map(Path::to_path_buf));
    }
    dirs.into_iter()
        .map(|dir| dir.join(&name))
        .find(|candidate| candidate.is_file())
        .and_then(|candidate| fs::read_to_string(candidate).ok())
}

/// Whether `TARGET` names a custom target specification this script could
/// not read. The arch, `llvm-target`, and features it would have named are
/// unknown, so an ARMv4T or ARMv5TE core, or a Cortex-M3, may be behind it.
fn custom_target_unlocated() -> bool {
    let Ok(target) = env::var("TARGET") else {
        return false;
    };
    if target_json_text().is_some() {
        return false;
    }
    // A built-in triple is in rustc's list. If rustc cannot be asked, a name
    // with no hyphen is not a triple.
    let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    match std::process::Command::new(rustc)
        .args(["--print", "target-list"])
        .output()
    {
        Ok(out) if out.status.success() => !String::from_utf8_lossy(&out.stdout)
            .lines()
            .any(|line| line == target),
        _ => !target.contains('-'),
    }
}
