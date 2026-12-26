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
//! The 32-bit ARM assembly is A32 code for ARMv7 in ELF objects (`arm_target`),
//! so a target for an earlier core, such as ARMv6's
//! `arm-unknown-linux-gnueabihf` or ARMv5TE's `arm-linux-androideabi`, for a
//! Cortex-M, which runs only Thumb, or for Windows or Apple's platforms, whose
//! objects are not ELF, gets the portable backend too.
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
//!
//! It sets `rind_poly1305_32` where the portable backend's Poly1305 runs
//! 26-bit limbs in `u32`s (`low::generic::poly1305_32`): on each 32-bit core
//! a board has timed it faster than HACL*'s there, the ESP32-S3 so far, and
//! on a 64-bit target given `--cfg rind_limb="32"`, so ctgrind's 32-bit limb
//! run checks it on x86_64. `--cfg rind_poly1305_32` forces it on another
//! portable target, so `admin/ct-vartime` can scan a core that has not been
//! timed; it is for testing, and refused on another backend. A core joins
//! the timed list only once a scan covers its own target, as
//! `admin/esp32s3-poly1305` does the ESP32-S3's and `admin/ct-vartime`
//! `thumbv6m`'s.
//!
//! `rind_poly1305_split` selects Xtensa's split sums and aligned loads.
//! Charon cannot target Xtensa, so `admin/prove` forces the same selection
//! on its little-endian 32-bit portable build.
//!
//! Where that Poly1305's 32x32->64-bit multiply ends early, is missing, or is
//! a library call, it sets `rind_mul16`, so each limb product is built from
//! 16-bit halves (`low::generic::mul16`): on `thumbv6m` and `thumbv8m.base`,
//! which have no `umull`, and `thumbv7m`, whose Cortex-M3 ends it early, each
//! half is one 32-bit `mul`, which their cores do in fixed time.
//! ARMv4T and ARMv5TE end that `mul` early too, so `rind_mul16_top` also sets
//! bit 31 of each half and the early-out takes its long path; so does a
//! 32-bit ARM target whose triple names no version this script knows, such
//! as a custom specification's, since the core behind it is unknown. rind
//! refuses 32-bit RISC-V without the M extension (`lib.rs`), which has no
//! multiply instruction at all.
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

pub fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!(
        r#"cargo::rustc-check-cfg=cfg(rind_backend, values("x86_64", "aarch64", "arm", "portable"))"#
    );

    println!(r#"cargo::rustc-check-cfg=cfg(rind_limb, values("32", "64"))"#);
    println!("cargo::rustc-check-cfg=cfg(rind_std)");
    println!("cargo::rustc-check-cfg=cfg(rind_asm_powerpc)");
    println!("cargo::rustc-check-cfg=cfg(rind_lazy_der)");
    println!("cargo::rustc-check-cfg=cfg(rind_poly1305_32)");
    println!("cargo::rustc-check-cfg=cfg(rind_poly1305_split)");
    println!("cargo::rustc-check-cfg=cfg(rind_mul16)");
    println!("cargo::rustc-check-cfg=cfg(rind_mul16_top)");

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
    let target = env::var("TARGET").expect("cargo sets the target");
    let assembly = little && !forced;
    let (backend, half) = match arch.as_str() {
        "x86_64" if assembly && enabled("sse2") => ("x86_64", None),
        "aarch64" if assembly && enabled("neon") => ("aarch64", None),
        "arm" => arm_target(&target, &os, assembly),
        _ => ("portable", None),
    };
    println!(r#"cargo::rustc-cfg=rind_backend="{backend}""#);

    let wide = env::var("CARGO_CFG_TARGET_POINTER_WIDTH").is_ok_and(|w| w == "64")
        || (arch == "wasm32"
            && env::var("CARGO_CFG_TARGET_FEATURE")
                .is_ok_and(|f| f.split(',').any(|f| f == "wide-arithmetic")));
    if env::var_os("CARGO_CFG_RIND_LIMB").is_none() {
        let limb = if wide { 64 } else { 32 };
        println!(r#"cargo::rustc-cfg=rind_limb="{limb}""#);
    }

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

    if half.is_some() {
        println!("cargo::rustc-cfg=rind_mul16");
    }
    if half == Some(Half::Top) {
        println!("cargo::rustc-cfg=rind_mul16_top");
    }
}

/// How the 26-bit Poly1305 multiplies a 16-bit half, where it must not use a
/// 32x32->64-bit product.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Half {
    /// One 32-bit `mul`, which takes the same time for every operand.
    Plain,
    /// That `mul` with bit 31 set on both operands, so ARMv4T's and XScale's
    /// early-out takes its long path.
    Top,
}

/// The backend a 32-bit ARM target gets, and the half its 26-bit Poly1305
/// needs, or none where a 32x32->64-bit product is one instruction that takes
/// the same time for every operand.
///
/// `target` is the triple, or a custom specification's file name, `os` its
/// `target_os`, and `assembly` whether the build may use assembly at all: it
/// is little-endian and `--cfg rind_portable` is not set.
///
/// Stable Rust hides the `v7` and `mclass` target features from build
/// scripts, so the triple's first field, such as `thumbv8m.main`, is all that
/// tells the version and profile. One naming no version, such as
/// `arm-unknown-linux-gnueabi`'s, is for a core before ARMv7.
/// See UPSTREAM.md, "Build scripts cannot see ARM's `v7` target feature".
pub fn arm_target(target: &str, os: &str, assembly: bool) -> (&'static str, Option<Half>) {
    let name = target.split('-').next().unwrap_or_default();
    let core = name
        .strip_prefix("arm")
        .or_else(|| name.strip_prefix("thumb"))
        .map(|core| core.strip_prefix("eb").unwrap_or(core))
        .unwrap_or_default();
    // `v8m.main` is version 8 with suffix `m.main`, and `v8.1m.main` is too.
    let number = core.strip_prefix('v').unwrap_or_default();
    let suffix = number.trim_start_matches(|c: char| c.is_ascii_digit());
    let version = number[..number.len() - suffix.len()]
        .parse::<u32>()
        .unwrap_or(0);
    let suffix = suffix.trim_start_matches(|c: char| c == '.' || c.is_ascii_digit());
    // The M profile runs only Thumb: `v6m`, `v7m`, `v7em`, `v8m.base`, `v8m.main`.
    let m_profile = suffix.starts_with('m') || suffix.starts_with("em");
    // Windows' and UEFI's objects are PE/COFF, and Apple's Mach-O.
    let elf = !matches!(os, "windows" | "uefi" | "ios" | "watchos");

    let backend = if assembly && version >= 7 && !m_profile && elf {
        "arm"
    } else {
        "portable"
    };
    let half = match core {
        // ARMv6-M and ARMv8-M Baseline have no `umull`, and ARMv7-M's
        // Cortex-M3 ends it early.
        "v6m" | "v7m" | "v8m.base" => Some(Half::Plain),
        // Rust's unversioned 32-bit ARM triples for Linux are ARMv6's.
        "" if os == "linux" => None,
        // The rest from ARMv6 on are taken to have a `umull` that takes the
        // same time for every operand (docs/platforms.md).
        _ if version >= 6 => None,
        // ARMv4T, ARMv5TE, which `arm-linux-androideabi` is too, and anything
        // else, such as a custom specification's file name, which could be
        // either.
        _ => Some(Half::Top),
    };
    (backend, half)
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

/// Whether the target has compare-and-swap on a 32-bit word, which `WaitOnce`
/// needs.
fn target_has_cas() -> bool {
    env::var("CARGO_CFG_TARGET_HAS_ATOMIC").is_ok_and(|widths| widths.split(',').any(|w| w == "32"))
}
