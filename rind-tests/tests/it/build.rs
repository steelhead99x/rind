// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The backend and 26-bit Poly1305 multiply `rind/build.rs` picks for each
//! 32-bit ARM target.

#[path = "../../../rind/build.rs"]
#[expect(dead_code, reason = "cargo runs the rest of the build script")]
mod script;

use script::{Half, arm_target};

const PLAIN: Option<Half> = Some(Half::Plain);
const TOP: Option<Half> = Some(Half::Top);

/// Every 32-bit ARM target of `rustc --print target-list` in Rust 1.98.1,
/// under what it gets, by its `target_os`.
#[expect(
    clippy::type_complexity,
    reason = "a table read in one place, whose rows need no name"
)]
const LITTLE_ENDIAN: &[((&str, Option<Half>), &[(&str, &[&str])])] = &[
    // The A and R profiles from ARMv7 on, in ELF objects.
    (
        ("arm", None),
        &[
            (
                "linux",
                &[
                    "armv7-oe-linux-gnueabihf",
                    "armv7-unknown-linux-gnueabi",
                    "armv7-unknown-linux-gnueabihf",
                    "armv7-unknown-linux-musleabi",
                    "armv7-unknown-linux-musleabihf",
                    "armv7-unknown-linux-ohos",
                    "armv7-unknown-linux-uclibceabi",
                    "armv7-unknown-linux-uclibceabihf",
                    "thumbv7neon-unknown-linux-gnueabihf",
                    "thumbv7neon-unknown-linux-musleabihf",
                ],
            ),
            (
                "android",
                &["armv7-linux-androideabi", "thumbv7neon-linux-androideabi"],
            ),
            (
                "none",
                &[
                    "armv7a-none-eabi",
                    "armv7a-none-eabihf",
                    "armv7r-none-eabi",
                    "armv7r-none-eabihf",
                    "armv8r-none-eabihf",
                    "thumbv7a-none-eabi",
                    "thumbv7a-none-eabihf",
                    "thumbv7r-none-eabi",
                    "thumbv7r-none-eabihf",
                    "thumbv8r-none-eabihf",
                ],
            ),
            (
                "nuttx",
                &[
                    "armv7a-nuttx-eabi",
                    "armv7a-nuttx-eabihf",
                    "thumbv7a-nuttx-eabi",
                    "thumbv7a-nuttx-eabihf",
                ],
            ),
            ("freebsd", &["armv7-unknown-freebsd"]),
            ("netbsd", &["armv7-unknown-netbsd-eabihf"]),
            ("rtems", &["armv7-rtems-eabihf"]),
            (
                "solid_asp3",
                &["armv7a-kmc-solid_asp3-eabi", "armv7a-kmc-solid_asp3-eabihf"],
            ),
            ("trusty", &["armv7-unknown-trusty"]),
            ("vexos", &["armv7a-vex-v5"]),
            ("vita", &["armv7-sony-vita-newlibeabihf"]),
            ("vxworks", &["armv7-wrs-vxworks-eabihf"]),
        ],
    ),
    // ARMv6, the Cortex-M4, M7, and M33, and objects other than ELF.
    (
        ("portable", None),
        &[
            (
                "linux",
                &[
                    "arm-unknown-linux-gnueabi",
                    "arm-unknown-linux-gnueabihf",
                    "arm-unknown-linux-musleabi",
                    "arm-unknown-linux-musleabihf",
                ],
            ),
            (
                "none",
                &[
                    "armv6-none-eabi",
                    "armv6-none-eabihf",
                    "thumbv6-none-eabi",
                    "thumbv7em-none-eabi",
                    "thumbv7em-none-eabihf",
                    "thumbv8m.main-none-eabi",
                    "thumbv8m.main-none-eabihf",
                ],
            ),
            (
                "nuttx",
                &[
                    "thumbv7em-nuttx-eabi",
                    "thumbv7em-nuttx-eabihf",
                    "thumbv8m.main-nuttx-eabi",
                    "thumbv8m.main-nuttx-eabihf",
                ],
            ),
            ("freebsd", &["armv6-unknown-freebsd"]),
            ("horizon", &["armv6k-nintendo-3ds"]),
            ("ios", &["armv7s-apple-ios"]),
            ("netbsd", &["armv6-unknown-netbsd-eabihf"]),
            ("watchos", &["armv7k-apple-watchos"]),
            (
                "windows",
                &["thumbv7a-pc-windows-msvc", "thumbv7a-uwp-windows-msvc"],
            ),
        ],
    ),
    // The Cortex-M0, M0+, M1, M3, and M23.
    (
        ("portable", PLAIN),
        &[
            (
                "none",
                &[
                    "thumbv6m-none-eabi",
                    "thumbv7m-none-eabi",
                    "thumbv8m.base-none-eabi",
                ],
            ),
            (
                "nuttx",
                &[
                    "thumbv6m-nuttx-eabi",
                    "thumbv7m-nuttx-eabi",
                    "thumbv8m.base-nuttx-eabi",
                ],
            ),
        ],
    ),
    // ARMv4T and ARMv5TE.
    (
        ("portable", TOP),
        &[
            ("android", &["arm-linux-androideabi"]),
            (
                "linux",
                &[
                    "armv4t-unknown-linux-gnueabi",
                    "armv5te-unknown-linux-gnueabi",
                    "armv5te-unknown-linux-musleabi",
                    "armv5te-unknown-linux-uclibceabi",
                ],
            ),
            (
                "none",
                &[
                    "armv4t-none-eabi",
                    "armv5te-none-eabi",
                    "thumbv4t-none-eabi",
                    "thumbv5te-none-eabi",
                ],
            ),
        ],
    ),
];

#[test]
fn arm_targets() {
    for &((backend, half), rows) in LITTLE_ENDIAN {
        for &(os, targets) in rows {
            for target in targets {
                assert_eq!(arm_target(target, os, true), (backend, half), "{target}");
                // `--cfg rind_portable` changes only the backend.
                assert_eq!(
                    arm_target(target, os, false),
                    ("portable", half),
                    "{target} without assembly"
                );
            }
        }
    }
}

#[test]
fn big_endian_arm_targets() {
    for (target, os) in [
        ("armeb-unknown-linux-gnueabi", "linux"),
        ("armebv7r-none-eabi", "none"),
        ("armebv7r-none-eabihf", "none"),
    ] {
        assert_eq!(arm_target(target, os, false), ("portable", None), "{target}");
    }
}

/// A custom specification's `TARGET` is its file name, which need not follow
/// Rust's names.
#[test]
fn custom_arm_targets() {
    for (target, os, want) in [
        ("thumbv8.1m.main-none-eabihf", "none", ("portable", None)),
        ("armv7-unknown-uefi", "uefi", ("portable", None)),
        ("armv7-board", "none", ("arm", None)),
        ("armv5-board", "none", ("portable", TOP)),
        ("arm-board", "none", ("portable", TOP)),
        ("board", "none", ("portable", TOP)),
    ] {
        assert_eq!(arm_target(target, os, true), want, "{target}");
    }
}
