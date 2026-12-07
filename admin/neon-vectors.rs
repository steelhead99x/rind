//! Runs each aarch64 intrinsic `proofs/Rind/Aarch64/Neon.lean` models on this
//! CPU and prints a Lean file of `#guard`s that each model computes what the
//! instruction did: every immediate the instruction reads, zero and all-ones
//! lanes, and random inputs from a fixed seed. Its output is committed as
//! `proofs/Rind/Aarch64/NeonVectors.lean`, which `admin/prove` checks on any
//! host, and the `prove` workflow's `neon` job reruns this on an aarch64 CPU
//! and fails if the output differs.
//!
//! Usage: rustc --edition 2024 -O admin/neon-vectors.rs && ./neon-vectors

#[cfg(not(target_arch = "aarch64"))]
compile_error!("the aarch64 intrinsics run only on aarch64");

use std::arch::aarch64::*;
use std::fmt::Write;
use std::mem::transmute;

/// SplitMix64, from a fixed seed.
struct Rng(u64);

impl Rng {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn u128(&mut self) -> u128 {
        (u128::from(self.u64()) << 64) | u128::from(self.u64())
    }
}

fn v(x: u128) -> uint8x16_t {
    unsafe { transmute(x) }
}

fn q(x: uint8x16_t) -> String {
    format!("0x{:032x}#128", unsafe { transmute::<uint8x16_t, u128>(x) })
}

type Unary = unsafe fn(uint8x16_t) -> uint8x16_t;
type Binary = unsafe fn(uint8x16_t, uint8x16_t) -> uint8x16_t;
type Ternary = unsafe fn(uint8x16_t, uint8x16_t, uint8x16_t) -> uint8x16_t;

#[target_feature(enable = "neon")]
fn ext<const N: i32>(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
    vextq_u8::<N>(a, b)
}

#[target_feature(enable = "neon")]
fn dup_lane<const N: i32>(a: uint8x16_t) -> uint8x16_t {
    vreinterpretq_u8_u32(vdupq_laneq_u32::<N>(vreinterpretq_u32_u8(a)))
}

#[target_feature(enable = "neon")]
fn set_lane<const N: i32>(w: u32, a: uint8x16_t) -> uint8x16_t {
    vreinterpretq_u8_u32(vsetq_lane_u32::<N>(w, vreinterpretq_u32_u8(a)))
}

#[target_feature(enable = "neon")]
fn ext64<const N: i32>(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
    vreinterpretq_u8_u64(vextq_u64::<N>(vreinterpretq_u64_u8(a), vreinterpretq_u64_u8(b)))
}

#[target_feature(enable = "neon")]
fn get_s32<const N: i32>(a: uint8x16_t) -> i32 {
    vgetq_lane_s32::<N>(vreinterpretq_s32_u8(a))
}

#[target_feature(enable = "neon")]
fn set_s32<const N: i32>(w: i32, a: uint8x16_t) -> uint8x16_t {
    vreinterpretq_u8_s32(vsetq_lane_s32::<N>(w, vreinterpretq_s32_u8(a)))
}

#[target_feature(enable = "neon")]
fn shr_s32<const N: i32>(a: uint8x16_t) -> uint8x16_t {
    vreinterpretq_u8_s32(vshrq_n_s32::<N>(vreinterpretq_s32_u8(a)))
}

#[target_feature(enable = "neon")]
fn shl_u32<const N: i32>(a: uint8x16_t) -> uint8x16_t {
    vreinterpretq_u8_u32(vshlq_n_u32::<N>(vreinterpretq_u32_u8(a)))
}

#[target_feature(enable = "neon")]
fn shr_u32<const N: i32>(a: uint8x16_t) -> uint8x16_t {
    vreinterpretq_u8_u32(vshrq_n_u32::<N>(vreinterpretq_u32_u8(a)))
}

/// A binary intrinsic on 32-bit lanes, reinterpreting its operands and
/// result.
macro_rules! u32_lanes {
    ($f:ident) => {
        |a, b| unsafe { vreinterpretq_u8_u32($f(vreinterpretq_u32_u8(a), vreinterpretq_u32_u8(b))) }
    };
}

const ARM: &str = "core.core_arch.arm_shared.neon.generated";
const AARCH64: &str = "core.core_arch.aarch64.neon.generated";
const RANDOM: usize = 16;

fn main() {
    if !std::arch::is_aarch64_feature_detected!("aes") {
        eprintln!("admin/neon-vectors: this CPU lacks aes");
        std::process::exit(1);
    }
    if !std::arch::is_aarch64_feature_detected!("sha2") {
        eprintln!("admin/neon-vectors: this CPU lacks sha2");
        std::process::exit(1);
    }
    let mut rng = Rng(0x7269_6e64);
    let mut inputs = vec![0, u128::MAX, 0x8080_8080_8080_8080_8080_8080_8080_8080];
    inputs.extend((0..RANDOM).map(|_| rng.u128()));
    let pairs: Vec<(u128, u128)> = inputs
        .iter()
        .flat_map(|&a| [(a, 0), (a, u128::MAX), (a, rng.u128())])
        .collect();
    let mut out = String::from(
        "module\npublic import Rind.Aarch64.Neon\nmeta import Rind.Aarch64.Neon\n@[expose] public section\nopen Aeneas Aeneas.Std Result\n\n",
    );
    let mut guard = |call: String, result: String| {
        writeln!(out, "#guard reducesTo (R := BitVec _) ( {call} ) {result}").unwrap()
    };

    // `TBL`'s indices past 15 select zero: each pair's random second vector
    // has some, and these some at and around the edge.
    let tbl_edges = [0x0f10_1f20_7f80_ff00_0102_0304_0506_0708, 0x1011_1213_0f0e_0d0c_8000_7fff_4020_1008];
    let binary: [(String, Binary); 9] = [
        (format!("{ARM}.veorq_u8"), |a, b| unsafe { veorq_u8(a, b) }),
        (format!("{AARCH64}.vqtbl1q_u8"), |a, b| unsafe {
            vqtbl1q_u8(a, b)
        }),
        (format!("{AARCH64}.vzip1q_u64"), |a, b| unsafe {
            vreinterpretq_u8_u64(vzip1q_u64(
                vreinterpretq_u64_u8(a),
                vreinterpretq_u64_u8(b),
            ))
        }),
        (format!("{ARM}.vaeseq_u8"), |a, b| unsafe { vaeseq_u8(a, b) }),
        (format!("{ARM}.vaesdq_u8"), |a, b| unsafe { vaesdq_u8(a, b) }),
        (format!("{ARM}.vceqq_u32"), u32_lanes!(vceqq_u32)),
        (format!("{ARM}.vaddq_u32"), u32_lanes!(vaddq_u32)),
        (format!("{ARM}.vandq_u32"), u32_lanes!(vandq_u32)),
        (format!("{ARM}.veorq_u32"), u32_lanes!(veorq_u32)),
    ];
    // `CMEQ` on vectors equal in some 32-bit lanes and not the others.
    let lane_edges = [(inputs[3], inputs[3] ^ 1), (inputs[3], inputs[3] ^ (1 << 64))];
    for (name, f) in binary {
        let edges = tbl_edges.iter().map(|&b| (inputs[3], b)).chain(lane_edges);
        for (a, b) in pairs.iter().copied().chain(edges) {
            let r = unsafe { f(v(a), v(b)) };
            guard(format!("{name} {} {}", q(v(a)), q(v(b))), q(r));
        }
    }

    let unary: [(&str, Unary); 6] = [
        ("vaesmcq_u8", |a| unsafe { vaesmcq_u8(a) }),
        ("vaesimcq_u8", |a| unsafe { vaesimcq_u8(a) }),
        ("vreinterpretq_u32_u8", |a| unsafe {
            transmute(vreinterpretq_u32_u8(a))
        }),
        ("vreinterpretq_u8_u32", |a| unsafe {
            vreinterpretq_u8_u32(transmute(a))
        }),
        ("vreinterpretq_u64_u8", |a| unsafe {
            transmute(vreinterpretq_u64_u8(a))
        }),
        ("vreinterpretq_u8_u64", |a| unsafe {
            vreinterpretq_u8_u64(transmute(a))
        }),
    ];
    for (name, f) in unary {
        for &a in &inputs {
            let r = unsafe { f(v(a)) };
            guard(format!("{ARM}.{name} {}", q(v(a))), q(r));
        }
    }

    let exts: [Binary; 16] = [
        ext::<0>, ext::<1>, ext::<2>, ext::<3>, ext::<4>, ext::<5>, ext::<6>, ext::<7>,
        ext::<8>, ext::<9>, ext::<10>, ext::<11>, ext::<12>, ext::<13>, ext::<14>, ext::<15>,
    ];
    for (imm, f) in exts.iter().enumerate() {
        for (a, b) in [(inputs[1], 0), (rng.u128(), rng.u128())] {
            let r = unsafe { f(v(a), v(b)) };
            guard(
                format!("{ARM}.vextq_u8 ⟨{imm}#32⟩ {} {}", q(v(a)), q(v(b))),
                q(r),
            );
        }
    }
    let lanes: [Unary; 4] = [dup_lane::<0>, dup_lane::<1>, dup_lane::<2>, dup_lane::<3>];
    for (imm, f) in lanes.iter().enumerate() {
        let a = rng.u128();
        let r = unsafe { f(v(a)) };
        guard(format!("{ARM}.vdupq_laneq_u32 ⟨{imm}#32⟩ {}", q(v(a))), q(r));
    }

    for &a in &inputs {
        let (b, w) = (a as u8, a as u32);
        guard(format!("{ARM}.vdupq_n_u8 ⟨{b}#8⟩"), q(unsafe { vdupq_n_u8(b) }));
        let r = unsafe { vreinterpretq_u8_u32(vdupq_n_u32(w)) };
        guard(format!("{ARM}.vdupq_n_u32 ⟨{w}#32⟩"), q(r));
        let r = unsafe { vreinterpretq_u8_p128(a) };
        guard(format!("{ARM}.vreinterpretq_u8_p128 ⟨{a:#x}#128⟩"), q(r));
        let r = unsafe { vreinterpretq_p128_u8(v(a)) };
        guard(
            format!("((·.bv) <$> {ARM}.vreinterpretq_p128_u8 {})", q(v(a))),
            format!("{r:#x}#128"),
        );
    }

    type SetLane = unsafe fn(u32, uint8x16_t) -> uint8x16_t;
    let sets: [SetLane; 4] = [set_lane::<0>, set_lane::<1>, set_lane::<2>, set_lane::<3>];
    for (imm, f) in sets.iter().enumerate() {
        for (w, a) in [(0, u128::MAX), (u32::MAX, 0), (rng.u64() as u32, rng.u128())] {
            let r = unsafe { f(w, v(a)) };
            guard(format!("{ARM}.vsetq_lane_u32 ⟨{imm}#32⟩ ⟨{w}#32⟩ {}", q(v(a))), q(r));
        }
    }
    // PMULL GHASH and the one-pass AES-GCM's.
    let binary64: [(&str, Binary); 4] = [
        ("veorq_u64", |a, b| unsafe {
            vreinterpretq_u8_u64(veorq_u64(vreinterpretq_u64_u8(a), vreinterpretq_u64_u8(b)))
        }),
        ("vandq_u64", |a, b| unsafe {
            vreinterpretq_u8_u64(vandq_u64(vreinterpretq_u64_u8(a), vreinterpretq_u64_u8(b)))
        }),
        ("vaddq_u64", |a, b| unsafe {
            vreinterpretq_u8_u64(vaddq_u64(vreinterpretq_u64_u8(a), vreinterpretq_u64_u8(b)))
        }),
        ("vandq_u8", |a, b| unsafe { vandq_u8(a, b) }),
    ];
    for (name, f) in binary64 {
        for &(a, b) in &pairs {
            let r = unsafe { f(v(a), v(b)) };
            guard(format!("{ARM}.{name} {} {}", q(v(a)), q(v(b))), q(r));
        }
    }
    let unary64: [(&str, Unary); 3] = [
        ("vrev64q_u8", |a| unsafe { vrev64q_u8(a) }),
        ("vreinterpretq_s32_u64", |a| unsafe {
            transmute(vreinterpretq_s32_u64(transmute(a)))
        }),
        ("vreinterpretq_u64_s32", |a| unsafe {
            transmute(vreinterpretq_u64_s32(transmute(a)))
        }),
    ];
    for (name, f) in unary64 {
        for &a in &inputs {
            let r = unsafe { f(v(a)) };
            guard(format!("{ARM}.{name} {}", q(v(a))), q(r));
        }
    }
    let ext64: [Binary; 2] = [ext64::<0>, ext64::<1>];
    for (imm, f) in ext64.iter().enumerate() {
        for &(a, b) in &pairs {
            let r = unsafe { f(v(a), v(b)) };
            guard(format!("{ARM}.vextq_u64 ⟨{imm}#32⟩ {} {}", q(v(a)), q(v(b))), q(r));
        }
    }
    for &a in &inputs {
        for imm in 0..2 {
            let r = unsafe {
                if imm == 0 {
                    vgetq_lane_u64::<0>(transmute(v(a)))
                } else {
                    vgetq_lane_u64::<1>(transmute(v(a)))
                }
            };
            guard(
                format!("((·.bv) <$> {ARM}.vgetq_lane_u64 ⟨{imm}#32⟩ {})", q(v(a))),
                format!("{r:#x}#64"),
            );
        }
        let w = a as u64;
        let r: uint8x16_t = unsafe { transmute(vdupq_n_u64(w)) };
        guard(format!("{ARM}.vdupq_n_u64 ⟨{w:#x}#64⟩"), q(r));
    }
    for &(a, b) in &pairs {
        let (a, b) = (a as u64, b as u64);
        let r = unsafe { vmull_p64(a, b) };
        guard(
            format!("((·.bv) <$> {AARCH64}.vmull_p64 ⟨{a:#x}#64⟩ ⟨{b:#x}#64⟩)"),
            format!("{r:#x}#128"),
        );
    }
    let get32: [unsafe fn(uint8x16_t) -> i32; 4] = [get_s32::<0>, get_s32::<1>, get_s32::<2>, get_s32::<3>];
    for (imm, f) in get32.iter().enumerate() {
        for &a in &inputs[..4] {
            let r = unsafe { f(v(a)) } as u32;
            guard(
                format!("((·.bv) <$> {ARM}.vgetq_lane_s32 ⟨{imm}#32⟩ {})", q(v(a))),
                format!("{r:#x}#32"),
            );
        }
    }
    type SetS32 = unsafe fn(i32, uint8x16_t) -> uint8x16_t;
    let sets32: [SetS32; 4] = [set_s32::<0>, set_s32::<1>, set_s32::<2>, set_s32::<3>];
    for (imm, f) in sets32.iter().enumerate() {
        for (w, a) in [(0, u128::MAX), (-1, 0), (rng.u64() as i32, rng.u128())] {
            let r = unsafe { f(w, v(a)) };
            guard(
                format!("{ARM}.vsetq_lane_s32 ⟨{imm}#32⟩ ⟨{:#x}#32⟩ {}", w as u32, q(v(a))),
                q(r),
            );
        }
    }
    let shrs: [Unary; 32] = [
        shr_s32::<1>, shr_s32::<2>, shr_s32::<3>, shr_s32::<4>, shr_s32::<5>, shr_s32::<6>,
        shr_s32::<7>, shr_s32::<8>, shr_s32::<9>, shr_s32::<10>, shr_s32::<11>, shr_s32::<12>,
        shr_s32::<13>, shr_s32::<14>, shr_s32::<15>, shr_s32::<16>, shr_s32::<17>, shr_s32::<18>,
        shr_s32::<19>, shr_s32::<20>, shr_s32::<21>, shr_s32::<22>, shr_s32::<23>, shr_s32::<24>,
        shr_s32::<25>, shr_s32::<26>, shr_s32::<27>, shr_s32::<28>, shr_s32::<29>, shr_s32::<30>,
        shr_s32::<31>, shr_s32::<32>,
    ];
    for (i, f) in shrs.iter().enumerate() {
        for a in [inputs[2], rng.u128()] {
            let r = unsafe { f(v(a)) };
            guard(format!("{ARM}.vshrq_n_s32 ⟨{}#32⟩ {}", i + 1, q(v(a))), q(r));
        }
    }
    // NEON ChaCha20's.
    let chacha: [(String, Binary); 4] = [
        (format!("{ARM}.vorrq_u32"), u32_lanes!(vorrq_u32)),
        (format!("{AARCH64}.vzip1q_u32"), u32_lanes!(vzip1q_u32)),
        (format!("{AARCH64}.vzip2q_u32"), u32_lanes!(vzip2q_u32)),
        (format!("{AARCH64}.vzip2q_u64"), |a, b| unsafe {
            vreinterpretq_u8_u64(vzip2q_u64(
                vreinterpretq_u64_u8(a),
                vreinterpretq_u64_u8(b),
            ))
        }),
    ];
    for (name, f) in chacha {
        for &(a, b) in &pairs {
            let r = unsafe { f(v(a), v(b)) };
            guard(format!("{name} {} {}", q(v(a)), q(v(b))), q(r));
        }
    }
    let unary_chacha: [(&str, Unary); 5] = [
        ("vrev32q_u16", |a| unsafe {
            vreinterpretq_u8_u16(vrev32q_u16(vreinterpretq_u16_u8(a)))
        }),
        ("vreinterpretq_u16_u32", |a| unsafe {
            transmute(vreinterpretq_u16_u32(transmute(a)))
        }),
        ("vreinterpretq_u32_u16", |a| unsafe {
            transmute(vreinterpretq_u32_u16(transmute(a)))
        }),
        ("vreinterpretq_u64_u32", |a| unsafe {
            transmute(vreinterpretq_u64_u32(transmute(a)))
        }),
        ("vreinterpretq_u32_u64", |a| unsafe {
            transmute(vreinterpretq_u32_u64(transmute(a)))
        }),
    ];
    for (name, f) in unary_chacha {
        for &a in &inputs {
            let r = unsafe { f(v(a)) };
            guard(format!("{ARM}.{name} {}", q(v(a))), q(r));
        }
    }
    let shls: [Unary; 32] = [
        shl_u32::<0>, shl_u32::<1>, shl_u32::<2>, shl_u32::<3>, shl_u32::<4>, shl_u32::<5>,
        shl_u32::<6>, shl_u32::<7>, shl_u32::<8>, shl_u32::<9>, shl_u32::<10>, shl_u32::<11>,
        shl_u32::<12>, shl_u32::<13>, shl_u32::<14>, shl_u32::<15>, shl_u32::<16>, shl_u32::<17>,
        shl_u32::<18>, shl_u32::<19>, shl_u32::<20>, shl_u32::<21>, shl_u32::<22>, shl_u32::<23>,
        shl_u32::<24>, shl_u32::<25>, shl_u32::<26>, shl_u32::<27>, shl_u32::<28>, shl_u32::<29>,
        shl_u32::<30>, shl_u32::<31>,
    ];
    for (i, f) in shls.iter().enumerate() {
        for a in [inputs[0], inputs[1], rng.u128()] {
            let r = unsafe { f(v(a)) };
            guard(format!("{ARM}.vshlq_n_u32 ⟨{i}#32⟩ {}", q(v(a))), q(r));
        }
    }
    let shrs_u: [Unary; 32] = [
        shr_u32::<1>, shr_u32::<2>, shr_u32::<3>, shr_u32::<4>, shr_u32::<5>, shr_u32::<6>,
        shr_u32::<7>, shr_u32::<8>, shr_u32::<9>, shr_u32::<10>, shr_u32::<11>, shr_u32::<12>,
        shr_u32::<13>, shr_u32::<14>, shr_u32::<15>, shr_u32::<16>, shr_u32::<17>, shr_u32::<18>,
        shr_u32::<19>, shr_u32::<20>, shr_u32::<21>, shr_u32::<22>, shr_u32::<23>, shr_u32::<24>,
        shr_u32::<25>, shr_u32::<26>, shr_u32::<27>, shr_u32::<28>, shr_u32::<29>, shr_u32::<30>,
        shr_u32::<31>, shr_u32::<32>,
    ];
    for (i, f) in shrs_u.iter().enumerate() {
        for a in [inputs[0], inputs[1], rng.u128()] {
            let r = unsafe { f(v(a)) };
            guard(format!("{ARM}.vshrq_n_u32 ⟨{}#32⟩ {}", i + 1, q(v(a))), q(r));
        }
    }
    for &a in &inputs {
        let r = unsafe { vrev32q_u8(v(a)) };
        guard(format!("{ARM}.vrev32q_u8 {}", q(v(a))), q(r));
    }
    for &(a, b) in &pairs {
        let r = u32_lanes!(vsha256su0q_u32)(v(a), v(b));
        guard(
            format!("{ARM}.vsha256su0q_u32 {} {}", q(v(a)), q(v(b))),
            q(r),
        );
    }
    let sha: [(&str, Ternary); 3] = [
        ("vsha256hq_u32", |a, b, c| unsafe {
            vreinterpretq_u8_u32(vsha256hq_u32(
                vreinterpretq_u32_u8(a),
                vreinterpretq_u32_u8(b),
                vreinterpretq_u32_u8(c),
            ))
        }),
        ("vsha256h2q_u32", |a, b, c| unsafe {
            vreinterpretq_u8_u32(vsha256h2q_u32(
                vreinterpretq_u32_u8(a),
                vreinterpretq_u32_u8(b),
                vreinterpretq_u32_u8(c),
            ))
        }),
        ("vsha256su1q_u32", |a, b, c| unsafe {
            vreinterpretq_u8_u32(vsha256su1q_u32(
                vreinterpretq_u32_u8(a),
                vreinterpretq_u32_u8(b),
                vreinterpretq_u32_u8(c),
            ))
        }),
    ];
    for (name, f) in sha {
        for &(a, b) in &pairs {
            let c = rng.u128();
            let r = unsafe { f(v(a), v(b), v(c)) };
            guard(
                format!("{ARM}.{name} {} {} {}", q(v(a)), q(v(b)), q(v(c))),
                q(r),
            );
        }
    }
    print!("{out}");
}
