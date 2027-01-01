// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// Calls an `extern` assembly routine, through `abi`'s trampoline in ABI checks,
/// which checks it preserves what its ABI says it must.
#[cfg(all(rind_abi_check, rind_std))]
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
macro_rules! asm_call {
    (unsafe extern $abi:tt $f:tt($($arg:expr),* $(,)?)) => {
        $crate::low::abi::call!(unsafe extern $abi $f, $($arg),*)
    };
}

#[cfg(all(
    not(all(rind_abi_check, rind_std)),
    any(rind_backend = "x86_64", rind_backend = "aarch64")
))]
macro_rules! asm_call {
    (unsafe extern $abi:tt $f:tt($($arg:expr),* $(,)?)) => {
        $f($($arg),*)
    };
}

/// Sixteen rounds of SHA-2's `$round`, each with the round's index in the
/// sixteen and the eight working variables rotated one place from the round
/// before, so they rename instead of moving. The portable SHA-256 and
/// SHA-512 bodies use it.
#[cfg(any(test, rind_backend = "portable"))]
macro_rules! sixteen {
    ($round:ident, $a:ident, $b:ident, $c:ident, $d:ident, $e:ident, $f:ident, $g:ident, $h:ident) => {
        $round!(0, $a, $b, $c, $d, $e, $f, $g, $h);
        $round!(1, $h, $a, $b, $c, $d, $e, $f, $g);
        $round!(2, $g, $h, $a, $b, $c, $d, $e, $f);
        $round!(3, $f, $g, $h, $a, $b, $c, $d, $e);
        $round!(4, $e, $f, $g, $h, $a, $b, $c, $d);
        $round!(5, $d, $e, $f, $g, $h, $a, $b, $c);
        $round!(6, $c, $d, $e, $f, $g, $h, $a, $b);
        $round!(7, $b, $c, $d, $e, $f, $g, $h, $a);
        $round!(8, $a, $b, $c, $d, $e, $f, $g, $h);
        $round!(9, $h, $a, $b, $c, $d, $e, $f, $g);
        $round!(10, $g, $h, $a, $b, $c, $d, $e, $f);
        $round!(11, $f, $g, $h, $a, $b, $c, $d, $e);
        $round!(12, $e, $f, $g, $h, $a, $b, $c, $d);
        $round!(13, $d, $e, $f, $g, $h, $a, $b, $c);
        $round!(14, $c, $d, $e, $f, $g, $h, $a, $b);
        $round!(15, $b, $c, $d, $e, $f, $g, $h, $a);
    };
}

#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[macro_use]
mod macros;

pub(crate) mod ct;
#[cfg(test)]
pub(crate) mod ct_binsec;
#[cfg(test)]
#[cfg(any(rind_backend = "aarch64", rind_backend = "portable"))]
pub(crate) mod ct_qemu;
pub(crate) mod ctgrind;

#[cfg(rind_vartime_planted)]
mod vartime_planted;

#[cfg(doc)]
pub mod inline_assembly_safety;

mod generic {
    // The portable backend's RSA arithmetic, also built in tests elsewhere to
    // check it against s2n-bignum.
    #[cfg(any(rind_backend = "portable", test))]
    pub(crate) mod bignum;
    pub(super) mod blockwise;
    pub(crate) mod chacha20;
    // Where no one-pass routine runs, and in aarch64 tests to check it
    // against.
    #[cfg(any(not(rind_backend = "aarch64"), test))]
    pub(crate) mod chacha20poly1305;
    pub(super) mod ct_copy;
    pub(super) mod ct_equal;
    pub(super) mod ctr;
    // Ed25519 verification's and public sums' multi-scalar multiplication
    // over s2n-bignum's point routines. x86_64 dispatches verification's;
    // aarch64 runs this one.
    #[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
    pub(crate) mod edwards25519_msm;
    #[cfg(test)]
    pub(crate) mod ghash;
    // The register barrier MD5's steps and the 26-bit Poly1305 pass values
    // through.
    pub(super) mod hide;
    // The portable backend's public-key arithmetic on limbs of `rind_limb`
    // bits, also built on both widths in x86_64 and aarch64 tests to check
    // each against s2n-bignum.
    #[cfg(any(
        all(rind_backend = "portable", rind_limb = "32"),
        all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
    ))]
    pub(crate) mod limb32;
    #[cfg(any(
        all(rind_backend = "portable", rind_limb = "64"),
        all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
    ))]
    pub(crate) mod limb64;
    #[cfg(all(rind_backend = "portable", rind_limb = "32"))]
    pub(crate) use limb32 as limbs;
    #[cfg(all(rind_backend = "portable", rind_limb = "64"))]
    pub(crate) use limb64 as limbs;
    // Every target's MD5: no CPU has instructions for it.
    pub(super) mod md5;
    pub(super) mod naf;
    // ML-DSA arithmetic for the portable backend and x86_64 CPUs without
    // AVX2, and what s2n-bignum has no Neon routine for. aarch64 runs the
    // rest only in tests, to check its routines against.
    #[cfg(feature = "ml-dsa")]
    #[cfg_attr(
        all(rind_backend = "aarch64", not(test)),
        expect(dead_code, reason = "aarch64 runs it only in tests")
    )]
    pub(crate) mod mldsa_poly;
    pub(crate) mod mlkem;
    // pyca/verified-garbage's ML-KEM-768 where it does not run: aarch64's
    // key generation and decapsulation, and every operation elsewhere.
    #[cfg(not(rind_backend = "x86_64"))]
    pub(crate) mod mlkem768_vg;
    // pyca/verified-garbage's P-256 where it does not run: every backend but
    // x86_64.
    #[cfg(not(rind_backend = "x86_64"))]
    pub(crate) mod p256_vg;
    // pyca/verified-garbage's P-384 and RSA `R² mod n` where they do not run:
    // the portable backend.
    #[cfg(rind_backend = "portable")]
    pub(crate) mod p384_vg;
    #[cfg(rind_backend = "portable")]
    pub(crate) mod rsa_vg;
    // pyca/verified-garbage's HMAC key setup where it does not run: every
    // backend but x86_64.
    #[cfg(not(rind_backend = "x86_64"))]
    pub(crate) mod hmac_vg;
    // ML-KEM arithmetic for the portable backend and x86_64 CPUs without
    // AVX2.
    #[cfg(not(rind_backend = "aarch64"))]
    pub(crate) mod mlkem_poly;
    // The portable backend's group orders, picked from by modulus.
    #[cfg(rind_backend = "portable")]
    pub(crate) mod order;
    // The 26-bit Poly1305's 32x32->64-bit products from 16-bit halves, where
    // that multiply ends early, is missing, or is a library call (build.rs).
    #[cfg(any(
        all(
            any(
                rind_poly1305_32,
                all(rind_backend = "portable", target_pointer_width = "32")
            ),
            rind_mul16
        ),
        test
    ))]
    pub(crate) mod mul16;
    // x86_64's separate-pass Poly1305 (for CPUs without SSE4.1 or AVX2),
    // the 64-bit backends' streaming Poly1305, and the 64-bit portable
    // backend's.
    // Every backend's tests check `poly1305_32`.
    #[cfg(any(
        rind_backend = "x86_64",
        rind_backend = "aarch64",
        all(
            rind_backend = "portable",
            target_pointer_width = "64",
            not(rind_poly1305_32)
        ),
        test
    ))]
    pub(crate) mod poly1305;
    // Poly1305 in 26-bit limbs held in `u32`s: the portable backend's where
    // build.rs selects it (`rind_poly1305_32`), and on 32-bit targets
    // otherwise running HACL*'s, whose 2^32 - 1 byte cap a message sealed in
    // pieces can pass, the separate passes'. Every backend's tests check it.
    #[cfg(any(
        rind_poly1305_32,
        all(rind_backend = "portable", target_pointer_width = "32"),
        test
    ))]
    pub(crate) mod poly1305_32;
    // `ReuseCache` keeps a value by compare-and-swap on a 32-bit word, and
    // where the target has none, keeps nothing.
    #[cfg(target_has_atomic = "32")]
    pub(super) mod reuse_cache;
    #[cfg(any(not(target_has_atomic = "32"), test))]
    pub(super) mod reuse_none;
    // One SplitMix64, for the tests that need a reproducible stream.
    #[cfg(test)]
    pub(crate) mod splitmix;
    #[cfg(rind_lazy_der)]
    pub(super) mod wait_once;
    // The portable SHA compressors also serve as assembly test oracles.
    #[cfg(any(rind_backend = "portable", test))]
    pub(super) mod sha1;
    #[cfg(any(rind_backend = "portable", all(test, rind_backend = "x86_64")))]
    pub(super) mod sha256;
    // Only builds with the generic compressor need the FIPS 180-4 §4.2.2 table.
    #[cfg(any(rind_backend = "portable", all(test, rind_backend = "x86_64")))]
    pub(super) mod sha256_k;
    // Eight Keccak-f states four at a time, which every backend but x86_64
    // with AVX-512 runs.
    pub(crate) mod keccak8;
    // The portable backend's SHA-512, and its round constants. Tests compile
    // it everywhere, to check the assembly and the rolled loop against.
    #[cfg(any(rind_backend = "portable", test))]
    pub(super) mod sha512;
    // Rolled SHA-512 on 32-bit microcontrollers (ESP-IDF or no OS), whose
    // small instruction cache the unrolled body would crowd. Tests compile
    // it everywhere and check it against FIPS 180-4.
    #[cfg(any(
        all(
            rind_backend = "portable",
            not(target_pointer_width = "64"),
            any(target_os = "espidf", target_os = "none")
        ),
        test
    ))]
    pub(super) mod sha512_rolled;
    // pyca/verified-garbage's constant tables shared by x86_64 and aarch64.
    #[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
    pub(crate) mod vg;
    #[cfg(feature = "alloc")]
    pub(super) mod zeroable_box;
    pub(super) mod zeroable_option;
    pub(super) mod zeroise;
}

pub(crate) mod cpu;
mod entry;

/// Whether `RIND_CPU_DISABLE_<id>` denies the CPU feature `id`, so a CPU with
/// it also tests the code for one without. Only a debug build reads it, or a
/// release one with `--cfg rind_cpu_disable`, so benches and ctgrind time and
/// check the code that ships; only `RUSTFLAGS` sets that, never a dependent
/// crate. The variable drops the dot from `sse4.1`, since shells drop
/// variables whose names have one. A target without an OS has no variables.
#[cfg(all(rind_std, any(debug_assertions, rind_cpu_disable)))]
#[cfg_attr(
    rind_backend = "portable",
    allow(
        clippy::allow_attributes,
        dead_code,
        reason = "the portable backend asks only on x86"
    )
)]
pub(crate) fn cpu_denied(id: &str) -> bool {
    // Set is enough, whatever the value. Silent, since detection runs inside
    // any call, where the caller may hold stdout's lock or have closed it.
    std::env::var_os(std::format!("RIND_CPU_DISABLE_{}", id.replace('.', ""))).is_some()
}

/// Denies nothing, in a release build or without an OS. The portable backend
/// asks only on x86.
#[cfg(not(all(rind_std, any(debug_assertions, rind_cpu_disable))))]
#[cfg_attr(
    rind_backend = "portable",
    allow(
        clippy::allow_attributes,
        dead_code,
        reason = "the portable backend asks only on x86"
    )
)]
#[inline(always)]
pub(crate) fn cpu_denied(_id: &str) -> bool {
    false
}

/// Whether the build reads `RIND_CPU_DISABLE_*`: where `cpu_denied` can deny.
#[cfg_attr(
    rind_backend = "portable",
    expect(
        dead_code,
        reason = "only the x86_64 and aarch64 backends pick kernels by CPU feature"
    )
)]
const CPU_DENIABLE: bool = cfg!(all(rind_std, any(debug_assertions, rind_cpu_disable)));

/// Whether the target enables every CPU feature in `wanted`, in a build that
/// cannot deny one. Each is then on every CPU the binary runs on, so a check
/// for them is true at compile time, and the linker drops the kernels for
/// CPUs without them.
#[cfg_attr(
    rind_backend = "portable",
    expect(
        dead_code,
        reason = "only the x86_64 and aarch64 backends pick kernels by CPU feature"
    )
)]
#[inline(always)]
pub(crate) const fn cpu_enabled(enabled: u32, wanted: u32) -> bool {
    !CPU_DENIABLE && wanted & !enabled == 0
}

// Intel's MXCSR mitigation, where the instructions it covers exist: on x86
// and x86_64 targets with SSE2, outside Miri, which runs no assembly.
#[cfg_attr(
    not(all(
        any(target_arch = "x86_64", target_arch = "x86"),
        target_feature = "sse2",
        not(miri)
    )),
    path = "mcdt_none.rs"
)]
mod mcdt;
#[cfg(feature = "alloc")]
mod posint;

pub(crate) use entry::Entry;
pub(crate) use generic::blockwise::{Blockwise, UpdateBlocks, pad, sha256_digest, split_tail};
pub(crate) use generic::ct_copy::{ct_copy, ct_select_i16};
pub(crate) use generic::ct_equal::{ct_equal, ct_equal_word};
#[cfg(target_has_atomic = "32")]
pub(crate) use generic::reuse_cache::ReuseCache;
#[cfg(not(target_has_atomic = "32"))]
pub(crate) use generic::reuse_none::ReuseCache;
#[cfg(rind_lazy_der)]
pub(crate) use generic::wait_once::WaitOnce;
#[cfg(feature = "alloc")]
pub(crate) use generic::zeroable_box::ZeroableBox;
pub(crate) use generic::zeroable_option::ZeroableOption;
pub(crate) use generic::zeroise::{
    Zeroable, ZeroableBorrow, ZeroableRef, zeroable, zeroise, zeroise_value,
};
pub(crate) use mcdt::Mcdt;

#[cfg(test)]
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
mod tests;

#[cfg(test)]
#[cfg(not(rind_backend = "portable"))]
mod abi_inventory;

#[cfg(all(rind_abi_check, rind_std, not(rind_backend = "portable")))]
pub(crate) mod abi;

// A bounds test, not a constant-time one: valgrind does not fault guard
// pages on every target, so ctgrind builds leave it out, and Miri cannot run
// the PROT_NONE mappings it faults on.
// See UPSTREAM.md, "Valgrind on ARM does not fault guard pages".
#[cfg(test)]
#[cfg(all(unix, not(rind_ctgrind), not(miri)))]
mod guard_pages;

#[cfg(rind_backend = "aarch64")]
mod aarch64;
#[cfg(rind_backend = "portable")]
mod portable;
#[cfg(rind_backend = "x86_64")]
mod x86_64;

#[cfg(rind_backend = "aarch64")]
pub(crate) use aarch64::cpu::HaveCryptoExt;
#[cfg(all(rind_backend = "aarch64", test))]
pub(crate) use aarch64::cpu::force_vg_contracts;
#[cfg(rind_backend = "aarch64")]
pub(in crate::low) use aarch64::cpu::{
    ct_compare_16, enter_cpu_state, leave_cpu_state, zero_bytes,
};
#[cfg(rind_backend = "portable")]
pub(in crate::low) use portable::cpu::{
    ct_compare_16, enter_cpu_state, leave_cpu_state, zero_bytes,
};
#[cfg(all(rind_backend = "x86_64", test, feature = "ml-dsa"))]
pub(crate) use x86_64::cpu::HaveAvx512Vl;
#[cfg(all(rind_backend = "x86_64", test))]
pub(crate) use x86_64::cpu::force_vg_contracts;
#[cfg(rind_backend = "x86_64")]
pub(in crate::low) use x86_64::cpu::{ct_compare_16, enter_cpu_state, leave_cpu_state, zero_bytes};
#[cfg(all(rind_backend = "x86_64", test))]
pub(crate) use x86_64::ct_sde;

#[cfg(not(any(
    rind_backend = "x86_64",
    rind_backend = "aarch64",
    rind_backend = "portable"
)))]
compile_error!("build.rs sets rind_backend");

// Each family selects its exports here without moving the definitions that
// Charon names under generic and the architecture modules.
mod aes;
mod bignum;
mod chacha;
mod curves;
mod hash;
mod pq;
#[cfg(feature = "alloc")]
mod rsa;
mod sha3;

pub(crate) use aes::*;
pub(crate) use bignum::*;
pub(crate) use chacha::*;
pub(crate) use curves::*;
pub(crate) use hash::*;
pub(crate) use pq::*;
#[cfg(feature = "alloc")]
pub(crate) use rsa::*;
pub(crate) use sha3::*;

// Keep the helpers at low:: for the translated calls and their Lean models.
include!("mlkem.rs");
