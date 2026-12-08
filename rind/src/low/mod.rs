// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(rind_esp32s3_sha512_hardware)]
pub(crate) mod esp32s3_sha512;

/// Calls an `extern` assembly routine, through `abi`'s trampoline in tests,
/// which checks it preserves what its ABI says it must.
#[cfg(test)]
#[cfg(any(
    rind_backend = "x86_64",
    rind_backend = "aarch64",
    rind_backend = "arm"
))]
macro_rules! asm_call {
    (unsafe extern $abi:tt $f:tt($($arg:expr),* $(,)?)) => {
        $crate::low::abi::call!(unsafe extern $abi $f, $($arg),*)
    };
}

#[cfg(all(
    not(test),
    any(
        rind_backend = "x86_64",
        rind_backend = "aarch64",
        rind_backend = "arm"
    )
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
#[cfg(any(test, all(rind_backend = "portable", not(rind_sha256_iram))))]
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
#[cfg_attr(coverage_nightly, coverage(off))]
pub(crate) mod ct_binsec;

#[cfg(rind_vartime_planted)]
mod vartime_planted;

#[cfg(doc)]
pub mod inline_assembly_safety;

mod generic {
    pub(crate) mod argon2;
    // The portable backend's RSA arithmetic, which armv7 shares, also built
    // in tests elsewhere to check it against s2n-bignum.
    #[cfg(any(rind_backend = "arm", rind_backend = "portable", test))]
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
    // SLH-DSA's one-block SHAKE256 hashes, four or eight at once.
    #[cfg(feature = "slh-dsa")]
    pub(super) mod keccak4x;
    // Ed25519 verification's and public sums' multi-scalar multiplication
    // over s2n-bignum's point routines. x86_64 dispatches verification's;
    // aarch64 runs this one.
    #[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
    pub(crate) mod edwards25519_msm;
    #[cfg(test)]
    pub(crate) mod ghash;
    // The portable backend's public-key arithmetic on limbs of `rind_limb`
    // bits, whose 32-bit form armv7 shares, also built on both widths in
    // x86_64 and aarch64 tests to check each against s2n-bignum.
    #[cfg(any(
        all(any(rind_backend = "arm", rind_backend = "portable"), rind_limb = "32"),
        all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
    ))]
    pub(crate) mod limb32;
    #[cfg(any(
        all(rind_backend = "portable", rind_limb = "64"),
        all(test, any(rind_backend = "x86_64", rind_backend = "aarch64"))
    ))]
    pub(crate) mod limb64;
    #[cfg(all(any(rind_backend = "arm", rind_backend = "portable"), rind_limb = "32"))]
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
        allow(dead_code, reason = "aarch64 runs it only in tests")
    )]
    pub(crate) mod mldsa_poly;
    pub(crate) mod mlkem;
    // pyca/verified-garbage's ML-KEM-768 where it does not run: aarch64's
    // key generation and decapsulation, and every operation elsewhere.
    #[cfg(not(rind_backend = "x86_64"))]
    pub(crate) mod mlkem768_vg;
    // pyca/verified-garbage's P-256, P-384, and RSA `R² mod n` where they do
    // not run: armv7 and the portable backend.
    #[cfg(not(any(rind_backend = "x86_64", rind_backend = "aarch64")))]
    pub(crate) mod p256_vg;
    #[cfg(not(any(rind_backend = "x86_64", rind_backend = "aarch64")))]
    pub(crate) mod p384_vg;
    #[cfg(not(any(rind_backend = "x86_64", rind_backend = "aarch64")))]
    pub(crate) mod rsa_vg;
    // pyca/verified-garbage's HMAC key setup where it does not run: every
    // backend but x86_64.
    #[cfg(not(rind_backend = "x86_64"))]
    pub(crate) mod hmac_vg;
    // pyca/verified-garbage's PBKDF2 where it does not run: every backend
    // but aarch64's.
    #[cfg(not(rind_backend = "aarch64"))]
    pub(crate) mod pbkdf2_vg;
    // ML-KEM arithmetic for the portable backend and x86_64 CPUs without
    // AVX2.
    #[cfg(not(rind_backend = "aarch64"))]
    pub(crate) mod mlkem_poly;
    // The barrier Poly1305's 32-bit limbs and their 16-bit halves pass values
    // through, so the compiler cannot branch on a mask or fuse the halves.
    #[cfg(any(
        all(
            rind_backend = "portable",
            any(target_pointer_width = "32", rind_limb = "32", rind_mul16)
        ),
        test
    ))]
    pub(crate) mod hide;
    // Poly1305's 32x32->64-bit products from 16-bit halves where that
    // multiply ends early, is missing, or is a library call (see build.rs).
    // Only Poly1305 calls it.
    #[cfg(any(
        all(
            any(rind_mul16, rind_mul16_top, rind_mul16_soft),
            rind_backend = "portable",
            any(target_pointer_width = "32", rind_limb = "32", rind_mul16)
        ),
        test
    ))]
    pub(crate) mod mul16;
    // One SplitMix64 for the tests that need a reproducible stream.
    #[cfg(test)]
    pub(crate) mod splitmix;
    // The portable backend's group orders, picked from by modulus.
    #[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
    pub(crate) mod order;
    // x86_64's separate-pass Poly1305, around `x86_64::poly1305_sse2`'s
    // lanes, and the 64-bit portable backend's.
    // aarch64 runs Poly1305 only in aws-lc's one-pass ChaCha20-Poly1305,
    // whose tests check it against this, and every backend's tests check
    // `poly1305_32` against it.
    #[cfg(any(
        rind_backend = "x86_64",
        all(
            rind_backend = "portable",
            target_pointer_width = "64",
            not(any(rind_limb = "32", rind_mul16))
        ),
        test
    ))]
    pub(crate) mod poly1305;
    // The portable backend's Poly1305 on 32-bit targets, in 26-bit limbs,
    // and on 64-bit ones without a widening multiply or forced for tests.
    #[cfg(any(
        all(
            rind_backend = "portable",
            any(target_pointer_width = "32", rind_limb = "32", rind_mul16)
        ),
        test
    ))]
    pub(crate) mod poly1305_32;
    #[cfg(target_has_atomic = "8")]
    pub(super) mod reuse_cache;
    // Where there is no compare-and-swap, and in tests to test it.
    #[cfg(any(not(target_has_atomic = "8"), test))]
    pub(super) mod reuse_cache_without_cas;
    #[cfg(any(rind_no_cas_cache, test))]
    pub(super) mod verification_table;
    #[cfg(rind_lazy_der)]
    pub(super) mod wait_once;
    // The portable backend's SHA-1 and SHA-256 (but ESP-IDF Xtensa's
    // SHA-256, in `portable::sha`), and both in armv7 and x86_64 tests to
    // check the assembly against.
    #[cfg(any(
        rind_backend = "portable",
        all(test, any(rind_backend = "arm", rind_backend = "x86_64"))
    ))]
    pub(super) mod sha1;
    #[cfg(any(
        all(rind_backend = "portable", not(rind_sha256_iram)),
        all(test, any(rind_backend = "arm", rind_backend = "x86_64"))
    ))]
    pub(super) mod sha256;
    // FIPS 180-4 §4.2.2, one copy. The ESP-IDF Xtensa compressor and the
    // portable one above both read it, as do aarch64's interleaved SLH-DSA
    // lanes. Other aarch64 builds compile no reader, so the table stays out
    // there: clippy denies an unused static.
    #[cfg(any(
        rind_backend = "portable",
        all(feature = "slh-dsa", rind_backend = "aarch64"),
        all(test, any(rind_backend = "arm", rind_backend = "x86_64"))
    ))]
    pub(super) mod sha256_k;
    // SLH-DSA's SHA-256 lanes one at a time, which x86_64 runs with the SHA
    // extensions or without AVX2, and aarch64 without the SHA-256
    // instructions or for a group of one or two lanes.
    #[cfg(feature = "slh-dsa")]
    pub(super) mod sha256x8;
    // Eight Keccak-f states four at a time, which every backend but x86_64
    // with AVX-512 runs.
    pub(crate) mod keccak8;
    // The portable backend's SHA-512, and its round constants. Tests compile
    // it everywhere, to check the assembly and the rolled loop against.
    #[cfg(any(rind_backend = "portable", test))]
    pub(super) mod sha512;
    // Rolled SHA-512 on 32-bit microcontrollers (ESP-IDF or no OS), whose
    // small instruction cache the unrolled body would crowd, unless the
    // ESP32-S3 asks for its unrolled body. Tests compile
    // it everywhere and check it against FIPS 180-4.
    #[cfg(any(
        all(
            rind_backend = "portable",
            not(target_pointer_width = "64"),
            any(target_os = "espidf", target_os = "none"),
            not(all(rind_esp32s3, feature = "esp32s3-sha512-unrolled"))
        ),
        test
    ))]
    pub(super) mod sha512_rolled;
    // `u64` sums without a branch on the carry, which LLVM's Xtensa backend
    // emits for a plain `u64` add: the two SHA-512 bodies above and below
    // sum through it.
    #[cfg(any(
        all(
            rind_backend = "portable",
            not(target_pointer_width = "64"),
            any(target_os = "espidf", target_os = "none")
        ),
        rind_sha512_load_probe,
        test
    ))]
    pub(super) mod sum64;
    // The ESP32-S3's SHA-512: the rolled loop, or the unrolled IRAM body with
    // `esp32s3-sha512-unrolled`. Tests compile it everywhere.
    #[cfg(any(all(rind_backend = "portable", rind_esp32s3), test))]
    pub(super) mod sha512_esp32s3;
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
    any(rind_backend = "portable", rind_backend = "arm"),
    allow(
        dead_code,
        reason = "the portable backend asks only on x86, and arm only on Linux and Android"
    )
)]
pub(crate) fn cpu_denied(id: &str) -> bool {
    // Set is enough, whatever the value. Silent, since detection runs inside
    // any call, where the caller may hold stdout's lock or have closed it.
    std::env::var_os(std::format!("RIND_CPU_DISABLE_{}", id.replace('.', ""))).is_some()
}

/// Denies nothing, in a release build or without an OS. The portable backend
/// asks only on x86, and arm only on Linux and Android.
#[cfg(not(all(rind_std, any(debug_assertions, rind_cpu_disable))))]
#[cfg_attr(
    any(rind_backend = "portable", rind_backend = "arm"),
    allow(
        dead_code,
        reason = "the portable backend asks only on x86, and arm only on Linux and Android"
    )
)]
#[inline(always)]
pub(crate) fn cpu_denied(_id: &str) -> bool {
    false
}

/// Whether the build reads `RIND_CPU_DISABLE_*`: where `cpu_denied` can deny.
#[cfg_attr(
    any(rind_backend = "portable", rind_backend = "arm"),
    allow(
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
    any(rind_backend = "portable", rind_backend = "arm"),
    allow(
        dead_code,
        reason = "only the x86_64 and aarch64 backends pick kernels by CPU feature"
    )
)]
#[inline(always)]
pub(crate) const fn cpu_enabled(enabled: u32, wanted: u32) -> bool {
    !CPU_DENIABLE && wanted & !enabled == 0
}

// Intel's MXCSR mitigation, where `stmxcsr` exists: x86 and x86_64 with
// SSE2, outside Miri, which runs no assembly. `x86_64-unknown-none` leaves
// SSE2 off, and `stmxcsr` raises `#UD` there when `CR4.OSFXSR` is clear.
// Enabling SSE2, including the bare-metal lint's `+sse,+sse2,-soft-float`
// row, selects the real guard.
#[cfg_attr(
    not(all(
        any(target_arch = "x86_64", target_arch = "x86"),
        target_feature = "sse2",
        not(miri)
    )),
    path = "mcdt_none.rs"
)]
mod mcdt;
mod posint;

pub(crate) use entry::Entry;
#[cfg(not(any(rind_backend = "x86_64", rind_backend = "aarch64")))]
pub(crate) use generic::argon2::Argon2Kernel;
pub(crate) use generic::argon2::{Argon2Block, Argon2Memory};
pub(crate) use generic::blockwise::{Blockwise, UpdateBlocks, pad, sha256_digest, split_tail};
pub(crate) use generic::chacha20::{chacha20_block, hchacha20};
pub(crate) use generic::ct_copy::{ct_copy, ct_select_i16};
pub(crate) use generic::ct_equal::ct_equal;
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
pub(crate) use generic::edwards25519_msm::edwards25519_sum;
#[cfg(test)]
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use generic::ghash::gcm_model;
#[cfg(feature = "slh-dsa")]
pub(crate) use generic::keccak4x::{
    sha3_keccak4x_shake256, sha3_keccak8x_available, sha3_keccak8x_shake256,
};
pub(crate) use generic::md5::md5_compress_blocks;
pub(crate) use generic::naf::public_naf;
#[cfg(any(rind_backend = "x86_64", all(rind_backend = "aarch64", test)))]
pub(crate) use generic::poly1305;
#[cfg(target_has_atomic = "8")]
pub(crate) use generic::reuse_cache::ReuseCache;
#[cfg(not(target_has_atomic = "8"))]
pub(crate) use generic::reuse_cache_without_cas::ReuseCache;
#[cfg(rind_no_cas_cache)]
pub(crate) use generic::verification_table::VerificationTable;
#[cfg(rind_lazy_der)]
pub(crate) use generic::wait_once::WaitOnce;
pub(crate) use generic::zeroise::{Zeroable, ZeroableBox, ZeroableRef, zeroise, zeroise_value};
pub(crate) use mcdt::Mcdt;
#[cfg(rind_backend = "portable")]
pub(crate) use portable::poly1305;
pub(crate) use posint::{ModExp, PosInt, SecretPosInt, trim_leading_zeroes};

#[cfg(test)]
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests;

#[cfg(test)]
#[cfg(any(
    rind_backend = "x86_64",
    rind_backend = "aarch64",
    rind_backend = "arm"
))]
#[cfg_attr(coverage_nightly, coverage(off))]
pub(crate) mod abi;

// A bounds test, not a constant-time one: valgrind does not fault guard
// pages on every target, so ctgrind builds leave it out, and Miri cannot run
// the PROT_NONE mappings it faults on.
// See UPSTREAM.md, "Valgrind on ARM does not fault guard pages".
#[cfg(test)]
#[cfg(all(unix, not(feature = "__ctgrind"), not(miri)))]
#[cfg_attr(coverage_nightly, coverage(off))]
mod guard_pages;

#[cfg(feature = "ml-dsa")]
pub(crate) use generic::mldsa_poly::MldsaPoly;
pub(crate) use generic::mlkem::{MlkemMulCache, MlkemPoly};

// The portable backend, which armv7 builds on, and what both run alike.
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
mod portable;
#[cfg(all(
    feature = "ml-dsa",
    any(rind_backend = "arm", rind_backend = "portable")
))]
pub(crate) use generic::mldsa_poly::{
    mldsa_caddq, mldsa_chknorm, mldsa_decompose_32, mldsa_decompose_88, mldsa_intt, mldsa_ntt,
    mldsa_nttunpack, mldsa_pointwise, mldsa_pointwise_acc, mldsa_poly_use_hint_32,
    mldsa_poly_use_hint_88, mldsa_polyz_unpack_17, mldsa_polyz_unpack_19, mldsa_reduce,
    mldsa_rej_uniform_eta2_vartime, mldsa_rej_uniform_eta4_vartime, mldsa_rej_uniform_vartime,
};
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use generic::{
    bignum::{
        bignum_add, bignum_bitsize, bignum_cmp_lt, bignum_copy_row_from_table, bignum_ctz,
        bignum_digitsize, bignum_modsub, bignum_negmodinv, bignum_optsub, word_recip,
    },
    chacha20poly1305,
    limbs::mont::{bignum_montifier, bignum_montredc, bignum_mul},
    limbs::p256::{
        bignum_add_p256, bignum_demont_p256, bignum_inv_p256, bignum_mod_n256, bignum_montmul_p256,
        bignum_montsqr_p256, bignum_neg_p256, bignum_tomont_p256, p256_montjadd, p256_montjdouble,
        p256_montjmixadd, p256_montjscalarmul, p256_scalarmulbase,
    },
    limbs::p384::{
        bignum_add_p384, bignum_aff_point_select_p384, bignum_demont_p384, bignum_inv_p384,
        bignum_jac_point_select_p384, bignum_mod_n384, bignum_montmul_p384, bignum_montsqr_p384,
        bignum_mux, bignum_neg_p384, bignum_tomont_p384, p384_montjadd, p384_montjdouble,
        p384_montjmixadd,
    },
    limbs::p521::{
        Naf as P521Naf, bignum_add_p521, bignum_aff_point_select_p521, bignum_inv_p521,
        bignum_mod_n521, bignum_mul_p521, bignum_neg_p521, bignum_sqr_p521, p521_jadd,
        p521_jdouble, p521_jmixadd, p521_jscalarmul, p521_public_twin_multiply,
    },
    limbs::safegcd::bignum_coprime,
    mlkem::{
        mlkem_compress_d4, mlkem_compress_d5, mlkem_compress_d10, mlkem_compress_d11,
        mlkem_frombytes, mlkem_unpack,
    },
    mlkem_poly::{
        mlkem_basemul_k2, mlkem_basemul_k3, mlkem_basemul_k4, mlkem_intt, mlkem_mulcache_compute,
        mlkem_ntt, mlkem_reduce, mlkem_rej_uniform_vartime, mlkem_tobytes, mlkem_tomont,
    },
    // libcrux's P-256 runs 64-bit limbs and recomputes the nonce's point to
    // sign, it exports P-384 only as ECDH, and it has no P-521, so rind
    // composes their arithmetic itself.
    order::{bignum_demont, bignum_modadd, bignum_modinv, bignum_montmul},
};
#[cfg(any(rind_backend = "arm", rind_backend = "portable"))]
pub(crate) use portable::{
    aes::AesKey as PortableAesKey, bignum_eq::bignum_eq, curve25519::curve25519_x25519base,
    ghash_nohw::NohwTable,
};

#[cfg(rind_backend = "aarch64")]
mod aarch64;
#[cfg(rind_backend = "arm")]
mod arm;
#[cfg(rind_backend = "x86_64")]
mod x86_64;

/// The four-way AVX2 sampler can share a lane with keygen's noise or public-key hash.
#[cfg(rind_backend = "x86_64")]
pub(crate) fn mlkem_keygen_interleaves() -> bool {
    use x86_64::cpu::{HaveAvx2, HaveAvx512Vl};

    HaveAvx2::check().is_some() && HaveAvx512Vl::check().is_none()
}

cfg_if::cfg_if! {
    if #[cfg(rind_backend = "x86_64")] {
        pub(in crate::low) use x86_64::cpu::{enter_cpu_state, zero_bytes, ct_compare_bytes, ct_compare_16, leave_cpu_state};
        pub(crate) use x86_64::argon2::Argon2Kernel;
        #[cfg(rind_fips)]
        pub(crate) use x86_64::cpu::missing_cpu_feature;
        pub(crate) use x86_64::chacha20;
        pub(crate) use x86_64::chacha20poly1305;
        pub(crate) use x86_64::aes::{AesDecKey, AesKey};
        pub(crate) use x86_64::aes_cbc;
        pub(crate) use x86_64::aes_ctr;
        pub(crate) use x86_64::aes_gcm;
        #[cfg(test)]
        pub(crate) use x86_64::ct_sde;
        #[cfg(test)]
        pub(crate) use x86_64::cpu::force_avx512_for_vg_mlkem;
        #[cfg(test)]
        #[cfg(feature = "ml-dsa")]
        pub(crate) use x86_64::cpu::HaveAvx512Vl;
        pub(crate) use x86_64::bignum_add::bignum_add;
        pub(crate) use x86_64::bignum_add_p25519::bignum_add_p25519;
        pub(crate) use x86_64::bignum_add_p256::bignum_add_p256;
        pub(crate) use x86_64::bignum_add_p384::bignum_add_p384;
        pub(crate) use x86_64::bignum_add_p521::bignum_add_p521;
        pub(crate) use x86_64::bignum_bitsize::bignum_bitsize;
        pub(crate) use x86_64::bignum_cmp_lt::bignum_cmp_lt;
        pub(crate) use x86_64::bignum_coprime::bignum_coprime;
        #[cfg(test)]
        pub(crate) use x86_64::bignum_copy_row_from_table::bignum_copy_row_from_table;
        pub(crate) use x86_64::bignum_ctz::bignum_ctz;
        pub(crate) use x86_64::bignum_demont::bignum_demont;
        pub(crate) use x86_64::bignum_point_select::{
            bignum_aff_point_select_p256, bignum_aff_point_select_p384, bignum_aff_point_select_p521,
        };
        pub(crate) use x86_64::adx_mux::bignum_demont_p256;
        pub(crate) use x86_64::adx_mux::bignum_demont_p384;
        pub(crate) use x86_64::bignum_digitsize::bignum_digitsize;
        pub(crate) use x86_64::bignum_eq::bignum_eq;
        pub(crate) use x86_64::bignum_inv_p256::bignum_inv_p256;
        pub(crate) use x86_64::adx_mux::bignum_invsqrt_p25519;
        pub(crate) use x86_64::bignum_inv_p384::bignum_inv_p384;
        pub(crate) use x86_64::bignum_inv_p521::bignum_inv_p521;
        pub(crate) use x86_64::adx_mux::bignum_madd_n25519;
        pub(crate) use x86_64::bignum_mod_n25519::bignum_mod_n25519;
        pub(crate) use x86_64::bignum_mod_n256::bignum_mod_n256;
        pub(crate) use x86_64::bignum_mod_n384::bignum_mod_n384;
        pub(crate) use x86_64::adx_mux::bignum_mod_n521;
        pub(crate) use x86_64::bignum_modadd::bignum_modadd;
        pub(crate) use x86_64::bignum_modinv::bignum_modinv;
        pub(crate) use x86_64::bignum_modsub::bignum_modsub;
        pub(crate) use x86_64::bignum_montifier::bignum_montifier;
        pub(crate) use x86_64::bignum_montmul::bignum_montmul;
        pub(crate) use x86_64::adx_mux::bignum_montmul_p256;
        pub(crate) use x86_64::adx_mux::bignum_montmul_p384;
        pub(crate) use x86_64::bignum_montredc::bignum_montredc;
        pub(crate) use x86_64::adx_mux::bignum_montsqr_p256;
        pub(crate) use x86_64::adx_mux::bignum_montsqr_p384;
        pub(crate) use x86_64::bignum_mul::bignum_mul;
        pub(crate) use x86_64::adx_mux::bignum_mul_p25519;
        pub(crate) use x86_64::adx_mux::bignum_mul_p521;
        pub(crate) use x86_64::bignum_mux::bignum_mux;
        pub(crate) use x86_64::bignum_neg_p25519::bignum_neg_p25519;
        pub(crate) use x86_64::bignum_neg_p256::bignum_neg_p256;
        pub(crate) use x86_64::bignum_neg_p384::bignum_neg_p384;
        pub(crate) use x86_64::bignum_neg_p521::bignum_neg_p521;
        pub(crate) use x86_64::bignum_negmodinv::bignum_negmodinv;
        pub(crate) use x86_64::bignum_optsub::bignum_optsub;
        pub(crate) use x86_64::word_recip::word_recip;
        pub(crate) use x86_64::adx_mux::bignum_sqr_p25519;
        pub(crate) use x86_64::adx_mux::bignum_sqr_p521;
        pub(crate) use x86_64::bignum_sub_p25519::bignum_sub_p25519;
        pub(crate) use x86_64::adx_mux::bignum_tomont_p256;
        pub(crate) use x86_64::adx_mux::bignum_tomont_p384;
        pub(crate) use x86_64::adx_mux::curve25519_x25519;
        pub(crate) use x86_64::adx_mux::curve25519_x25519base;
        pub(crate) use x86_64::curve25519_avx_ifma::Curve25519AvxIfma;
        pub(crate) use x86_64::curve25519_ifma::Curve25519Ifma;
        pub(crate) use x86_64::adx_mux::edwards25519_decode;
        pub(crate) use x86_64::adx_mux::edwards25519_epadd;
        pub(crate) use x86_64::adx_mux::edwards25519_epdouble;
        pub(crate) use x86_64::adx_mux::edwards25519_pdouble;
        pub(crate) use x86_64::adx_mux::edwards25519_scalarmulbase;
        pub(crate) use x86_64::adx_mux::edwards25519_msm;
        pub(crate) use x86_64::adx_mux::edwards25519_mul_avx2;
        #[cfg(test)]
        pub(crate) use x86_64::adx_mux::edwards25519_mul_avx2_any;
        pub(crate) use x86_64::ghash;
        #[cfg(feature = "ml-dsa")]
        pub(crate) use x86_64::mldsa::{
            mldsa_ntt, mldsa_intt, mldsa_nttunpack, mldsa_pointwise, mldsa_pointwise_acc,
            mldsa_reduce, mldsa_caddq, mldsa_chknorm, mldsa_decompose_32, mldsa_decompose_88,
            mldsa_poly_use_hint_32, mldsa_poly_use_hint_88, mldsa_polyz_unpack_17,
            mldsa_polyz_unpack_19, mldsa_rej_uniform_vartime, mldsa_rej_uniform_eta2_vartime,
            mldsa_rej_uniform_eta4_vartime,
        };
        pub(crate) use x86_64::mlkem768_vg;
        pub(crate) use x86_64::p256_vg;
        pub(crate) use generic::pbkdf2_vg;
        pub(crate) use x86_64::hmac_vg;
        pub(crate) use x86_64::p384_vg;
        pub(crate) use x86_64::rsa_vg;
        pub(crate) use x86_64::mlkem::{
            mlkem_ntt,
            mlkem_intt,
            mlkem_mulcache_compute,
            mlkem_rej_uniform_vartime,
            mlkem_basemul_k2,
            mlkem_basemul_k3,
            mlkem_basemul_k4,
            mlkem_reduce,
            mlkem_compress_d4,
            mlkem_compress_d5,
            mlkem_compress_d10,
            mlkem_compress_d11,
            mlkem_frombytes,
            mlkem_tobytes,
            mlkem_tomont,
            mlkem_unpack,
        };
        pub(crate) use x86_64::mont::{mont_mul, mont_sqr};
        pub(crate) use x86_64::mont_exp::mont_exp;
        pub(crate) use x86_64::rsaz::Rsaz;
        pub(crate) use x86_64::rsaz_avx512::{Operands, RsazAvx512};
        pub(crate) use x86_64::rsa_ifma::{IfmaCrt, RsaIfma};
        pub(crate) use x86_64::mlkem_sample_poly_ntt_8x::mlkem_sample_poly_ntt_8x;

        pub(crate) use x86_64::adx_mux::p256_montjadd;
        pub(crate) use x86_64::adx_mux::p256_montjdouble;
        pub(crate) use x86_64::adx_mux::p256_montjmixadd;
        pub(crate) use x86_64::adx_mux::p256_scalarmul;
        pub(crate) use x86_64::ecp_nistz256::p256_point_add_affine;
        pub(crate) use x86_64::adx_mux::p384_montjadd;
        pub(crate) use x86_64::adx_mux::p384_montjmixadd;
        pub(crate) use x86_64::adx_mux::p384_montjdouble;
        pub(crate) use x86_64::adx_mux::p384_montjscalarmul;
        pub(crate) use x86_64::adx_mux::p521_jadd;
        pub(crate) use x86_64::adx_mux::p521_jdouble;
        pub(crate) use x86_64::adx_mux::p521_jmixadd;
        pub(crate) use x86_64::adx_mux::p521_jscalarmul;
        pub(crate) use x86_64::sha1_mux::{sha1_compress_blocks, sha1_compress_padded};
        pub(crate) use x86_64::sha256_mux::{sha256_compress_blocks, sha256_finish};
        #[cfg(feature = "slh-dsa")]
        pub(crate) use x86_64::sha256x8::sha256_finish_x8;
        pub(crate) use x86_64::sha512::sha512_compress_blocks;
        pub(crate) use x86_64::sha3_keccak_f1600::sha3_keccak_f1600;
        pub(crate) use x86_64::sha3_keccak4_f1600_shim::sha3_keccak4_f1600;
        pub(crate) use x86_64::sha3_keccak_nof4_f1600::sha3_keccak_nof4_f1600;
        pub(crate) use x86_64::sha3_keccak8_f1600::sha3_keccak_nof8_f1600;

    } else if #[cfg(rind_backend = "aarch64")] {
        pub(in crate::low) use aarch64::cpu::{enter_cpu_state, zero_bytes, ct_compare_bytes, ct_compare_16, leave_cpu_state};
        #[cfg(all(rind_dit, debug_assertions))]
        pub(in crate::low) use aarch64::cpu::dit_on;
        pub(crate) use aarch64::argon2::Argon2Kernel;
        #[cfg(rind_fips)]
        pub(crate) use aarch64::cpu::missing_cpu_feature;
        pub(crate) use aarch64::aes::{AesDecKey, AesKey};
        pub(crate) use aarch64::aes_cbc;
        pub(crate) use aarch64::aes_ctr;
        pub(crate) use aarch64::cpu::HaveCryptoExt;
        #[cfg(test)]
        pub(crate) use aarch64::ct_qemu;
        pub(crate) use aarch64::aes_gcm;
        pub(crate) use aarch64::bignum_add::bignum_add;
        pub(crate) use aarch64::bignum_add_p25519::bignum_add_p25519;
        pub(crate) use aarch64::bignum_add_p256::bignum_add_p256;
        pub(crate) use aarch64::bignum_add_p384::bignum_add_p384;
        pub(crate) use aarch64::bignum_add_p521::bignum_add_p521;
        pub(crate) use aarch64::bignum_bitsize::bignum_bitsize;
        pub(crate) use aarch64::bignum_cmp_lt::bignum_cmp_lt;
        pub(crate) use aarch64::bignum_coprime::bignum_coprime;
        pub(crate) use aarch64::bignum_copy_row_from_table_mux::bignum_copy_row_from_table;
        pub(crate) use aarch64::bignum_ctz::bignum_ctz;
        pub(crate) use aarch64::bignum_point_select::{bignum_aff_point_select_p384, bignum_aff_point_select_p521};
        pub(crate) use aarch64::bignum_demont::bignum_demont;
        pub(crate) use aarch64::bignum_demont_p256::bignum_demont_p256;
        pub(crate) use aarch64::bignum_demont_p384::bignum_demont_p384;
        pub(crate) use aarch64::bignum_digitsize::bignum_digitsize;
        pub(crate) use aarch64::bignum_eq::bignum_eq;
        pub(crate) use aarch64::bignum_inv_p256::bignum_inv_p256;
        pub(crate) use aarch64::bignum_inv_p384::bignum_inv_p384;
        pub(crate) use aarch64::bignum_inv_p521::bignum_inv_p521;
        pub(crate) use aarch64::wide_mux::bignum_invsqrt_p25519;
        pub(crate) use aarch64::wide_mux::bignum_madd_n25519;
        pub(crate) use aarch64::bignum_mod_n25519::bignum_mod_n25519;
        pub(crate) use aarch64::bignum_mod_n256::bignum_mod_n256;
        pub(crate) use aarch64::bignum_mod_n384::bignum_mod_n384;
        pub(crate) use aarch64::bignum_mod_n521::bignum_mod_n521;
        pub(crate) use aarch64::bignum_modadd::bignum_modadd;
        pub(crate) use aarch64::bignum_modinv::bignum_modinv;
        pub(crate) use aarch64::bignum_modsub::bignum_modsub;
        pub(crate) use aarch64::bignum_montifier::bignum_montifier;
        pub(crate) use aarch64::bignum_montmul::bignum_montmul;
        pub(crate) use aarch64::bignum_montmul_p256::bignum_montmul_p256;
        pub(crate) use aarch64::bignum_montmul_p384::bignum_montmul_p384;
        pub(crate) use aarch64::bignum_montredc::bignum_montredc;
        pub(crate) use aarch64::bignum_montsqr_p256::bignum_montsqr_p256;
        pub(crate) use aarch64::bignum_montsqr_p384::bignum_montsqr_p384;
        pub(crate) use aarch64::bignum_mul::bignum_mul;
        pub(crate) use aarch64::wide_mux::bignum_mul_p25519;
        pub(crate) use aarch64::bignum_mul_p521::bignum_mul_p521;
        pub(crate) use aarch64::bignum_mux::bignum_mux;
        pub(crate) use aarch64::bignum_neg_p25519::bignum_neg_p25519;
        pub(crate) use aarch64::bignum_neg_p256::bignum_neg_p256;
        pub(crate) use aarch64::bignum_neg_p384::bignum_neg_p384;
        pub(crate) use aarch64::bignum_neg_p521::bignum_neg_p521;
        pub(crate) use aarch64::bignum_negmodinv::bignum_negmodinv;
        pub(crate) use aarch64::bignum_optsub::bignum_optsub;
        pub(crate) use aarch64::word_recip::word_recip;
        pub(crate) use aarch64::wide_mux::bignum_sqr_p25519;
        pub(crate) use aarch64::bignum_sqr_p521::bignum_sqr_p521;
        pub(crate) use aarch64::bignum_sub_p25519::bignum_sub_p25519;
        pub(crate) use aarch64::bignum_tomont_p256::bignum_tomont_p256;
        pub(crate) use aarch64::bignum_tomont_p384::bignum_tomont_p384;
        pub(crate) use aarch64::wide_mux::curve25519_x25519;
        pub(crate) use aarch64::wide_mux::curve25519_x25519base;
        pub(crate) use aarch64::curve25519_avx_ifma::Curve25519AvxIfma;
        pub(crate) use aarch64::curve25519_ifma::Curve25519Ifma;
        pub(crate) use aarch64::wide_mux::edwards25519_decode;
        pub(crate) use aarch64::wide_mux::edwards25519_epadd;
        pub(crate) use aarch64::wide_mux::edwards25519_epdouble;
        pub(crate) use aarch64::wide_mux::edwards25519_pdouble;
        pub(crate) use aarch64::wide_mux::edwards25519_scalarmulbase;
        pub(crate) use generic::edwards25519_msm::edwards25519_msm;
        #[cfg(feature = "ml-dsa")]
        pub(crate) use aarch64::mldsa::{
            mldsa_ntt, mldsa_intt, mldsa_nttunpack, mldsa_pointwise, mldsa_pointwise_acc,
            mldsa_reduce, mldsa_caddq, mldsa_chknorm, mldsa_decompose_32, mldsa_decompose_88,
            mldsa_poly_use_hint_32, mldsa_poly_use_hint_88, mldsa_polyz_unpack_17,
            mldsa_polyz_unpack_19, mldsa_rej_uniform_vartime, mldsa_rej_uniform_eta2_vartime,
            mldsa_rej_uniform_eta4_vartime,
        };
        pub(crate) use aarch64::mlkem768_vg;
        pub(crate) use aarch64::p256_vg;
        pub(crate) use aarch64::pbkdf2_vg;
        pub(crate) use generic::hmac_vg;
        pub(crate) use aarch64::p384_vg;
        pub(crate) use aarch64::rsa_vg;
        pub(crate) use aarch64::mlkem::{
            mlkem_ntt,
            mlkem_intt,
            mlkem_mulcache_compute,
            mlkem_rej_uniform_vartime,
        };
        pub(crate) use aarch64::mlkem_basemul_k2::mlkem_basemul_k2;
        pub(crate) use aarch64::mlkem_basemul_k3::mlkem_basemul_k3;
        pub(crate) use aarch64::mlkem_basemul_k4::mlkem_basemul_k4;
        pub(crate) use aarch64::mlkem_reduce::mlkem_reduce;
        pub(crate) use aarch64::mlkem_tobytes::mlkem_tobytes;
        pub(crate) use aarch64::mlkem_tomont::mlkem_tomont;
        pub(crate) use aarch64::mont::{mont_mul, mont_sqr};
        pub(crate) use aarch64::ghash;
        pub(crate) use aarch64::p256_montjadd::p256_montjadd;
        pub(crate) use aarch64::p256_montjdouble::p256_montjdouble;
        pub(crate) use aarch64::wide_mux::p256_montjmixadd;
        pub(crate) use aarch64::wide_mux::p256_scalarmul;
        pub(crate) use aarch64::wide_mux::p256_scalarmulbase;
        pub(crate) use aarch64::p384_montjadd::p384_montjadd;
        pub(crate) use aarch64::wide_mux::p384_montjmixadd;
        pub(crate) use aarch64::p384_montjdouble::p384_montjdouble;
        pub(crate) use aarch64::wide_mux::p384_montjscalarmul;
        pub(crate) use aarch64::wide_mux::p521_jadd;
        pub(crate) use aarch64::wide_mux::p521_jdouble;
        pub(crate) use aarch64::wide_mux::p521_jmixadd;
        pub(crate) use aarch64::wide_mux::p521_jscalarmul;
        pub(crate) use aarch64::sha1::{sha1_compress_blocks, sha1_compress_padded};
        pub(crate) use aarch64::sha256::{sha256_compress_blocks, sha256_finish};
        #[cfg(feature = "slh-dsa")]
        pub(crate) use aarch64::sha256x8::sha256_finish_x8;
        pub(crate) use aarch64::sha3_keccak_f1600_mux::sha3_keccak_f1600;
        pub(crate) use aarch64::sha3_keccak4_f1600_mux::sha3_keccak4_f1600;
        pub(crate) use aarch64::sha3_keccak_nof4_f1600::sha3_keccak_nof4_f1600;
        pub(crate) use generic::keccak8::sha3_keccak_nof8_f1600;
        pub(crate) use aarch64::sha512::sha512_compress_blocks;

        pub(crate) use aarch64::chacha20;
        pub(crate) use aarch64::chacha20poly1305;
        pub(crate) use aarch64::mlkem::{mlkem_compress_d4, mlkem_compress_d5, mlkem_compress_d10, mlkem_compress_d11};
        pub(crate) use generic::mlkem::{mlkem_frombytes, mlkem_unpack};
    } else if #[cfg(rind_backend = "arm")] {
        pub(in crate::low) use arm::cpu::{enter_cpu_state, zero_bytes, ct_compare_bytes, ct_compare_16, leave_cpu_state};
        pub(crate) use arm::aes::{AesDecKey, AesKey};
        pub(crate) use arm::aes_cbc;
        pub(crate) use arm::aes_ctr;
        pub(crate) use arm::aesv8_armx::AesHwKey;
        pub(crate) use arm::cpu::{HaveCryptoExt, HaveNeon};
        #[cfg(test)]
        pub(crate) use arm::ct_qemu;
        pub(crate) use arm::ghash_armv4::NeonTable;
        pub(crate) use arm::ghashv8_armx::GhashTable;
        pub(crate) use arm::vpaes_armv7::NeonKey;
        pub(crate) use arm::chacha20;
        pub(crate) use arm::poly1305;
        pub(crate) use arm::curve25519::curve25519_x25519;
        pub(crate) use arm::mont::{mont_mul, mont_sqr};
        // SHA-1, SHA-256, and SHA-512 are aws-lc's assembly: SHA-1 and SHA-256
        // on the crypto extension where present, else NEON or scalar.
        pub(crate) use arm::keccak1600_armv4::{
            sha3_keccak4_f1600, sha3_keccak_f1600, sha3_keccak_nof4_f1600,
        };
        pub(crate) use generic::keccak8::sha3_keccak_nof8_f1600;
        pub(crate) use arm::sha_armv4::{
            sha1_compress_blocks, sha1_compress_padded, sha256_compress_blocks, sha256_finish,
            sha512_compress_blocks,
        };
        pub(crate) use generic::mlkem768_vg;
        pub(crate) use generic::p256_vg;
        pub(crate) use generic::p384_vg;
        pub(crate) use generic::pbkdf2_vg;
        pub(crate) use generic::hmac_vg;
        pub(crate) use generic::rsa_vg;
        #[cfg(feature = "slh-dsa")]
        pub(crate) use generic::sha256x8::sha256_finish_x8;
    } else if #[cfg(rind_backend = "portable")] {
        pub(in crate::low) use portable::cpu::{enter_cpu_state, zero_bytes, ct_compare_bytes, ct_compare_16, leave_cpu_state};
        pub(crate) use portable::aes::{AesDecKey, AesKey};
        pub(crate) use portable::aes_cbc;
        pub(crate) use portable::aes_ctr;
        pub(crate) use portable::chacha20;
        pub(crate) use portable::curve25519::curve25519_x25519;
        pub(crate) use generic::limbs::mont::{mont_mul, mont_sqr};
        pub(crate) use portable::keccak::{
            sha3_keccak4_f1600, sha3_keccak_f1600, sha3_keccak_nof4_f1600,
        };
        pub(crate) use generic::keccak8::sha3_keccak_nof8_f1600;
        pub(crate) use portable::sha::{
            sha1_compress_blocks, sha1_compress_padded, sha256_compress_blocks, sha256_finish,
            sha512_compress_blocks,
        };
        pub(crate) use generic::mlkem768_vg;
        pub(crate) use generic::p256_vg;
        pub(crate) use generic::p384_vg;
        pub(crate) use generic::pbkdf2_vg;
        pub(crate) use generic::hmac_vg;
        pub(crate) use generic::rsa_vg;
        #[cfg(feature = "slh-dsa")]
        pub(crate) use generic::sha256x8::sha256_finish_x8;
    } else {
        compile_error!("build.rs sets rind_backend");
    }
}
