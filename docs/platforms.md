# Platforms

rind has assembly for `aarch64`, `x86_64`, and 32-bit `arm` from ARMv7 on
except Cortex-M and Windows, and a portable Rust backend for every other
target. CI tests Linux (glibc and musl) and Windows on `x86_64` and `aarch64`, macOS on `aarch64`,
Windows on 32-bit `x86`, iOS in the simulator on `aarch64`, Android on `aarch64`,
`armv7`, ARMv5TE, `x86_64`, and 32-bit `x86`, all but the `x86` ones under qemu, and
Linux on `armv7`, big-endian `s390x`, and `riscv64gc` under qemu. CI builds for
iOS devices and the `x86_64` iOS simulator without running them. Builds for
`x86_64` macOS are untested.

- The `aarch64` assembly backend requires NEON, which every aarch64 target
  with `std` enables at compile time; a build without it uses the portable
  backend. Where the CPU has the crypto
  extension (`aes`, `pmull`, and `sha2`), as the Raspberry Pi 5 and most
  aarch64 servers and phones do, AES, GHASH, SHA1, and SHA256 run on its
  instructions. Without it, as on the Raspberry Pi 4, CM4, and Zero 2 W, they
  run [aws-lc]'s NEON and scalar assembly instead (see
  [ALGORITHMS.md](../ALGORITHMS.md)), `rind::cpu::has_aes_hardware()` is false, and
  rind-rustls and rind-dimpl prefer ChaCha20-Poly1305. Where the CPU has
  SVE2, as Armv9 cores from Neoverse N2 and Cortex-A710 on do,
  ChaCha20-Poly1305 runs [verified-garbage]'s SVE2 assembly; otherwise it
  selects between verified-garbage's NEON assembly and aws-lc's by
  [message length](../ALGORITHMS.md#symmetric-cryptography). Where the CPU has DIT, as Armv8.4 cores and
  Apple's do, secret-dependent code runs with data-independent timing, set
  and cleared in each call unless `rind::cpu::Dit::hold()` holds it across a
  batch of calls, as Arm
  [recommends](https://developer.arm.com/documentation/ka005181/1-0/). It
  runs without DIT wherever the OS doesn't report it: Rust's detection finds
  it only on Linux, Android, and Apple's platforms, not on Windows or the
  BSDs, and a hypervisor may hide it, as that of GitHub's Neoverse N2
  runners does.
- `x86_64` runs on every x86_64 CPU. It needs a target that enables SSE2,
  as every one with an OS does; `x86_64-unknown-none` and
  `x86_64-unknown-uefi` disable it and run the portable backend. Without `aes` and `pclmulqdq`, as on
  Core 2 and Nehalem, AES and GHASH run [aws-lc]'s SSSE3 assembly instead
  (see [ALGORITHMS.md](../ALGORITHMS.md)), `rind::cpu::has_aes_hardware()` is false,
  and rind-rustls and rind-dimpl prefer ChaCha20-Poly1305. Without `avx2`, as
  on Sandy Bridge, Ivy Bridge, and AMD's Bulldozer and Jaguar cores,
  ChaCha20-Poly1305 runs rind's copies of [aws-lc]'s SSE4.1 assembly,
  ChaCha20, SHA1, and SHA256 aws-lc's SSSE3 assembly, or for SHA its AVX
  assembly on Intel's cores,
  SHA-512 its scalar assembly on other vendors' cores,
  ML-KEM's and ML-DSA's arithmetic runs Rust ports of [mlkem-native]'s and
  [mldsa-native]'s portable C, but for ML-KEM-768's encapsulation, which runs
  [verified-garbage]'s assembly, and
  table lookups use SSE2 (see [ALGORITHMS.md](../ALGORITHMS.md)). Without `sse4.1`,
  as on the first Core 2s and Atoms and AMD's Bobcat, ChaCha20 and Poly1305
  run in separate passes.
  Without `ssse3` either, as on Intel's CPUs before Core 2, AMD's before
  Bobcat and Bulldozer, and QEMU's default `qemu64` model, AES runs rind's
  constant-time bitsliced Rust, GHASH a Rust port of [aws-lc]'s integer C, SHA1
  and SHA256 its integer assembly, and ChaCha20 [HACL\*]'s verified rounds.
  Without `adx`, as on Haswell, AMD's cores before Zen, and virtual CPUs
  that hide it, [s2n-bignum]'s `_alt` routines replace those that use it,
  P-384's `d·G`, for key generation and ECDSA signing, runs
  [verified-garbage]'s baseline routine and its ECDSA verification rind's own,
  and [aws-lc]'s Montgomery multiplication replaces its Karatsuba routines
  for RSA; with `avx2` there, as on Haswell, RSA-2048 signing runs aws-lc's
  RSAZ exponentiation. Ed25519 verification's multiplication runs the generic Straus loop over
  [s2n-bignum]'s proven point routines on every x86_64 CPU without AVX-512 IFMA. With `avx2` but without `sha`, as on
  Intel's cores before Ice Lake and AMD's before Zen, SLH-DSA's SHA-2
  parameter sets hash eight SHA-256 inputs at once with a port of the
  SPHINCS+ team's AVX2 code. With `avxifma` but without `avx512ifma`, as on
  Arrow Lake, X25519 and Ed25519 verification with a public key loaded from
  its bytes run [verified-garbage]'s AVX-512 IFMA routines re-encoded for it. With `avx512ifma`, as on Ice Lake,
  Sapphire Rapids, and AMD's Zen 4 and 5, ChaCha20-Poly1305 runs
  [verified-garbage]'s assembly at the
  [lengths selected by the dispatcher](../ALGORITHMS.md#symmetric-cryptography).
  RSA signing and the public operation with e = 65537 run
  [verified-garbage]'s routines at 2048, 3072 and 4096 bits.
  Signing falls back to the 24-word power routines for 2945- to 3008-bit
  keys and 32-word Karatsuba for 3969- to 4032-bit keys.
  For RSA-2048 CRT, Zen 5 model
  44h uses the kernel for two 512-bit multipliers. It was 21% slower on
  both core types of [mobile model 24h](../quest/m5/speed/zen5-mobile-512.md),
  so the exception is limited to 44h. On AMD's Zen 5,
  AES-GCM seals and opens of 9 KB or more run [verified-garbage]'s AVX-512
  assembly, which is slower on Intel's cores and for shorter messages. With
  `avx512fp16` and `avx512vl`, HMAC-SHA384 and HMAC-SHA512 key setup runs
  [verified-garbage]'s routine, as on Intel's cores since Sapphire Rapids.
  Intel's cores from Skylake-SP to Tiger Lake lower their clock while
  512-bit registers are in use. rind still runs a 512-bit kernel there
  wherever the core has the features it needs, without having measured
  whether that slows other work sharing the core.
- Little-endian 32-bit `arm` from ARMv7 on, in the A and R profiles and ELF
  objects (tested on `armv7-unknown-linux-gnueabihf` and
  `armv7-linux-androideabi`), runs portable Rust instead, mostly from
  [libcrux] (see [ALGORITHMS.md](../ALGORITHMS.md)), and needs no CPU features. RSA's
  Montgomery multiplication runs [aws-lc]'s assembly, with NEON where the CPU
  has it. Where
  the CPU has the ARMv8 crypto extension, as most 32-bit Android devices do,
  AES, GHASH, SHA1, and SHA256 run [aws-lc]'s assembly for it instead, and
  without it AES and GHASH run aws-lc's NEON assembly where the CPU has NEON.
  Without it, `rind::cpu::has_aes_hardware()` is false, and rind-rustls and
  rind-dimpl prefer ChaCha20-Poly1305, which is faster there: ChaCha20 runs
  aws-lc's assembly, and so does Poly1305 where the CPU has NEON. SHA-384,
  SHA-512, and SHA-512/256 always run aws-lc's assembly, with NEON where the
  CPU has it, as do SHA-1 and SHA-256 without the crypto extension, and with
  NEON, X25519's shared secret runs [BoringSSL]'s assembly. SHA-3's, ML-KEM's,
  and ML-DSA's Keccak-f runs [OpenSSL]'s assembly, on NEON where the CPU has it.
  That assembly, the constant-time compares' included, is A32 on every
  target, though `armv7-linux-androideabi` and targets such as
  `thumbv7neon-unknown-linux-gnueabihf` build Rust as Thumb-2, so the
  compares' proofs (see
  [proofs/README.md](../proofs/README.md)), which hold for a caller in either
  instruction set, cover every target.

- An RSA public key encodes its PKCS#1 DER on first use, into a `WaitOnce`,
  on Unix and Windows targets with `std` and compare-and-swap: a use racing
  another thread's encoding spins until it is done, rind's one wait. On
  bare-metal targets, ESP-IDF, QNX and the other real-time OSes, it encodes
  it at load.
- Builds with `-Z cf-protection=branch` or `-Z branch-protection=bti`, both
  unstable, are unsupported: rind calls aws-lc's x86_64 and aarch64 routines
  through function pointers, and their text, as rind imports it, holds no
  `endbr64` or `bti` landing pad. `admin/import-aws-lc` should keep aws-lc's
  markers once either flag stabilizes.

- Every other architecture, big-endian `aarch64` and `arm`, whose assembly
  assumes little-endian, `arm` before ARMv7, which rind's ARMv7 assembly
  does not run on, every Cortex-M (`thumbv6m`, `thumbv7m`, `thumbv7em`, and
  `thumbv8m.*`), which has no A32 instruction set, and 32-bit `arm` for
  Windows and Apple's platforms, whose objects are not ELF, run the portable
  backend: what 32-bit `arm` runs without
  NEON and the crypto extension, with portable Rust in place of the assembly
  `arm` always runs (see [ALGORITHMS.md](../ALGORITHMS.md)). It needs no CPU
  features, `rind::cpu::has_aes_hardware()` is false, and rind-rustls and
  rind-dimpl prefer ChaCha20-Poly1305. Stable Rust shows a build script an
  ARM target's version only in its triple, so `arm-unknown-linux-gnueabihf`
  runs the portable backend even when built for a newer core. CI tests it on
  32-bit `x86` (`i686`, on Windows and Android), and under qemu on big-endian
  `s390x`, on `riscv64gc` (scalar only: rind uses neither the vector nor the
  scalar crypto extensions), on `arm-linux-androideabi`, which Rust builds for
  ARMv5TE, and on `x86_64`, where `--cfg rind_portable` forces it. ctgrind
  checks the release builds for `i686`, `s390x`, `riscv64gc`, and hard-float
  ARMv6, and `admin/ct-qemu` traces the release build for `loongarch64`, which
  valgrind has no port for, under qemu ([TESTING.md](../TESTING.md#tiers)).
  32-bit and 64-bit PowerPC are built and scanned for variable-time
  instructions (`admin/ct-vartime`), but no job runs rind's tests or ctgrind
  there.
  The nightly check also compiles the
  library for `wasm32-wasip2` and `wasm32-unknown-unknown` (its `cross`
  task), and every published adapter for both, with rind-rustls's and
  rind-ring's tests for each (`wasm`); `CHECK_MODULES='cross wasm' just ci`
  does so over a branch's diff. `wasm32-unknown-unknown` enables `getrandom/wasm_js`
  for JavaScript randomness, as rind-ring's `wasm32_unknown_unknown_js` does
  for a ring caller; the WASI target uses its system random source. There the
  adapters' upstreams need what they need with any backend, which
  [admin/wasm-fixture](../admin/wasm-fixture/Cargo.toml) adds: rustls's clock
  (`rustls-pki-types/web`) and the random sources of jsonwebtoken and str0m.
  The nightly `build.yml` runs rind's vector tests and rind-rustls's and
  rind-ring's tests on `wasm32-wasip2` under wasmtime (`just wasm`), without
  the differential tests, since aws-lc does not build for wasm; Ed25519's CCTV
  vectors and the expanded ML-DSA wipe check run against data recorded from
  aws-lc instead, and the adapters' handshakes run rind against itself. It
  runs rind-rustls's and rind-ring's tests again on `wasm32-unknown-unknown`
  in Node, under wasm-bindgen's test runner, where rind takes its random
  source and rustls its clock from JavaScript; rind's own tests read their
  vectors from files, which that target cannot open. Constant time is unchecked on
  wasm: ctgrind and the trace checks inspect native code, and a wasm engine
  compiles rind again, so its JIT may turn a select into a branch.
  RSA and the NIST curves run on 64-bit limbs on 64-bit targets and on
  `wasm32` built with `-C target-feature=+wide-arithmetic` (stable from Rust
  1.101), whose 128-bit products take one or two multiply instructions, and
  on 32-bit limbs elsewhere, where a 128-bit product would be a library call.

A backend requires only what its target enables at compile time, so rind runs
on every CPU its target does; every other feature only picks a faster path.
On x86_64 and aarch64, a release build for a CPU with a feature, such as one
with `-C target-cpu=icelake-server`, links no code for the CPUs without it,
so it is smaller: a rustls client over rind-rustls drops from 5.4 MB to
4.5 MB there.

rind is `no_std` with `alloc`, so a target without `std` builds it, given a
global allocator. CI builds it for `x86_64-unknown-none`,
`aarch64-unknown-none`, `armv7a-none-eabi`, `thumbv6m-none-eabi` (the
Cortex-M0, M0+, and M1), and `riscv32imc-unknown-none-elf`, and runs it on
none of them. Where the target has compare-and-swap, rind-ring builds there as
ring does, rind-rustls with its `std` feature off as rustls does, and
rind-aws-lc-rs as it is, though aws-lc-rs needs `std`; CI builds all three
for `x86_64-unknown-none`. Without an OS:

- rind draws random bytes from [getrandom], which has no source there until
  the caller supplies one through its custom backend, as the README's
  [Supplying randomness](../README.md#supplying-randomness) shows. Pass the cfg
  through `RUSTFLAGS` or the target's `rustflags` in `.cargo/config.toml`
  rather than `cargo rustc`, so it reaches every crate.
- A target with no 32-bit compare-and-swap, such as `thumbv6m` and 32-bit
  RISC-V with the M extension but without A, builds rind, as CI builds it for
  `thumbv6m-none-eabi` and `riscv32imc-unknown-none-elf`. rind-ring,
  rind-rustls, and rind-aws-lc-rs need compare-and-swap, so do not build
  there. A key there keeps nothing
  between uses, so each is as slow as a fresh key's first: an ECDSA verifying
  key computes its point's multiples again at every verification, an ML-DSA
  one expands its matrix again, and an ECDSA signing key derives its public
  key at each import and each PKCS#8 export, twice for an import that carries
  a public point, once to check it and once for the key pair, which keeps the
  derived point, so reading it or exporting SEC1 costs nothing more.
- The x86_64 backend, which a target needs SSE2 for (`x86_64-unknown-none`
  runs the portable one), reads `cpuid` and XCR0 itself, as `std` does, so it
  takes a vector path only where the CPU has it and XCR0 says its registers
  are saved. It detects once, at its first call, for every core and every
  later call. So without a kernel, before that call the firmware must enable
  every vector state the target enables at compile time, and the state XCR0
  then enables must stay enabled; every core that runs rind must report the
  same features and XCR0; and the code that switches contexts must save
  every state XCR0 enables (or, where the target leaves AVX off, XCR0's AVX
  bit can stay clear throughout).
- aarch64 cannot ask without an OS, so it runs what the target enables at
  compile time: `-C target-feature=+aes,+sha2` turns on its crypto extension
  paths, `+sha3` those that use the SHA3 extension, such as SHA-512's and
  four-way Keccak-f1600's (fewer states run on it only on Apple's cores, so
  not here), and `+sve2`
  the SVE2 ChaCha20-Poly1305. 32-bit `arm` asks only Linux and Android, so
  elsewhere it runs the code for a core with neither NEON nor the crypto
  extension, whatever the target enables.
- curve25519-dalek, which the portable backend runs X25519 and Ed25519 on,
  compiles its AVX2 backend on every x86_64 target, which LLVM fails to do
  where SSE is off, as on `x86_64-unknown-none` and `x86_64-unknown-uefi`
  ([curve25519-dalek#601]): build with
  `--cfg curve25519_dalek_backend="serial"` there, as UPSTREAM.md's
  "curve25519-dalek cannot compile without SSE" says.
- The aarch64 and `arm` assembly makes unaligned loads and stores and runs
  vector instructions, so it needs what an OS sets up for its code: the MMU
  on, buffers in Normal memory, alignment checking off (SCTLR.A clear), and
  Advanced SIMD, and SVE in a `+sve2` build, untrapped at every exception
  level that runs rind. The `*-none` targets
  build Rust with `strict-align` for code that runs before that.
- `RIND_CPU_DISABLE_*` does nothing, and `rind::cpu::Dit::hold()` holds
  nothing, since there are no threads to count guards per: on aarch64 each
  call sets DIT itself where the target enables `+dit`.

rind's secret-dependent code divides no secret and does no floating-point
arithmetic on any architecture, as `admin/ct-vartime` checks, but it multiplies
secrets, so it runs in constant time only where the integer multiplier does.
rind has no masked multiply for the cores whose multiplier finishes early for
some operands, so it is not constant-time on them. The one exception built is
the portable backend's 26-bit Poly1305 (`low::generic::poly1305_32`), which
builds each product from 16-bit halves where build.rs sets `rind_mul16`:
plain 32-bit `mul`s on `thumbv6m` and `thumbv8m.base`, which have no `umull`,
and `thumbv7m`, whose Cortex-M3 ends it early, and the same `mul`s with bit 31
set on ARMv4T and ARMv5TE (`rind_mul16_top`), which misses every
early-out row of [XScale] Table 10-6 and the ARM7TDMI's. `admin/ct-vartime`
scans that code on `thumbv6m` and ARMv5TE. On those cores only
ChaCha20-Poly1305 sealed in pieces (`aead::Sealer`) runs it: one-shot Poly1305
runs HACL*'s until a board times this one faster there, so the cores below keep
their exposure:

- `aarch64`: Arm's Cortex-A53 (Raspberry Pi 3 and Zero 2 W), whose 64-bit
  multiply takes a cycle longer when both operands exceed 32 bits, as measured
  on a Raspberry Pi 3 ([Gu and Shacham] 2.1). Arm's A53 manual documents no
  such variation. The same likely holds for `umull` and `smull` on 32-bit
  `arm` built for an A53, which no one has measured.
- 32-bit `powerpc`: the 603e, 604e, 750 (G3), 7400 and 7410 (G4), 7441
  through 7457 (G4), and e300c1, each of whose `mullw`, `mulhw`, and `mulhwu`
  take fewer cycles when the top bits of an operand are all zeros or all ones
  ([MPC603EUM] Table 6-4, [MPC604EUM] 6.7, [MPC750UM] Table 6-6,
  [MPC7410UM] Table 6-6, [MPC7450UM] Table 6-5, [e300coreRM] Table 7-4). The
  e300c2 through c4, e500v1 and v2, and e500mc multiply in fixed time
  ([e300coreRM] Table 7-4, [E500CORERM] Table 4-6, [E500MCRM] Table 10-2).
- 64-bit `powerpc64`: NXP's e6500, whose 64-bit `mulld` and `mulhd` take 4 to
  7 cycles by the width of their operands ([E6500RM] Table 10-2). Its
  predecessor the e5500 likely does too, but its manual is not public.
  POWER8 and POWER9, the only cores `powerpc64le` runs on that rind has
  documents for, list one multiply latency ([POWER8 UM] Table 10-16, [POWER9 UM]
  Table A-1). Neither the PowerPC 970 (G5) nor POWER10 has a public multiply
  timing rind could check.
- `riscv64gc`: T-Head's C906 (Allwinner D1, Sophgo CV1800B), whose open RTL
  iterates a 64-bit `mul` or `mulh` when an operand's high half is significant
  ([openc906] `aq_iu_mul.v`), and Rocket cores built with `mulEarlyOut`, as
  rocket-chip's big and huge core configurations are ([rocket-chip]). A core
  with the Zkt extension, which the RVA22 and RVA23 profiles require, such as
  SpacemiT's X60, guarantees its multiplies' timing ([Zkt]), and SiFive's U54
  and U74 and T-Head's C910 and C920 document a fixed latency.
- `s390x`: IBM publishes no instruction timing for IBM Z, so rind cannot say.
- 32-bit RISC-V without the M extension: rind refuses to build there
  (a `compile_error!`). Every multiply LLVM does not turn into shifts would
  call `__mulsi3` or `__muldi3`, which loop until no bit of one operand is
  left, and X25519, Ed25519, the NIST curves, RSA, ML-KEM, ML-DSA, GHASH, and
  HACL*'s Poly1305 all multiply secrets. A core with Zmmul but not M is
  refused too, since stable `cfg(target_feature)` cannot see Zmmul
  (UPSTREAM.md, "Build scripts cannot see Zmmul or ARMv4T and ARMv5TE").
- `thumbv6m`: Arm's Cortex-M0, M0+, and M1 take the same time for every `muls`,
  however many cycles the chip's multiplier was built with, and
  `__aeabi_lmul`, which multiplies to 64 bits with them, holds no branch, as
  `admin/ct-vartime` checks. It reads every other compiler routine rind's
  code calls there too, but the memory ones, whose `memcmp` stops at the first
  difference: it does not see a secret compared with `==`. ARMv6-M has no count-leading-zeros instruction, so
  `leading_zeros` and `ilog2` call `__clzsi2`, which branches on its operand:
  the scan fails on each call from rind's code unless `admin/ct-vartime.toml`
  lists its operand as public. RSA's bit lengths and trailing zero counts
  of secret words (`low::generic::bignum`, and `PosInt::reduce_even` on
  this backend) call neither: a bit length is a binary search of masked
  selects, and a trailing zero count a population count, which LLVM
  expands there without a routine. A 64-bit shift by a count that is not a constant calls
  `__aeabi_llsl` or `__aeabi_llsr`, which branch on the count, whether it is
  zero or 32 or more, and, as the scan proves, never on the value shifted.
  Every count rind passes them is public: a loop's position in a secret, such
  as a window's bit in a scalar or a byte's in a word, a length, or a bit of
  a public exponent; the one taken from a secret, `PosInt::reduce_even`'s,
  is a prime's length, which RSA reveals. Nothing checks that of new code.
  ARMv6-M has no conditional move either, so LLVM may lower a select on a
  secret to a branch. Two checks of `thumbv6m-none-eabi`'s release build found
  no select compiled so:
  - Nightly, `admin/ct-vartime` proves that rind's ciphers, hashes, and
    arithmetic (`KERNELS` there) branch on no argument and no value they load,
    but for the lengths, counts, and other public values
    `admin/ct-vartime.toml` lists. They are AES with its key expansion and key
    wrap, GHASH, ChaCha20, Poly1305, SHA-1, SHA-2, and SHA-3; the arithmetic
    of RSA and the NIST curves, with their scalar multiplications and table
    lookups; curve25519-dalek, for X25519 and Ed25519; and ML-KEM's and
    ML-DSA's polynomial arithmetic, with ML-KEM's re-encryption, comparison,
    and implicit rejection. It takes that list on trust, and reads no address.
  - Once, on this target's first build in December 2026, [an
    emulator](https://github.com/kixel-ai/rind/issues/2647) that tracks which
    bits derive from a secret ran rind's ciphers, AEADs, digests, MACs, key
    derivations, key agreements, KEMs, HPKE, and signing, with the keys they
    load or generate, on a few inputs each, watching every branch, jump, and
    address. It left out nine of SLH-DSA's twelve parameter sets, HKDF with
    SHA-1, AEAD messages sealed in pieces, and RSA key generation above 2048
    bits. Each branch it found to depend on a secret was on a value rind
    declassifies for ctgrind too, such as which candidates ML-DSA rejects, but
    for one: RSA key generation branches, on every target, on the leading zero
    bytes of the random base it tests a candidate prime with.

  Nothing repeats the second, so a change to code only it reached may add
  such a branch unseen: RSA's integers (`PosInt`), CRT, and padding checks,
  ML-DSA's signing loop, ML-KEM's noise sampling, Argon2id, and the rest of
  `rind::mid` and `rind::high`. Neither covers another compiler, `opt-level`,
  or LTO setting, nor 32-bit RISC-V, which has no conditional move either and
  is checked only in the 26-bit Poly1305
  ([rind#2648](https://github.com/kixel-ai/rind/issues/2648)).
- `thumbv7m`: Arm's Cortex-M3, whose `umull` and `smull` take 3 to 5 cycles
  and `umlal` and `smlal` 4 to 7, ending early by the size of their operands
  (Arm DDI 0337, "Cortex-M3 instructions"; [BearSSL ctmul]). Every algorithm
  that multiplies secrets to 64 bits, such as X25519, Ed25519, the NIST curves,
  RSA, ML-DSA, and one-shot Poly1305, runs them on secrets; the 26-bit Poly1305
  above is the one exception.
- `thumbv8m.base`: Arm's Cortex-M23, which has no `umull`, so the same
  algorithms call `__aeabi_lmul`, whose timing nothing documents. Nothing scans
  this target's build: the checks of `thumbv6m`'s, for that routine's branches
  and for a select compiled to a branch, do not cover it.
- `thumbv7em` and `thumbv8m.main`: Arm lists one cycle for every multiply of
  the Cortex-M4 (Arm DDI 0439, "Cortex-M4 instructions"), and rind takes the
  other cores of these targets, such as the Cortex-M7 and M33, to multiply in
  fixed time too, without having found Arm's timing for them. rind runs no
  constant-time check on either target.
- Xtensa: Cadence and Espressif publish no instruction timing for the
  ESP32-S3's LX7, so rind cannot say whether its `mull` and `muluh` take the
  same time for every operand. The 26-bit Poly1305 runs there on them, and
  `admin/esp32s3-poly1305` checks that it calls no multiply or division
  routine and branches on no secret, as LLVM's add of two `u64`s there
  would, on its carry.
- 32-bit `arm` before ARMv7: Intel's XScale (ARMv5TE), whose `mul`, `umull`,
  and `smull` terminate early by the top bits of their second operand
  ([XScale] Table 10-6), and ARMv4T's ARM7TDMI and ARM9TDMI ([BearSSL ctmul]).
  ARMv6's ARM1176 does not terminate early ([ARM1176 TRM] Table 3-46), nor does
  the ARM926EJ-S.
- `x86_64` and 32-bit `x86`: VIA's Nano 2000 series ([BearSSL ctmul]). Intel
  lists `mul` and `imul` as data-independent-time ([Intel DOIT]).

On 32-bit `powerpc`, rind's Curve25519 also branches on secrets whatever the
core, in compiled code that is not rind's: LLVM compiles curve25519-dalek
5.1.0's table lookup (`LookupTable::select`, `window.rs`), through subtle
2.6.1's `u16::ct_eq`, to a compare and branch on the secret window, since the
target has no conditional move. That lookup runs in every Edwards multiplication,
fixed-base and variable-base: Ed25519 key derivation and signing and X25519
public-key derivation.
Unoptimized builds of curve25519-dalek, wherever armv7 or the portable backend
runs it, also branch in X25519's ladder, on each scalar bit's test against
`Option`'s niche, which `opt-level = 3` folds away. Your workspace must set
that itself: see [Debug builds](#debug-builds).
rind's own portable code compiles without a secret branch on `riscv64gc` and
`s390x`, as ctgrind checked under qemu in release and debug builds, and
`ctgrind.yml`'s `portable-targets` job checks it weekly on both in release
builds. ctgrind found none in rind's own code on 32-bit `powerpc` either, but
rind no longer runs it there, so a newer rind or compiler may add one. That
check held only from Rust 1.95 on PowerPC, whose inline assembly
rind's value barrier needs: before it, the barrier is `core::hint::black_box`,
which LLVM honors only as a hint.

Intel guarantees the timing of the instructions it lists as data-independent
([Intel DOIT]) only on two conditions:

- On processors that enumerate DOITM, those from Ice Lake and Gracemont on
  with current microcode, only while the operating system sets it in
  `IA32_UARCH_MISC_CTL`, which user code cannot. A processor that does not
  enumerate it with current microcode behaves as if it were set, and an SGX
  enclave on one that does runs with it set whatever the OS does
  ([Intel DOITM]). Linux does not set it, as of 7.4, nor does KVM pass it to
  guests, and rind knows of no other kernel that does. Intel's list leaves out
  the `VSHA512` instructions (`VSHA512RNDS2`, `VSHA512MSG1`, and
  `VSHA512MSG2`). SHA-384 and SHA-512 do not run them, including on Arrow Lake
  and Lunar Lake: they take OpenSSL's AVX2 routine on every CPU with AVX2, BMI1, BMI2, POPCNT, and SSSE3,
  and `admin/ct-vartime` refuses `vsha512*`. Should Intel add them to its
  list, the SHA512-extension routine is worth importing again.
- On Intel processors that do not report `MCDT_NO`, such as its Core processors
  from Skylake to Alder Lake, only while MXCSR holds `0x1FBF`: otherwise some
  vector integer multiplies, such as `vpmuludq` and `vpmullw`, may take a cycle
  longer for some values ([Intel MCDT]), and SGX enclaves are no exception.
  rind loads `0x1FBF` around its x86_64 ML-KEM, ML-DSA, RSA exponentiation
  with AVX2 or AVX-512, verified-garbage's AVX2 and AVX-512 IFMA Poly1305
  updates (`aead::Sealer`), its AVX2 P-384 public key derivation and ECDSA
  verification,
  and around every call on 32-bit `x86`, whose compiled arithmetic may use
  them anywhere, then
  restores the caller's MXCSR. On the x86_64 backend, `admin/ct-vartime`
  checks that nothing rind exports reaches one unless the mitigation is held
  on every path to it: in a function that enters it, it follows the control
  flow from the function's start, so a multiply before the mitigation is
  entered or after it ends still fails. On
  32-bit `x86` and the portable backend, coverage rests on every call's
  `Entry`, which the scan does not check. aws-lc and BoringSSL do not
  mitigate this.

[docs/compatibility.md](compatibility.md) lists the features of each Intel CPU
family since 2004, and of some AMD cores.

## Debug builds

Debug builds of three dependencies branch on secrets:

- curve25519-dalek and subtle, which X25519 and Ed25519 run on `armv7` and the
  portable backend;
- base64ct, which adapters such as rind-rcgen and rind-object-store decode PEM
  private keys with, on every target.

Cargo reads profiles only from the workspace being built, so rind's own
overrides do not reach yours. If a debug build handles real keys, add these to
your workspace's root `Cargo.toml`, leaving out any Cargo warns that your
build does not use:

```toml
[profile.dev.package.curve25519-dalek]
debug-assertions = false
overflow-checks = false
opt-level = 3

[profile.dev.package.subtle]
debug-assertions = false

[profile.dev.package.base64ct]
overflow-checks = false
```

A custom profile that lowers `opt-level` or turns on either check needs the
same. The default release profile needs none of them. They do not fix 32-bit
`powerpc`, where curve25519-dalek branches on secrets in every build, as
described above.

[s2n-bignum]: https://github.com/awslabs/s2n-bignum
[getrandom]: https://docs.rs/getrandom
[curve25519-dalek#601]: https://github.com/dalek-cryptography/curve25519-dalek/issues/601
[curve25519-dalek]: https://github.com/dalek-cryptography/curve25519-dalek
[HACL\*]: https://github.com/hacl-star/hacl-star
[mlkem-native]: https://github.com/pq-code-package/mlkem-native
[verified-garbage]: https://github.com/pyca/verified-garbage
[mldsa-native]: https://github.com/pq-code-package/mldsa-native
[libcrux]: https://github.com/cryspen/libcrux
[aws-lc]: https://github.com/aws/aws-lc
[BoringSSL]: https://boringssl.googlesource.com/boringssl
[OpenSSL]: https://github.com/openssl/openssl
[MPC603EUM]: https://www.nxp.com/docs/en/reference-manual/MPC603EUM.pdf
[MPC604EUM]: https://www.nxp.com/docs/en/reference-manual/MPC604EUM.pdf
[MPC750UM]: https://www.nxp.com/docs/en/reference-manual/MPC750UM.pdf
[MPC7410UM]: https://www.nxp.com/docs/en/reference-manual/MPC7410UM.pdf
[MPC7450UM]: https://www.nxp.com/docs/en/reference-manual/MPC7450UM.pdf
[e300coreRM]: https://www.nxp.com/docs/en/reference-manual/e300coreRM.pdf
[E500CORERM]: https://www.nxp.com/docs/en/reference-manual/E500CORERM.pdf
[E500MCRM]: https://www.nxp.com/docs/en/reference-manual/E500MCRM.pdf
[E6500RM]: https://www.nxp.com/docs/en/reference-manual/E6500RM.pdf
[POWER8 UM]: https://www.setphaserstostun.org/power8/POWER8_UM_v1.3_16MAR2016_pub.pdf
[POWER9 UM]: https://wiki.raptorcs.com/w/images/c/ce/POWER9_um_OpenPOWER_v21_10OCT2019_pub.pdf
[openc906]: https://github.com/T-head-Semi/openc906/blob/main/C906_RTL_FACTORY/gen_rtl/iu/rtl/aq_iu_mul.v
[rocket-chip]: https://github.com/chipsalliance/rocket-chip/blob/master/src/main/scala/rocket/Configs.scala
[Zkt]: https://docs.riscv.org/reference/isa/v20240411/unpriv/scalar-crypto.html
[XScale]: https://download.intel.com/design/intelxscale/27347302.pdf
[ARM1176 TRM]: https://developer.arm.com/documentation/ddi0301/h
[BearSSL ctmul]: https://www.bearssl.org/ctmul.html
[Gu and Shacham]: https://arxiv.org/abs/2311.14246
[Intel DOIT]: https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/resources/data-operand-independent-timing-instructions.html
[Intel DOITM]: https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/data-operand-independent-timing-isa-guidance.html
[Intel MCDT]: https://www.intel.com/content/www/us/en/developer/articles/technical/software-security-guidance/best-practices/mxcsr-configuration-dependent-timing.html
