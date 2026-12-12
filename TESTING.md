# Testing

What checks each primitive rind exports, on each backend and CPU tier it runs on.
[CONTRIBUTING.md](CONTRIBUTING.md#building-and-testing) says how to run the tests,
and [ALGORITHMS.md](ALGORITHMS.md) whose code each tier runs.

A primitive is checked five ways:

- **Vectors**: published known-answer tests, from [Wycheproof] (each file's
  name below, in `thirdparty/vectors/wycheproof/testvectors_v1/`), NIST's CAVP
  (`thirdparty/vectors/cavp/`) and [ACVP](thirdparty/acvp/README.md) samples, the RFCs, [CCTV], and the [aws-lc and BoringSSL
  files](thirdparty/vectors/README.md), run by `cargo nextest run`. Each
  Wycheproof loader fails on a file that does not hold its `numberOfTests`,
  and each reader outside `rind`'s unit tests also fails unless every one of
  them ran or was skipped for a stated reason, sampled-out tests included.
- **Fuzz target**: a `fuzz/fuzzer/` target that compares rind with aws-lc-rs
  and with the row's independent oracle on fuzzed input, and fails on any
  disagreement. aws-lc-rs decides what to accept, and the oracle checks the
  values both accept; where the standard fixes a verdict, as for a tag,
  padding, or a key's encoding, the oracle must reach the same one. Where
  aws-lc-rs lacks the algorithm, the target compares rind with the oracle
  alone. `fuzz.yml` runs each weekly, then
  replays its corpus on every tier and fuzzes it again against the portable
  backend.
- **Differential test**: a test in one of `rind/tests/crosschecks_*.rs`, a
  binary per family of primitives, that compares rind with aws-lc-rs and with its **independent oracle**, a Rust implementation
  that shares no code with the path rind runs on that tier, run by
  `cargo nextest run`. aws-lc-rs runs some of the same code rind does, such as
  s2n-bignum's, mlkem-native's, and aws-lc's own assembly, so on those paths
  it checks only rind's glue around the routine, and the oracle checks the
  routine. A protocol's oracle implements the protocol; the rows it builds
  on check its primitives.
- **Constant time**: a test that marks the secrets. `admin/ctgrind` runs the
  unit tests under valgrind, which fails when a branch or address depends on a
  marked byte; the mid layer marks each key it builds, so every unit test that
  builds one is checked. `admin/ct-sde` and `admin/ct-qemu` compare the traces
  of `ct_sde_...` and `ct_qemu_...` tests for two secrets, for the code
  valgrind cannot run. `admin/ct-binsec` has [BINSEC] explore the region of
  each `ct_binsec_...` test symbolically, for every value of its secrets at
  once, on x86_64, aarch64, and the portable backend, but not on armv7,
  which stays with ctgrind and `admin/ct-qemu` since BINSEC decodes none of
  its NEON table lookups or crypto extension; it denies the CPU features
  whose instructions BINSEC cannot decode, AES-NI, VAES, and AVX-512 on
  x86_64, and the crypto extension, SHA-3, SVE2, and DIT on aarch64, so those
  paths stay with the other three, and gives it the effect of the few others
  rind and glibc run, such as aarch64's `tbl`.
  Each harness fixes its public inputs, so it checks the paths those values
  take, except that ChaCha20 and ChaCha20-Poly1305 take every message
  length up to a block and a partial one; and BINSEC's lifter
  merges a branch whose two sides are empty, so it misses a secret branch of
  that shape ([arXiv 2501.04183]).
  Of the variable-time instructions, only BINSEC sees any, divisions;
  `admin/ct-vartime` scans the release builds for all of them. Where a cell
  cites s2n-bignum's `_SAFE` theorems, they prove the routines they cover
  constant time for every input, including variable-time instructions, and
  `admin/prove bytes` checks that rind runs the code they are about.
- **Zeroing**: a `rind/tests/zeroing.rs` test that drops each value owning
  the primitive's secrets and fails on any of its
  bytes left nonzero. It runs on every tier, native runner, and Windows.
  `rind/tests/heap_scratch.rs` checks the heap blocks each private-key
  operation frees: it runs each under two keys with the same public inputs
  and fails on a freed block whose bytes differ between them, since those
  vary with the key, and fails on any nonzero block key generation frees.
  A randomized protocol step that frees public values its randomness
  reached, such as a VOPRF proof's terms, fails instead on a freed block
  holding one of the step's secrets, such as its key or output, in either
  byte order. Refused inputs, such as a forged ciphertext or a corrupt key,
  run through the same checks.
  It runs wherever the zeroing tests do, RSA key generation only in the
  nightly native, portable, and wasm runs. wasm generates RSA-2048 keys only,
  so `just portable` also generates every size on the 32-bit limbs wasm uses.
  Its canaries report a planted leak without panicking, so they run on wasm,
  where a test cannot catch a panic.

Separately, `low::guard_pages` checks buffer bounds. It runs each kernel
that takes a caller's slice (AES-GCM, ChaCha20-Poly1305, AES-CTR, AES-CBC,
ChaCha20, the digests and their block functions, HMAC, the constant-time
compare, and `zero_bytes`) with each slice against a `PROT_NONE` page, before and after,
at every length up to 1100 bytes and, for the AEADs, 2000 to 2600 around
AES-GCM's 512-bit kernel, so an access outside it faults. Valgrind
cannot decode the fastest tiers and AddressSanitizer does not instrument
assembly, so this is the only bounds check on them. It is an ordinary unit
test on Unix, so it runs wherever the [tier table](#tiers) runs the tests;
`planted_over_read_faults` shows a read one byte past either end kills a
forked child.

`admin/ctgrind` leaves out `tests/it/wycheproof.rs`. Valgrind's constant-time
check follows the path, not the values: a constant-time path branches only on
public lengths and parameters, so memcheck flags a secret branch on any input
that takes the path, and the marked unit tests take those paths with valid and
refused input, ACVP's sets and Wycheproof's ECDH, ML-KEM, HPKE, and ML-DSA
vectors among them. Built with the hooks, the suite's only memcheck errors, on
x86_64 and the portable backend, were its own comparisons of secret outputs.
Without them, valgrind checks only memory. AddressSanitizer runs the
Wycheproof vectors through the x86_64 and aarch64 backends' Rust code; on the
portable and armv7 backends nothing checks memory under them, but their
unsafe code and assembly take only lengths and limb counts, which memcheck
checks under the marked unit tests: `low::guard_pages`'s lengths for the
kernels that take a caller's slice, and the Montgomery routines' width sweeps,
odd and multiple-of-eight limb counts among them, for the RSA arithmetic.

`admin/testing`, in `just ci`, fails when an export, fuzz target, differential
test, constant-time test, zeroing test, vector file, or CCTV/imported-vector test is missing
from the [primitives table](#primitives), when the table names one the code lacks,
or when a row names no independent oracle or a crate rind does not depend on for its tests.

## Tiers

The tests run the vectors and the differential tests together, so each
tier's row says where all of them run, which fuzz targets reach it, and which
constant-time checks. A primitive's cell on a tier is its row in the
[primitives table](#primitives) narrowed to what the tier's row runs. A
"denied" tier is the runner's CPU with `RIND_CPU_DISABLE_*` hiding features,
as `build.yml`, `ctgrind.yml`, and `sh/fuzz-replay.sh` set them; an SDE tier is
an Intel SDE CPU model, as `admin/x86-cpu` names them.

| Backend | Tier | Vectors and differential tests | Fuzz targets | Constant time |
|---|---|---|---|---|
| x86_64 | AVX-512 (Ice Lake and later, Zen 4 and 5) | SDE: Cannon Lake (RSA only), Ice Lake server (without FP16), Granite Rapids, Diamond Rapids, Nova Lake | SDE: Diamond Rapids; the runner's tier, when it has AVX-512 | `admin/ct-sde`: AES-GCM, RSA, ChaCha20, SLH-DSA's SHAKE four- and eight-way Keccak, X25519, Ed25519, but not verified-garbage's ML-KEM-768 or P-256 ECDH, whose leakage is their proven contract and whose Rust BINSEC checks; Graviola's AVX-512 sampler reads only the public matrix |
| x86_64 | AVX-IFMA without AVX-512 (Sierra Forest, Arrow Lake, Lunar Lake) | SDE: Arrow Lake, Sierra Forest; denied | SDE: Diamond Rapids, AVX-512 denied | `admin/ct-sde`: X25519; `admin/ctgrind` never takes it, as valgrind reports `cpuid` leaf 7 subleaf 1 as zero, hiding AVX-IFMA; `admin/ct-binsec`: denied |
| x86_64 | VAES without AVX-512 (Alder Lake, Arrow Lake, Zen 3) | SDE: Alder Lake, Arrow Lake, Sierra Forest; the runner, when Zen 3 | SDE: Diamond Rapids, denied; the runner's tier, when Zen 3; denied, when it has AVX-512 | `admin/ct-sde`: AES-GCM |
| x86_64 | SHA extensions (Goldmont, Cannon Lake and later, Zen) | SDE: Goldmont and later | SDE: Diamond Rapids; the runner's tier | `admin/ct-sde`: HMAC |
| x86_64 | AVX2 and ADX, no SHA extensions or VAES (Broadwell to Cooper Lake) | SDE: Skylake server; denied | denied | ctgrind: valgrind hides AVX-512, VAES, and the SHA extensions, so the runner's own run lands here |
| x86_64 | AVX2 without ADX (Haswell) | SDE: Haswell; denied | denied | ctgrind: denied (`no-adx`) |
| x86_64 | AVX without AVX2 (Sandy and Ivy Bridge, Bulldozer, Jaguar) | SDE: Sandy Bridge, which runs Intel's AVX SHA; denied, which runs other vendors' | denied | ctgrind: denied (`no-avx2`); Intel's AVX SHA, which GitHub's AMD runners never pick, in the SHA `paths_match` tests |
| x86_64 | AES-NI without AVX (Westmere, Silvermont, Goldmont) | SDE: Westmere, Goldmont; denied | denied | ctgrind: denied (`no-avx`) |
| x86_64 | SSSE3 without AES-NI (Core 2, Nehalem) | SDE: Merom, Nehalem; denied | denied | ctgrind: denied (`no-aes`) |
| x86_64 | SSE2 (Pentium 4, `qemu64`) | SDE: Prescott; denied | denied | ctgrind: denied (`no-ssse3`) |
| aarch64 | crypto extension, SHA-512 and SHA-3 instructions, and SVE2 where the CPU has it (Graviton 3, Apple M; Cobalt 100 with SVE2) | `build.yml` on the arm64 runners | the arm64 runner | `admin/ct-qemu`: AES-GCM, HMAC-SHA384 and HMAC-SHA512, and ML-KEM, for SHA3's Keccak kernels, and ChaCha20 and ChaCha20-Poly1305, for verified-garbage's SVE2 routines; ctgrind for the rest, as the next row |
| aarch64 | crypto extension without SHA-3 or SVE2 (Graviton 2, Raspberry Pi 5) | denied | denied | ctgrind on the arm64 runner, which valgrind hides SHA3 and SVE2 from |
| aarch64 | no crypto extension (Raspberry Pi 4) | denied | denied | ctgrind: denied (`aarch64-portable`); `admin/ct-binsec`: denied |
| aarch64 | narrow multiplier (Cortex-A72, Cortex-A76, Neoverse N1) | `admin/ctgrind`'s unit suite with `RIND_CPU_DISABLE_wide_mul=1` and `RIND_TEST_MIDR=narrow`; `low::aarch64::wide_mux::schedules_agree` compares both schedules in ordinary `cargo test` | denied | `admin/ctgrind` runs every aarch64 suite twice with `--cfg rind_cpu_disable`, forcing the wide schedules with `RIND_CPU_FORCE_wide_mul=1` and then the narrow ones with `RIND_CPU_DISABLE_wide_mul=1`, each with the matching `RIND_TEST_ARM_WIDE_MUL` so `detects_the_expected_cpu` checks it, since valgrind hides the core from detection; its fips suite, whose module honours no force, runs detected and then denied; `admin/ct-qemu` traces each `ct_qemu` test with `RIND_CPU_FORCE_wide_mul=1` and again with `RIND_CPU_DISABLE_wide_mul=1`; BINSEC repeats `test::binsec::ct_binsec_x25519`, `test::binsec::ct_binsec_ed25519`, `test::binsec::ct_binsec_ecdh_p256`, `test::binsec::ct_binsec_ecdh_p384`, `test::binsec::ct_binsec_ecdh_p521`, `test::binsec::ct_binsec_ecdsa_p256`, `test::binsec::ct_binsec_ecdsa_p384`, `test::binsec::ct_binsec_ecdsa_p521`, `test::binsec::ct_binsec_mont16`, and `test::binsec::ct_binsec_mont_mul` with each variable. Both scripts first run `low::aarch64::cpu::tests::detects_the_expected_cpu` with `RIND_TEST_ARM_WIDE_MUL` and stop if the binary did not pick the forced schedule. In all three the narrow pass also sets `RIND_TEST_MIDR=narrow`, a Cortex-A76, since P-256 key derivation, ECDH, and signing stay on verified-garbage's routines without it, and `RIND_TEST_ARM_NARROW_P256` checks which ones each pass picked |
| aarch64 | Cortex-A72's Keccak-f, s2n-bignum's `sha3_keccak_f1600_alt2` (Raspberry Pi 4) | `low::aarch64::sha3_keccak_f1600_mux::tests::alt2_matches_scalar` compares it, the scalar kernel, and the dispatch in ordinary `cargo test` on any aarch64 CPU; `RIND_TEST_MIDR=a72` stands in for the core | denied | `admin/ctgrind`'s narrow pass forces it with `RIND_CPU_FORCE_keccak_alt2=1` and `RIND_TEST_ARM_KECCAK_ALT2=1`, and its wide pass checks the scalar kernel ran with `RIND_TEST_ARM_KECCAK_ALT2=0`, since valgrind hides the core from detection; the fips suite runs the scalar kernel only |
| armv7 | crypto extension (most 32-bit Android) | `just armv7`: natively on an aarch64 host whose AArch32 has the extension, such as `build.yml`'s arm64 runner, else qemu `max` | the arm64 runner: natively where its CPU's AArch32 has the extension, else qemu `max` | `admin/ct-qemu`: AES, AES-CBC, AES-KW, AES-GCM, HMAC, and P-256 ECDH, for OpenSSL's field arithmetic |
| armv7 | NEON without the crypto extension | `just armv7`: qemu Cortex-A15; with `RIND_ARMV7_NATIVE_A15=1`, natively with the extension denied, on an aarch64 host whose AArch32 has it | denied | `admin/ct-qemu`: AES, AES-CBC, AES-KW, AES-GCM, under qemu's Cortex-A15; ctgrind on the arm64 runner, which valgrind hides the crypto extension from |
| armv7 | no NEON | `just armv7`: denied, natively on an aarch64 host that runs AArch32 code, else on qemu Cortex-A15 | denied | ctgrind: denied (`no-neon`) |
| portable | forced on x86_64 (`--cfg rind_portable`) | `just portable`: clippy and release vectors and differential tests | `fuzz.yml`'s `fuzz-portable` job: every target, from the x86_64 corpus and a corpus of its own | ctgrind: the `portable` job forces this backend, with `--cfg rind_no_sse2` for AES's integer words, in release and debug builds; the schedule skips the 32-bit limbs' debug row, which a dispatch naming it runs |
| portable | 32-bit x86 (`i686`) | `just qemu i686`: clippy and release vectors and differential tests, natively on an x86_64 host; `build.yml`'s `i686-windows` and `android` jobs | the forced run's, of the same code built for x86_64 | ctgrind's forced run, of the same code built for x86_64, but for AES's SSE2 words, which the x86_64 backend's no-SSSE3 rows check; its test binary also compiles the 32-bit rolled HChaCha20 and checks it in `low::generic::chacha20::rolled_hchacha_matches_rounds` |
| portable | big-endian s390x | `just qemu s390x`: clippy and release vectors and differential tests under qemu | as above | ctgrind's forced run, of the same code built for x86_64 |
| portable | riscv64gc Linux, glibc and musl | `just qemu riscv64` and `just qemu riscv64-musl`: as s390x | as above | as s390x |
| portable | PowerPC Linux: powerpc64le, big-endian powerpc64 and powerpc | `just qemu powerpc64le`, `just qemu powerpc64`, and `just qemu powerpc`: as s390x | as above | as s390x; 32-bit powerpc's rolled HChaCha20 as i686 |
| portable | ARM before ARMv7 (Raspberry Pi 1 and Zero) | `just qemu armv6` and `just qemu armv6-softfloat`: as s390x, on qemu's ARM1176; `build.yml`'s `android` job: ARMv5TE Android | as above | as i686 |
| portable | wasm32-wasip2 and wasm32-unknown-unknown | `just wasm`: release vectors, and rind-rustls's and rind-ring's tests, under wasmtime, then the adapters' tests on the browser's target in Node, in the nightly `build.yml`; no differential tests, since aws-lc does not build for wasm, and `just portable` runs the same Rust against it; Ed25519's CCTV vectors compare with verdicts recorded from aws-lc | as above | unchecked: a wasm engine compiles rind again, and its JIT may turn a select into a branch |
| portable | bare metal without std: ARMv6-M (`thumbv6m-none-eabi`, the RP2040) and RV32IMC (`riscv32imc-unknown-none-elf`), without compare-and-swap; ARMv7E-M (`thumbv7em-none-eabihf`); A- and R-profile (`armv7a-none-eabi`, `armv7r-none-eabihf`) and `aarch64-unknown-none` and `aarch64-unknown-none-softfloat`, portable, since their assembly makes unaligned accesses; `x86_64-unknown-none` twice: without SSE2, with dalek `serial` (portable, and the rlib's object code must not disassemble to `stmxcsr`; dalek's default `simd` backend does not compile there), and with `-C target-feature=+sse,+sse2,-soft-float` (the x86_64 backend; SSE2 without clearing soft-float makes LLVM abort). AVX, AVX2, SHA512, VAES, VPCLMULQDQ, and AVX-512 stay off unless those target features are enabled; Xtensa bare metal (`xtensa-esp32-none-elf`, `xtensa-esp32s2-none-elf` without compare-and-swap, `xtensa-esp32s3-none-elf`) and ESP-IDF (`xtensa-esp32s3-espidf`, which has std) | `just bare-metal`, in `just ci`'s cross module, and `just xtensa` in `.github/workflows/xtensa.yml`: clippy, debug and release, a library build of the SSE2 `x86_64-unknown-none` assembly, and on Xtensa the same two clippy rows, ESP-IDF checks on getrandom's own backend, debug and release, with the default SHA-512 and with `esp32s3-sha512-hardware`, and a `rind-bench` check whose benches are empty programs there; a ring or OpenSSL name inside `cfg(not(target_arch = "xtensa"))` is not typechecked; no vectors run | unchecked | unchecked: no test runs on these cores |

## Vector suites

`aws_lc::NAME` and `cctv::NAME` below are tests in
[`rind/tests/it/aws_lc.rs`](rind/tests/it/aws_lc.rs) and
[`rind/tests/it/cctv.rs`](rind/tests/it/cctv.rs). The former reads the files under
`thirdparty/vectors/aws-lc/` and `thirdparty/vectors/boringssl/`; the latter
reads CCTV's `ed25519/ed25519vectors.json`. The tests run only the algorithms,
key forms, and operations rind supports in these mixed upstream files.
Their EVP cases cover key loading as well as the operations listed below;
randomized signatures and encryption are checked by verification or round trips.

The unit tests named below read the remaining imported sets: ECDSA signing
and verification with fixed digests/nonces, BoringSSL's ML-KEM-768 (including
NIST's vectors), Miller-Rabin, modular multiplication and exponentiation,
P-256 point addition, and Poly1305. P-256's point-addition test runs only on
x86_64, for affine inputs supported by rind's routine. The modular ones run
each unproven Montgomery and RSAZ routine of the backend that takes the
modulus's width, not only the one the CPU picks; beside them, each routine's
unit tests compare it with proven or portable arithmetic on values built from
edge-case limbs, in its own radix. Poly1305's standalone tests run on every backend, for the 64-bit limbs and
for the 26-bit ones the ESP32-S3 runs, which they also check against HACL*'s where the portable backend
builds; `low::generic::poly1305_32::finish_carries_far` takes every carry of the 26-bit limbs' final
reduction, and `low::generic::poly1305_32::through_split` reruns those tests through Xtensa's sums in
`u32` halves, which `split_matches_wide` and `add_s_split_matches_wide` compare with the `u64` ones. The
AEAD vectors check the other Poly1305 implementations. `--cfg rind_portable --cfg rind_limb="32"` selects the 26-bit one
on x86_64: `just portable` runs the ChaCha20-Poly1305 and XChaCha20-Poly1305 Wycheproof and aws-lc-rs
tests through it that way, and ctgrind's 32-bit limb run checks it, through HPKE's vectors among its
library tests.

CCTV's ML-KEM tests read `ML-KEM/{intermediate,unluckysample,strcmp,modulus}/`.
The first two use draft keys to check encapsulation and decapsulation, not
final-standard key generation. The modulus cases check key rejection.
`high::kem::cctv_accumulated` derives final-FIPS-203 key-generation,
encapsulation, decapsulation, and implicit-rejection cases from a SHAKE stream,
with 10,000 cases by default and 1,000,000 with `SLOW_TESTS=1`. CCTV's RFC 6979
rejection case is embedded in `high::ecdsa::rfc6979_test_vectors`.

The `acvp_...` unit tests read NIST's ACVP sample sets in `thirdparty/acvp/`,
which `admin/sync-acvp` trims to the groups rind runs; a group a test does not
expect fails it. The SHA-2 and SHA-3 sets' 1 to 8 GiB messages run only with
`SLOW_TESTS=1`. HMAC_DRBG and ECDH read CAVP's files, as ACVP's samples test
neither as rind uses them. [rind-acvp](rind-acvp/README.md)'s offline test
answers the sets for rind-fips's module through aws-lc's `acvptool`, on each
CPU path, with the sets it builds for what the samples lack.

These suites run wherever the [tier table](#tiers) runs the tests, including
the forced portable backend. On wasm, where aws-lc does not build, Ed25519's
CCTV vectors compare with `rind/tests/cctv/ed25519-verdicts.txt`, aws-lc's
recorded verdicts, which `cctv::ed25519_verdicts_match_aws_lc` keeps equal to
aws-lc elsewhere. Rewrite it with

```sh
RIND_RECORD_VERDICTS=1 cargo test -p rind --test cctv -- --ignored ed25519_record_aws_lc_verdicts
```

The nightly `build.yml` runs the million-case accumulation once per distinct
ML-KEM-768 path in native release builds and through `just portable`. Every
CPU mask checks dispatch and the 10,000-case digest. The tier loop reruns the
TLS and DTLS adapters on the AES-denied mask to exercise their
ChaCha20-Poly1305 preference. `just armv7` and `x86-cpu.yml`'s SDE models use
the default 10,000 cases in release builds.

## Undefined behavior

The weekly `miri` workflow, or `just miri TARGET`, runs the portable
backend's tests under [Miri], forced on x86_64, again as
big-endian `s390x-unknown-linux-gnu`, and as `i686-unknown-linux-gnu`, whose
32-bit limbs and pointers no other Miri run takes. Miri fails a test on undefined behavior,
such as a key type's wipe leaving an invalid value for the drop that follows,
a misaligned or out-of-bounds pointer, or a data race in `ReuseCache`, `WaitOnce`, or the
FIPS DRBG's registry, in rind
or in the libcrux, fiat-crypto, and curve25519-dalek code it calls; a
byte-order assumption fails the test's own assertions on s390x. Miri runs no
assembly, so the other backends are out. It runs weekly, not on pull
requests: a run takes hours, so a change to the portable backend runs
`just miri` locally or dispatches the workflow before it lands.

Miri runs each test hundreds of times slower than a native build, so it runs a
subset: the unit tests and `tests/it/cpu.rs` and `tests/it/debug.rs`, without the
tests `sh/miri.sh` lists as slow, which are the vector sets and long loops
over inputs, RSA key generation and private-key operations beyond one for each
key type, and the
tests that run many scalar multiplications. `sh/miri.sh` fails on an entry
that names no test, so a rename cannot slip a slow test back in. A test that
repeats one code path over parameter sets or cases runs only those that take
each branch under `cfg(miri)`, as ML-DSA's do. Every primitive keeps a test that builds, uses,
and drops its keys. Miri cannot run aws-lc's C, so its builds leave out
aws-lc-rs and the differential tests, `tests/crosschecks_*.rs` and
`tests/it/cctv.rs` among them.
`tests/it/wycheproof.rs` and `tests/it/aws_lc.rs` are vector sets too, and
`tests/zeroing.rs` reads a dropped value on purpose. On i686 it runs only
what a 32-bit width changes: the `low` and `mid` tests and the encodings
`high` parses. The rest of `high` composes those, which the 64-bit runs
check whole, and would add hours.

A test whose oracle or checks would take nearly all its Miri time, such as
safegcd's against num-bigint's inverses, runs natively first: `sh/miri.sh`
lists it as replayed, and it records each case it drew with the checked
answer. Under Miri it replays those cases, the same ones in number and kind
it would draw, against rind's answers alone (`rind/src/test/replay.rs`).
Their values are target independent, so the host records them for every
target; safegcd's tests record only 64-bit limbs, so i686 draws its own.

## Sanitizers

The nightly `sanitizers` workflow runs the native backends' tests under
the sanitizers Rust offers, for the Rust code Miri cannot run: the x86_64
and aarch64 backends' glue and rind-fips's module, whose build script
passes the sanitizer on. Neither sees inside assembly. rind compiles no C,
so UndefinedBehaviorSanitizer, a C compiler's, has nothing to check;
Miri and debug builds' overflow checks find Rust's undefined behavior.

- **AddressSanitizer**, on the x86_64 and arm64 runners, fails an
  out-of-bounds or freed access in the workspace's tests, then in rind's
  unit tests on each denied tier (`sh/cpu-tiers.sh`), whose fallbacks
  include Rust ones. It leaves out the module's globals, since the
  integrity test reads the module's whole image, and leaks, since tests
  leak on purpose; the doctests, since a cross build's doctests cannot load
  the module ([rust-lang/cargo#8531]). It links Rust's own runtime, which,
  unlike Ubuntu's, locks its allocator across fork, so rind-fips's fork
  tests' children do not deadlock in it.
- **ThreadSanitizer**, on x86_64, fails a data race in rind's unit tests and
  rind-fips's tests, among them those that share keys across threads
  (`high::signature::keys_shared_across_threads`, rind-fips's
  `keys_shared_across_threads`, which also frees a handle on a thread
  other than its own), and the DRBG's threads that come and go
  (`fips_rng::threads_come_and_go`). It leaves out rind-fips's fork tests,
  whose children start threads after a multi-threaded fork or fork with a
  raw system call; rind's own, whose children start no thread, run.

rind-fips's `tests/raw_fork.rs` forks with a raw `clone`, which runs none of
the module's fork handlers, and checks the child's draw differs from its
parent's: every draw reseeds from the OS first, so a child needs no fork
detection to diverge.

## Primitives

A cell's "none" says why, or links the quest that fills it.
Verification and encryption under a public key handle no secret, so their
constant-time and zeroing cells are empty by design. A row that marks a
secret names a zeroing test, or says why it has none.

| Primitive | Exports | Vectors | Fuzz target | Differential test | Independent oracle | Constant time | Zeroing |
|---|---|---|---|---|---|---|---|
| AES-GCM | `aead::{Algorithm, Key, Nonce, Tag, AES_128_GCM, AES_192_GCM, AES_256_GCM}`, `aead::gcm::{Iv, Key, Tag, TagLength}` | `aes_gcm_test`, `aes_gmac_test`, `cavp/gcm`, `aws_lc::aead`, `aws_lc::cipher`, `aws_lc::gcm`, ACVP: `aead::gcm::acvp` | `fuzz::aead`, with any IV and tag length | `crosschecks_symmetric::aead::aes_gcm`, `crosschecks_symmetric::aead::aes_gcm_every_length`, `crosschecks_symmetric::aead::aes_gcm_any_iv` | RustCrypto's `aes-gcm`; any IV and tag length: SP 800-38D's construction over RustCrypto's `aes`, `ghash`, and `ctr` | ctgrind: `low::x86_64::aes_gcm::paths_match`, `low::x86_64::aes_gcm::counter_wraps`, `low::aarch64::aes_gcm::kernels_match_composed`, armv7 and portable keys `mid::portable::aes_gcm::new`; SDE: `low::x86_64::aes_gcm::ct_sde_aes128_gcm`, `low::x86_64::aes_gcm::ct_sde_aes192_gcm`, `low::x86_64::aes_gcm::ct_sde_aes256_gcm`, `low::x86_64::aes_gcm::ct_sde_aes_gcm_vaes_avx2`; qemu: `mid::portable::aes_gcm::ct_qemu_aes_gcm`, and VG's AES-192 seal and open with a right and a wrong tag `low::aarch64::aes_gcm::ct_qemu_aes_gcm_vg`; Lean: the leakage of VG's aarch64 AES-GCM seal, open, and powers setup, axioms in proofs/Rind/Aarch64/VgAesGcmCt.lean restating pyca/verified-garbage's at 7768cb5e (the routines alone, not rind's Rust around them); proof: the branch and memory-access traces of armv7's crypto-extension [key setup](proofs/hol-light/armv7/aes_hw_set_key.ml), [CTR](proofs/hol-light/armv7/aes_hw_ctr32_encrypt_blocks.ml), and GHASH [init](proofs/hol-light/armv7/gcm_init_v8.ml) and [update](proofs/hol-light/armv7/gcm_ghash_v8.ml); BINSEC: `test::binsec::ct_binsec_aes_gcm`, with a Lean-proven leakage contract for the aarch64 NEON GHASH call | `zeroing::aead` |
| ChaCha20-Poly1305 | `aead::{Algorithm, Key, Nonce, Tag, CHACHA20_POLY1305}` | `chacha20_poly1305_test`, `aws_lc::aead`, standalone Poly1305: `low::generic::poly1305::aws_lc`, `low::generic::poly1305_32::aws_lc`, `low::generic::poly1305_32::rfc8439`, `low::generic::poly1305_32::finish_carries_far` | `fuzz::aead` | `crosschecks_symmetric::aead::chacha20_poly1305` | RustCrypto's `chacha20poly1305` | ctgrind: the key `mid::chacha20poly1305::new`, `low::x86_64::chacha20poly1305::paths_match`, `low::aarch64::chacha20poly1305::matches_separate_passes`, `low::arm::chacha_armv4::neon_matches_nohw`, `low::arm::poly1305::neon_matches_portable`, `low::generic::poly1305_32::matches_hacl_and_generic`, `low::generic::mul16::matches_the_wide_product`; Lean: the leakage of VG's SVE2 seal and open on aarch64, axioms in proofs/Rind/Aarch64/VgChaCha20Poly1305Ct.lean restating pyca/verified-garbage's Fn.sealWhole and Fn.openZero at 7768cb5e (the routines alone, not rind's Rust around them), and of rind's copy of aws-lc's NEON seal and open on aarch64, proven in proofs/Rind/Aarch64/ChaCha20Poly1305Asm.lean (the routines alone); SDE: `low::x86_64::chacha20poly1305::ct_sde_chacha20poly1305` and, under Arrow Lake, `low::x86_64::chacha20poly1305::ct_sde_chacha20poly1305_vg_avx2`; qemu, which stays for that wrapper: `low::aarch64::chacha20poly1305::ct_qemu_chacha20poly1305`; BINSEC: `test::binsec::ct_binsec_chacha20_poly1305`, and on aarch64 the Rust around VG's SVE2 seal and open, each stubbed by its contract, `test::binsec::ct_binsec_chacha20_poly1305_vg` | `zeroing::aead` |
| XChaCha20-Poly1305 | `aead::{RandomizedNonceKey, RandomNonce}` | `xchacha20_poly1305_test`, draft-irtf-cfrg-xchacha: `mid::xchacha20poly1305::test_vector`, `aws_lc::aead` | `fuzz::xchacha` | `crosschecks_symmetric::aead::xchacha20_poly1305` | RustCrypto's `chacha20poly1305` | ctgrind: the key `mid::xchacha20poly1305::new`, the rolled 32-bit body `low::generic::chacha20::rolled_hchacha_matches_rounds`; BINSEC: `test::binsec::ct_binsec_xchacha20_poly1305` | `zeroing::aead` |
| QUIC header protection | `aead::quic::{Algorithm, AES_128, AES_256, CHACHA20, HeaderProtectionKey, SAMPLE_LEN}` | RFC 9001: `aead::quic::rfc9001` | `fuzz::cipher` | `crosschecks_symmetric::cipher::quic_header_protection_mask` | RFC 9001's masks over RustCrypto's `aes` and `chacha20` | ctgrind: AES's key, as below, and ChaCha20's `mid::chacha20::new`; qemu: `mid::aes::ct_qemu_aes`; BINSEC: `test::binsec::ct_binsec_quic_header_protection` | `zeroing::aead` |
| AES block | `cipher::{Aes, Algorithm, AES_128, AES_192, AES_256}` | `aws_lc::aes`, `aws_lc::cipher`, ACVP: `mid::aes::acvp_ecb` | `fuzz::cipher` | `crosschecks_symmetric::cipher::aes_block` | RustCrypto's `aes` | ctgrind: `mid::aes::expand_key`, `mid::aes::encrypt_block`; qemu: `mid::aes::ct_qemu_aes`; proof: the branch and memory-access traces of armv7's crypto-extension [key setup](proofs/hol-light/armv7/aes_hw_set_key.ml) and [block cipher](proofs/hol-light/armv7/aes_hw_encrypt.ml); BINSEC: `test::binsec::ct_binsec_aes` | `zeroing::cipher` |
| AES-CTR | `cipher::AesCtr` | RFC 3711: `mid::aes::srtp_aes_cm`, `aws_lc::cipher`, ACVP: `mid::aes::acvp_ctr` | `fuzz::cipher` | `crosschecks_symmetric::cipher::aes_ctr` | RustCrypto's `ctr` | ctgrind: `mid::aes::expand_key`, `mid::aes::apply_keystream`; SDE: verified-garbage's VAES routine, `low::x86_64::aes_ctr::ct_sde_aes_ctr_vaes_avx2`; qemu: `mid::aes::ct_qemu_aes`; proof: the branch and memory-access traces of armv7's crypto-extension [key setup](proofs/hol-light/armv7/aes_hw_set_key.ml) and [CTR](proofs/hol-light/armv7/aes_hw_ctr32_encrypt_blocks.ml); BINSEC: `test::binsec::ct_binsec_aes` | `zeroing::cipher` |
| AES-CBC | `cipher::{AesCbcDecryptingKey, AesCbcEncryptingKey, CbcIv}` | `aes_cbc_pkcs5_test`, `aws_lc::cipher`, ACVP: `mid::aes_cbc::acvp` | `fuzz::aes_cbc` | `crosschecks_symmetric::cipher::aes_cbc_pkcs7`, `crosschecks_symmetric::cipher::aes_cbc_unpadded` | RustCrypto's `cbc` | ctgrind: the key `mid::aes_cbc::new`; SDE: the VAES decryption, `low::x86_64::aes_cbc::ct_sde_aes_cbc_vaes_avx2`; Lean: the VAES decryption's branch and address trace, in proofs/Rind/X86_64/AesCbcVaesAsm.lean; qemu: `mid::aes_cbc::ct_qemu_aes_cbc`; proof: the branch and memory-access traces of armv7's crypto-extension [key setups](proofs/hol-light/armv7/aes_hw_set_key.ml) and [CBC](proofs/hol-light/armv7/aes_hw_cbc_encrypt.ml), both directions; BINSEC: `test::binsec::ct_binsec_aes_cbc` | `zeroing::cipher` |
| ChaCha20 | `cipher::ChaCha20` | `chacha20_counter_test`, RFC 8439: `mid::chacha20::rfc8439` | `fuzz::cipher` | `crosschecks_symmetric::cipher::chacha20_keystream`, `crosschecks_symmetric::cipher::chacha20_every_length` | RustCrypto's `chacha20` | ctgrind: the key `mid::chacha20::new`, `low::x86_64::chacha20::paths_match`, `low::aarch64::chacha20::paths_match`, `low::arm::chacha_armv4::neon_matches_nohw`; SDE: `low::x86_64::chacha20::ct_sde_chacha20`; qemu: `low::aarch64::chacha20::ct_qemu_chacha20`; BINSEC: `test::binsec::ct_binsec_chacha20` | `zeroing::cipher` |
| AES-KW, AES-KWP | `key_wrap::{AesKek, Mode, AES_128, AES_192, AES_256}` | `aes_wrap_test`, `aes_kwp_test`, `aws_lc::aes`, ACVP: `mid::aes_kw::acvp_kw`, `mid::aes_kw::acvp_kwp` | `fuzz::key_wrap` | `crosschecks_symmetric::key_wrap::wrap_and_unwrap`, `crosschecks_symmetric::key_wrap::wrap_and_unwrap_padded` | RustCrypto's `aes-kw` | ctgrind: the key `mid::aes_kw::new`; qemu: `mid::aes_kw::ct_qemu_aes_kw`; BINSEC: `test::binsec::ct_binsec_aes_kw` | `zeroing::key_wrap` |
| MD5 | `digest::legacy::MD5` | RFC 1321: `high::digest::rfc1321` | `fuzz::legacy` | `crosschecks_symmetric::hashes_match`, `crosschecks_symmetric::hashes_every_length` | RustCrypto's `md-5` | ctgrind: `high::digest::secret_message`; BINSEC: `test::binsec::ct_binsec_digest` | none: a digest context is not wiped |
| SHA-1 | `digest::legacy::SHA1` | `cavp-sha1` | `fuzz::legacy` | `crosschecks_symmetric::hashes_match`, `crosschecks_symmetric::hashes_every_length` | RustCrypto's `sha1` | ctgrind: `high::digest::secret_message`, each x86_64 path `low::x86_64::sha1::paths_match_generic`; SDE and qemu: through HMAC; BINSEC: `test::binsec::ct_binsec_digest`; proof: the branch and memory-access traces of armv7's [crypto-extension, NEON, and integer routines](proofs/hol-light/armv7/sha1_armv4.ml) | none: a digest context is not wiped |
| SHA-2 | `digest::{Algorithm, Context, Digest, digest, SHA256, SHA384, SHA512, SHA512_256}` | `cavp/sha2`, ACVP: `high::digest::acvp_sha256`, `high::digest::acvp_sha384`, `high::digest::acvp_sha512`, `high::digest::acvp_sha512_256`, and the ESP32-S3 SHA peripheral context's padding, 32-block batches, split updates, and interleaved and cloned contexts on the host over a software stand-in for the ESP-IDF driver, `mid::sha2::esp32s3::fips180_abc`, `mid::sha2::esp32s3::one_shot_and_split_updates_match_software`, and `mid::sha2::esp32s3::interleaved_and_cloned_contexts` (no CI test runs the driver or the peripheral; the board harness under Running the tools runs FIPS 180-4's known answers and RustCrypto comparisons through it) | `fuzz::sha2` | `crosschecks_symmetric::hashes_match`, `crosschecks_symmetric::hashes_every_length` | RustCrypto's `sha2` | ctgrind: `high::digest::secret_message`, ESP-IDF Xtensa's SHA-256 on its Rust fallbacks `low::portable::sha::iram_compression_matches_references`, `low::portable::sha::fips180_sha256`, and `low::portable::sha::iram_digest_matches_aws_lc`, the portable SHA-256 and SHA-512 `low::generic::sha256::fips180`, `low::generic::sha256::keyed_states`, `low::generic::sha512::fips180`, and `low::generic::sha512::keyed_states`, the microcontrollers' rolled SHA-512 `low::generic::sha512_rolled::fips180_abc`, the ESP32-S3's opt-in unrolled SHA-512 against the rolled loop `low::generic::sha512_esp32s3::fips180_abc` and `low::generic::sha512_esp32s3::bodies_agree`, and on QEMU's ESP32-S3 CPU admin/esp32s3-sha512-layout runs that body's l32i / ssai / src message load, at byte offsets 1 and 3, and FIPS 180-4's "abc" block through its IRAM build (host tests `low::generic::sha512_esp32s3::message_word_matches_from_be_bytes` and `low::generic::sha512_esp32s3::abc_probe_matches_fips180`), and checks ESP-IDF v5.5.1's ESP32-S3 core-isa.h for unaligned l32i, each x86_64 path `low::x86_64::sha256::paths_match_generic`, `low::x86_64::sha512::paths_match_nohw`; SDE: SHA-256 through HMAC; qemu: through HMAC; BINSEC: `test::binsec::ct_binsec_digest` | none: a digest context is not wiped |
| SHA-3 | `digest::{SHA3_256, SHA3_384, SHA3_512}` | `cavp/sha3`, ACVP: `high::digest::acvp_sha3_256`, `high::digest::acvp_sha3_384`, `high::digest::acvp_sha3_512` | `fuzz::sha3` | `crosschecks_symmetric::hashes_match`, `crosschecks_symmetric::hashes_every_length` | RustCrypto's `sha3` | ctgrind: `high::digest::secret_message`; proof: on aarch64, s2n-bignum's _SAFE theorems, for the routines [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one; qemu: `low::aarch64::sha3_keccak_nof4_f1600::ct_qemu_sha3_kernels`, and aarch64's SHA3 kernels through ML-KEM; BINSEC: `test::binsec::ct_binsec_digest` | none: a digest context is not wiped |
| HMAC | `hmac::{Algorithm, Context, Key, Tag, sign, verify, HMAC_SHA256, HMAC_SHA384, HMAC_SHA512}`, `hmac::legacy::HMAC_SHA1` | `hmac_sha*_test`, `cavp/hmac`, `aws_lc::hmac`, ACVP: `high::hmac::acvp` | `fuzz::legacy`, `fuzz::sha2` | `crosschecks_symmetric::hmac_matches`, and, on x86_64 with AVX-512 FP16, where only the x86-cpu workflow's SDE models give a test one, `high::hmac::key_setup_routine_matches_compression` for pyca/verified-garbage's key setup against rind's compressions | RustCrypto's `hmac` | ctgrind: `high::hmac::secret_key_and_message`; SDE: `high::hmac::ct_sde_hmac`, `high::hmac::ct_sde_key_fp16`; qemu: `high::hmac::ct_qemu_hmac`; BINSEC: `test::binsec::ct_binsec_hmac` | `zeroing::hmac` |
| HKDF | `hkdf::{Algorithm, KeyType, Okm, Prk, Salt, HKDF_SHA256, HKDF_SHA384, HKDF_SHA512}`, `hkdf::legacy::HKDF_SHA1` | `hkdf_sha*_test`, RFC 5869: `high::hkdf::rfc5869`, ACVP's SP 800-56C KDA: `high::hkdf::acvp_kda` | `fuzz::hkdf` | `crosschecks_symmetric::hkdf::matches`, `crosschecks_symmetric::hkdf::keys` | RustCrypto's `hkdf`, which refuses a PRK shorter than the hash, so aws-lc-rs alone checks those | ctgrind: `high::hkdf::secret_ikm`; BINSEC: `test::binsec::ct_binsec_hkdf` | `zeroing::hkdf` |
| PBKDF2 | `pbkdf2::{Algorithm, Secret, PBKDF2_HMAC_SHA256, PBKDF2_HMAC_SHA384, PBKDF2_HMAC_SHA512}`, `pbkdf2::legacy::PBKDF2_HMAC_SHA1` | `pbkdf2_hmacsha*_test` | `fuzz::pbkdf2` | `crosschecks_symmetric::pbkdf2::matches`, and on aarch64 `high::pbkdf2::vg_matches_rind` for pyca/verified-garbage's routine against rind's loop | RustCrypto's `pbkdf2` | ctgrind: `high::pbkdf2::secret_password`, on aarch64 over both rind's loop and verified-garbage's routine; SDE: `high::pbkdf2::ct_sde_pbkdf2_hmac_sha256` for the SHA-256 round loop on the SHA extensions; qemu: `high::pbkdf2::ct_qemu_pbkdf2` for verified-garbage's PBKDF2-HMAC-SHA384 and -SHA512; BINSEC: `test::binsec::ct_binsec_pbkdf2` | `zeroing::pbkdf2` |
| Argon2id | `argon2::{Params, Secret}` | RFC 9106: `mid::argon2::rfc9106_vector`, the reference implementation's test.c: `mid::argon2::reference_kat`, BLAKE2b's RFC 7693 and reference: `mid::blake2b::rfc7693_appendix_a` | `fuzz::argon2`, against RustCrypto's argon2 crate | `mid::argon2::matches_rustcrypto`, against RustCrypto's argon2 crate, as aws-lc-rs has no Argon2; BLAKE2b at every output length: `mid::blake2b::matches_rustcrypto`, against RustCrypto's blake2 crate; each SIMD kernel against the portable one: `low::x86_64::argon2::matches_portable` (AVX2), `low::x86_64::argon2_avx512::matches_portable`, `low::x86_64::argon2_ssse3::matches_portable`, `low::aarch64::argon2::neon_matches_portable`, `low::aarch64::argon2::sha3_matches_portable` | RustCrypto's `argon2` and `blake2` | ctgrind: `high::argon2::secret_password`, but for the data-dependent references, which it declassifies, over AVX2, SSSE3 with AVX2 denied, the portable G, and plain NEON; SDE: `low::x86_64::argon2_avx512::ct_sde_argon2_avx512`; qemu: `low::aarch64::argon2::ct_qemu_argon2` for plain NEON and the SHA3 fill; BINSEC, but not on aarch64, where it cannot finish in a nightly's time: `test::binsec::ct_binsec_argon2` | `zeroing::argon2`, and tests/heap_scratch.rs checks that its memory and the password's copy are wiped |
| SPAKE2+ | `spake2plus::{Confirm, MATTER_PASE, MatterPase, ProverAwaiting, ProverSecrets, RFC9383, Rfc9383, Session, Share, SharedKey, Suite, VerifierAwaiting, VerifierRecord}` | RFC 9383: `high::spake2plus::rfc9383`; draft-01 and connectedhomeip's PASE file: `high::spake2plus::draft01`, `high::spake2plus::connectedhomeip` | `fuzz::spake2plus`, with fuzzer-written password scalars, labels, and every message tampered with, against pakery-spake2plus at fuzzer-written ephemeral scalars for RFC 9383's suite, as aws-lc-rs has no SPAKE2+ | `high::spake2plus::matches_pakery`, `high::spake2plus::matches_matter_crypto`, `high::spake2plus::matches_rs_matter` | `pakery-spake2plus`, `matter-crypto`, and rs-matter's `rs-matter-sc`, for the protocol; P-256's row checks the curve | ctgrind: `high::spake2plus::secrets_stay_secret`, `high::spake2plus::zero_residue_fails_closed`; BINSEC: `test::binsec::ct_binsec_spake2plus` | `zeroing::spake2plus` |
| X25519 | `agreement::{Algorithm, PrivateKey, PublicKey, Scalar, SharedSecret, X25519}` | `x25519_test`, `x25519_asn_test`, `aws_lc::evp`, ACVP: `high::agreement::acvp_x25519`, `high::agreement::acvp_x25519_key_gen`, `high::agreement::acvp_x25519_key_ver` | `fuzz::kx`, `fuzz::keys` | `crosschecks_curves::ecdh_scalars::x25519`, `crosschecks_curves::ecdh_scalars::x25519_pkcs8` | libcrux's `libcrux-curve25519`, HACL*'s, which rind runs nowhere | ctgrind: the key `mid::x25519::from_bytes`, `mid::x25519::new_random`, `high::agreement::loads_in_constant_time`, `low::arm::curve25519::neon_matches_dalek`; SDE: `low::x86_64::curve25519_ifma::ct_sde_x25519`, `low::x86_64::curve25519_ifma::ct_sde_x25519_base`, and the re-encoded AVX-IFMA ladder, `low::x86_64::curve25519_avx_ifma::ct_sde_x25519_avx_ifma`; proof: [the branch and memory-access trace of armv7's NEON ladder](proofs/hol-light/armv7/x25519_neon.ml); s2n-bignum's _SAFE theorems, for the routines [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one, and for the AVX-IFMA ladder VG's leakage contract, which rind's Lean proof carries to the re-encoded exchange (proofs/README.md, "The AVX-IFMA re-encoding"); BINSEC: `test::binsec::ct_binsec_x25519`; qemu: `low::aarch64::schedules::ct_qemu_x25519` | `zeroing::ecdh` |
| ECDH P-256, P-384, P-521 | `agreement::{Algorithm, PrivateKey, PublicKey, Scalar, SharedSecret, ECDH_P256, ECDH_P384, ECDH_P521}` | `ecdh_secp*r1_test`, `ecdh_secp*r1_ecpoint_test`, `cavp/ecdsa` (key pairs and public key validation), `aws_lc::ecdh`, `aws_lc::ec_scalar_base_mult`, `aws_lc::evp`; x86_64 P-256 point addition: `low::x86_64::ecp_nistz256::aws_lc_point_add_affine`, `cavp/ecdh`: `high::agreement::cavp_ecdh`; P-384's verified-garbage d·G against rind's comb: `mid::p384::vg_public_key_matches_comb` | `fuzz::kx`, `fuzz::keys` | `crosschecks_curves::*::ecdh`, `crosschecks_curves::*::ecdh_stored`, `crosschecks_curves::ecdh_scalars::p256`, `crosschecks_curves::*::ec_oracle` | RustCrypto's `p256`, `p384`, and `p521` on x86_64 and aarch64; on armv7 and portable, where rind, aws-lc-rs, and `p521` run fiat-crypto's field arithmetic, libcrux's `libcrux-p256` for P-256 and the textbook reference in `rind/src/test/reference.rs`, over `num-bigint` for P-384 and P-521 | ctgrind: the keys `mid::p256::from_bytes`, `mid::p256::generate`, `mid::p384::from_bytes`, `mid::p384::generate`, `mid::p521::from_bytes`, `mid::p521::generate`, `high::agreement::loads_in_constant_time`, and P-384's verified-garbage d·G, as for ECDSA signing; proof: s2n-bignum's _SAFE theorems, but not for P-256's scalar multiplications on aarch64 or its variable-base one on x86_64, for the routines [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one; Lean: [the P-256 axiom](proofs/Rind/X86_64/VgP256Ct.lean) restates the leakage of verified-garbage's AVX-512 IFMA ECDH from exchangeIfma_scrubbed at 7768cb5e, including the registered scrub; BINSEC: `test::binsec::ct_binsec_ecdh_p256`, `low::x86_64::p256_vg::ct_binsec_p256_ifma_ecdh` (the Rust wrapper of that ECDH, the assembly stubbed by its contract), `test::binsec::ct_binsec_ecdh_p384`, `test::binsec::ct_binsec_ecdh_p521`; qemu: `low::aarch64::schedules::ct_qemu_ecdh_p256`, `low::aarch64::schedules::ct_qemu_ecdh_p384`, `low::aarch64::schedules::ct_qemu_ecdh_p521`, `low::arm::ecp_nistz256::ct_qemu_ecdh_p256`, `low::arm::ecp_nistz256::ct_qemu_nistz256_mul`, `low::arm::ecp_nistz256::ct_qemu_nistz256_sqr`, `low::arm::ecp_nistz256::ct_qemu_nistz256_add`, `low::arm::ecp_nistz256::ct_qemu_nistz256_sub` | `zeroing::ecdh` |
| ML-KEM-512, ML-KEM-768, ML-KEM-1024 | `kem::{Algorithm, Ciphertext, DecapsulationKey, DecapsulationKeyBytes, EncapsulationKey, Message, MlKem, Seed, SharedSecret, MlKem512, MlKem768, MlKem1024}` | `high::kem::wycheproof_keygen`, `high::kem::wycheproof_encaps`, `high::kem::wycheproof_decaps`, `high::kem::wycheproof_semi_expanded_decaps`, `high::kem::boringssl` and `high::kem::boringssl_evp` (ML-KEM-768 and ML-KEM-1024), `high::kem::cctv_intermediate`, `high::kem::cctv_unlucky_sample`, `high::kem::cctv_strcmp`, `high::kem::cctv_modulus`, `high::kem::cctv_accumulated` (ML-KEM-768), draft-ietf-hpke-pq's seeds and encapsulations: `high::kem::hpke_pq_kem_vectors`, ACVP: `mid::mlkem::acvp_key_gen`, `mid::mlkem::acvp_encap_decap` (decapsulation and the key checks), and `high::kem::acvp_encapsulation_through_the_public_message` (encapsulation, through the public message type) | `fuzz::kem` (all three sets), `fuzz::keys` | `crosschecks_pq::mlkem::encapsulated_by_ours_512`, `crosschecks_pq::mlkem::encapsulated_by_ours_768`, `crosschecks_pq::mlkem::encapsulated_by_ours_1024`, `high::kem::encapsulated_by_theirs_512`, `high::kem::encapsulated_by_theirs_768`, `high::kem::encapsulated_by_theirs_1024`, `high::kem::a_message_fixes_the_encapsulation`, `crosschecks_pq::mlkem::encapsulated_from_a_message_512`, `crosschecks_pq::mlkem::encapsulated_from_a_message_768`, `crosschecks_pq::mlkem::encapsulated_from_a_message_1024`, `high::kem::loaded_from_theirs_512`, `high::kem::loaded_from_theirs_768`, `high::kem::loaded_from_theirs_1024`, RustCrypto's: `high::kem::matches_rustcrypto_512`, `high::kem::matches_rustcrypto_768`, `high::kem::matches_rustcrypto_1024` | RustCrypto's `ml-kem` | ctgrind: `mid::mlkem::keygen_internal`, `mid::mlkem::encaps_internal`, `high::kem::keys_load_in_constant_time`, and pyca/verified-garbage's ML-KEM-768 with the CPU's widest variant, `low::x86_64::mlkem768_vg::widths_match_acvp` for each variant's encapsulation; Lean: the leakage of verified-garbage's x86_64 ML-KEM-768 key generation and decapsulation with AVX-512 and encapsulation, with H(ek) given or not, at each width, axioms in proofs/Rind/X86_64/VgMlKem768Ct.lean restating its keyGen_scrubbed, encapsH_scrubbed, encaps_scrubbed, and decaps_scrubbed at 7768cb5e, of the functions as emitted with their cleanup (the routines alone, not rind's Rust around them), whose Rust BINSEC checks with each AVX-512 routine stubbed by its contract: `mid::mlkem::ct_binsec_mlkem768_vg`, and `mid::mlkem::ct_binsec_mlkem768_vg_fallback` for rind's arithmetic on a key VG generated; proof: on aarch64, and on x86_64 only for reduction and rejection sampling, s2n-bignum's _SAFE theorems, for the routines [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one; qemu: `mid::mlkem::ct_qemu_mlkem`, and `low::aarch64::mlkem768_vg::ct_qemu_mlkem768_variants` for both of verified-garbage's aarch64 encapsulation variants; BINSEC: `test::binsec::ct_binsec_mlkem512`, `test::binsec::ct_binsec_mlkem768`, `test::binsec::ct_binsec_mlkem1024` | `zeroing::mlkem` |
| X-Wing | `kem::{Ciphertext, DecapsulationKey, EncapsulationKey, Seed, SharedSecret, XWing}` | draft-connolly-cfrg-xwing-kem's Appendix C: `high::kem::xwing_draft_vectors`; draft-ietf-hpke-pq's MLKEM768-X25519: `high::kem::hpke_pq_kem_vectors`; refused lengths and moduli: `high::kem::xwing_refuses_malformed`; small-order X25519 shares: `high::kem::xwing_decapsulates_small_order_shares` | `fuzz::xwing`, against RustCrypto's x-wing | `high::kem::xwing_matches_libcrux_and_rustcrypto`, `high::kem::xwing_interoperates`, `high::kem::xwing_matches_on_altered_ciphertexts`, `high::kem::xwing_matches_on_malformed_keys`, `high::kem::xwing_non_contributory_shares`, against libcrux-kem and RustCrypto's x-wing, as aws-lc-rs has no X-Wing | `libcrux-kem` and RustCrypto's `x-wing` | ctgrind: `high::kem::xwing_stays_secret`, and ML-KEM-768's, X25519's, and SHA-3's rows | `zeroing::mlkem` |
| MLKEM768-P256, MLKEM1024-P384 | `kem::{Ciphertext, DecapsulationKey, EncapsulationKey, Seed, SharedSecret, MlKem768P256, MlKem1024P384}` | draft-irtf-cfrg-concrete-hybrid-kems's Appendix B: `high::kem::concrete_hybrid_draft_vectors`; draft-ietf-hpke-pq's: `high::kem::hpke_pq_kem_vectors`; P-256's and P-384's scalar sampling: `mid::hybrid::p256_keeps_the_first_scalar_in_range`, `mid::hybrid::p384_rejects_zero_and_all_ones`; points off the curve: `high::kem::hybrid_refuses_off_curve_points` | none yet: the KEMs alone have no target, and `fuzz::hpke` runs the DHKEMs only | `crosschecks_protocols::hpke::matches_hpke_rs`, through HPKE's KEMs 0x0050 and 0x0051, against hpke-rs's libcrux backend, as aws-lc-rs has neither | `hpke-rs`, over libcrux's ML-KEM, P-256, and P-384 | ctgrind: `high::kem::hybrid_stays_secret`, and ML-KEM's, ECDH's, and SHA-3's rows | `zeroing::mlkem` |
| HPKE | `hpke::{Aead, EncapsulatedKey, Exporter, Kdf, Kem, PrivateKey, PrivateKeyBytes, PublicKey, Recipient, Sender, Suite, AES_128_GCM, AES_256_GCM, CHACHA20_POLY1305, DHKEM_P256_HKDF_SHA256, DHKEM_P384_HKDF_SHA384, DHKEM_P521_HKDF_SHA512, DHKEM_X25519_HKDF_SHA256, HKDF_SHA256, HKDF_SHA384, HKDF_SHA512, ML_KEM_512, ML_KEM_768, ML_KEM_1024, MLKEM768_X25519, MLKEM768_P256, MLKEM1024_P384}` | `hpke_x25519_*_test`, `hpke_mlkem512_*_test`, `hpke_mlkem768_*_test`, `hpke_mlkem1024_*_test`: `high::hpke::wycheproof_encap`, `high::hpke::wycheproof_decrypt`, `high::hpke::wycheproof_sequence`; draft-ietf-hpke-pq-05's Appendix A (every post-quantum KEM, and the messages and exports of its four HKDF suites): `high::hpke::hpke_pq`; RFC 9180 (X25519, P-256, and P-521 KEMs): `high::hpke::rfc9180`; the IETF revision's edge cases (hpkewg/hpke e298f94: P-256 DeriveKeyPair at counter 1, empty and zero-byte aad, pt, info, and exporter context, and the PSK vector's KEM): `high::hpke::rfc9180_edge_cases`, `high::hpke::derive_rejects_a_candidate_at_or_above_the_order` | `fuzz::hpke`, against rustls's aws-lc-rs provider, and hpke-rs but for P-521, which its RustCrypto backend lacks, for the DHKEMs, and against hpke-rs over libcrux for the post-quantum KEMs, as rustls has none | `crosschecks_protocols::hpke::matches_hpke_rs`, against hpke-rs, as aws-lc-rs has no HPKE, over RustCrypto for the DHKEMs and libcrux for the post-quantum KEMs; rind-rustls's tests/it/hpke.rs compares its suites with rustls's aws-lc-rs provider's | `hpke-rs`, over libcrux's ML-KEM, X-Wing, P-256, and P-384 for the post-quantum KEMs, for the protocol; the rows it builds on check its primitives | ctgrind: `high::hpke::secret_decapsulation`, `high::hpke::secret_key_derivation`, every KEM; the keys, as X25519, ECDH, ML-KEM, X-Wing, and the NIST hybrids above; BINSEC, with ChaCha20-Poly1305: `test::binsec::ct_binsec_hpke` | `zeroing::hpke` |
| Ed25519 signing | `ed25519::{KeyPair, Seed}` | RFC 8032: `mid::ed25519::test_rfc8032_test_vectors`, `aws_lc::ed25519`, `aws_lc::evp`, ACVP: `high::ed25519::acvp_key_gen`, `high::ed25519::acvp_sig_gen` | `fuzz::sign`; its seeds load in `fuzz::keys` | `crosschecks_curves::ed25519::sign_verify`, `crosschecks_curves::ed25519::seed_alone`, `crosschecks_curves::ed25519::seed_and_public_key` | libcrux's `libcrux-ed25519`, HACL*'s, which rind runs nowhere | ctgrind: the seed `mid::ed25519::from_seed`, armv7 and portable seeds `mid::portable::ed25519::from_seed`; SDE: `low::x86_64::curve25519_ifma::ct_sde_ed25519_key_pair`, `low::x86_64::curve25519_ifma::ct_sde_ed25519_sign`; proof: s2n-bignum's _SAFE theorems, for the routines [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one; BINSEC: `test::binsec::ct_binsec_ed25519`; qemu: `low::aarch64::schedules::ct_qemu_ed25519` | `zeroing::ed25519`, and inside rind::KeyPair: `zeroing::key_pair` |
| Ed25519 verification | `ed25519::{PublicKey, Signature}` | `ed25519_test`, `aws_lc::ed25519`, `aws_lc::evp`, `cctv::ed25519_edge_cases` (small-order keys refused, others against aws-lc's recorded verdicts), `cctv::ed25519_verdicts_match_aws_lc`, whose file `cctv::ed25519_record_aws_lc_verdicts` records, non-canonical commitments refused: `mid::ed25519::non_canonical_commitments_are_refused`, ACVP: `high::ed25519::acvp_key_ver`, `high::ed25519::acvp_sig_ver` | `fuzz::verify`, `fuzz::keys` | `crosschecks_curves::ed25519::small_order_public_keys`; the half-size check against aws-lc-rs and RFC 8032's check as written, with keys and commitments of every torsion component, on x86_64 and aarch64: `mid::ed25519::half_size_check_matches_the_plain_one_with_torsion`, and its four-point multiplication against double-and-add: `low::generic::edwards25519_msm::matches_double_and_add` | libcrux's `libcrux-ed25519`, HACL*'s, which rind runs nowhere | | |
| ECVRF | `vrf::{Algorithm, KeyPair, Output, Proof, PublicKey, Seed, ECVRF_EDWARDS25519_SHA512_TAI, ECVRF_P256_SHA256_TAI}` | RFC 9381: `high::vrf::rfc9381_vectors`, and refused proofs and keys: `high::vrf::refuses_altered_proofs`, `high::vrf::refuses_unreduced_s`, `high::vrf::refuses_bad_public_keys`; a U and V at infinity hash as SEC 1's 0x00: `high::vrf::verifies_u_and_v_at_infinity`; an Ed25519 signature on h_string reuses the nonce: `high::vrf::ed25519_signature_on_h_string_reveals_the_scalar` | `fuzz::vrf`, under a fuzzer-written seed, against akd_core for Edwards25519 and vrf-rfc9381 for P-256, as aws-lc-rs has no VRF | `crosschecks_protocols::vrf::matches_akd`, against akd_core for Edwards25519, and `crosschecks_protocols::vrf::matches_vrf_rfc9381`, against vrf-rfc9381 for P-256, as aws-lc-rs has no VRF | `akd_core` and `vrf-rfc9381`, for the protocol; the curve rows check the curves | ctgrind: secret keys are marked when loaded, `high::vrf::stays_secret`. P-256's RFC 6979 nonce retry is declassified in mid::p256::Scalar::into_range_check, so that test does not cover it | `zeroing::vrf` |
| OPRF, VOPRF | `oprf::{Blind, BlindedElement, EvaluatedElement, Output, Scalar, ServerKey, Suite, P256_SHA256, P384_SHA384, P521_SHA512, RISTRETTO255_SHA512}`, `oprf::voprf::{Blind, EvaluatedElements, Proof, PublicKey, ServerKey}` | RFC 9497: `high::oprf::tests::rfc9497_oprf_vectors`, `high::oprf::voprf::tests::rfc9497_voprf_vectors`, and refused proofs, keys, elements, batches, and lengths: `high::oprf::voprf::tests::refuses_altered_proofs`, `high::oprf::voprf::tests::refuses_bad_public_keys`, `high::oprf::voprf::tests::refuses_bad_batches`, `high::oprf::tests::refuses_bad_keys`, `high::oprf::tests::refuses_bad_elements`, `high::oprf::tests::refuses_long_inputs` | `fuzz::oprf`, both modes, under a fuzzer-written scalar or DeriveKeyPair seed, against the voprf crate, as aws-lc-rs has no OPRF; on armv7 and portable, its group operations against the textbook reference too | `crosschecks_protocols::oprf::ristretto255_matches_voprf`, `crosschecks_protocols::oprf::p256_matches_voprf`, `crosschecks_protocols::oprf::p384_matches_voprf`, `crosschecks_protocols::oprf::p521_matches_voprf`, against the voprf crate in both modes, as aws-lc-rs has no OPRF | `voprf`, for the protocol; the curve and hash-to-curve rows check what it builds on | ctgrind: server keys are marked when loaded, `high::oprf::tests::stays_secret`, `high::oprf::voprf::tests::stays_secret`; BINSEC: `test::binsec::ct_binsec_oprf`, `test::binsec::ct_binsec_voprf`, and the VOPRF client's blinding only on the portable backend, as BINSEC cannot finish s2n-bignum's P-384 arithmetic on a hashed input in a scheduled run's time: `test::binsec::ct_binsec_voprf_client` | `zeroing::oprf` |
| FROST | `frost::{Commitments, deal, Identifier, PublicKey, Scalar, Signature, SignatureShare, SigningNonces, SigningPackage, SigningShare, Suite, VssCommitment, ED25519_SHA512, P256_SHA256, RISTRETTO255_SHA512}` | RFC 9591: `high::frost::tests::rfc9591_ed25519`, `high::frost::tests::rfc9591_ristretto255`, `high::frost::tests::rfc9591_p256`, and refused values: `high::frost::tests::refuses_misuse`, `high::frost::tests::refuses_bad_elements`, `high::frost::tests::refuses_altered_signatures`, `high::frost::tests::identifiers_are_nonzero_scalars`, `high::frost::tests::bad_shares_are_identified` | `fuzz::frost`, under a fuzzer-written group key and threshold, signers split between rind and the reference, whose dealer and nonces draw from a generator the input seeds, against the frost crates, as aws-lc-rs has no FROST; `high::frost::tests::arbitrary_inputs_never_panic` feeds every loader arbitrary bytes | `crosschecks_protocols::frost::ed25519::reference_dealer_mixed_signers`, `crosschecks_protocols::frost::ed25519::rind_dealer_reference_signers`, `crosschecks_protocols::frost::ristretto255::reference_dealer_mixed_signers`, `crosschecks_protocols::frost::ristretto255::rind_dealer_reference_signers`, `crosschecks_protocols::frost::p256::reference_dealer_mixed_signers`, `crosschecks_protocols::frost::p256::rind_dealer_reference_signers`, against the Zcash Foundation's frost-ed25519, frost-ristretto255, and frost-p256, as aws-lc-rs has no FROST | `frost-ed25519`, `frost-ristretto255`, and `frost-p256`, for the protocol; the curve rows check the curves | ctgrind: the dealer's polynomial and the nonces' randomness are marked, `high::frost::tests::stays_secret`; BINSEC: `test::binsec::ct_binsec_frost` | `zeroing::frost` |
| OPAQUE | `opaque::{ClientLogin, ClientRegistration, Credential, ExportKey, Ke1, Ke2, Ke3, RegistrationRecord, RegistrationRequest, RegistrationResponse, ServerLogin, ServerSetup, Session, SessionKey, SetupBytes, Suite, P256_SHA256_ARGON2ID, RISTRETTO255_SHA512_ARGON2ID}` | RFC 9807 Appendix C, which stretches with the identity function, so only tests reach it: `high::opaque::tests::rfc9807_vectors`, and refused messages, sessions, suites, and tampering: `high::opaque::tests::refuses_bad_messages`, `high::opaque::tests::refuses_bad_sessions_and_passwords`, `high::opaque::tests::refuses_other_suites`, `high::opaque::tests::refuses_tampered_messages`, and loading a record by presence: `high::opaque::tests::load_record_selects_stored_or_fake` | `fuzz::opaque`, the server under a fuzzer-written setup, account, and session, with every message tampered with, against opaque-ke's client, and under cargo fuzz's cfg(fuzzing) rind's client against opaque-ke's server, with the registration response and KE2 tampered with, as aws-lc-rs has no OPAQUE; the client runs opaque::fuzzing_suite's identity stretch there, since the shipped suites' 2 GiB Argon2id is too slow to fuzz | `high::opaque::tests::matches_opaque_ke`, each side against the other's, with the identity stretch and a small Argon2id, as aws-lc-rs has no OPAQUE | `opaque-ke`, for the protocol; the OPRF, Argon2id, HKDF, HMAC, and curve rows check what it builds on | ctgrind: `high::opaque::tests::stays_secret`, `high::opaque::tests::account_presence_stays_secret`, which marks whether the account exists secret, and `high::opaque::tests::loaded_presence_stays_secret`, which marks it secret through the loader | `zeroing::opaque` |
| ristretto255 and edwards25519 scalar multiplication | none: crate-internal, under the OPRF's ristretto255 suite and FROST | `ristretto255_scalar_invert_test`, RFC 9496: `mid::ristretto255_tests::rfc9496_multiples_of_the_generator`, `mid::ristretto255_tests::rfc9496_invalid_encodings`, `mid::ristretto255_tests::rfc9496_from_uniform_bytes`, `mid::edwards25519::sqrt_ratio_m1_vectors`, RFC 9497: `mid::ristretto255_tests::rfc9497_oprf` | through `fuzz::oprf` | `mid::ristretto255_tests::matches_dalek`, against curve25519-dalek, as aws-lc-rs has no ristretto255; armv7 and portable run dalek's, so there the textbook reference checks it; x86_64's AVX2 port, which dalek's formulas share, against s2n-bignum's routines: `mid::edwards25519::mul_paths_agree` | `curve25519-dalek` on x86_64 and aarch64; on armv7 and portable, where rind runs dalek, the textbook reference in `rind/src/test/reference.rs`, over `num-bigint` | ctgrind: `mid::ristretto255_tests::constant_time`, decoding only on x86_64 and aarch64, as dalek's branches on whether an encoding is valid, and x86_64's AVX2 multiplication on any runner with AVX2: `mid::edwards25519::mul_paths_agree`; SDE: `low::x86_64::edwards25519_msm_avx2::ct_sde_mul` | `zeroing::oprf`, whose keys and blinds hold its scalars |
| Hash to P-256, P-384, and P-521 | none: crate-internal, under OPRF's HashToGroup and HashToScalar | RFC 9380 Appendix J: `mid::p256::hash_to_curve::rfc9380`, `mid::p384::hash_to_curve::rfc9380`, `mid::p521::hash_to_curve::rfc9380`; expand_message_xmd: `mid::hash_to_curve::expand_message_xmd_vectors`, `mid::hash_to_curve::expand_message_xmd_oversize_dst`; opposite-point sums: `mid::p256::hash_to_curve::opposite_points_are_refused`, `mid::p384::hash_to_curve::opposite_points_are_refused`, `mid::p521::hash_to_curve::opposite_points_are_refused`, propagated through both OPRF modes: `high::oprf::tests::p256_refuses_identity_hash_at_oprf_boundaries`, `high::oprf::tests::p384_refuses_identity_hash_at_oprf_boundaries`, `high::oprf::tests::p521_refuses_identity_hash_at_oprf_boundaries` | through `fuzz::oprf` | `mid::p256::hash_to_curve::crosscheck` and `mid::p384::hash_to_curve::crosscheck`, against aws-lc and RustCrypto; `mid::p521::hash_to_curve::crosscheck`, against RustCrypto, as aws-lc has no P-521 suite; empty DST: `mid::p256::hash_to_curve::empty_dst` and `mid::p384::hash_to_curve::empty_dst`, against aws-lc; `mid::p521::hash_to_curve::empty_dst`, against RustCrypto; armv7 and portable: against the textbook reference too | RustCrypto's `p256`, `p384`, and `p521` on x86_64 and aarch64; on armv7 and portable, where rind, aws-lc-rs, and `p521` run fiat-crypto's field arithmetic, the textbook reference in `rind/src/test/reference.rs`, over `num-bigint` | ctgrind: `mid::p256::hash_to_curve::hashes_in_constant_time`, `mid::p384::hash_to_curve::hashes_in_constant_time`, `mid::p521::hash_to_curve::hashes_in_constant_time`, `mid::p256::hash_to_curve::scalar_in_constant_time`, `mid::p384::hash_to_curve::scalar_in_constant_time`, `mid::p521::hash_to_curve::scalar_in_constant_time`, plus all six identity regressions with secret coordinates; only the validation verdict becomes public | none: no key type; a hash holds no long-lived secret |
| ECDSA signing | `ecdsa::{KeyPair, Scalar, SigningAlgorithm}`, `ecdsa::sign::{P256_SHA256_ASN1, P256_SHA256_FIXED, P384_SHA384_ASN1, P384_SHA384_FIXED, P521_SHA512_ASN1, P521_SHA512_FIXED}` | RFC 6979 and CCTV rejection: `high::ecdsa::rfc6979_test_vectors`, `high::ecdsa::rfc6979_p521_test_vectors`; `high::ecdsa::aws_lc_sign`, `aws_lc::evp`, ACVP: `high::ecdsa::acvp_key_gen`, `high::ecdsa::acvp_sig_gen`, `high::ecdsa::acvp_det_sig_gen`; its nonces' HMAC_DRBG: `cavp/drbg`, `high::hmac_drbg::cavp`, `high::hmac_drbg::rfc6979_matches_hmac_drbg`, `high::hmac_drbg::rfc6979_example`; P-384's verified-garbage k·G against rind's comb: `mid::p384::vg_public_key_matches_comb` | `fuzz::sign`; its keys load in `fuzz::keys` | `crosschecks_curves::*::ecdsa`, `crosschecks_curves::ecdsa_digest::theirs_verify_ours`, `crosschecks_curves::pkcs8_attributes::ecdsa_and_rsa_refuse_v2`, `crosschecks_curves::pkcs8_attributes::attributes`, `crosschecks_curves::*::ec_oracle` | RustCrypto's `p256`, `p384`, and `p521` on x86_64 and aarch64; on armv7 and portable, where rind, aws-lc-rs, and `p521` run fiat-crypto's field arithmetic, libcrux's `libcrux-p256` for P-256 and the textbook reference in `rind/src/test/reference.rs`, over `num-bigint` for P-384 and P-521 | ctgrind: the keys, as for ECDH, `high::signature::tests::ecdsa_signs_and_verifies_any_digest`, `high::hmac_drbg::rfc6979_secret_key`, and P-384's verified-garbage k·G, each x86_64 variant: `low::x86_64::p384_vg::variants_agree`, `low::aarch64::p384_vg::derives`; SDE: `high::hmac_drbg::ct_sde_hmac_drbg_key_fp16`; proof: s2n-bignum's _SAFE theorems, but not for P-256's scalar multiplications on aarch64, for the routines [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one; BINSEC, in both encodings: `test::binsec::ct_binsec_ecdsa_p256`, `test::binsec::ct_binsec_ecdsa_p384`, `test::binsec::ct_binsec_ecdsa_p521` | `zeroing::ecdsa`, and inside rind::KeyPair: `zeroing::key_pair` |
| ECDSA verification | `ecdsa::{PublicKey, Signature, VerificationAlgorithm}`, `ecdsa::verify::{P256_SHA256_ASN1, P256_SHA256_FIXED, P256_SHA384_ASN1, P256_SHA512_ASN1, P384_SHA256_ASN1, P384_SHA384_ASN1, P384_SHA384_FIXED, P384_SHA512_ASN1, P521_SHA256_ASN1, P521_SHA384_ASN1, P521_SHA512_ASN1, P521_SHA512_FIXED}` | `ecdsa_secp*_test`, `cavp/ecdsa`, `high::ecdsa::aws_lc_verify`, `aws_lc::evp`, ACVP: `high::ecdsa::acvp_key_ver`, `high::ecdsa::acvp_sig_ver`; P-384's verified-garbage verification against rind's: `mid::p384::vg_verify_matches_rind`, and against Wycheproof, as aarch64 runs it only until a key's multiples are ready: `low::x86_64::p384_vg::verify_matches_wycheproof`, `low::aarch64::p384_vg::verify_matches_wycheproof` | `fuzz::verify`, `fuzz::keys` | `crosschecks_curves::*::public_key_forms`, `crosschecks_curves::ecdsa_digest::ours_verify_theirs`, `crosschecks_curves::*::ec_oracle` | RustCrypto's `p256`, `p384`, and `p521` on x86_64 and aarch64; on armv7 and portable, where rind, aws-lc-rs, and `p521` run fiat-crypto's field arithmetic, libcrux's `libcrux-p256` for P-256 and the textbook reference in `rind/src/test/reference.rs`, over `num-bigint` for P-384 and P-521 | | |
| RSA signing and key generation | `rsa::{KeyPair, KeyPairComponents, KeySize, PssSaltLength, SigningAlgorithm}`, `rsa::sign::{PKCS1_SHA256, PKCS1_SHA384, PKCS1_SHA512, PSS_SHA256, PSS_SHA384, PSS_SHA512}` | `rsa_pkcs1_*_sig_gen_test`, Wycheproof's primality tests: `mid::rsa_priv::generate::test_valid_primes`, `aws_lc::evp`, `mid::rsa_priv::generate::aws_lc_miller_rabin`, modular products: `low::posint::aws_lc_mod_mul`, `low::x86_64::mont::aws_lc_mod_mul`, `low::aarch64::mont::aws_lc_mod_mul`, `low::arm::mont::aws_lc_mod_mul`, exponentiation: `low::posint::aws_lc_mod_exp`, `low::x86_64::mont_exp::aws_lc_mod_exp`, `low::x86_64::rsaz::aws_lc_mod_exp`, `low::x86_64::rsaz_avx512::aws_lc_mod_exp`, pyca/verified-garbage's IFMA CRT and public operation against rind's: `high::rsa::ifma_matches_rind`, ACVP: `high::rsa::acvp_sig_gen`, `mid::rsa_priv::acvp_signature_primitive` | `fuzz::sign`, which also checks that aws-lc-rs loads the key rind generates as it starts; its keys load in `fuzz::keys` | `crosschecks_rsa::rsa::sign_verify`, `crosschecks_rsa::rsa::pss_salt_lengths`, `crosschecks_rsa::rsa::pss_salt_lengths_oracle`, `crosschecks_rsa::rsa::key_generation_2048`, `crosschecks_rsa::rsa::key_generation_3072`, `crosschecks_rsa::rsa::key_generation_8192`, `crosschecks_rsa::rsa::oaep::pkcs8_algorithms_agree`, `crosschecks_rsa::rsa::from_components`, `crosschecks_rsa::rsa::from_components_padded` | RustCrypto's `rsa`, over crypto-bigint, which loads rind's keys, verifies its signatures, and signs alike | ctgrind: private keys are marked when loaded, `mid::rsa_priv::generate::random_prime_one`; `low::x86_64::rsa_ifma::precompute_on_secret_primes`; SDE: `low::x86_64::rsaz_avx512::ct_sde_rsa3072`, `low::x86_64::rsaz_avx512::ct_sde_rsa4096`, `low::x86_64::rsa_ifma::ct_sde_crt_ifma_2048`, `low::x86_64::rsa_ifma::ct_sde_crt_ifma_3072`, `low::x86_64::rsa_ifma::ct_sde_crt_ifma_4096`, `low::x86_64::rsa_ifma::ct_sde_crt_ifma512_2048`, `low::x86_64::rsa_ifma::ct_sde_crt_ifma512_nofp16_2048`, `low::x86_64::rsa_ifma::ct_sde_crt_ifma512_3072`, `low::x86_64::rsa_ifma::ct_sde_crt_ifma512_4096`; BINSEC of loading the key and signing, at 2048 bits with PKCS#1 v1.5 and PSS, and at 3072 on x86_64, where its 24-word primes take other code; at 4096 bits, of the 32-word Montgomery products, as BINSEC cannot finish the exponentiation in a scheduled run's time, and of the 16-word product the narrow multiplier runs for RSA-2048: `test::binsec::ct_binsec_rsa2048_sign`, `test::binsec::ct_binsec_rsa2048_pss`, `test::binsec::ct_binsec_rsa3072_sign`, `test::binsec::ct_binsec_mont16`, `test::binsec::ct_binsec_mont_mul`; qemu: `high::rsa::ct_qemu_rsa`, `low::aarch64::schedules::ct_qemu_mont16`, `low::aarch64::schedules::ct_qemu_mont32` | `zeroing::rsa`, and inside rind::KeyPair: `zeroing::key_pair` |
| RSA verification | `rsa::{PublicKey, PublicKeyComponents, Signature, VerificationAlgorithm}`, `rsa::verify::{PKCS1_SHA256, PKCS1_SHA384, PKCS1_SHA512, PSS_SHA256, PSS_SHA256_ANY_SALT, PSS_SHA384, PSS_SHA384_ANY_SALT, PSS_SHA512, PSS_SHA512_ANY_SALT}`, `rsa::verify::legacy::{PKCS1_1024_SHA1, PKCS1_1024_SHA256, PKCS1_1024_SHA512, PKCS1_3072_SHA384, PKCS1_SHA1}` | `rsa_signature_*_test`, `rsa_pss_*_test`, `rsa_pkcs1_*_sig_gen_test`, `aws_lc::evp`, ACVP: `high::rsa::acvp_sig_ver`, pyca/verified-garbage's R² mod n against rind's: `low::x86_64::rsa_vg::matches_pub_montifier`, `low::aarch64::rsa_vg::matches_pub_montifier` | `fuzz::verify`, `fuzz::keys` | `crosschecks_rsa::rsa::verification_agrees`, `crosschecks_rsa::rsa::loads_2047_bit_private_key`, `crosschecks_rsa::rsa::refuses_exponent_over_33_bits`, `crosschecks_rsa::rsa::oaep::spki_forms_agree` | RustCrypto's `rsa`, over crypto-bigint | | |
| ML-DSA signing | `ml_dsa::{KeyPair, MlDsa44, MlDsa65, MlDsa87, ParameterSet, Seed, Signature}` | `mldsa_*_sign_seed_test`, `mldsa_*_sign_noseed_test`, ACVP: `mid::mldsa::acvp_key_gen`, `mid::mldsa::acvp_sig_gen`; the portable arithmetic against the AVX2 and Neon routines: `low::generic::mldsa_poly::backend_matches_port` | `fuzz::keys`, which signs with each key it loads, and with seeds, contexts (past FIPS 204's 255 bytes too), and messages it writes, which RustCrypto verifies, and aws-lc-rs for the empty context, as it does rind's | `crosschecks_pq::ml_dsa_*::sign_verify`, `crosschecks_pq::ml_dsa_*::expanded`, `crosschecks_pq::ml_dsa_*::oracle`, `crosschecks_pq::ml_dsa_*::context`, which signs and verifies under a context string through aws-lc-sys, for each of ML-DSA-44, ML-DSA-65, and ML-DSA-87 | RustCrypto's `ml-dsa` | ctgrind: the seed `mid::mldsa::from_seed`, the expanded key `mid::mldsa::from_secret_key`, and the randomness `mid::mldsa::sign` draws, and every value derived from them; SDE: `mid::mldsa::ct_sde_expand_mask`, the mask on the eight-way AVX-512 Keccak-f; proof: s2n-bignum's _SAFE theorems, but not for x86_64's NTT and inverse NTT, for the routines [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one; BINSEC, with one region per parameter set so that aarch64 finishes each in under a minute: `test::binsec::ct_binsec_mldsa_44`, `test::binsec::ct_binsec_mldsa_65`, `test::binsec::ct_binsec_mldsa_87` | `zeroing::ml_dsa`, and inside rind::KeyPair: `zeroing::key_pair` |
| ML-DSA verification | `ml_dsa::PublicKey` | `mldsa_*_verify_test`, ACVP: `mid::mldsa::acvp_sig_ver` | `fuzz::verify`, `fuzz::keys` | `crosschecks_pq::ml_dsa_*::sign_verify`, `crosschecks_pq::ml_dsa_*::oracle`, `crosschecks_pq::ml_dsa_*::context`, all both ways; rind-rustls accepts and refuses the same signatures as aws-lc-rs | RustCrypto's `ml-dsa` | | |
| ML-DSA over a message in pieces | `ml_dsa::Signer`, `ml_dsa::Verifier` | `mldsa_*_verify_test`, each message also hashed in 7-byte pieces: `mid::mldsa::wycheproof` | | `crosschecks_pq::ml_dsa_*::oracle`, which signs and verifies a message hashed in two pieces split anywhere, both ways; rind-openssl's pq test of a message given in pieces against OpenSSL's default provider, whole and, from OpenSSL 3.6, in pieces | RustCrypto's `ml-dsa` | ctgrind: `mid::mldsa::sign_verify_round_trip` signs a message hashed across SHAKE256's block bounds with a generated key, whose seed is secret | none: a signer or verifier borrows its key and holds only the message's public hash; the key pair's row wipes the key |
| SLH-DSA signing | `slh_dsa::{KeyPair, ParameterSet, Signature, SlhDsaSha2_128s, SlhDsaSha2_128f, SlhDsaSha2_192s, SlhDsaSha2_192f, SlhDsaSha2_256s, SlhDsaSha2_256f, SlhDsaShake128s, SlhDsaShake128f, SlhDsaShake192s, SlhDsaShake192f, SlhDsaShake256s, SlhDsaShake256f}` | ACVP: `mid::slhdsa::acvp_key_gen`, `mid::slhdsa::acvp_sig_gen_sha2_128s`, `mid::slhdsa::acvp_sig_gen_sha2_128f`, `mid::slhdsa::acvp_sig_gen_sha2_192s`, `mid::slhdsa::acvp_sig_gen_sha2_192f`, `mid::slhdsa::acvp_sig_gen_sha2_256s`, `mid::slhdsa::acvp_sig_gen_sha2_256f`, `mid::slhdsa::acvp_sig_gen_shake_128s`, `mid::slhdsa::acvp_sig_gen_shake_128f`, `mid::slhdsa::acvp_sig_gen_shake_192s`, `mid::slhdsa::acvp_sig_gen_shake_192f`, `mid::slhdsa::acvp_sig_gen_shake_256s`, `mid::slhdsa::acvp_sig_gen_shake_256f`; RFC 9909's examples: `high::signature::tests::slh_dsa_rfc9909` | `fuzz::keys`, against RustCrypto's, which signs with each key it loads, and in the f sets with seeds and messages it writes, but in a replay only with the first of each set and arm | `crosschecks_pq::slh_dsa_sha2_128s::sign_verify`, `crosschecks_pq::slh_dsa_sha2_128f::sign_verify`, `crosschecks_pq::slh_dsa_sha2_192s::sign_verify`, `crosschecks_pq::slh_dsa_sha2_192f::sign_verify`, `crosschecks_pq::slh_dsa_sha2_256s::sign_verify`, `crosschecks_pq::slh_dsa_sha2_256f::sign_verify`, `crosschecks_pq::slh_dsa_shake_128s::sign_verify`, `crosschecks_pq::slh_dsa_shake_128f::sign_verify`, `crosschecks_pq::slh_dsa_shake_192s::sign_verify`, `crosschecks_pq::slh_dsa_shake_192f::sign_verify`, `crosschecks_pq::slh_dsa_shake_256s::sign_verify`, `crosschecks_pq::slh_dsa_shake_256f::sign_verify`, against RustCrypto's and fips205's, in release builds only | RustCrypto's `slh-dsa` and `fips205` | ctgrind: SK.seed and SK.prf, from `mid::slhdsa::from_seeds` and `mid::slhdsa::from_secret_key`, and every value derived from them; the debug build checks only the 128f sets; BINSEC of loading an SLH-DSA-SHA2-128f key and signing through the hypertree's first layer, as BINSEC cannot finish all 22 in a scheduled run's time: `mid::slhdsa::ct_binsec_slhdsa`; SDE: `low::x86_64::sha3_keccak4x_avx2::ct_sde_keccak4x_vl`, the AVX-512 VL copy of the four-way Keccak that hashes SK.seed, and `low::x86_64::sha3_keccak8_f1600::ct_sde_keccak8x`, the eight-way hash that does the same | `zeroing::slh_dsa`, and inside rind::KeyPair: `zeroing::key_pair` |
| SLH-DSA verification | `slh_dsa::PublicKey` | ACVP: `mid::slhdsa::acvp_sig_ver` | `fuzz::verify`, against RustCrypto's, `fuzz::keys` | the same tests, both ways | RustCrypto's `slh-dsa` and `fips205` | | |
| RSA-OAEP | `rsa::{Ciphertext, DecryptingKey, EncryptingKey, OaepAlgorithm, Plaintext, OAEP_SHA256, OAEP_SHA384, OAEP_SHA512}`, `rsa::legacy::OAEP_SHA1` | `rsa_oaep_*_test`, `aws_lc::evp`, ACVP's decryption primitive: `mid::rsa_priv::acvp_decryption_primitive` | `fuzz::oaep` | `crosschecks_rsa::rsa::oaep::encrypt_decrypt`, `crosschecks_rsa::rsa::oaep::decrypt_agrees` | RustCrypto's `rsa`, over crypto-bigint | ctgrind: private keys are marked when loaded, `high::oaep::stays_secret`, `high::pkcs1::encode_oaep`; SDE: as RSA signing, and encryption's public operation: `low::x86_64::rsa_ifma::ct_sde_public_ifma_2048`, `low::x86_64::rsa_ifma::ct_sde_public_ifma_3072`, `low::x86_64::rsa_ifma::ct_sde_public_ifma_4096`; BINSEC of loading the key and decrypting, at 2048 bits: `test::binsec::ct_binsec_rsa2048_oaep`, and the rest as RSA signing | `zeroing::rsa_oaep` |
| RSA blind signatures | `blind_rsa::{Algorithm, BlindSignature, BlindedMessage, Blinding, KeyPair, PublicKey, Signature, RSABSSA_SHA384_PSS_DETERMINISTIC, RSABSSA_SHA384_PSS_RANDOMIZED, RSABSSA_SHA384_PSSZERO_DETERMINISTIC, RSABSSA_SHA384_PSSZERO_RANDOMIZED}` | `rsa_pss_2048_sha384_mgf1_48_test`, `rsa_pss_4096_sha384_mgf1_48_test`, RFC 9474: `high::blind_rsa::rfc9474_vectors`, RFC 9578's token: `high::blind_rsa::rfc9578_token`, aws-lc's modular inverses for the blind's on armv7 and the portable backend: `low::generic::safegcd::aws_lc` | `fuzz::blind_rsa`, under fuzzer-edited PKCS#8 keys of 2048 to 4096 bits, against blind-rsa-signatures, as aws-lc-rs has no blind RSA | `crosschecks_rsa::blind_rsa::matches_blind_rsa_signatures`, against blind-rsa-signatures, as aws-lc-rs has no blind RSA | `blind-rsa-signatures` | ctgrind: private keys are marked when loaded, `high::blind_rsa::stays_secret`, and on armv7 and the portable backend the blind's inverse and coprimality, `low::generic::safegcd::inverse` and `low::generic::safegcd::gcd_one`; SDE and BINSEC: as RSA signing | `zeroing::blind_rsa` |
| Key encodings | `encoding::{Pkcs8, Sec1, Spki}` | `aws_lc::evp` (PKCS#8, SPKI); the other keys in the files above | `fuzz::keys` | `crosschecks_curves::*::encodings`, `crosschecks_curves::pkcs8_attributes::v2_without_public_key` | RustCrypto's `pkcs8`, `p256`, `p384`, and `p521`, which read rind's EC, Ed25519, and X25519 keys, and `rsa`, which reads its RSA keys | none: a key is marked once parsed, and its DER's lengths are not secret | `zeroing::ecdh`, `zeroing::ecdsa`, `zeroing::ed25519`, `zeroing::rsa` |
| Constant-time comparison | `constant_time::verify` | none: no published set | none: it returns whether two slices are equal, which the differential test covers | `crosschecks_symmetric::slice_comparison_matches_aws_lc_rs` | slice equality | ctgrind: `high::constant_time::contents_stay_secret`, `low::generic::ct_equal::equiv`; BINSEC: `test::binsec::ct_binsec_constant_time_verify` | none: it keeps nothing |
| Random bytes | `rand::fill` | none: the operating system's generator, which no vector can check | none, as for vectors | none, as for vectors | none: no output to compare | none: rind passes the bytes on | none: rind keeps no copy of the bytes |

Exports that are not primitives: `Error`, `KeyRejected`, `KeyPair`, `doc::inline_assembly_safety`, `cpu::Dit`, `cpu::has_aes_hardware`, `cpu::Routines` and `cpu::routines`, which only a build with the rind_cpu_disable cfg exports, `opaque::fuzzing_suite`, which only cargo fuzz's cfg(fuzzing) exports, and the hooks the FIPS module builds on: `fips::DrbgHold`, `fips::SelfTest`, `fips::broken`, `fips::check_rsa_modulus`, `fips::digest`, `fips::error_code`, `fips::error_from_code`, `fips::fail`, `fips::hold_drbgs`, `fips::missing_cpu_feature`, `fips::zeroise_drbgs`, and the deterministic forms of its randomized services that only its ACVP build exports, which the rind-acvp crate's offline test checks against ACVP's answers: `fips::acvp::{Drbg, Generate, MlDsaMessage, MlKemSet, ml_dsa_key_gen, ml_dsa_sign, ml_dsa_verify, ml_kem_check_decapsulation_key, ml_kem_check_encapsulation_key, ml_kem_decap, ml_kem_encap, ml_kem_key_gen}`.

## Adapters

Each adapter crate gets a fuzz target that feeds it a hostile peer's bytes:
records, packets, key shares, tickets, certificates, and signatures, through
the traits its upstream calls, compared with upstream's own aws-lc-rs
provider, then whole handshakes between two rind endpoints with their bytes
edited in flight. A panic, a hang, or an answer that differs from aws-lc-rs's
fails the run, as does a failed open that leaves plaintext in the caller's
buffer.

rind-openssl's target calls its C ABI as OpenSSL does, through
`OSSL_provider_init` and the dispatch tables it returns, with parameter
arrays of any names, types, and sizes and output buffers of any length. Each
answer must match rind's own API, and each error must reach OpenSSL's core
with a known reason and a format that reads no arguments. Its core table
gives the provider `ec = 1`, so the same inputs reach the NIST curves: keys
imported or generated from any parameters on each curve, signatures and
verifications with any digest name, parameters, and buffer size, and
exchanges with a peer of any bytes. The provider takes the compressed and hybrid points
OpenSSL does, which rind's one-shot `agree` refuses, so only uncompressed
peers must be refused alike. The same target drives each ML-KEM and ML-DSA
parameter set's key management, KEM, and signature tables: keys imported
from any parameters, and from seed, expanded, and public forms that agree,
disagree, or are edited, which must hold the forms' key or fail each use;
generation from a `seed`; encapsulation with `ikme` at lengths around 32,
given as the operation begins or later, repeated, and consumed once;
decapsulation of any bytes; and signing and verification whole, as
`EVP_DigestSign` does, and in pieces, on duplicated contexts, with
`context-string` at lengths around 255 and the parameters rind refuses
(`deterministic`, `test-entropy`, `mu`, `message-encoding`). Each output is
checked with rind's `kem` and `ml_dsa` API, and an expanded ML-DSA key comes
from RustCrypto's `ml-dsa`.

rind-openssl's integration tests (`tests/ec.rs`) run the provider under
OpenSSL itself, differentially against the default provider on each curve,
through TLS 1.3 handshakes, and for the refusals. `tests/ctgrind.rs`
(`nist_curves`) runs valgrind over the private scalar's every use.

Adapter fuzz targets: `fuzz::rustls`, `fuzz::dimpl`, `fuzz::str0m`, `fuzz::openssl`.

`rind-kem/tests/it/kem.rs` compares all three ML-KEM sets with RustCrypto's
`ml-kem`, including decapsulation key equality, the FIPS 203 implicit-rejection
secret, and the input length, modulus, and RNG request size checks.
`tests/it/upstream.rs` builds RustCrypto's example with the crate path swapped.
`tests/it/ctgrind.rs` covers key generation, cloning, equality, seed export,
encapsulation, and decapsulation. `tests/it/zeroing.rs` checks both key types.

## Bindings

Each binding's FFI boundary gets a fuzz target that calls it as its foreign
caller would, within the boundary's contract (every pointer valid for its
length, every handle live and of its type, which the caller's own side
guarantees) and with everything else hostile: lengths from zero (as a null
pointer) up, output buffers too short, exact, and long, unknown algorithm
ids, sources, and export kinds, and malformed or tampered keys from rind's
test keys. AddressSanitizer catches an access outside a buffer,
LeakSanitizer a leaked handle, and a panic aborts across the boundary.

- `fuzz::dart` drives rind-dart's C ABI, a sequence of calls on live
  handles of every type, each of whose answers must match the same call
  on rind.
- `fuzz::python` embeds CPython and calls pyrind's native module, `_rind`,
  as `fuzz/fuzzer/python.py` directs: every export it finds, with arguments
  of every Python type and buffer shape, including the objects and bytes
  earlier calls returned and objects of the wrong class. Only `pyrind.Error`
  or Python's own conversion errors may come back. It checks no answer:
  `rind-python/tests` checks them against Wycheproof and `hashlib`, buffers
  of every shape included, since every bytes-like argument takes the same
  conversion. It builds only under cargo fuzz, on 64-bit glibc Linux, and
  needs CPython 3.11 or later with its shared library: `LD_LIBRARY_PATH`
  and `PYTHONHOME` find one outside the loader's path.
- `fuzz::fips` calls rind-fips's services, whose every call crosses the
  module's C ABI. Under cargo fuzz, rind-fips's build script gives the module
  the fuzzer's coverage and sanitizer flags, so libFuzzer and
  AddressSanitizer see inside it. The module must refuse at least what rind
  refuses, and give rind's bytes and verdicts where both accept. The module
  loads from beside the target, or from the build's output.

`cargo fuzz run dart`, `python`, or `fips` runs one locally. `fuzz.yml`
fuzzes them weekly with the rest; it replays `fips` only on the tiers that
keep the module's required CPU features, `python` not under SDE, neither on
armv7, where they do not build, and none on the portable backend, which a
binding reaches only as its twin does.

Binding fuzz targets: `fuzz::dart`, `fuzz::python`, `fuzz::fips`.

## Coverage

`nix develop .#coverage --command admin/coverage [TIER]` measures how much of
the published code its own tests run on one tier: the `rind` crate and its
adapters under `cargo test`, and on the native tier also rind-dart under
`dart test` and pyrind under `sh/python.sh test`, leaving out the tools
(rind-bench, rind-cpuid, rind-timing, and the fuzzer). The native tier runs
the suites as the nightly jobs do, with `SLOW_TESTS=1`, and the tests that
reach a CPU's own code again under most CPU tiers `build.yml` tests (on
x86_64, under Intel SDE too), so a plain `cargo llvm-cov` reports less;
`portable` forces the portable backend on x86_64 Linux, and `armv7` runs
`just armv7`'s three tiers.

The nightly `coverage` workflow measures the native tier on x86_64 Linux,
aarch64 Linux, and macOS, the portable tier, and armv7, then its `gate` job
merges them with `admin/coverage-gate check`, counting a function, region,
or branch as run when any tier runs it. It fails on a published function no
tier runs, unless [admin/coverage.allow](admin/coverage.allow) says why none
can, and on a file whose uncovered regions, uncovered branch sides, or
monomorphization gaps (copies of a generic or closure that ran, such as an
instantiation for a type no test uses) rise past
[admin/coverage.baseline](admin/coverage.baseline). That leaves out the
regions and branches of rind's backends (`rind/src/low/`), which vary with
the CPU the hosted runner draws, Intel or AMD, with or without AVX-512 IFMA,
and with thread races; the functions and copies each tier runs there are the
same from run to run, so they still count. Its log lists each
unrun function and gap as `path:line`, each tier's log carries llvm-cov's
table, and its `coverage.baseline` artifact holds the run's counts, to
commit when tests cover more. A test module's functions don't count. Four
kinds of function are marked `coverage(off)`, each with a comment saying why:
those only constant evaluation runs, such as a table builder behind a
`const`; no-op markers, such as `low::ct`'s release-build ones, whose copies
track their callers rather than any missing test; code only some hosted
runners' CPUs run, such as the GHASH key only Zen 5 builds; and `cfg(test)`
helpers outside a test module.

## Running the tools

On Linux, `just armv7` runs the nightly armv7 job: it builds and lints for
32-bit ARM, then runs the tests with the ARMv8 crypto extension and with NEON
denied, each natively on an aarch64 host whose AArch32 can run it and under
qemu elsewhere, and under qemu's Cortex-A15 with NEON alone. `just qemu <shell>` runs an entry of
the nightly `qemu` job, which lints and tests the portable backend: `s390x`
(big-endian), `riscv64`, `riscv64-musl`, `loongarch64`, `armv6` and
`armv6-softfloat` (the Raspberry Pi 1's core), or `powerpc64le`, `powerpc64`,
and `powerpc` (the last two big-endian) under qemu, or `i686` (32-bit x86)
natively.
`just powerset` runs the `lints` workflow's `powerset` job, nightly and on
dispatch, never on pull requests: clippy over each published crate's library
under every combination of its Cargo features, through cargo-hack, with the
features that change nothing, those that turn on nothing and that no code
names, toggled together as one.
`just miri` runs the weekly `miri` job, the portable backend's tests under
Miri, on x86_64, `just miri s390x-unknown-linux-gnu` big-endian, and
`just miri i686-unknown-linux-gnu` on 32-bit x86.
`nix develop .#ctgrind --command admin/ctgrind` runs the weekly
constant-time checks under valgrind, `nix develop .#sde --command
admin/ct-sde` those of the AVX-512, VAES, and SHA extension code
valgrind cannot run, under Intel SDE, and `nix develop .#ct-qemu --command
admin/ct-qemu` those of the armv7 crypto extension code valgrind hides, under
qemu; on an aarch64 host, `nix develop .#ct-qemu-aarch64 --command
admin/ct-qemu --target aarch64-unknown-linux-gnu` those of the aarch64 code
that runs only with SHA3, once with the `_alt` schedules forced and once with
the narrow-multiplier schedules forced. `nix develop .#binsec --command admin/ct-binsec
[--exact] [test]` has BINSEC prove the region of each `ct_binsec_...` test
constant time for every secret, symbolically, and on aarch64 repeats the
elliptic-curve and 16- and 32-word Montgomery regions with each schedule forced.
`admin/ctgrind` on aarch64 does the same for its whole suite, including fips. None of them but BINSEC, which
sees divisions, can see an instruction whose timing depends on its
operands, so `admin/ct-vartime`, which `just ci --all` runs nightly,
scans its release builds for every architecture it builds for, and its
portable backend's on x86_64 and armv7, for divisions and floating-point arithmetic, and fails on one that `admin/ct-vartime.toml` does
not list as taking only public operands. On the x86_64 backend it also fails
on a multiply Intel's MXCSR configuration dependent timing affects that any
function rind exports reaches on a path that has not entered `rind::low::Mcdt`,
Intel's mitigation, or has left it.
Its `+mul16`, `+soft`, and `+branch` rows scan the 26-bit Poly1305
(`--cfg rind_poly1305_32`) where build.rs builds its products from 16-bit
halves, on armv7, ARMv5TE, and 32-bit RISC-V, for a long multiply, a
multiply routine, a `mul` without bit 31 set on ARMv5TE, and on RISC-V a
branch in `Poly1305::blocks` or `poly1305_32::tag` on a value loaded from
memory other than the stack, or computed from one. Those cores run HACL*'s
Poly1305 until a board times this one; ctgrind runs `poly1305_32`'s tests
on the widening multiply and does not pass `rind_mul16`, so these rows are
the scan of that path.
`admin/esp32s3-poly1305` is the ESP32-S3's row, which runs the 26-bit
Poly1305, since rustc's LLVM cannot disassemble Xtensa: with the esp
toolchain it builds rind at opt-level 3, s, and z, and fails on a division,
floating-point arithmetic, or a call to a multiply, division, or
floating-point routine in `Poly1305::blocks`, `finish`, and
`poly1305_32::tag`, on any branch in `tag`, and on a branch in `blocks` on a
value loaded from memory other than the stack, such as the carry of a
`u64` add, which LLVM emits there as a branch.
The weekly `ctgrind` workflow's `profile` job reruns the valgrind suites and
BINSEC on x86_64 as consumers often build rind: with thin LTO, and at
`opt-level = "z"` with fat LTO and one codegen unit, where LLVM divides by a
constant with `div`, which only BINSEC's division checks tell apart from a
public division. Set `CARGO_PROFILE_RELEASE_LTO=fat` and
`CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1` beside the opt level to reproduce it.
`opt-level = "z"`, where LLVM divides by a constant with `div`, which only
BINSEC's division checks tell apart from a public division.
`admin/ct-vartime` also scans `thumbv6m-none-eabi`, `thumbv7m-none-eabi`, and
`thumbv8m.base-none-eabi`, plus `armv5te-unknown-linux-gnueabi`,
`riscv32i-unknown-none-elf`, and `riscv64imac-unknown-none-elf` built with
M and Zmmul off, the cores whose `build.rs` sets `rind_mul16`,
and armv7's portable build with that cfg forced, and fails on a
variable-time multiply in Poly1305's `blocks` and `finish`, which build
each product from 16-bit halves there. On ARMv5TE it also fails unless every
`mul` and `mla` in those functions takes both operands from `orr #0x80000000`,
and on RISC-V without M it fails on a conditional branch there whose
condition is a masked bit. `armv4t`, `thumbv4t`, `thumbv5te`,
and `riscv32e` take the same cfgs and have no prebuilt standard library in
this toolchain, so they are not separate rows. ctgrind runs
`poly1305_32`'s tests on the widening multiply; it does not pass
`rind_mul16`.
`nix develop .#timing --command admin/timing marvin` runs the Marvin toolkit
against RSA-OAEP decryption. It needs quiet hardware: the weekly `timing`
workflow runs it on GitHub's runners, and a shared host adds noise that no gate
removes.
`nix develop .#prove --command admin/prove` checks rind's HOL Light proofs of
its assembly and the s2n-bignum proofs its fork changes, then translates the Rust under proof to Lean with Aeneas and
checks the proofs in [`proofs/`](proofs/README.md).
On aarch64 macOS, `nix develop .#prove --command admin/prove lean` translates
every target and builds the Lean proofs, so a proof iterates without a
dispatched `prove` run. It cannot run the intrinsic vectors, which need an
x86_64 CPU with AVX2, so it names them as not run and exits nonzero, and
it computes no cache key. The HOL Light proofs, `vg`, and the cosimulation are
not run on macOS.
On a native Windows x86_64 host, in Git for Windows' bash with
[CONTRIBUTING.md](CONTRIBUTING.md#windows)'s setup, `admin/prove lean` runs
without nix or WSL: it runs itself through `admin/windows-shell`, which
provides what the `prove` dev shell does, Charon and Aeneas from
kixel-ai/aeneas's Windows builds of the pinned releases
([UPSTREAM.md](UPSTREAM.md#charon-and-aeneas)). It writes the same
translations as Linux and runs the intrinsic vectors, so it runs every Lean
check, `dalek` too. Like macOS, it computes no cache key, which only the
`prove` workflow on Linux reads. The HOL Light proofs, `vg`, the
cosimulation, and `bytes` are not run on Windows.

On any host, `admin/prove lean Rind.X86_64.AesGcm` (any Lean modules) builds
only those modules and what they import. It regenerates and checks the
translations those imports reach, as `admin/lean-translations` selects them.
A module whose imports reach only committed `Rind` modules, such as
`Rind.X86_64.Simd` or the assembly proofs over `RindIsa`, selects none.
Copy guards run only for selected architectures.
Use bare `admin/prove lean` for Rust quotation checks, fresh kernel replay,
and the rest of the proof suite.

On Linux x86_64 with the espup toolchain and an ESP32-S3 on `RIND_S3_PORT`,
`admin/hw/esp32s3-sha512-hw.sh` builds `admin/hw/esp32s3-sha512-hw`, an
ESP-IDF image, with `esp32s3-sha512-hardware` on and off, flashes each, and
reads its console. On the board it runs FIPS 180-4's SHA-512 known answers,
compares `digest::SHA512` with RustCrypto's `sha2` over every length to 1,024
bytes and the DMA and batch edges, from aligned and unaligned DRAM, flash,
the stack, and PSRAM, with split and chunked updates, cloned and interleaved
contexts, and a concurrent mbedTLS task; times rind and mbedTLS at 16, 243,
1,500, and 16,384 bytes; and checks that with every GDMA TX channel held only
the first digest waits for the SDK's DMA allocation. It writes the PR's
validation section to `.tmp/hw/esp32s3-sha512-hw-<time>/summary.md`. No CI
job has the board.

## Scheduled workflows

The heavy suites run weekly on GitHub's hosted runners: `fuzz`, `ctgrind`,
and `bench` on Saturday, `miri`, `x86-cpu`, `timing`, and the
ESP32-S3 SHA-256 layout and Poly1305 and SHA-512 layout checks on Sunday (UTC),
each hours from the others, as their `cron:` lines set, so no two fill the
organization's 60 concurrent hosted jobs together, and off the hour, which
GitHub delays most. `build`, `sanitizers`, `coverage`, `lints`, `prove`,
`python`, `dart-libraries`, `openssl-libraries`, and `regenerate` run daily, and `Check` runs
`just ci --all` on main's head daily as the backstop for the local `just ci`'s
and the merge queue's diff-scoped gate, and the one run of the modules and the
rest of `rs` (past its tests) that the merge queue leaves out. OpenSSF `Scorecard` scores main on Monday and whenever branch
protection changes, and runs only on main. `prove` also runs each push to main that reaches it,
checking the bytes, and the HOL Light and Lean proofs and the cosimulation
that main has not passed on the same inputs; a release waits for that run to
pass. Each runs on demand with
`gh workflow run <name> --ref <branch>`; a dispatched `bench` measures every
bench target unless `-f benches='aes_gcm sha2'` names the ones to measure,
and each CPU-tier row then times only those of them it covers.
rind-bench's benchmarks are kixel-ai/swole `#[bench]` functions, which the
`swole` that `flake.nix` pins with Valgrind counts and times.
`bench`'s `instructions` job counts each benchmark's instructions under
Valgrind with `swole sim`, and uploads them for Kixel Quest, which bisects a
count that moved by dispatching the workflow with `benchmarks`, the names to
count. Its other jobs time the CPU tiers with `swole bench`. Valgrind
hides AVX-512, VAES, VPCLMULQDQ, and the SHA extensions, and the `bench` shell
sets `VALGRIND_BUG_494162`, so the counts measure the x86_64 tier with AVX2
and ADX, Broadwell's to Cooper Lake's, on any host CPU that has them, and counts
compare only under one `swole` fingerprint. swole fixes the randomness glibc
hands out, and, for aws-lc's hardware entropy, replaces `rdtsc`, `rdtscp`,
`rdrand`, and `rdseed` in a per-job copy of the executable and masks RDRAND
under Valgrind (so `swole sim` refuses a set `OPENSSL_ia32cap`), so each count
repeats exactly on one commit, RSA key generation's included. The job lists the benchmarks natively and counts them
under Valgrind, so it leaves out by name the rows a count would get wrong:
the Graviola handshakes, which assert ADX, and the threaded handshakes,
which count what the scheduler runs. A dispatched
`ctgrind` runs every job unless `-f jobs='x86_64-sde:rsa4096 armv7:no-neon'`
names some, each whole or narrowed to the rows with the named matrix values,
as `sh/select-jobs.sh` describes, and a dispatched `prove` every job unless
`-f jobs='hol-light-armv7 cosim'` names some, which main refuses since a
release takes any passing run there. A dispatched `fuzz` fuzzes and replays
every target unless `-f targets='keys verify'` names the ones to. `alert.yml`
posts a scheduled run that fails, times out, or is cancelled to Discord: a
job past its timeout ends cancelled, so a suite that stops finishing alerts
like one that fails.

[Wycheproof]: https://github.com/C2SP/wycheproof
[CCTV]: https://github.com/C2SP/CCTV
[Miri]: https://github.com/rust-lang/miri
[rust-lang/cargo#8531]: https://github.com/rust-lang/cargo/issues/8531
[BINSEC]: https://github.com/binsec/binsec
[arXiv 2501.04183]: https://arxiv.org/abs/2501.04183
