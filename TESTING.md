# Testing

What checks each primitive rind exports, on each backend and CPU tier it runs on.
[CONTRIBUTING.md](CONTRIBUTING.md#building-and-testing) says how to run the tests,
and [ALGORITHMS.md](ALGORITHMS.md) whose code each tier runs.

A primitive is checked five ways:

- **Vectors**: published known-answer tests, from [Wycheproof] (each file's
  name below, in `thirdparty/vectors/wycheproof/testvectors_v1/`), NIST's CAVP
  (`thirdparty/vectors/cavp/`) and [ACVP](thirdparty/acvp/README.md) samples, the RFCs, [CCTV], and the [aws-lc and BoringSSL
  files](thirdparty/vectors/README.md), run by `cargo nextest run`.
- **Fuzz target**: a `fuzz/fuzzer/` target that compares rind with aws-lc-rs
  and with the row's independent oracle on fuzzed input, and fails on any
  disagreement. aws-lc-rs decides what to accept, and the oracle checks the
  values both accept; where the standard fixes a verdict, as for a tag,
  padding, or a key's encoding, the oracle must reach the same one. Where
  aws-lc-rs lacks the algorithm, the target compares rind with the oracle
  alone. `fuzz.yml` runs each weekly, then
  replays its corpus on every tier and fuzzes it again against the portable
  backend.
- **Differential test**: a test in one of `rind-tests/tests/crosschecks_*.rs`, a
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
  paths need separate coverage. For each VG entry point in `admin/import-vg`,
  the architecture's `Vg*Ct` module proves `<entry point>_ct` from the vendored
  registration. The proof assumes VG's unaudited ISA model, so a routine that
  takes a secret also keeps its trace under valgrind, SDE, or qemu until that
  theorem rests on audited foundations alone; `admin/testing` lists which check
  covers each routine and refuses a retired one. BINSEC checks the
  Rust wrapper with a stub that tests the contract's public inputs, supplies
  symbolic secret outputs and returns success. The harness verifies that
  each region reached its assigned routines under gdb.
  Each harness fixes its public inputs, so it checks the paths those values
  take, except that ChaCha20 and ChaCha20-Poly1305 take every message
  length up to a block and a partial one; and BINSEC's lifter
  merges a branch whose two sides are empty, so it misses a secret branch of
  that shape ([arXiv 2501.04183]).
  Of the variable-time instructions, only BINSEC sees any, divisions;
  `admin/ct-vartime` scans the release builds for all of them. Where a cell
  cites s2n-bignum's `_SAFE` theorems, they prove the routines they cover
  constant time for every input, including variable-time instructions, and
  `admin/prove bytes` checks that rind runs the code they are about, except
  x86_64 `bignum_mul_p521`, whose rewrite `admin/prove lean` binds to them
  through a Lean equivalence proof.
- **Zeroing**: a `rind-tests/tests/zeroing.rs` test that drops each value owning
  the primitive's secrets and fails on any of its
  bytes left nonzero. It runs on every tier, native runner, and Windows.
  `rind-tests/tests/heap_scratch.rs` checks the heap blocks each private-key
  operation frees: it runs each under two keys with the same public inputs
  and fails on a freed block whose bytes differ between them, since those
  vary with the key, and fails on any nonzero block key generation frees.
  Refused inputs, such as a forged ciphertext or a corrupt key,
  run through the same checks.
  It runs wherever the zeroing tests do, RSA key generation only in the
  nightly native and portable runs, and on wasm only for RSA-2048.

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
from the [primitive list](#primitives), when the list names one the code lacks,
or when an entry names no independent oracle or a crate rind does not depend on for its tests.

## Tiers

The tests run the vectors and the differential tests together, so each
tier's row says where all of them run, which fuzz targets reach it, and which
constant-time checks. A primitive's cell on a tier is its entry in the
[primitive list](#primitives) narrowed to what the tier's row runs. A
"denied" tier is the runner's CPU with `RIND_CPU_DISABLE_*` hiding features,
as `build.yml`, `ctgrind.yml`, and `sh/fuzz-replay.sh` set them; an SDE tier is
an Intel SDE CPU model, as `admin/x86-cpu` names them.

| Backend | Tier | Vectors and differential tests | Fuzz targets | Constant time |
|---|---|---|---|---|
| x86_64 | AVX-512 (Ice Lake and later, Zen 4 and 5) | SDE: Cannon Lake (RSA only), Ice Lake server (without FP16), Granite Rapids, Nova Lake | SDE: Diamond Rapids; the runner's tier, when it has AVX-512 | `admin/ct-sde`: AES-GCM, RSA, ChaCha20, Poly1305, Keccak, ML-DSA, HMAC-SHA384 and -SHA512 key setup, X25519, Ed25519, Argon2, and verified-garbage's ML-KEM-768 and P-256 ECDH |
| x86_64 | AVX-IFMA without AVX-512 (Sierra Forest, Arrow Lake, Lunar Lake) | SDE: Arrow Lake, Sierra Forest; denied | SDE: Diamond Rapids, AVX-512 denied | `admin/ct-sde`: X25519; `admin/ctgrind` never takes it, as valgrind reports `cpuid` leaf 7 subleaf 1 as zero, hiding AVX-IFMA; `admin/ct-binsec`: denied |
| x86_64 | VAES without AVX-512 (Alder Lake, Arrow Lake, Zen 3) | SDE: Alder Lake, Arrow Lake, Sierra Forest; the runner, when Zen 3 | SDE: Diamond Rapids, denied; the runner's tier, when Zen 3; denied, when it has AVX-512 | `admin/ct-sde`: AES-GCM, AES-CTR, AES-CBC |
| x86_64 | SHA extensions (Goldmont, Cannon Lake and later, Zen) | SDE: Goldmont and later | SDE: Diamond Rapids; the runner's tier | `admin/ct-sde`: HMAC |
| x86_64 | AVX2 and ADX, no SHA extensions or VAES (Broadwell to Cooper Lake) | SDE: Skylake server; denied | denied | ctgrind: valgrind hides AVX-512, VAES, and the SHA extensions, so the runner's own run lands here |
| x86_64 | AVX2 without ADX (Haswell) | SDE: Haswell; denied | denied | ctgrind: denied (`no-adx`) |
| x86_64 | AVX without AVX2 (Sandy and Ivy Bridge, Bulldozer, Jaguar) | SDE: Sandy Bridge, which runs Intel's AVX SHA; denied, which runs other vendors' | denied | ctgrind: denied (`no-avx2`); Intel's AVX SHA, which GitHub's AMD runners never pick, in the SHA `paths_match` tests |
| x86_64 | AES-NI without AVX (Westmere, Silvermont, Goldmont) | SDE: Westmere, Goldmont; denied | denied | ctgrind: denied (`no-avx`) |
| x86_64 | SSSE3 without AES-NI (Core 2, Nehalem) | SDE: Merom, Nehalem; denied | denied | ctgrind: denied (`no-aes`) |
| x86_64 | SSE2 (Pentium 4, `qemu64`) | SDE: Prescott; denied | denied | ctgrind: denied (`no-ssse3`) |
| aarch64 | crypto extension, SHA-512 and SHA-3 instructions, and SVE2 where the CPU has it (Graviton 3, Apple M; Cobalt 100 with SVE2) | `build.yml` on the arm64 runners | the arm64 runner | `admin/ct-qemu`: AES inverse key setup, eight-way AES-GCM, HMAC and PBKDF2 over SHA-384 and SHA-512, SHA3's Keccak kernels, ML-KEM, and verified-garbage's SVE2 ChaCha20 and its SVE2 and NEON ChaCha20-Poly1305; ctgrind for the rest, as the next row |
| aarch64 | crypto extension without SHA-3 or SVE2 (Graviton 2, Raspberry Pi 5) | denied | denied | ctgrind on the arm64 runner, which valgrind hides SHA3 and SVE2 from |
| aarch64 | no crypto extension (Raspberry Pi 4) | denied | denied | ctgrind: denied (`aarch64-portable`); `admin/ct-binsec`: denied |
| armv7 | crypto extension (most 32-bit Android) | `just armv7`: natively on an aarch64 host whose AArch32 has the extension, such as most of GitHub's arm64 runners, else qemu `max`, as `build.yml` on main | the arm64 runner: natively where its CPU's AArch32 has the extension, else qemu `max` | `admin/ct-qemu`: AES, AES-CBC, AES-KW, AES-GCM, HMAC |
| armv7 | NEON without the crypto extension | `just armv7`: qemu Cortex-A15 | denied | ctgrind on the arm64 runner, which valgrind hides the crypto extension from |
| armv7 | no NEON | `just armv7`: denied, natively on an aarch64 host that runs AArch32 code, else on qemu Cortex-A15 | denied | ctgrind: denied (`no-neon`) |
| portable | forced on x86_64 (`--cfg rind_portable`) | `just portable`: clippy and release vectors and differential tests | `fuzz.yml`'s `fuzz-portable` job: every target, from the x86_64 corpus and a corpus of its own | ctgrind: the `portable` job forces this backend, in release and debug builds; the schedule skips the 32-bit limbs' debug row, which a dispatch naming it runs |
| portable | 32-bit x86 (`i686`) | `build.yml`'s `i686-windows` and `android (i686-linux-android)` jobs | the forced run's, of the same code built for x86_64 | ctgrind's unit suite, natively (`portable-targets`) |
| portable | big-endian s390x | `just qemu s390x`: clippy and release vectors and differential tests under qemu | as above | ctgrind's unit suite under the target's valgrind on qemu (`portable-targets`) |
| portable | riscv64gc Linux | `just qemu riscv64`: as s390x | as above | as s390x |
| portable | PowerPC Linux (32-bit and 64-bit) | none: `admin/ct-vartime` builds it nightly | as above | none: s390x covers big-endian, and [platforms](docs/platforms.md) lists curve25519-dalek's branches on 32-bit |
| portable | LoongArch64 Linux | none: `admin/ct-vartime` builds it nightly | as above | `admin/ct-qemu` under qemu-loongarch64 (`loongarch64-qemu`), since valgrind has no LoongArch port: the `ct_qemu` tests the rows below name for loongarch64 |
| portable | ARMv5TE (Android) and ARMv6 Linux | `build.yml`'s `android (arm-linux-androideabi)` job for ARMv5TE, unit tests only for ARMv6 | as above | ctgrind's unit suite on hard-float ARMv6 on the arm64 runner (`armv6`), forced x86_64 portable build for ARMv5TE |
| portable | ARMv6-M without an OS (`thumbv6m-none-eabi`) | none: `just ci` builds it | as above | ctgrind: the cases `rind-tests/thumbv6m` names, under ARM's memcheck on qemu-arm (`thumbv6m`) |
| portable | wasm32-wasip2 and wasm32-unknown-unknown | `just wasm`: release vectors, and rind-rustls's and rind-ring's tests, under wasmtime, then the adapters' tests on the browser's target in Node, in the nightly `build.yml`; no differential tests, since aws-lc does not build for wasm, and `just portable` runs the same Rust against it | as above | unchecked: a wasm engine compiles rind again, and its JIT may turn a select into a branch |

## Vector suites

`aws_lc::NAME` and `cctv::NAME` below are tests in
[`rind-tests/tests/it/aws_lc.rs`](rind-tests/tests/it/aws_lc.rs) and
[`rind-tests/tests/it/cctv.rs`](rind-tests/tests/it/cctv.rs). The former reads the files under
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
each Montgomery and RSAZ routine of the backend that takes the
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
neither as rind uses them.

These suites run wherever the [tier table](#tiers) runs the tests, including
the forced portable backend. The nightly `build.yml` runs the million-case
accumulation once per distinct ML-KEM-768 path in native release builds and
through `just portable`. Every CPU mask checks dispatch and the 10,000-case
digest. The tier loop reruns the TLS and DTLS adapters on the AES-denied mask
to exercise their ChaCha20-Poly1305 preference. `just armv7` and
`x86-cpu.yml`'s SDE models use the default 10,000 cases in release builds.

## Undefined behavior

The weekly `miri` workflow, or `just miri TARGET`, runs the portable
backend's tests under [Miri], forced on x86_64, again as
big-endian `s390x-unknown-linux-gnu`, and as `i686-unknown-linux-gnu`, whose
32-bit limbs and pointers no other Miri run takes. Miri fails a test on undefined behavior,
such as a key type's wipe leaving an invalid value for the drop that follows,
a misaligned or out-of-bounds pointer, or a data race in `ReuseCache` or `WaitOnce`, in rind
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

Miri runs one thread schedule per test. `cargo test -p rind-loom`
(`admin/loom`), in `just ci`, compiles `ReuseCache` from rind's own file over
[loom](https://docs.rs/loom)'s atomics and runs two threads through every order
of their steps that the C11 memory model allows, and three within a bound on
preemptions. The Lean proofs of ECDSA and ML-DSA assume of its atomics only what
those tests check.

## Sanitizers

The nightly `sanitizers` workflow runs the native backends' tests under
the sanitizers Rust offers, for the Rust code Miri cannot run: the x86_64
and aarch64 backends' glue. Neither sees inside assembly. rind compiles no C,
so UndefinedBehaviorSanitizer, a C compiler's, has nothing to check;
Miri and debug builds' overflow checks find Rust's undefined behavior.

- **AddressSanitizer**, on the x86_64 and arm64 runners, fails an
  out-of-bounds or freed access in the workspace's tests, then in rind's
  unit tests on each denied tier (`sh/cpu-tiers.sh`), whose fallbacks
  include Rust ones. It leaves out leaks, since tests leak on purpose, and
  the doctests, since a cross build's doctests lose build scripts' library
  directories ([rust-lang/cargo#8531]). It links Rust's own runtime, which,
  unlike Ubuntu's, locks its allocator across fork, so a forked test child
  does not deadlock in it. `rind-loom` builds without stack redzones, which
  report falsely on loom's own thread stacks (UPSTREAM.md, "Loom hides its
  threads' stacks from AddressSanitizer").
- **ThreadSanitizer**, on x86_64, fails a data race in rind's unit tests,
  among them those that share keys across threads
  (`unit::high::signature::keys_shared_across_threads`). rind's fork tests, whose
  children start no thread, run.

## Primitives

On the hot x86_64 and aarch64 tiers, every assembly routine used by ML-KEM,
ML-DSA, X-Wing and SHA-3 has a machine-checked constant-time proof except
the variable-time rejection samplers. For ML-KEM and ML-DSA matrix sampling
and ML-DSA eta sampling, s2n-bignum’s `_SAFE` theorems prove only memory bounds.
ctgrind checks that eta sampling reveals only which nibbles it accepts:
`mid::mldsa::acvp_key_gen` and `low::*::mldsa::eta_marks_spare_accepted_values`.
X-Wing shares the routines in the ML-KEM-768, X25519 and SHA-3 entries.
The entries below pair the assembly proofs with BINSEC checks of the Rust
wrappers. Where BINSEC substitutes a contract for a routine, the assembly
proof covers the routine itself.

Each “none” explains the gap or links the quest that fills it.
Verification and encryption under a public key handle no secret, so their
constant-time and zeroing fields are empty by design. A primitive that marks a
secret names a zeroing test, or says why it has none.

### AES-GCM

- **Exports** `aead::{Algorithm, Key, Nonce, Sealer, Tag, AES_128_GCM, AES_192_GCM,
  AES_256_GCM}`, `aead::gcm::{Iv, Key, Tag, TagLength}`
- **Vectors** `aes_gcm_test`, `aes_gmac_test` (both also sealed in random pieces by the sealer),
  `cavp/gcm`, `aws_lc::aead`, `aws_lc::cipher`, `aws_lc::gcm`, ACVP: `unit::aead::gcm::acvp`
- **Fuzz target** `fuzz::aead`, with any IV and tag length; `fuzz::sealer`, in pieces the fuzzer
  picks
- **Differential test** `crosschecks_symmetric::aead::aes_gcm`,
  `crosschecks_symmetric::aead::aes_gcm_every_length`,
  `crosschecks_symmetric::aead::aes_gcm_any_iv`, `crosschecks_symmetric::aead::sealer`,
  `crosschecks_symmetric::aead::sealer_block_boundaries`
- **Independent oracle** RustCrypto's `aes-gcm`; any IV and tag length: SP 800-38D's
  construction over RustCrypto's `aes`, `ghash`, and `ctr`
- **Constant time** ctgrind: sealing in pieces `mid::gcm_sealer::test::pieces_match_one_shot`,
  `low::x86_64::aes_gcm::test::paths_match_128`, `low::x86_64::aes_gcm::test::paths_match_192`,
  `low::x86_64::aes_gcm::test::paths_match_256`, `low::x86_64::aes_gcm::test::counter_wraps`,
  `low::x86_64::ghash::test::hash_blocks_matches_model`,
  `low::aarch64::aes_gcm::kernels_match_composed`, armv7 and portable keys
  `mid::portable::aes_gcm::new`; SDE: `low::x86_64::aes_gcm::test::ct_sde_aes128_gcm`,
  `low::x86_64::aes_gcm::test::ct_sde_aes192_gcm`,
  `low::x86_64::aes_gcm::test::ct_sde_aes256_gcm`,
  `low::x86_64::aes_gcm::test::ct_sde_aes_gcm_vaes_avx2`,
  `low::x86_64::aes_gcm::test::ct_sde_aes_gcm_vg`,
  `low::x86_64::ghash::test::ct_sde_ghash_clmul`. [VgAesGcmCt](proofs/Rind/X86_64/VgAesGcmCt.lean)
  covers x86_64's preparation, seal and open. BINSEC checks their wrapper in
  `low::x86_64::aes_gcm_vg::ct_binsec_aes_gcm_prepared`. QEMU runs `mid::portable::aes_gcm::ct_qemu_aes_gcm`
  and `low::aarch64::aes_gcm::ct_qemu_aes_gcm`.
  HOL Light checks the branch and memory-access traces of armv7's crypto-extension [key
  setup](proofs/hol-light/armv7/aes_hw_set_key.ml),
  [CTR](proofs/hol-light/armv7/aes_hw_ctr32_encrypt_blocks.ml), and GHASH
  [init](proofs/hol-light/armv7/gcm_init_v8.ml) and
  [update](proofs/hol-light/armv7/gcm_ghash_v8.ml); BINSEC: `test::binsec::ct_binsec_aes_gcm`,
  using the [aarch64 NEON GHASH update contract](proofs/Rind/Aarch64/GhashNeonCt.lean). Lean
  also proves the traces of NEON GHASH setup, of
  [PCLMULQDQ GHASH](proofs/Rind/X86_64/HashBlocks.lean) and
  [its key's powers](proofs/Rind/X86_64/KeyPowers.lean), of
  [AES-NI's counter mode](proofs/Rind/X86_64/AesCtr.lean), of
  [PMULL GHASH setup and update](proofs/Rind/Aarch64/GhashPmullAsm.lean), of the
  [one-pass routines for short messages](proofs/Rind/Aarch64/AesGcmShortAsm.lean) and of the VPAES calls
  listed below; qemu on
  loongarch64: `test::qemu::ct_qemu_aes_gcm`
- **Zeroing** `zeroing::aead`

### ChaCha20-Poly1305

- **Exports** `aead::{Algorithm, Key, Nonce, Sealer, Tag, CHACHA20_POLY1305}`
- **Vectors** `chacha20_poly1305_test` (also sealed in random pieces by the sealer),
  `aws_lc::aead`, standalone Poly1305: `low::generic::poly1305::aws_lc`,
  `low::x86_64::poly1305::test::aws_lc`, `low::generic::poly1305_32::aws_lc`,
  `low::generic::poly1305_32::rfc8439`, `low::generic::poly1305_32::finish_carries_far`
- **Fuzz target** `fuzz::aead`; `fuzz::sealer`, in pieces the fuzzer picks
- **Differential test** `crosschecks_symmetric::aead::chacha20_poly1305`,
  `crosschecks_symmetric::aead::sealer`, `crosschecks_symmetric::aead::sealer_block_boundaries`
- **Independent oracle** RustCrypto's `chacha20poly1305`
- **Constant time** ctgrind: the key `mid::chacha20poly1305::new`, sealing in pieces
  `mid::chacha20poly1305::test::pieces_match_one_shot`,
  `low::x86_64::chacha20poly1305::paths_match`,
  `low::x86_64::poly1305::test::stream_matches_26_bit_limbs_across_splits`,
  `low::x86_64::poly1305::test::ones_carry_far`,
  `low::aarch64::chacha20poly1305::matches_separate_passes`,
  `low::arm::chacha_armv4::neon_matches_nohw`, `low::arm::poly1305::neon_matches_portable`,
  `low::generic::poly1305_32::matches_hacl_and_generic`,
  `low::generic::mul16::matches_the_wide_product`. Lean checks VG's
  IFMA, NEON and SVE2 seal and open in VgChaCha20Poly1305Ct for
  [x86_64](proofs/Rind/X86_64/VgChaCha20Poly1305Ct.lean) and [aarch64](proofs/Rind/Aarch64/VgChaCha20Poly1305Ct.lean).
  VgPoly1305Ct covers the x86_64 AVX2 and IFMA update routines
  ([proofs/Rind/X86_64/VgPoly1305Ct.lean](proofs/Rind/X86_64/VgPoly1305Ct.lean)).
  SDE: `low::x86_64::poly1305::test::ct_sde_poly1305`,
  `low::x86_64::chacha20poly1305::ct_sde_chacha20poly1305`; qemu, VG's SVE2 and NEON seal and open:
  `low::aarch64::chacha20poly1305::ct_qemu_chacha20poly1305`; aws-lc's NEON routines are covered in [ChaCha20Poly1305Asm](proofs/Rind/Aarch64/ChaCha20Poly1305Asm.lean).
  The IFMA and NEON wrappers run in `low::x86_64::chacha20poly1305::ct_binsec_chacha20poly1305_ifma`
  and `test::binsec::ct_binsec_chacha20_poly1305_neon`, and both Poly1305 updates' in
  `low::x86_64::poly1305::test::ct_binsec_poly1305_vg`.
  BINSEC: `test::binsec::ct_binsec_chacha20_poly1305`, incremental sealing with 1024- and
  1089-byte pieces on x86_64 (AVX2 where available) and aarch64 (scalar) in
  `test::binsec::ct_binsec_chacha20_poly1305_sealer`, and on aarch64 the Rust around VG's SVE2
  seal and open, each stubbed by its contract, `test::binsec::ct_binsec_chacha20_poly1305_vg`;
  qemu on loongarch64: `test::qemu::ct_qemu_chacha20_poly1305`
- **Zeroing** `zeroing::aead`

### XChaCha20-Poly1305

- **Exports** `aead::{RandomizedNonceKey, RandomNonce}`
- **Vectors** `xchacha20_poly1305_test`, draft-irtf-cfrg-xchacha:
  `mid::xchacha20poly1305::test_vector`, `aws_lc::aead`
- **Fuzz target** `fuzz::xchacha`
- **Differential test** `crosschecks_symmetric::aead::xchacha20_poly1305`
- **Independent oracle** RustCrypto's `chacha20poly1305`
- **Constant time** ctgrind: the key `mid::xchacha20poly1305::new`, the rolled 32-bit body
  `low::generic::chacha20::rolled_hchacha_matches_rounds`; BINSEC:
  `test::binsec::ct_binsec_xchacha20_poly1305`; qemu on loongarch64:
  `test::qemu::ct_qemu_chacha20_poly1305`
- **Zeroing** `zeroing::aead`

### QUIC header protection

- **Exports** `aead::quic::{Algorithm, AES_128, AES_256, CHACHA20, HeaderProtectionKey,
  SAMPLE_LEN}`
- **Vectors** RFC 9001: `unit::aead::quic::rfc9001`
- **Fuzz target** `fuzz::cipher`
- **Differential test** `crosschecks_symmetric::cipher::quic_header_protection_mask`
- **Independent oracle** RFC 9001's masks over RustCrypto's `aes` and `chacha20`
- **Constant time** ctgrind: AES's key, as below, and ChaCha20's `mid::chacha20::new`; qemu:
  `mid::aes::ct_qemu_aes`; BINSEC: `test::binsec::ct_binsec_quic_header_protection`; qemu on
  loongarch64: `test::qemu::ct_qemu_chacha20_poly1305`
- **Zeroing** `zeroing::aead`

### AES block

- **Exports** `cipher::{Aes, Algorithm, AES_128, AES_192, AES_256}`
- **Vectors** `aws_lc::aes`, `aws_lc::cipher`, ACVP: `mid::aes::acvp_ecb`
- **Fuzz target** `fuzz::cipher`
- **Differential test** `crosschecks_symmetric::cipher::aes_block`
- **Independent oracle** RustCrypto's `aes`
- **Constant time** ctgrind: `mid::aes::expand_key`, `mid::aes::encrypt_block`; qemu:
  `mid::aes::ct_qemu_aes` and `low::aarch64::aes::test::ct_qemu_aes_inverse_schedule`;
  Lean checks [AArch64 block, AES-128, AES-192 and AES-256 expansion and inverse schedule traces](proofs/Rind/Aarch64/AesBlock.lean).
  HOL Light checks the branch and memory-access traces of armv7's
  crypto-extension [key setup](proofs/hol-light/armv7/aes_hw_set_key.ml) and [block
  cipher](proofs/hol-light/armv7/aes_hw_encrypt.ml). Lean checks [aarch64 VPAES key setup and
  block traces](proofs/Rind/Aarch64/VpaesCt.lean) in both directions. BINSEC:
  `test::binsec::ct_binsec_aes`; qemu on loongarch64: `test::qemu::ct_qemu_aes`
- **Zeroing** `zeroing::cipher`

### AES-CTR

- **Exports** `cipher::AesCtr`
- **Vectors** RFC 3711: `mid::aes::srtp_aes_cm`, `aws_lc::cipher`, ACVP: `mid::aes::acvp_ctr`
- **Fuzz target** `fuzz::cipher`
- **Differential test** `crosschecks_symmetric::cipher::aes_ctr`
- **Independent oracle** RustCrypto's `ctr`
- **Constant time** ctgrind: `mid::aes::expand_key`, `mid::aes::apply_keystream`.
  Lean covers VAES in [VgAesCtrCt](proofs/Rind/X86_64/VgAesCtrCt.lean) and BINSEC checks
  `low::x86_64::aes_ctr::ct_binsec_aes_ctr_vaes`; SDE:
  `low::x86_64::aes_ctr::ct_sde_aes_ctr_vaes_avx2`; qemu:
  `mid::aes::ct_qemu_aes`; proof: the branch and memory-access traces of armv7's
  crypto-extension [key setup](proofs/hol-light/armv7/aes_hw_set_key.ml) and
  [CTR](proofs/hol-light/armv7/aes_hw_ctr32_encrypt_blocks.ml). Lean checks the [aarch64 VPAES
  CTR trace](proofs/Rind/Aarch64/VpaesModes.lean). BINSEC: `test::binsec::ct_binsec_aes`; qemu
  on loongarch64: `test::qemu::ct_qemu_aes`
- **Zeroing** `zeroing::cipher`

### AES-CBC

- **Exports** `cipher::{AesCbcDecryptingKey, AesCbcEncryptingKey, CbcIv}`
- **Vectors** `aes_cbc_pkcs5_test`, `aws_lc::cipher`, ACVP: `mid::aes_cbc::acvp`
- **Fuzz target** `fuzz::aes_cbc`
- **Differential test** `crosschecks_symmetric::cipher::aes_cbc_pkcs7`,
  `crosschecks_symmetric::cipher::aes_cbc_unpadded`
- **Independent oracle** RustCrypto's `cbc`
- **Constant time** ctgrind: the key `mid::aes_cbc::new`; SDE: the VAES decryption,
  `low::x86_64::aes_cbc::ct_sde_aes_cbc_vaes_avx2`; Lean: the VAES decryption's branch and
  address trace, in proofs/Rind/X86_64/AesCbcVaesAsm.lean; qemu:
  `mid::aes_cbc::ct_qemu_aes_cbc`; proof: the branch and memory-access traces of armv7's
  crypto-extension [key setups](proofs/hol-light/armv7/aes_hw_set_key.ml) and
  [CBC](proofs/hol-light/armv7/aes_hw_cbc_encrypt.ml), both directions. Lean checks the [aarch64
  VPAES CBC traces](proofs/Rind/Aarch64/VpaesModes.lean) in both directions. BINSEC:
  `test::binsec::ct_binsec_aes_cbc`; qemu on loongarch64: `test::qemu::ct_qemu_aes`
- **Zeroing** `zeroing::cipher`

### ChaCha20

- **Exports** `cipher::ChaCha20`
- **Vectors** `chacha20_counter_test`, RFC 8439: `mid::chacha20::rfc8439`
- **Fuzz target** `fuzz::cipher`
- **Differential test** `crosschecks_symmetric::cipher::chacha20_keystream`,
  `crosschecks_symmetric::cipher::chacha20_every_length`
- **Independent oracle** RustCrypto's `chacha20`
- **Constant time** ctgrind: the key `mid::chacha20::new`, `low::x86_64::chacha20::paths_match`,
  `low::aarch64::chacha20::test::paths_match`, `low::arm::chacha_armv4::neon_matches_nohw`; Lean: the
  Linux x86_64 SSSE3 routine's [branch and address
  trace](proofs/Rind/X86_64/ChaCha20Ssse3.lean). Lean checks VgChaCha20Ct for
  [x86_64](proofs/Rind/X86_64/VgChaCha20Ct.lean) and [aarch64](proofs/Rind/Aarch64/VgChaCha20Ct.lean).
  BINSEC runs `low::x86_64::chacha20::ct_binsec_chacha20_vg` and
  `low::aarch64::chacha20::test::ct_binsec_chacha20_vg` for initialization and apply.
  SDE: `low::x86_64::chacha20::ct_sde_chacha20`; qemu:
  `low::aarch64::chacha20::test::ct_qemu_chacha20`; BINSEC: `test::binsec::ct_binsec_chacha20`;
  qemu on loongarch64: `test::qemu::ct_qemu_chacha20_poly1305`
- **Zeroing** `zeroing::cipher`

### AES-KW, AES-KWP

- **Exports** `key_wrap::{AesKek, Mode, AES_128, AES_192, AES_256}`
- **Vectors** `aes_wrap_test`, `aes_kwp_test`, `aws_lc::aes`, ACVP: `mid::aes_kw::acvp_kw`,
  `mid::aes_kw::acvp_kwp`
- **Fuzz target** `fuzz::key_wrap`
- **Differential test** `crosschecks_symmetric::key_wrap::wrap_and_unwrap`,
  `crosschecks_symmetric::key_wrap::wrap_and_unwrap_padded`
- **Independent oracle** RustCrypto's `aes-kw`
- **Constant time** ctgrind: the key `mid::aes_kw::new`; qemu: `mid::aes_kw::ct_qemu_aes_kw`;
  BINSEC: `test::binsec::ct_binsec_aes_kw`; qemu on loongarch64: `test::qemu::ct_qemu_aes`
- **Zeroing** `zeroing::key_wrap`

### MD5

- **Exports** `digest::legacy::MD5`
- **Vectors** RFC 1321: `unit::high::digest::rfc1321`
- **Fuzz target** `fuzz::legacy`
- **Differential test** `crosschecks_symmetric::hashes_match`,
  `crosschecks_symmetric::hashes_every_length`
- **Independent oracle** RustCrypto's `md-5`
- **Constant time** ctgrind: `unit::high::digest::secret_message`; BINSEC:
  `test::binsec::ct_binsec_digest`; qemu on loongarch64: `test::qemu::ct_qemu_digest`
- **Zeroing** none: a digest context is not wiped

### SHA-1

- **Exports** `digest::legacy::SHA1`
- **Vectors** `cavp-sha1`
- **Fuzz target** `fuzz::legacy`
- **Differential test** `crosschecks_symmetric::hashes_match`,
  `crosschecks_symmetric::hashes_every_length`
- **Independent oracle** RustCrypto's `sha1`
- **Constant time** ctgrind: `unit::high::digest::secret_message`, each x86_64 path
  `low::x86_64::sha1::paths_match_generic`; SDE and qemu: through HMAC; BINSEC:
  `test::binsec::ct_binsec_digest`; proof: the branch and memory-access traces of armv7's
  [crypto-extension, NEON, and integer routines](proofs/hol-light/armv7/sha1_armv4.ml) and aarch64's
  [crypto-extension and scalar routines](proofs/Rind/Aarch64/Sha1Sail.lean); qemu on
  loongarch64: `test::qemu::ct_qemu_digest`
- **Zeroing** none: a digest context is not wiped

### SHA-2

- **Exports** `digest::{Algorithm, Context, Digest, digest, SHA256, SHA384, SHA512, SHA512_256}`
- **Vectors** `cavp/sha2`, ACVP: `unit::high::digest::acvp_sha256`,
  `unit::high::digest::acvp_sha384`, `unit::high::digest::acvp_sha512`,
  `unit::high::digest::acvp_sha512_256`
- **Fuzz target** `fuzz::sha2`
- **Differential test** `crosschecks_symmetric::hashes_match`,
  `crosschecks_symmetric::hashes_every_length`
- **Independent oracle** RustCrypto's `sha2`
- **Constant time** ctgrind: `unit::high::digest::secret_message`, the portable SHA-256 and SHA-512
  `low::portable::sha::sha256_compression_matches_rustcrypto`, `low::generic::sha256::fips180`,
  `low::generic::sha256::keyed_states`, `low::generic::sha512::fips180`, and
  `low::generic::sha512::keyed_states`, the microcontrollers' rolled SHA-512
  `low::generic::sha512_rolled::fips180_abc`, each x86_64 path
  `low::x86_64::sha256::paths_match_generic`, `low::x86_64::sha512::paths_match_nohw`; SDE:
  SHA-256 through HMAC; qemu: through HMAC.
  On aarch64, [VgSha512Ct](proofs/Rind/Aarch64/VgSha512Ct.lean) and `low::aarch64::sha512::ct_binsec_sha512_vg` cover SHA-512 compression.
  Lean checks the [aarch64 scalar SHA-256
  trace](proofs/Rind/Aarch64/Sha256ScalarAsm.lean). BINSEC: `test::binsec::ct_binsec_digest`;
  qemu on loongarch64: `test::qemu::ct_qemu_digest`
- **Zeroing** none: a digest context is not wiped

### SHA-3

- **Exports** `digest::{SHA3_256, SHA3_384, SHA3_512}`
- **Vectors** `cavp/sha3`, ACVP: `unit::high::digest::acvp_sha3_256`,
  `unit::high::digest::acvp_sha3_384`, `unit::high::digest::acvp_sha3_512`
- **Fuzz target** `fuzz::sha3`
- **Differential test** `crosschecks_symmetric::hashes_match`,
  `crosschecks_symmetric::hashes_every_length`
- **Independent oracle** RustCrypto's `sha3`
- **Constant time** ctgrind: `unit::high::digest::secret_message`; Lean: the branch and address
  traces of s2n-bignum's x86_64 scalar and four-way Keccak-f1600 in
  [S2nKeccakCt](proofs/Rind/X86_64/S2nKeccakCt.lean) and
  [S2nMlKemCt](proofs/Rind/X86_64/S2nMlKemCt.lean); proof: on aarch64, s2n-bignum's _SAFE
  theorems, for the routines [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems)
  lists with one; qemu: `low::aarch64::sha3_keccak_nof4_f1600::ct_qemu_sha3_kernels`, and
  aarch64's SHA3 kernels through ML-KEM; BINSEC: `test::binsec::ct_binsec_digest`; qemu on
  loongarch64: `test::qemu::ct_qemu_digest`
- **Zeroing** none: a digest context is not wiped

### HMAC

- **Exports** `hmac::{Algorithm, Context, Key, Tag, sign, verify, HMAC_SHA256, HMAC_SHA384,
  HMAC_SHA512}`, `hmac::legacy::HMAC_SHA1`
- **Vectors** `hmac_sha*_test`, `cavp/hmac`, `aws_lc::hmac`, ACVP: `unit::high::hmac::acvp`
- **Fuzz target** `fuzz::legacy`, `fuzz::sha2`
- **Differential test** `crosschecks_symmetric::hmac_matches`, and, on x86_64 with AVX-512 FP16,
  where only the x86-cpu workflow's SDE models give a test one,
  `high::hmac::key_setup_routine_matches_compression` for pyca/verified-garbage's key setup
  against rind's compressions
- **Independent oracle** RustCrypto's `hmac`
- **Constant time** ctgrind: `high::hmac::secret_key_and_message`; SDE:
  `high::hmac::ct_sde_hmac`, `high::hmac::ct_sde_key_fp16`. [VgHmacCt](proofs/Rind/X86_64/VgHmacCt.lean) covers key setup for SHA-384 and
  SHA-512 with `high::hmac::ct_binsec_hmac_key_vg`. qemu: `high::hmac::ct_qemu_hmac` on armv7,
  `high::hmac::ct_qemu_hmac_sha512_vg` on aarch64.
  BINSEC: `test::binsec::ct_binsec_hmac`; qemu on loongarch64: `test::qemu::ct_qemu_hmac`
- **Zeroing** `zeroing::hmac`

### HKDF

- **Exports** `hkdf::{Algorithm, KeyType, Prk, Salt, HKDF_SHA256, HKDF_SHA384, HKDF_SHA512}`,
  `hkdf::legacy::HKDF_SHA1`
- **Vectors** `hkdf_sha*_test`, RFC 5869: `high::hkdf::test::rfc5869`, ACVP's SP 800-56C KDA:
  `unit::high::hkdf::acvp_kda`
- **Fuzz target** `fuzz::hkdf`
- **Differential test** `crosschecks_symmetric::hkdf::matches`,
  `crosschecks_symmetric::hkdf::keys`
- **Independent oracle** RustCrypto's `hkdf`, which refuses a PRK shorter than the hash, so
  aws-lc-rs alone checks those
- **Constant time** ctgrind: `unit::high::hkdf::secret_ikm`; BINSEC:
  `test::binsec::ct_binsec_hkdf`; qemu on loongarch64: `test::qemu::ct_qemu_hkdf`
- **Zeroing** `zeroing::hkdf`

### PBKDF2

- **Exports** `pbkdf2::{Algorithm, Secret, PBKDF2_HMAC_SHA256, PBKDF2_HMAC_SHA384,
  PBKDF2_HMAC_SHA512}`, `pbkdf2::legacy::PBKDF2_HMAC_SHA1`
- **Vectors** `pbkdf2_hmacsha*_test`
- **Fuzz target** `fuzz::pbkdf2`
- **Differential test** `crosschecks_symmetric::pbkdf2::matches`, and on aarch64
  `high::pbkdf2::vg_matches_rind` for pyca/verified-garbage's routine against rind's loop
- **Independent oracle** RustCrypto's `pbkdf2`
- **Constant time** ctgrind: `high::pbkdf2::secret_password`, on aarch64 over both rind's loop
  and verified-garbage's routine; SDE: `high::pbkdf2::ct_sde_pbkdf2_hmac_sha256` for the SHA-256
  round loop on the SHA extensions. [VgPbkdf2Ct](proofs/Rind/Aarch64/VgPbkdf2Ct.lean) covers the four HMAC variants
  with `low::aarch64::pbkdf2_vg::test::ct_binsec_pbkdf2_vg`; qemu, over SHA-384 and SHA-512:
  `high::pbkdf2::ct_qemu_pbkdf2`.
  BINSEC: `test::binsec::ct_binsec_pbkdf2`; qemu on loongarch64:
  `test::qemu::ct_qemu_pbkdf2`
- **Zeroing** `zeroing::pbkdf2`

### Argon2id

- **Exports** `argon2::{Config, Params, Secret}`
- **Vectors** RFC 9106: `mid::argon2::rfc9106_vector`, the reference implementation's test.c:
  `mid::argon2::reference_kat`, whose 64 and 256 MiB vectors run only when SLOW_TESTS is set,
  BLAKE2b's RFC 7693 and reference: `mid::blake2b::rfc7693_appendix_a`
- **Fuzz target** `fuzz::argon2`, against RustCrypto's argon2 crate
- **Differential test** `mid::argon2::matches_rustcrypto`, against RustCrypto's argon2 crate, as
  aws-lc-rs has no Argon2; BLAKE2b at every output length: `mid::blake2b::matches_rustcrypto`,
  against RustCrypto's blake2 crate; each SIMD kernel against the portable one:
  `low::x86_64::argon2::matches_portable` (AVX2),
  `low::x86_64::argon2_avx512::matches_portable`, `low::x86_64::argon2_ssse3::matches_portable`,
  `low::aarch64::argon2::neon_matches_portable`, `low::aarch64::argon2::sha3_matches_portable`
- **Independent oracle** RustCrypto's `argon2` and `blake2`
- **Constant time** ctgrind: `unit::high::argon2::secret_password`, but for the data-dependent
  references, which it declassifies, over AVX2, SSSE3 with AVX2 denied, the portable G, and
  plain NEON; SDE: `low::x86_64::argon2_avx512::ct_sde_argon2_avx512`; qemu:
  `low::aarch64::argon2::ct_qemu_argon2` for plain NEON and the SHA3 fill; BINSEC, but not on
  aarch64, where it cannot finish in a nightly's time: `test::binsec::ct_binsec_argon2`; qemu on
  loongarch64: `mid::argon2::ct_qemu_argon2`
- **Zeroing** `zeroing::argon2`, and tests/heap_scratch.rs checks that its memory and the
  password's copy are wiped

### X25519

- **Exports** `agreement::{Algorithm, PrivateKey, PublicKey, Scalar, SharedSecret, X25519}`
- **Vectors** `x25519_test`, `x25519_asn_test`, `aws_lc::evp`, ACVP:
  `unit::high::agreement::acvp_x25519`, `unit::high::agreement::acvp_x25519_key_gen`,
  `unit::high::agreement::acvp_x25519_key_ver`
- **Fuzz target** `fuzz::kx`, `fuzz::keys`
- **Differential test** `crosschecks_curves::ecdh_scalars::x25519`,
  `crosschecks_curves::ecdh_scalars::x25519_pkcs8`
- **Independent oracle** libcrux's `libcrux-curve25519`, HACL*'s, which rind runs nowhere
- **Constant time** ctgrind: the key `mid::x25519::from_bytes`, `mid::x25519::new_random`,
  `high::agreement::loads_in_constant_time`, `low::arm::curve25519::neon_matches_dalek`.
  Lean covers AVX-512 IFMA in [VgCurve25519Ct](proofs/Rind/X86_64/VgCurve25519Ct.lean). SDE:
  `low::x86_64::curve25519_ifma::ct_sde_x25519`,
  `low::x86_64::curve25519_ifma::ct_sde_x25519_base`, and the re-encoded AVX-IFMA ladder,
  `low::x86_64::curve25519_avx_ifma::ct_sde_x25519_avx_ifma`; BINSEC wrapper:
  `low::x86_64::curve25519_ifma::ct_binsec_curve25519_ifma`; proof: [the branch and
  memory-access trace of armv7's NEON ladder](proofs/hol-light/armv7/x25519_neon.ml);
  s2n-bignum's _SAFE theorems, for the routines
  [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one, and for the
  AVX-IFMA ladder VG's leakage contract, which rind's Lean proof carries to the re-encoded
  exchange (proofs/docs/assembly-x86_64.md, "The AVX-IFMA re-encoding"); BINSEC:
  `test::binsec::ct_binsec_x25519`; qemu on loongarch64: `test::qemu::ct_qemu_x25519`
- **Zeroing** `zeroing::ecdh`

### ECDH P-256, P-384, P-521

- **Exports** `agreement::{Algorithm, PrivateKey, PublicKey, Scalar, SharedSecret, ECDH_P256,
  ECDH_P384, ECDH_P521}`
- **Vectors** `ecdh_secp*r1_test`, `ecdh_secp*r1_ecpoint_test`, `cavp/ecdsa` (key pairs and
  public key validation), `aws_lc::ecdh`, `aws_lc::ec_scalar_base_mult`, `aws_lc::evp`; x86_64
  P-256 point addition: `low::x86_64::ecp_nistz256::aws_lc_point_add_affine`, `cavp/ecdh`:
  `high::agreement::cavp_ecdh`; P-384's verified-garbage d·G against rind's comb:
  `mid::p384::test::vg_public_key_matches_comb`
- **Fuzz target** `fuzz::kx`, `fuzz::keys`
- **Differential test** `crosschecks_curves::*::ecdh`, `crosschecks_curves::*::ecdh_stored`,
  `crosschecks_curves::ecdh_scalars::p256`, `crosschecks_curves::*::ec_oracle::*`
- **Independent oracle** RustCrypto's `p256`, `p384`, and `p521` on x86_64 and aarch64; on armv7
  and portable, where rind, aws-lc-rs, and `p521` run fiat-crypto's field arithmetic, libcrux's
  `libcrux-p256` for P-256 and the textbook reference in `rind-tests/tests/oracle/reference.rs`,
  over `num-bigint` for P-384 and P-521
- **Constant time** ctgrind: the keys `mid::p256::from_bytes`, `mid::p256::generate`,
  `mid::p384::from_bytes`, `mid::p384::generate`, `mid::p521::from_bytes`,
  `mid::p521::generate`, `high::agreement::loads_in_constant_time`, and P-384's verified-garbage
  d·G, as for ECDSA signing; proof: s2n-bignum's _SAFE theorems, but not for P-256's scalar
  multiplications on aarch64 or its variable-base one on x86_64, for the routines
  [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one.
  Lean covers VG public keys, P-256 agreement and signature verification in
  VgP256Ct ([x86_64](proofs/Rind/X86_64/VgP256Ct.lean), [aarch64](proofs/Rind/Aarch64/VgP256Ct.lean))
  and VgP384Ct ([x86_64](proofs/Rind/X86_64/VgP384Ct.lean), [aarch64](proofs/Rind/Aarch64/VgP384Ct.lean)).
  SDE, verified-garbage's AVX-512 IFMA agreement: `low::x86_64::p256_vg::ct_sde_p256_ifma_ecdh`.
  BINSEC runs `test::binsec::ct_binsec_vg_ec` on both architectures and
  `low::x86_64::p256_vg::ct_binsec_p256_ifma_ecdh` and `low::x86_64::p384_vg::ct_binsec_p384_base` on x86_64.
  Other regions include `test::binsec::ct_binsec_ecdh_p256`,
  `test::binsec::ct_binsec_ecdh_p384`, `test::binsec::ct_binsec_ecdh_p521`; qemu on loongarch64:
  `test::qemu::ct_qemu_ecdh`
- **Zeroing** `zeroing::ecdh`

### ML-KEM-512, ML-KEM-768, ML-KEM-1024

- **Exports** `kem::{Algorithm, Ciphertext, DecapsulationKey, DecapsulationKeyBytes,
  EncapsulationKey, Message, MlKem, Seed, SharedSecret, MlKem512, MlKem768, MlKem1024}`
- **Vectors** `unit::high::kem::wycheproof_keygen`, `unit::high::kem::wycheproof_encaps`,
  `high::kem::wycheproof_decaps`, `unit::high::kem::wycheproof_semi_expanded_decaps`,
  `high::kem::boringssl` and `unit::high::kem::boringssl_evp` (ML-KEM-768 and ML-KEM-1024),
  `unit::high::kem::cctv_intermediate`, `unit::high::kem::cctv_unlucky_sample`,
  `unit::high::kem::cctv_strcmp`, `high::kem::cctv_modulus`, `high::kem::cctv_accumulated`
  (ML-KEM-768), draft-ietf-hpke-pq's seeds and encapsulations: `high::kem::hpke_pq_kem_vectors`,
  ACVP: `mid::mlkem::acvp_key_gen`, `mid::mlkem::acvp_encap_decap` (decapsulation and the key
  checks), and `unit::high::kem::acvp_encapsulation_through_the_public_message` (encapsulation,
  through the public message type)
- **Fuzz target** `fuzz::kem` (all three sets), `fuzz::keys`
- **Differential test** `crosschecks_pq::mlkem::encapsulated_by_ours_512`,
  `crosschecks_pq::mlkem::encapsulated_by_ours_768`,
  `crosschecks_pq::mlkem::encapsulated_by_ours_1024`,
  `unit::high::kem::encapsulated_by_theirs_512`, `unit::high::kem::encapsulated_by_theirs_768`,
  `unit::high::kem::encapsulated_by_theirs_1024`,
  `unit::high::kem::a_message_fixes_the_encapsulation`,
  `crosschecks_pq::mlkem::encapsulated_from_a_message_512`,
  `crosschecks_pq::mlkem::encapsulated_from_a_message_768`,
  `crosschecks_pq::mlkem::encapsulated_from_a_message_1024`,
  `unit::high::kem::loaded_from_theirs_512`, `unit::high::kem::loaded_from_theirs_768`,
  `unit::high::kem::loaded_from_theirs_1024`, RustCrypto's:
  `unit::high::kem::matches_rustcrypto_512`, `unit::high::kem::matches_rustcrypto_768`,
  `unit::high::kem::matches_rustcrypto_1024`
- **Independent oracle** RustCrypto's `ml-kem`
- **Constant time** ctgrind: `mid::mlkem::keygen_internal`, `mid::mlkem::encaps_internal`,
  `unit::high::kem::keys_load_in_constant_time`, and pyca/verified-garbage's ML-KEM-768 with the
  CPU's widest variant, `low::x86_64::mlkem768_vg::widths_match_acvp` for each variant's
  encapsulation; Lean: secret-independent branches and memory addresses for [s2n-bignum's x86_64
  AVX2 polynomial routines](proofs/Rind/X86_64/S2nMlKemCt.lean) apart from reduction and
  rejection sampling, for ciphertext compression at all four widths on
  [AVX2](proofs/Rind/X86_64/MlKemCompressCt.lean) and
  [NEON](proofs/Rind/Aarch64/MlKemCompressCt.lean) (Rust callers use Mcdt::enter() to mitigate
  Intel's MXCSR-dependent multiply timing), and the leakage of verified-garbage's x86_64
  ML-KEM-768 key generation and decapsulation with AVX-512 and encapsulation, with H(ek) given
  or not, at each width, theorems in proofs/Rind/X86_64/VgMlKem768Ct.lean derived from its
  keyGen_scrubbed, encapsH_scrubbed, encaps_scrubbed, and decaps_scrubbed at c692639e, of the
  functions as emitted with their cleanup (the routines alone, not rind's Rust around them),
  whose Rust BINSEC checks in `low::x86_64::mlkem768_vg::ct_binsec_mlkem768_widths` for both key checks
  and the baseline, AVX and AVX2 encapsulations, and for AVX-512 in
  `mid::mlkem::ct_binsec_mlkem768_vg`, and `mid::mlkem::ct_binsec_mlkem768_vg_fallback` for
  rind's arithmetic on a key VG generated; proof: on aarch64 except rejection sampling, and on
  x86_64 only for reduction, s2n-bignum's _SAFE theorems, for the routines
  [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one; Lean:
  [verified-garbage’s two aarch64 encapsulation
  routines](proofs/Rind/Aarch64/VgMlKem768Ct.lean), with and without H(ek);
  qemu: `mid::mlkem::ct_qemu_mlkem`, on aarch64 and on loongarch64's portable backend,
  and verified-garbage's aarch64 encapsulation,
  `low::aarch64::mlkem768_vg::ct_qemu_mlkem768_keccak_sha3`; SDE, its AVX-512 routines:
  `low::x86_64::mlkem768_vg::ct_sde_mlkem768_encaps`,
  `low::x86_64::mlkem768_vg::ct_sde_mlkem768_keygen`,
  `low::x86_64::mlkem768_vg::ct_sde_mlkem768_decaps`;
  BINSEC: `low::aarch64::mlkem768_vg::ct_binsec_mlkem768_vg_aarch64` for the key check and both encapsulation calls
  with the routines stubbed by their contracts, `test::binsec::ct_binsec_mlkem512`,
  `test::binsec::ct_binsec_mlkem768`, `test::binsec::ct_binsec_mlkem1024` (re-encryption reaches
  the 10- and 4-bit compression wrappers for ML-KEM-512 and ML-KEM-768, 11- and 5-bit for
  ML-KEM-1024)
- **Zeroing** `zeroing::mlkem`

### X-Wing

- **Exports** `kem::{Ciphertext, DecapsulationKey, EncapsulationKey, Seed, SharedSecret, XWing}`
- **Vectors** draft-connolly-cfrg-xwing-kem's Appendix C: `high::kem::xwing_draft_vectors`;
  draft-ietf-hpke-pq's MLKEM768-X25519: `high::kem::hpke_pq_kem_vectors`; refused lengths and
  moduli: `high::kem::xwing_refuses_malformed`; small-order X25519 shares:
  `unit::high::kem::xwing_decapsulates_small_order_shares`
- **Fuzz target** `fuzz::xwing`, against RustCrypto's x-wing
- **Differential test** `unit::high::kem::xwing_matches_libcrux_and_rustcrypto`,
  `unit::high::kem::xwing_interoperates`,
  `unit::high::kem::xwing_matches_on_altered_ciphertexts`,
  `unit::high::kem::xwing_matches_on_malformed_keys`,
  `unit::high::kem::xwing_non_contributory_shares`, against libcrux-kem and RustCrypto's x-wing,
  as aws-lc-rs has no X-Wing
- **Independent oracle** `libcrux-kem` and RustCrypto's `x-wing`
- **Constant time** ctgrind: `unit::high::kem::xwing_stays_secret`, and ML-KEM-768's, X25519's,
  and SHA-3's rows
- **Zeroing** `zeroing::mlkem`

### HPKE

- **Exports** `hpke::{Aead, EncapsulatedKey, Exporter, Kdf, Kem, PrivateKey, PrivateKeyBytes,
  PublicKey, Recipient, Sender, Suite, AES_128_GCM, AES_256_GCM, CHACHA20_POLY1305,
  DHKEM_P256_HKDF_SHA256, DHKEM_P384_HKDF_SHA384, DHKEM_P521_HKDF_SHA512,
  DHKEM_X25519_HKDF_SHA256, HKDF_SHA256, HKDF_SHA384, HKDF_SHA512,
  ML_KEM_512, ML_KEM_768, ML_KEM_1024, MLKEM768_X25519}`
- **Vectors** `hpke_x25519_*_test`, `hpke_mlkem512_*_test`, `hpke_mlkem768_*_test`,
  `hpke_mlkem1024_*_test`: `high::hpke::wycheproof_encap`, `high::hpke::wycheproof_decrypt`,
  `high::hpke::wycheproof_sequence`; draft-ietf-hpke-pq-05's Appendix A (every post-quantum KEM,
  and the messages and exports of its four HKDF suites): `high::hpke::hpke_pq`; RFC 9180
  (X25519, P-256, and P-521 KEMs): `high::hpke::rfc9180`. The IETF revision's edge cases
  (hpkewg/hpke e298f94: P-256 DeriveKeyPair at counter 1, empty and zero-byte aad, pt, info, and
  exporter context, and the PSK vector's KEM): `high::hpke::rfc9180_edge_cases`,
  `high::hpke::derive_rejects_a_candidate_at_or_above_the_order`
- **Fuzz target** `fuzz::hpke`, against rustls's aws-lc-rs provider, and hpke-rs but for P-521,
  which its RustCrypto backend lacks, for the DHKEMs, and against hpke-rs over libcrux
  for the post-quantum KEMs, as rustls has none
- **Differential test** `crosschecks_hpke::hpke::matches_hpke_rs`, against hpke-rs, as aws-lc-rs
  has no HPKE, over RustCrypto for the supported DHKEMs and libcrux for the
  post-quantum KEMs; rind-rustls's tests/it/hpke.rs compares its suites with rustls's aws-lc-rs
  provider's
- **Independent oracle** `hpke-rs`, over libcrux's ML-KEM and X-Wing for the post-quantum KEMs,
  for the protocol; the rows it builds on check its primitives
- **Constant time** ctgrind: `unit::high::hpke::secret_decapsulation`,
  `unit::high::hpke::secret_key_derivation`, every KEM; the keys, as X25519, ECDH, ML-KEM,
  and X-Wing above; BINSEC, with ChaCha20-Poly1305: `test::binsec::ct_binsec_hpke`
- **Zeroing** `zeroing::hpke`

### Ed25519 signing

- **Exports** `ed25519::{KeyPair, Seed}`
- **Vectors** RFC 8032: `mid::ed25519::test_rfc8032_test_vectors`, `aws_lc::ed25519`,
  `aws_lc::evp`, ACVP: `high::ed25519::acvp_key_gen`, `high::ed25519::acvp_sig_gen`
- **Fuzz target** `fuzz::sign`; its seeds load in `fuzz::keys`
- **Differential test** `crosschecks_curves::ed25519::sign_verify`,
  `crosschecks_curves::ed25519::seed_alone`, `crosschecks_curves::ed25519::seed_and_public_key`
- **Independent oracle** libcrux's `libcrux-ed25519`, HACL*'s, which rind runs nowhere
- **Constant time** ctgrind: the seed `mid::ed25519::from_seed`, armv7 and portable seeds
  `mid::portable::ed25519::from_seed`. [VgCurve25519Ct](proofs/Rind/X86_64/VgCurve25519Ct.lean) covers key generation,
  signing and verification with
  `low::x86_64::curve25519_ifma::ct_binsec_curve25519_ifma`; SDE:
  `low::x86_64::curve25519_ifma::ct_sde_ed25519_key_pair`,
  `low::x86_64::curve25519_ifma::ct_sde_ed25519_sign`; proof: s2n-bignum's _SAFE theorems, for
  the routines [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one;
  BINSEC: `test::binsec::ct_binsec_ed25519`; qemu on loongarch64:
  `test::qemu::ct_qemu_ed25519`
- **Zeroing** `zeroing::ed25519`, and inside rind::KeyPair: `zeroing::key_pair`

### Ed25519 verification

- **Exports** `ed25519::{PublicKey, Signature}`
- **Vectors** `ed25519_test`, `aws_lc::ed25519`, `aws_lc::evp`, `cctv::ed25519_edge_cases`
  (small-order keys refused, others against aws-lc's recorded verdicts),
  `cctv::ed25519_verdicts_match_aws_lc`, non-canonical commitments refused:
  `mid::ed25519::non_canonical_commitments_are_refused`, ACVP: `high::ed25519::acvp_key_ver`,
  `high::ed25519::acvp_sig_ver`
- **Fuzz target** `fuzz::verify`, `fuzz::keys`
- **Differential test** `crosschecks_curves::ed25519::small_order_public_keys`; the half-size
  check against aws-lc-rs and RFC 8032's check as written, with keys and commitments of every
  torsion component, on x86_64 and aarch64:
  `mid::ed25519::half_size_check_matches_the_plain_one_with_torsion`, and its four-point
  multiplication against double-and-add:
  `low::generic::edwards25519_msm::matches_double_and_add`
- **Independent oracle** libcrux's `libcrux-ed25519`, HACL*'s, which rind runs nowhere
- **Constant time**
- **Zeroing**

### ECDSA signing

- **Exports** `ecdsa::{KeyPair, Scalar, SigningAlgorithm}`, `ecdsa::sign::{P256_SHA256_ASN1,
  P256_SHA256_FIXED, P256_SHA384_ASN1, P256_SHA384_FIXED, P256_SHA512_ASN1, P256_SHA512_FIXED,
  P384_SHA256_ASN1, P384_SHA256_FIXED, P384_SHA384_ASN1, P384_SHA384_FIXED, P384_SHA512_ASN1,
  P384_SHA512_FIXED, P521_SHA256_ASN1, P521_SHA256_FIXED, P521_SHA384_ASN1, P521_SHA384_FIXED,
  P521_SHA512_ASN1, P521_SHA512_FIXED}`
- **Vectors** RFC 6979 and CCTV rejection: `high::ecdsa::rfc6979_test_vectors`,
  `high::ecdsa::rfc6979_p521_test_vectors`; `high::ecdsa::aws_lc_sign`, `aws_lc::evp`, ACVP:
  `high::ecdsa::acvp_key_gen`, `high::ecdsa::acvp_sig_gen`, `high::ecdsa::acvp_det_sig_gen`; its
  nonces' HMAC_DRBG: `cavp/drbg`, `high::hmac_drbg::cavp`,
  `high::hmac_drbg::rfc6979_matches_hmac_drbg`, `high::hmac_drbg::rfc6979_example`; P-384's
  verified-garbage k·G against rind's comb: `mid::p384::test::vg_public_key_matches_comb`
- **Fuzz target** `fuzz::sign`; its keys load in `fuzz::keys`
- **Differential test** `crosschecks_curves::*::ecdsa`,
  `crosschecks_curves::ecdsa_digest::theirs_verify_ours`,
  `crosschecks_curves::ecdsa_digest::fixed_cross_hash`,
  `crosschecks_curves::pkcs8_attributes::ecdsa_and_rsa_refuse_v2`,
  `crosschecks_curves::pkcs8_attributes::attributes`, `crosschecks_curves::*::ec_oracle::*`
- **Independent oracle** RustCrypto's `p256`, `p384`, and `p521` on x86_64 and aarch64; on armv7
  and portable, where rind, aws-lc-rs, and `p521` run fiat-crypto's field arithmetic, libcrux's
  `libcrux-p256` for P-256 and the textbook reference in `rind-tests/tests/oracle/reference.rs`,
  over `num-bigint` for P-384 and P-521
- **Constant time** ctgrind: the keys, as for ECDH,
  `unit::high::signature::ecdsa_pins_the_digest_hash`, `high::hmac_drbg::rfc6979_secret_key`,
  and P-384's verified-garbage k·G, each x86_64 variant: `low::x86_64::p384_vg::variants_agree`,
  `low::aarch64::p384_vg::derives`. For VG, see the VgP256Ct and VgP384Ct proofs
  and BINSEC regions under ECDH. [VgHmacCt](proofs/Rind/X86_64/VgHmacCt.lean) also covers key setup in
  `high::hmac_drbg::ct_binsec_hmac_drbg_key_vg`; SDE: `high::hmac_drbg::ct_sde_hmac_drbg_key_fp16`; proof:
  s2n-bignum's _SAFE theorems, but not for P-256's scalar multiplications on aarch64, for the
  routines [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists with one;
  BINSEC, in both encodings: `test::binsec::ct_binsec_ecdsa_p256`,
  `test::binsec::ct_binsec_ecdsa_p384`, `test::binsec::ct_binsec_ecdsa_p521`; qemu on
  loongarch64: `test::qemu::ct_qemu_ecdsa`
- **Zeroing** `zeroing::ecdsa`, and inside rind::KeyPair: `zeroing::key_pair`

### ECDSA verification

- **Exports** `ecdsa::{PublicKey, Signature, VerificationAlgorithm}`,
  `ecdsa::verify::{P256_SHA256_ASN1, P256_SHA256_FIXED, P256_SHA384_ASN1, P256_SHA384_FIXED,
  P256_SHA512_ASN1, P256_SHA512_FIXED, P384_SHA256_ASN1, P384_SHA256_FIXED, P384_SHA384_ASN1,
  P384_SHA384_FIXED, P384_SHA512_ASN1, P384_SHA512_FIXED, P521_SHA256_ASN1, P521_SHA256_FIXED,
  P521_SHA384_ASN1, P521_SHA384_FIXED, P521_SHA512_ASN1, P521_SHA512_FIXED}`
- **Vectors** `ecdsa_secp*_test`, `cavp/ecdsa`, `high::ecdsa::aws_lc_verify`, `aws_lc::evp`,
  ACVP: `high::ecdsa::acvp_key_ver`, `high::ecdsa::acvp_sig_ver`; P-384's verified-garbage
  verification against rind's: `mid::p384::test::vg_verify_matches_rind`, and against
  Wycheproof, on x86_64 with AVX2, BMI2 and ADX and on aarch64 until a key's multiples are ready:
  `low::x86_64::p384_vg::verify_matches_wycheproof`,
  `low::aarch64::p384_vg::verify_matches_wycheproof`
- **Fuzz target** `fuzz::verify`, `fuzz::keys`
- **Differential test** `crosschecks_curves::*::public_key_forms`,
  `crosschecks_curves::ecdsa_digest::ours_verify_theirs`, `crosschecks_curves::*::ec_oracle::*`
- **Independent oracle** RustCrypto's `p256`, `p384`, and `p521` on x86_64 and aarch64; on armv7
  and portable, where rind, aws-lc-rs, and `p521` run fiat-crypto's field arithmetic, libcrux's
  `libcrux-p256` for P-256 and the textbook reference in `rind-tests/tests/oracle/reference.rs`,
  over `num-bigint` for P-384 and P-521
- **Constant time**
- **Zeroing**

### RSA signing and key generation

- **Exports** `rsa::{KeyPair, KeyPairComponents, KeySize, PssSaltLength, SigningAlgorithm}`,
  `rsa::sign::{PKCS1_SHA256, PKCS1_SHA384, PKCS1_SHA512, PSS_SHA256, PSS_SHA384, PSS_SHA512}`
- **Vectors** `rsa_pkcs1_*_sig_gen_test`, Wycheproof's primality tests:
  `mid::rsa_priv::generate::test_valid_primes`, `aws_lc::evp`,
  `mid::rsa_priv::generate::aws_lc_miller_rabin`, modular products:
  `low::posint::aws_lc_mod_mul`, `low::x86_64::mont::aws_lc_mod_mul`,
  `low::aarch64::mont::aws_lc_mod_mul`, `low::arm::mont::aws_lc_mod_mul`, exponentiation:
  `low::posint::aws_lc_mod_exp`, `low::x86_64::mont_exp::aws_lc_mod_exp`,
  `low::x86_64::rsaz::aws_lc_mod_exp`,
  pyca/verified-garbage's IFMA CRT and public operation against rind's:
  `high::rsa::ifma_matches_rind`, ACVP: `high::rsa::acvp_sig_gen`,
  `mid::rsa_priv::acvp_signature_primitive`, aws-lc's modular inverses for the CRT coefficient
  on armv7 and the portable backend: `low::generic::safegcd::aws_lc`
- **Fuzz target** `fuzz::sign`, which also checks that aws-lc-rs loads the key rind generates as
  it starts; its keys load in `fuzz::keys`
- **Differential test** `crosschecks_rsa::rsa::sign_verify`,
  `crosschecks_rsa::rsa::pss_salt_lengths`, `crosschecks_rsa::rsa::pss_salt_lengths_oracle`,
  `crosschecks_rsa::rsa::key_generation_2048`, `crosschecks_rsa::rsa::key_generation_3072`,
  `crosschecks_rsa::rsa::key_generation_8192`,
  `crosschecks_rsa::rsa::oaep::pkcs8_algorithms_agree`, `crosschecks_rsa::rsa::from_components`,
  `crosschecks_rsa::rsa::from_components_padded`
- **Independent oracle** RustCrypto's `rsa`, over crypto-bigint, which loads rind's keys,
  verifies its signatures, and signs alike
- **Constant time** ctgrind: private keys are marked when loaded,
  `mid::rsa_priv::generate::random_prime_one`;
  `low::x86_64::rsa_ifma::precompute_on_secret_primes`; on armv7 and the portable backend,
  safegcd's inverse and coprimality: `low::generic::safegcd::inverse`,
  `low::generic::safegcd::gcd_one`. Lean covers precomputation in VgRsaCt for
  [x86_64](proofs/Rind/X86_64/VgRsaCt.lean) and [aarch64](proofs/Rind/Aarch64/VgRsaCt.lean).
  Both run `test::binsec::ct_binsec_vg_rsa_precompute` for the public modulus. The x86_64 module also
  covers both private CRT routines with
  `low::x86_64::rsa_ifma::ct_binsec_rsa_crt_ifma`,
  `low::x86_64::rsa_ifma::ct_binsec_rsa_crt_ifma512`; SDE:
  `low::x86_64::rsa_ifma::ct_sde_crt_ifma_2048`,
  `low::x86_64::rsa_ifma::ct_sde_crt_ifma_3072`,
  `low::x86_64::rsa_ifma::ct_sde_crt_ifma_4096`,
  `low::x86_64::rsa_ifma::ct_sde_crt_ifma512_2048`,
  `low::x86_64::rsa_ifma::ct_sde_crt_ifma512_nofp16_2048`,
  `low::x86_64::rsa_ifma::ct_sde_crt_ifma512_3072`,
  `low::x86_64::rsa_ifma::ct_sde_crt_ifma512_4096`; BINSEC of loading the key and signing, at
  2048 bits with PKCS#1 v1.5 and PSS, and at 3072 on x86_64, where its 24-word primes take other
  code; at 4096 bits, of the 32-word Montgomery products, as BINSEC cannot finish the
  exponentiation in a scheduled run's time: `test::binsec::ct_binsec_rsa2048_sign`,
  `test::binsec::ct_binsec_rsa2048_pss`, `test::binsec::ct_binsec_rsa3072_sign`,
  `test::binsec::ct_binsec_mont_mul`; qemu on loongarch64: `high::rsa::ct_qemu_rsa`,
  `test::qemu::ct_qemu_bignum`
- **Zeroing** `zeroing::rsa`, and inside rind::KeyPair: `zeroing::key_pair`

### RSA verification

- **Exports** `rsa::{PublicKey, PublicKeyComponents, Signature, VerificationAlgorithm}`,
  `rsa::verify::{PKCS1_SHA256, PKCS1_SHA384, PKCS1_SHA512, PSS_SHA256, PSS_SHA256_ANY_SALT,
  PSS_SHA384, PSS_SHA384_ANY_SALT, PSS_SHA512, PSS_SHA512_ANY_SALT}`,
  `rsa::verify::legacy::{PKCS1_1024_SHA1, PKCS1_1024_SHA256, PKCS1_1024_SHA512,
  PKCS1_3072_SHA384, PKCS1_SHA1}`
- **Vectors** `rsa_signature_*_test`, `rsa_pss_*_test`, `rsa_pkcs1_*_sig_gen_test`,
  `aws_lc::evp`, ACVP: `high::rsa::acvp_sig_ver`, pyca/verified-garbage's R² mod n against
  rind's: `low::x86_64::rsa_vg::matches_pub_montifier`,
  `low::aarch64::rsa_vg::matches_pub_montifier`, ARMv7 Montgomery products against the portable
  reduction in `low::arm::mont::matches_portable` and aws-lc vectors in
  `low::arm::mont::aws_lc_mod_mul`
- **Fuzz target** `fuzz::verify`, `fuzz::keys`
- **Differential test** `crosschecks_rsa::rsa::verification_agrees`,
  `crosschecks_rsa::rsa::loads_2047_bit_private_key`,
  `crosschecks_rsa::rsa::refuses_exponent_over_33_bits`,
  `crosschecks_rsa::rsa::oaep::spki_forms_agree`
- **Independent oracle** RustCrypto's `rsa`, over crypto-bigint
- **Constant time**
- **Zeroing**

### ML-DSA signing

- **Exports** `ml_dsa::{KeyPair, MlDsa44, MlDsa65, MlDsa87, ParameterSet, Seed, Signature}`
- **Vectors** `mldsa_*_sign_seed_test`, `mldsa_*_sign_noseed_test`, ACVP:
  `mid::mldsa::acvp_key_gen`, `mid::mldsa::acvp_sig_gen`; the portable arithmetic against the
  AVX2 and Neon routines: `low::generic::mldsa_poly::backend_matches_port`
- **Fuzz target** `fuzz::keys`, which signs with each key it loads, and with seeds, contexts
  (past FIPS 204's 255 bytes too), and messages it writes, which RustCrypto verifies, and
  aws-lc-rs for the empty context, as it does rind's
- **Differential test** `crosschecks_pq::ml_dsa_*::sign_verify`,
  `crosschecks_pq::ml_dsa_*::expanded`, `crosschecks_pq::ml_dsa_*::oracle`,
  `crosschecks_pq::ml_dsa_*::context`, which signs and verifies under a context string through
  aws-lc-sys, for each of ML-DSA-44, ML-DSA-65, and ML-DSA-87
- **Independent oracle** RustCrypto's `ml-dsa`
- **Constant time** ctgrind: the seed `mid::mldsa::from_seed`, the expanded key
  `mid::mldsa::from_secret_key`, and the randomness `mid::mldsa::sign` draws, and every value
  derived from them; SDE: `mid::mldsa::ct_sde_expand_mask`, the mask on the eight-way AVX-512
  Keccak-f; proof: [s2n-bignum's _SAFE
  theorems](ALGORITHMS.md#s2n-bignums-constant-time-theorems) where applicable outside rejection
  sampling, rind's Lean proofs for x86_64's NTT, inverse NTT, reduction and pointwise product
  and both targets' multiply-accumulates, including overlapping inputs; BINSEC of key generation
  and signing through the Rust wrappers on x86_64 and aarch64, one region per parameter set:
  `test::binsec::ct_binsec_mldsa_44`, `test::binsec::ct_binsec_mldsa_65`,
  `test::binsec::ct_binsec_mldsa_87`; qemu on loongarch64: `mid::mldsa::ct_qemu_mldsa`
- **Zeroing** `zeroing::ml_dsa`, and inside rind::KeyPair: `zeroing::key_pair`

### ML-DSA verification

- **Exports** `ml_dsa::PublicKey`
- **Vectors** `mldsa_*_verify_test`, ACVP: `mid::mldsa::acvp_sig_ver`
- **Fuzz target** `fuzz::verify`, `fuzz::keys`
- **Differential test** `crosschecks_pq::ml_dsa_*::sign_verify`,
  `crosschecks_pq::ml_dsa_*::oracle`, `crosschecks_pq::ml_dsa_*::context`, all both ways;
  rind-rustls accepts and refuses the same signatures as aws-lc-rs
- **Independent oracle** RustCrypto's `ml-dsa`
- **Constant time**
- **Zeroing**

### ML-DSA over a message in pieces

- **Exports** `ml_dsa::Signer`, `ml_dsa::Verifier`
- **Vectors** `mldsa_*_verify_test`, each message also hashed in 7-byte pieces:
  `mid::mldsa::wycheproof`
- **Fuzz target**
- **Differential test** `crosschecks_pq::ml_dsa_*::oracle`, which signs and verifies a message
  hashed in two pieces split anywhere, both ways
- **Independent oracle** RustCrypto's `ml-dsa`
- **Constant time** ctgrind: `mid::mldsa::sign_verify_round_trip` signs a message hashed across
  SHAKE256's block bounds with a generated key, whose seed is secret
- **Zeroing** none: a signer or verifier borrows its key and holds only the message's public
  hash; the key pair's row wipes the key

### SLH-DSA signing

- **Exports** `slh_dsa::{KeyPair, ParameterSet, Signature, SlhDsaSha2_128s, SlhDsaSha2_128f,
  SlhDsaSha2_192s, SlhDsaSha2_192f, SlhDsaSha2_256s, SlhDsaSha2_256f, SlhDsaShake128s,
  SlhDsaShake128f, SlhDsaShake192s, SlhDsaShake192f, SlhDsaShake256s, SlhDsaShake256f}`
- **Vectors** ACVP: `mid::slhdsa::acvp_key_gen`, `mid::slhdsa::acvp_sig_gen`; RFC 9909's
  examples: `unit::high::signature::slh_dsa_rfc9909`
- **Fuzz target** `fuzz::keys`, against RustCrypto's, which signs with each key it loads, and in
  the f sets with seeds, contexts, and messages it writes, but in a replay only with the first
  of each set and arm
- **Differential test** `crosschecks_pq::slh_dsa_sha2_128s::sign_verify`,
  `crosschecks_pq::slh_dsa_sha2_128f::sign_verify`,
  `crosschecks_pq::slh_dsa_sha2_192s::sign_verify`,
  `crosschecks_pq::slh_dsa_sha2_192f::sign_verify`,
  `crosschecks_pq::slh_dsa_sha2_256s::sign_verify`,
  `crosschecks_pq::slh_dsa_sha2_256f::sign_verify`,
  `crosschecks_pq::slh_dsa_shake_128s::sign_verify`,
  `crosschecks_pq::slh_dsa_shake_128f::sign_verify`,
  `crosschecks_pq::slh_dsa_shake_192s::sign_verify`,
  `crosschecks_pq::slh_dsa_shake_192f::sign_verify`,
  `crosschecks_pq::slh_dsa_shake_256s::sign_verify`,
  `crosschecks_pq::slh_dsa_shake_256f::sign_verify`, against RustCrypto's and fips205's, in
  release builds only
- **Independent oracle** RustCrypto's `slh-dsa` and `fips205`
- **Constant time** ctgrind: SK.seed and SK.prf, from `mid::slhdsa::from_seeds` and
  `mid::slhdsa::from_secret_key`, and every value derived from them;
  `unit::high::signature::slh_dsa_context` exercises the public API with empty and non-empty
  contexts; the debug build checks only the 128f sets; BINSEC of loading an SLH-DSA-SHA2-128f
  key and signing through the hypertree's first layer, as BINSEC cannot finish all 22 in a
  scheduled run's time: `mid::slhdsa::ct_binsec_slhdsa`; SDE:
  `low::x86_64::sha3_keccak4x_avx2::test::ct_sde_keccak4x_vl`, the AVX-512 VL four-way
  Keccak that hashes SK.seed, and `low::x86_64::sha3_keccak8_f1600::test::ct_sde_keccak8x`, the
  eight-way hash that does the same; qemu on loongarch64: `mid::slhdsa::ct_qemu_slhdsa`
- **Zeroing** `zeroing::slh_dsa`, and inside rind::KeyPair: `zeroing::key_pair`

### SLH-DSA verification

- **Exports** `slh_dsa::PublicKey`
- **Vectors** ACVP: `mid::slhdsa::acvp_sig_ver`, through the public API for the external
  interface
- **Fuzz target** `fuzz::verify`, against RustCrypto's, `fuzz::keys`
- **Differential test** the same tests, both ways
- **Independent oracle** RustCrypto's `slh-dsa` and `fips205`
- **Constant time**
- **Zeroing**

### RSA-OAEP

- **Exports** `rsa::{Ciphertext, DecryptingKey, EncryptingKey, OaepAlgorithm, Plaintext,
  OAEP_SHA256, OAEP_SHA384, OAEP_SHA512}`, `rsa::legacy::OAEP_SHA1`
- **Vectors** `rsa_oaep_*_test`, `aws_lc::evp`, ACVP's decryption primitive:
  `mid::rsa_priv::acvp_decryption_primitive`
- **Fuzz target** `fuzz::oaep`
- **Differential test** `crosschecks_rsa::rsa::oaep::encrypt_decrypt`,
  `crosschecks_rsa::rsa::oaep::decrypt_agrees`
- **Independent oracle** RustCrypto's `rsa`, over crypto-bigint
- **Constant time** ctgrind: private keys are marked when loaded,
  `unit::high::oaep::stays_secret`, `high::pkcs1::encode_oaep`. [VgRsaCt](proofs/Rind/X86_64/VgRsaCt.lean) covers the
  public operation with
  `low::x86_64::rsa_ifma::ct_binsec_rsa_public_ifma`; SDE:
  `low::x86_64::rsa_ifma::ct_sde_public_ifma_2048`,
  `low::x86_64::rsa_ifma::ct_sde_public_ifma_3072`,
  `low::x86_64::rsa_ifma::ct_sde_public_ifma_4096`; BINSEC of loading the key and decrypting, at
  2048 bits: `test::binsec::ct_binsec_rsa2048_oaep`, and the rest as RSA signing; qemu on
  loongarch64: `high::rsa::ct_qemu_rsa`
- **Zeroing** `zeroing::rsa_oaep`

### Key encodings

- **Exports** `encoding::{Pkcs8, Sec1, Spki}`
- **Vectors** `aws_lc::evp` (PKCS#8, SPKI); the other keys in the files above
- **Fuzz target** `fuzz::keys`
- **Differential test** `crosschecks_curves::*::encodings`,
  `crosschecks_curves::pkcs8_attributes::v2_without_public_key`
- **Independent oracle** RustCrypto's `pkcs8`, `p256`, `p384`, and `p521`, which read rind's EC,
  Ed25519, and X25519 keys, and `rsa`, which reads its RSA keys
- **Constant time** none: a key is marked once parsed, and its DER's lengths are not secret
- **Zeroing** `zeroing::ecdh`, `zeroing::ecdsa`, `zeroing::ed25519`, `zeroing::rsa`

### Constant-time comparison

- **Exports** `constant_time::verify`
- **Vectors** none: no published set
- **Fuzz target** none: it returns whether two slices are equal, which the differential test
  covers
- **Differential test** `crosschecks_symmetric::slice_comparison_matches_aws_lc_rs`
- **Independent oracle** slice equality
- **Constant time** ctgrind: `unit::high::constant_time::contents_stay_secret`,
  `low::generic::ct_equal::equiv`; BINSEC: `test::binsec::ct_binsec_constant_time_verify`; qemu
  on loongarch64: `test::qemu::ct_qemu_compare_and_select`
- **Zeroing** none: it keeps nothing

### Random bytes

- **Exports** `rand::fill`
- **Vectors** none: the operating system's generator, which no vector can check
- **Fuzz target** none, as for vectors
- **Differential test** none, as for vectors
- **Independent oracle** none: no output to compare
- **Constant time** none: rind passes the bytes on
- **Zeroing** none: rind keeps no copy of the bytes

Exports that are not primitives: `Error`, `KeyRejected`, `KeyPair`, `Boxed`, `doc::inline_assembly_safety`, `cpu::Dit`, `cpu::has_aes_hardware`.

## Adapters

Each adapter crate gets a fuzz target that feeds it a hostile peer's bytes:
records, packets, key shares, tickets, certificates, and signatures, through
the traits its upstream calls, compared with upstream's own aws-lc-rs
provider, then whole handshakes between two rind endpoints with their bytes
edited in flight. A panic, a hang, or an answer that differs from aws-lc-rs's
fails the run, as does a failed open that leaves plaintext in the caller's
buffer.

Adapter fuzz targets: `fuzz::rustls`, `fuzz::dimpl`, `fuzz::str0m`.

## Coverage

`sh/subshell.sh coverage -- admin/coverage [TIER]` measures how much of
the published code its own tests run on one tier: the `rind` crate and its
adapters under `cargo test`, leaving out the tools
(rind-bench, rind-cpuid, rind-timing, and the fuzzer). The native tier runs
the full suites with `SLOW_TESTS=1`, then exercises CPU fallbacks. On x86_64
it reruns only the affected primitive tests under each CPU mask and Intel
SDE, plus the TLS and DTLS suite preference and peer handshake tests without
hardware AES. SDE also runs an RSA-2048 signing test on Ice Lake server to
cover IFMA dispatch without FP16. `portable` forces the
portable backend on x86_64 Linux, and `armv7` runs `just armv7`'s three tiers.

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
commit when tests cover more. Functions defined in `test` or `tests` modules
don't count. Four kinds of functions use `coverage(off)`.

- Functions used only during constant evaluation, such as a table builder.
- `low::ct`'s markers, whose copies track their callers.
- Aliases for wrapping integer operations in generated field arithmetic.
  Counting each operation twice slows armv7 emulation.
- `cfg(test)` helpers outside a test module.

## Running the tools

On Linux, `just armv7` runs the nightly armv7 job: it builds and lints for
32-bit ARM, then runs the tests with the ARMv8 crypto extension and with NEON
denied, each natively on an aarch64 host whose AArch32 can run it and under
qemu elsewhere, and under qemu's Cortex-A15 with NEON alone. `just qemu <shell>` runs an entry of
the nightly `qemu` job, which lints and tests the portable backend under
qemu: `s390x` (64-bit big-endian) or `riscv64` (64-bit little-endian).
`just powerset` runs the `lints` workflow's `powerset` job, nightly and on
dispatch, never on pull requests: clippy over each published crate's library
under every combination of its Cargo features, through cargo-hack, with the
features that change nothing, those that turn on nothing and that no code
names, toggled together as one.
`just miri` runs the weekly `miri` job, the portable backend's tests under
Miri, on x86_64, `just miri s390x-unknown-linux-gnu` big-endian, and
`just miri i686-unknown-linux-gnu` on 32-bit x86.
The daily `kani` workflow, or `sh/subshell.sh kani -- sh/kani.sh` locally,
runs on x86_64 Linux: Kani's bounded panic-freedom harnesses over the hostile-input parsers,
which supplement the Lean `PanicFree` theorems (proofs/docs/panic-freedom.md, "Panic
freedom").
For ARMv6, use [the armv6 job](.github/workflows/ctgrind.yml) on an arm64
host that runs AArch32. It uses `ctgrind-armv6`'s patched armhf Valgrind
natively and Ubuntu's armhf compiler and runtime because the Nix armhf
loader faults under Memcheck.

`sh/subshell.sh ctgrind -- admin/ctgrind` runs the weekly
constant-time checks under valgrind, and `sh/subshell.sh ctgrind-<shell>
-- sh -c 'admin/ctgrind unit --target "$RIND_QEMU_TARGET" --release'`
those of the portable backend built for `i686`, `s390x`, or `riscv64`,
under that target's valgrind on qemu, or natively for `i686`;
`sh/subshell.sh sde --
admin/ct-sde` those of the AVX-512, VAES, and SHA extension code
valgrind cannot run, under Intel SDE, and `sh/subshell.sh ct-qemu --
admin/ct-qemu` those of the armv7 crypto extension code valgrind hides, under
qemu; on an aarch64 host, `sh/subshell.sh ct-qemu-aarch64 --
admin/ct-qemu --target aarch64-unknown-linux-gnu` those of the aarch64 code
that runs only with SHA3; `sh/subshell.sh ct-qemu-loongarch64 --
admin/ct-qemu --target loongarch64-unknown-linux-gnu` those of the portable
backend on loongarch64, which valgrind has no port for; and `sh/subshell.sh binsec -- admin/ct-binsec
[--exact] [test]` has BINSEC prove the region of each `ct_binsec_...` test
constant time for every secret, symbolically. Its `--check`, which `just ci` runs,
only checks that each imported verified-garbage routine has a contract and a region. None of them but BINSEC, which
sees divisions, can see an instruction whose timing depends on its
operands, so `admin/ct-vartime`, which runs nightly,
scans its release builds for every architecture it builds for, and its
portable backend's on x86_64 and armv7, for divisions and floating-point arithmetic, and fails on one that `admin/ct-vartime.toml` does
not list as taking only public operands. On the x86_64 backend it also fails
on a multiply Intel's MXCSR configuration dependent timing affects that any
function rind exports reaches on a path that has not entered `rind::low::Mcdt`,
Intel's mitigation, or has left it.
On `thumbv6m-none-eabi` it reads each compiler routine rind calls there,
but the division and memory routines: `__aeabi_lmul` must hold no branch,
the 64-bit shifts must branch on nothing but their count, and a call to
`__clzsi2` or another bit count, which branches on its operand, fails unless
listed public ([docs/platforms.md](docs/platforms.md)).
rind refuses to build on 32-bit RISC-V without the M extension, whose multiply
routines loop over an operand's bits.
Its `thumbv6m-none-eabi+kernels` row reads every conditional branch in rind's
ciphers, hashes, and arithmetic there, taking all they are passed or load as
secret, and fails on one `admin/ct-vartime.toml` does not list as public.
`sh/subshell.sh ctgrind-thumbv6m -- admin/ctgrind thumbv6m`, a job of the
weekly `ctgrind` workflow, checks whole operations there, addresses and
`memcmp` included: `rind-tests/thumbv6m` runs cases of the unit and
`ct_qemu` tests, built for that target, under ARM's memcheck on qemu-arm.
Each of its `planted_leak_...` tests fails unless memcheck reports it
([docs/platforms.md](docs/platforms.md) says what it leaves out).
Its `+mul16` and `+branch` rows scan the 26-bit Poly1305
(`--cfg rind_poly1305_32`): where build.rs builds its products from 16-bit
halves, on ARMv5TE and `thumbv6m`, for a long multiply, a
multiply routine, and a `mul` without bit 31 set on ARMv5TE, and on
`thumbv6m` and RISC-V for a branch in `Poly1305::blocks` or
`poly1305_32::tag` on a value loaded from memory other than the stack, or
computed from one. Those cores run HACL*'s
Poly1305 until a board times this one; ctgrind runs `poly1305_32`'s tests
on the widening multiply and does not pass `rind_mul16`, so these rows are
the scan of that path.
`admin/esp32s3-poly1305` is the ESP32-S3's row, which runs the 26-bit
Poly1305, since rustc's LLVM cannot disassemble Xtensa: with the esp
toolchain (`nix develop .#esp32s3`, which `flake.nix` pins) it builds rind for
`xtensa-esp32s3-none-elf` and for `xtensa-esp32s3-espidf`, the target
firmware ships and the boards timed, at opt-level 3, s, and z, and fails on a
division, floating-point arithmetic, or a call to a multiply, division, or
floating-point routine in `Poly1305::blocks`, `finish`, and
`poly1305_32::tag` (a call's target is read from its literal, as Xtensa
loads it), on any branch in `tag`, and on a branch in `blocks` on a
value loaded from memory other than the stack, such as the carry of a
`u64` add, which LLVM emits there as a branch, followed through stores by
registers derived from `a1` and around `loop`s, and on an indirect jump
there, which it cannot follow. It must reject what
`rind/src/low/vartime_planted.rs` plants for each of those. The `vartime` task
runs only its self-test; a change to `poly1305_32.rs`, the helpers it
inlines, the planted fixtures, the cfg that selects it, or the script runs the
scan as the `esp32s3-poly1305` task, in the merge queue, and the weekly
`esp32s3-poly1305` workflow runs it on main, which is why check.yml's
nightly `--all` run skips it.
The weekly `ctgrind` workflow's `profile` job reruns the valgrind suites and
BINSEC on x86_64 as consumers often build rind: with thin LTO, and at
`opt-level = "z"` with fat LTO and one codegen unit, where LLVM divides by a
constant with `div`, which only BINSEC's division checks tell apart from a
public division. Set `CARGO_PROFILE_RELEASE_LTO=fat` and
`CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1` beside the opt level to reproduce it.
`sh/subshell.sh timing -- admin/timing marvin` runs the Marvin toolkit
against RSA-OAEP decryption. It needs quiet hardware: the weekly `timing`
workflow runs it on GitHub's runners, and a shared host adds noise that no gate
removes.
`sh/subshell.sh timing -- admin/timing dudect` runs dudect's fixed-against-random
t-test on the operations that take 512-bit VAES or AVX-512 IFMA and whose
secret the API can set (`rind-timing/src/cases.rs`). It looks for timing effects
inside a core, which the trace checks above cannot see. No workflow runs it,
since it needs a dedicated core: pick one with `RIND_TIMING_CPU` and keep its SMT
sibling idle. The script's header says how it judges a case, and
[the security review guide](docs/audit/overview.md#checks-and-their-limits) has
the one run so far, a contributor's on Zen 5 and Zen 5c. Report a leak privately
([SECURITY.md](SECURITY.md)).
`just prove` checks rind's HOL Light proofs of
its assembly and the s2n-bignum proofs its fork changes, then translates the Rust under proof to Lean with Aeneas and
checks the proofs in [`proofs/`](proofs/README.md).

Run a local proof with `just prove <arguments>`, such as `just prove lean` or
`just prove lean Rind.X86_64.AesGcm`. It runs `sh/subshell.sh prove --
admin/prove <arguments>` under `quest gate` with a 12-hour deadline, so do not
gate it again: the gate's default deadline also counts the wait for a Lean slot.
In an agent session, start it in the background with the longest timeout the
harness allows, since the harness counts that wait too.

A run's own time budget, 4 hours unless `RIND_PROVE_BUDGET_MINUTES` says
otherwise, starts when it takes its slot. The exit status is the run's own,
except when its last line says that time ran out:

| Exit status | Last line | Meaning |
| ---: | --- | --- |
| 75 | `timed out after waiting … for a Lean slot` | No Lean proof ran. The wait may last 11 hours from the start, less the budget. |
| 124 | `timed out while proving` | The budget ran out. |

A signal from anything else, such as the gate's deadline or the harness, makes a
run that is proving, or waiting on Linux, say `stopped from outside` and which it
was. One stopped before it asks for a slot, or killed outright, says nothing
more. None of these is a proof failure.

One user's local Lean runs take turns across checkouts. On Linux two run at
once when each has a memory cap and the host has room for both to grow to it
(`admin/memory-budget --lean-slot`). `sh/subshell.sh prove` and, inside
`quest gate`, `admin/prove` itself set the cap (`sh/memory-cap.sh`), lowering
each of the gate's own limits that is higher and raising none. An uncapped run,
or one from a checkout before the second slot, runs alone or beside a run
already admitted. Waiting runs take the free slots in the order they came, but
one that has no cap, or shares the running proof's, waits for the first slot and
leaves the second to the next in line. A waiting run says why it waits.

On aarch64 macOS, `just prove lean` translates
every target and builds the Lean proofs. It skips the intrinsic vectors,
which need an x86_64 CPU with AVX2, and the LRAT certificate check, which
needs Linux. It reports both omissions, exits nonzero and computes no cache key. The HOL Light proofs, `vg`, and the cosimulation are
not run on macOS.
On a native Windows x86_64 host, in Git for Windows' bash with
[CONTRIBUTING.md](CONTRIBUTING.md#windows)'s setup, `admin/prove lean` runs
without nix or WSL: it runs itself through `admin/windows-shell`, which
provides what the `prove` dev shell does, Charon and Aeneas from
kixel-ai/aeneas's Windows builds of the pinned releases
([UPSTREAM.md](UPSTREAM.md#charon-and-aeneas)). It writes the same
translations as Linux and runs the intrinsic vectors and `dalek`. It reports
the missing LRAT certificate check and exits nonzero. Like macOS, it
computes no cache key. The HOL Light proofs, `vg`, the
cosimulation, and `bytes` are not run on Windows.

On any host, `admin/prove lean Rind.X86_64.AesGcm` (any Lean modules) builds
only those modules and what they import. It regenerates and checks the
translations those imports reach, as `admin/lean-translations` selects them.
A module whose imports reach only committed `Rind` modules, such as
`Rind.X86_64.Simd` or the assembly proofs over `RindIsa`, selects none.
Copy guards run only for selected architectures. The special target
`admin/prove lean RindIsa.Rust` runs all RindIsa ELF checks, including
assembly and drop glue, on both Linux targets. See [release Rust](proofs/docs/release-rust.md#release-rust)
for the SymCrypt bridge and shared ISA cosimulation.
`admin/prove lean --changed` is what a PR runs. It builds the Lean modules
changed since the merge base with `origin/main`, including local edits and new
files, and their transitive importers. It replays those through the kernel,
audits every axiom they reach, checks their LRAT certificates and compiled
files, and runs the full run's other steps that the diff reaches. A diff that
reaches the release build of rind's assembly also runs `admin/apple-bytes check`
before the proofs, on any Linux or macOS host. Pass
`--changed=<base>` to compare with another ref. Rust edits select translation
families by backend and algorithm. Shared inputs, including `admin/prove` and
`proofs/lakefile.toml`, select all of them. A line of
`proofs/allowed-axioms.jsonl` selects the module that declares the axiom, and
one of `admin/tcb-allowlist` the modules it names.

If the diff affects a module, or a file that decides what counts as proven, the run
also checks the verdicts in `benchmarks/lean-proofs.json`
([what to do when they differ](CONTRIBUTING.md#benchmark-proof-marks)). Any pinned
theorem can prove what another assumes, so it then builds and audits every module
that a full run does, though it replays only the affected ones.
On `azure-arm` that added 3 minutes to a 55-minute run over 1,584 affected modules,
to write the graphs and classify them. A diff whose modules import 721 pays about
15 minutes, since auditing all 6,152 takes 13 minutes and its own 14 seconds, plus
any translation or module its caches lack.

`admin/test-lean-dependencies` holds these verdicts to a full run's on small
compiled trees, and `admin/lean-verdicts-test` checks the report and that every
file the classifier reads is one the selection knows.

The run ends by naming what it left to main's nightly run. It fails on a host that
cannot run a step the diff reaches: the intrinsic vectors need x86_64 with
AVX2. Only `proofs/lean-toolchain`, and `proofs/lake-manifest.json` for any
package but Kraken, sit under every proof and still need the full run.

Local replays share per-module verdicts under
`${XDG_CACHE_HOME:-$HOME/.cache}/rind/verdicts`, one empty file per module, mode
and hash of what the replay read, so concurrent branches keep each other's. A run
that passes deletes those no run has used for 14 days. Use
`admin/prove --no-verdict-cache lean` for a cold replay or
`--verdict-dir <dir>` to choose another directory. GitHub Actions uses only
an explicit verdict directory.

To replay a scoped module and its exact local import closure, including every
`bv_decide` LRAT certificate in that closure, run
`admin/prove lean --replay <module>...`. Scoped replay uses an empty axiom
allowlist, prints the checked module list and both check results, and writes no
whole-run Lean summary. It accepts the same verdict-cache options as other
Lean runs. Like the full Lean proof check, it requires Linux for `cake_lpr`.

Bare `admin/prove lean`, which main runs [every night](#strict-lean), does all
of this for every proof, rejects unused allowlist entries, and compares the
verdicts in `benchmarks/lean-proofs.json`.

The weekly `nanoda` workflow runs `nix develop .#prove --command admin/prove external-kernels`.
It builds the pinned fork on demand (or uses `RIND_NANODA_BIN`) and checks
Rind roots outside the VG registration audits and their importers.
Dependencies of those roots are checked too. It builds con-leche with
the same Lean toolchain and requires verified acceptance of each export
that uses only standard Lean axioms. This job alerts on failure
and does not gate releases.

## Lean spec fuzzing

The weekly `spec-fuzz` job builds `spec-server` and the three model executables
`admin/prove model-check` links in the pinned Lean shell,
runs `admin/spec-fuzz`'s server tests (100,000 requests to one server with
its memory bounded, each malformed binary frame answered by one error frame
and a non-zero exit, and every fuzzed operation once), then fuzzes for
twenty minutes with one worker per core, starting from the corpus the last
run saved. Each fuzz worker keeps all four servers open in binary mode. It reuses
the vector driver's comparisons with rind and its reference implementations
for operations rind exposes only through higher-level APIs. The target is
a root workspace member outside `fuzz/`, so it shares the vetted
`Cargo.lock` but stays off the usual fuzz target list and replay matrix;
`just ci` runs its unit tests, which need no Lean, with the other crates'.

Saved crashes reproduce from the input and the checkout's vectors.
ML-KEM keys come from `DecapsulationKey::from_seed` and encapsulations
from `kem::Message`. RSA-PSS signs with an empty salt. SLH-DSA fuzzes
verification across all twelve parameter sets by selecting ACVP cases
and mutating the key, message, context or signature. The line-mode suite
checks SLH-DSA key generation and signing, which can take minutes per case
in Lean. For ECDSA, hedged ML-DSA, X-Wing encapsulation, and `RandomizedNonceKey`,
which take no caller randomness, the spec signs, encapsulates, or seals
with input bytes and rind must verify, decapsulate, or open the result. The
line-mode vector driver still checks rind's own randomized outputs.

From the repository root on a host with cargo-fuzz and nightly Rust, build the servers and run the target.
`SPEC_FUZZ_MODELS` names `model-check`; the other two are found beside it.

```shell
nix develop .#prove --command admin/prove spec-server
nix develop .#prove --command admin/prove model-check
SPEC_FUZZ_MODELS="$PWD/proofs/.lake/build/bin/model-check" \
SPEC_FUZZ_SERVER="$PWD/proofs/.lake/build/bin/spec-server" \
  cargo +nightly fuzz run --fuzz-dir admin/spec-fuzz lean_oracle -- \
  -max_len=4096 -len_control=0 -max_total_time=120 -timeout=600
```

## Scheduled workflows

`nightly.yml` runs the suites that gate a release on `main`'s head once a day,
around 5am Pacific (13:17 UTC), through Kixel Quest's
[nightly batch](https://github.com/kixel-ai/quest/blob/main/docs/github-actions.md#nightly-batches):
`build`, `check`, `kani`, `lints`, `regenerate`, `sanitizers`, and `prove` in
`mode: push`. `coverage` runs beside them but gates nothing. The batch skips a
suite that already has a verdict at that head, so an unmoved `main` reruns
nothing, and it records each verdict in the name of a `checkpoint` job. Once
every gating suite is green at the head, Quest opens or refreshes one Promotion
PR, `quest-sync/main-to-stable`, which moves `stable` to that commit and lists
each crate's next version (`sh/release-preview.sh`). Only the maintainer merges
it. A red suite leaves it as it was.

`weekly.yml` runs the suites that take too long for every day: `fuzz`,
`ctgrind` and `bench` on Saturday, and `miri`, `timing`, `x86-cpu`, the
ESP32-S3 Poly1305 check, `spec-fuzz` and the full `prove` (18:00 UTC) on Sunday
(UTC). Each has its own cron, hours from the others, so no two fill the
organization's 60 concurrent hosted jobs together, and off the hour, which
GitHub delays most. `ctgrind` alone exceeds that cap, so some rows queue. Its
six-hour portable jobs can overlap `bench`, which starts five hours later.
`nanoda` (Sunday), `nix-cache`, OpenSSF `Scorecard` (Monday, and whenever
branch protection changes) and `release-pr`, which refreshes the release PR
daily, keep workflows and crons of their own.

Each suite is a workflow that these two call, and that runs on demand with
`gh workflow run <name> --ref <branch>`. `gh workflow run nightly.yml -f
suite=<name>`, or `weekly.yml`, runs one as the schedule calls it. Neither
dispatch records a verdict or promotes anything. A scheduled suite's artifacts
belong to its caller's run, whose jobs are named `<suite> / <job>`.

On `kixel-ai/rind`'s `main`, the Nix-backed x86_64 Linux jobs in `prove`,
`check`, `miri`, `x86-cpu`, `build` (wasm, qemu and portable) and `fuzz` (SDE
replay) use the `public-async` runners with Nix preinstalled, except `prove`'s
`bytes`, `keys` and HOL Light jobs, which need no x86 CPU and use azure-arm's
`public-async-arm64` runners ([measured](#proofs-on-public-async-arm64)). So do
`nanoda`, `build`'s aarch64 glibc and `armv7` jobs and `lints`' aarch64 clippy.
The nightly batch starts all of its suites at once, so these queue behind each
other. Branch and fork dispatches use GitHub-hosted runners, as do the other ARM
jobs, `prove`'s selector, and all of `coverage` and `lints`' powerset
([why](#coverage-and-lints-back-on-hosted-runners)).

`check` runs `quest test --tier nightly --all`. It selects every task through
the nightly tier, including `rs-extended`, and reuses matching public passes,
which covers tasks the diff-scoped gates omit. To rerun them all locally without
reusing passes, run `just ci --all`. Kani is a suite of its own because its
uncached model checking can take about half an hour.

How far `prove` trusts what `main` already passed is its caller's `mode`. The
nightly `push` mode checks the bytes, and the HOL Light proofs, cosimulation and
Lean proofs that `main` has not passed on the same inputs. Lean replays only the
modules that changed or import, even indirectly, one that did
([Strict Lean](#strict-lean)). The weekly `full`
mode and dispatches run everything, always with strict `admin/prove lean`,
including fresh kernel replay and the compiled axiom audit. `strict`, for a
release candidate, also runs everything but skips a check that passed on `main`
with the same inputs. `prove` also runs in `push` mode on a push to `main` that
lands a release PR, and checks no other push, so a mistake that a PR's own
checks miss can sit on `main` until the next night. A release waits for that
push's run, or a dispatch on its inputs, to pass with its `lean` job.

A dispatched `bench` measures every bench target unless
`-f benches='aes_gcm sha2'` names the ones to measure, and each CPU-tier row
then times only those of them it covers. The weekly run leaves out x86_64's
rows without AVX, AES-NI or SSSE3 and rind's portable backend, which only a
dispatch times.
rind-bench's benchmarks are kixel-ai/swole `#[bench]` functions, which the
`swole` that `flake.nix` pins counts and times.
`bench`'s `instructions` job counts each benchmark's instructions under
SwoleSim, swole's own x86_64 translator, with `swole sim`, and uploads them as
the `kixel-metrics` artifact. Its other jobs time the CPU tiers with
`swole bench`. SwoleSim shows the guest the host's CPUID less RDRAND, RDSEED,
AVX-512, AVX10, AMX, and APX ([swole's
reference](https://github.com/kixel-ai/swole/blob/f71ab4f5698518430d13efc46183c6b5597a4a29/docs/reference.md#cpu-features-swolesim-hides)),
so the counts take the paths the host CPU picks short of AVX-512, such as the
SHA extensions and ADX, and counts compare only under one `swole`
fingerprint, which the host CPU is part of. SwoleSim pins `getrandom`,
`rdrand`, `rdseed`, `rdtsc`, `rdtscp`, and the clock ([swole's
reference](https://github.com/kixel-ai/swole/blob/f71ab4f5698518430d13efc46183c6b5597a4a29/docs/reference.md#randomness-and-the-clock)),
so each count repeats exactly on one commit, RSA key generation's included. The job
leaves out by name the rows a count would get wrong: the threaded handshakes,
which count what the scheduler runs.

The multi-library runs save each row's timing window and the clock resolution
from Swole's v4 report alongside the elapsed time. The weekly summary and
benchmark report flag libraries that time different parts of the same operation
at the same size, including the reasons for per-call timing such as
`output_drop`. These warnings leave the timings and independent instruction
counts intact and do not fail the job.

On a schedule each tier also runs `swole bench <base> --report` once per
reference commit, pairing rind with itself on the same runner. Random RSA
key generation and threaded TLS handshakes sit out. The first suite-adjusted
`slower` verdict warns. A second consecutive one against that commit fails
the gate, even if rind still leads the other libraries. An `unresolved`
verdict, which Swole gives when the two sides' timing windows differ or a
per-call window is too short for the clock, counts as neither a slowdown nor
a recovery: the weekly summary lists it, and the reference and any warning
stay. Missing rows and weeks on another tier also leave the warning in place. Native x86_64 keeps separate
references with and without AVX-512. A recovery advances the reference to
the current commit. For a deliberate slowdown, record the first slow commit
and responsible PR in `benchmarks/gaps.toml` to compare against that commit
instead. Each tier saves its references in `history.json` beside the usual
times before the gate runs. If a paired build fails, the ordinary timings
and previous references still upload. Swole releases have incompatible
harness protocols, so each release keeps its own references. Swole includes
the file name in each row's identity, so a moved benchmark starts a fresh
reference when the base lacks its new name. The separate 10% gate against
other libraries still checks two scheduled runs.

A dispatched `ctgrind` runs every job unless `-f jobs='x86_64-sde:aes256_gcm armv7:no-neon'`
names some, each whole or narrowed to the rows with the named matrix values,
as `sh/select-jobs.sh` describes, and a dispatched `prove` every job unless
`-f jobs='hol-light-armv7 cosim'` names some, which main refuses since a
release takes any passing run there. A dispatched `fuzz` fuzzes and replays
every target unless `-f targets='keys verify'` names the ones to. `alert.yml`
reports failed runs to T3 (`alerts.kixel.quest`) when `ALERT_TOKEN` is set and
falls back to Discord if the token is unset or delivery fails. Timeouts also
trigger alerts, even when GitHub marks the run cancelled. A nightly or weekly
run alerts once per failed suite, and not at all when a batch with nothing to do
cancels itself.

### Hosted baseline for the second public-async rollout

Wall times exclude queue wait. Each job has one limit across runners.
The initial limits allow roughly twice the slowest hosted row for cold
builds and contention. SDE replay keeps its existing hour for expensive
signatures. Miri interprets all three targets on an x86_64 host.

| Hosted run | Job | Wall time | Limit (minutes) |
| --- | --- | ---: | ---: |
| [Check](https://github.com/kixel-ai/rind/actions/runs/49743361057) | Check | 26m46s | 60 |
| [miri](https://github.com/kixel-ai/rind/actions/runs/49116452557) | i686 / s390x / x86_64 | 136m15s / 145m59s / 147m12s | 300 |
| [x86-cpu](https://github.com/kixel-ai/rind/actions/runs/49181668047) | build / slowest check (Diamond Rapids) | 7m14s / 60m13s | 20 / 135 |
| [coverage](https://github.com/kixel-ai/rind/actions/runs/49752867057) | x86 native / portable | 20m14s / 77m50s | 180 |
| [build](https://github.com/kixel-ai/rind/actions/runs/49752444726) | wasm / slowest qemu (powerpc, retired) / portable | 8m00s / 92m52s / 12m43s | 20 / 200 / 30 |
| [fuzz](https://github.com/kixel-ai/rind/actions/runs/49001267632) | slowest SDE replay (frost) | 4m39s | 60 |

The powerpc qemu row is historical and retired. The current qemu matrix retains s390x and riscv64, while the build job keeps its 200-minute limit for the remaining emulated targets. All rows above passed. The separate hosted coverage gate failed.

### Second public-async rollout

All 80 switched jobs in the Dec 16 UTC dispatches ran on Azure. Wall times
below exclude queue wait. Of those jobs, 63 passed and 17 failed.

| Dispatch | Job | Wall time |
| --- | --- | ---: |
| [Check](https://github.com/kixel-ai/rind/actions/runs/49906167324) | Failed during hosted-only mbx setup | 57s |
| [miri](https://github.com/kixel-ai/rind/actions/runs/49906167654) | i686 / s390x / x86_64 | 22m45s / 19m56s / 22m49s |
| [x86-cpu](https://github.com/kixel-ai/rind/actions/runs/49906167797) | Build / six SLH-DSA signing rows / 16 failed model rows | 2m55s / 32–35s / 3m52s–9m46s |
| [coverage](https://github.com/kixel-ai/rind/actions/runs/49906167573) | x86 native / portable | 41m53s / 75m37s |
| [build](https://github.com/kixel-ai/rind/actions/runs/49906167609) | wasm / qemu (s390x, riscv64, powerpc) / portable | 5m41s / 7m33s, 19m54s, 21m30s / 6m12s |
| [fuzz](https://github.com/kixel-ai/rind/actions/runs/49906167738) | Slowest of 46 SDE replays (keys, VAES) | 2m33s |

Intel SDE worked in the container for the CPU scan, signing, native coverage
and both replay tiers. The full CPU rows hit two spec tests that expected
Cargo to set `CARGO_MANIFEST_DIR` when running archived binaries.
Native coverage, slower here than on hosted Ubuntu, finished within the
allowance for portable coverage.

After the setup fixes in [#2166](https://github.com/kixel-ai/rind/pull/2166),
the Dec 20 UTC scheduled runs on `main` passed on Azure:

| Run | Job | Wall time | Limit (min) |
| --- | --- | ---: | ---: |
| [Check](https://github.com/kixel-ai/rind/actions/runs/50669026953) | Check | 7m32s | 60 |
| [x86-cpu](https://github.com/kixel-ai/rind/actions/runs/50638847295) | Build | 2m27s | 20 |
| [x86-cpu](https://github.com/kixel-ai/rind/actions/runs/50638847295) | 16 full SDE model rows / 6 signing rows | 3m39s–8m22s / 32–34s | 135 |

Check reached the nightly tasks, and the full CPU rows passed the spec tests
under SDE. Keep the existing limits. They cover the slower reference runs
above, including 60m13s for Diamond Rapids. `x86-cpu` has since dropped Diamond
Rapids and packed the other rows into five jobs, four balanced by the model
times above and one for all the signing, so its limit is now 300 minutes: on
hosted runners without AVX-512, one four-model job [took
147](https://github.com/kixel-ai/rind/actions/runs/51755313554). On `public-async`, Check uses
Quest's remote task cache and the preinstalled Nix store. The [hosted Check baseline](https://github.com/kixel-ai/rind/actions/runs/49743361057)
used `mbx`.

### Coverage and lints back on hosted runners

`public-async` has two slots, whose jobs yield CPU to the host's merge queue
and agents, and `prove`'s pushes keep them busy. On Dec 22, 2026 the x86_64
jobs of `coverage` and `lints` returned to hosted runners. Below are the
passing scheduled runs on `public-async` from Dec 15 to 23 UTC and the
passing hosted runs of the same jobs from Dec 15 on.

| Job | public-async wait / wall time | Hosted wait / wall time |
| --- | ---: | ---: |
| coverage, native | 0–127m / 36–40m | 0m / 20–82m |
| coverage, portable | 7–69m / 78–83m | 0–1m / 28–80m |
| lints, powerset | 1–92m / 3–6m | 0m / 4–6m |

The Dec 22 [coverage run](https://github.com/kixel-ai/rind/actions/runs/51190646732)
waited 55 minutes for `portable`, which then ran past its 2-hour test limit.
Its two hosted runs that day took
[28](https://github.com/kixel-ai/rind/actions/runs/50948874726) and
[31 minutes](https://github.com/kixel-ai/rind/actions/runs/50959787122).
Powerset's limit is now 15 minutes, about twice its slowest hosted run.

### Proofs on public-async-arm64

On Dec 23, 2026, `prove`'s `bytes`, `keys` and HOL Light jobs on main moved
from azure-x64 to azure-arm, whose three `public-async-arm64` runners take no
x86-only job. `lean`, `cosim`, `vg`'s x86_64 row, the spec tests and
`model-check` stay on `public-async`. Each check passed on
azure-arm that day, run by hand outside the runners on `b2d53eac8`'s proofs
with `RIND_PROVE_HOL_JOBS=8`, the runners' own count:

| Check | Wall time | Limit (min) |
| --- | ---: | ---: |
| HOL Light aarch64 | 10m59s | 60 |
| HOL Light x86_64 | 13m08s | 100 |
| HOL Light armv7 | 9m44s | 75 |
| bytes, uncached | 22m36s | 105 |

A result's key hashes the dev shell, so an aarch64 runner's differs from an
x86_64 one's: `keys` runs where the HOL Light jobs do, and a branch's hosted
`bytes` prints every statement rather than reuse main's.

On Dec 25, 2026, `nanoda`, `build`'s aarch64 glibc and `armv7` jobs and
`lints`' aarch64 clippy followed. The commands of the last three passed on
azure-arm that day, run by hand outside the runners with a warm mbx store and
`CARGO_BUILD_JOBS=16`. Its CPU has no AArch32, so qemu ran every armv7 tier:

| Job | Wall time | Limit (min) |
| --- | ---: | ---: |
| build, aarch64 glibc | 5m16s | 75 |
| build, armv7 | 28m58s | 60 |
| lints, aarch64 clippy | 41s | 12 |

### public-async canary

On 2026-12-15 UTC, a [push to main](https://github.com/kixel-ai/rind/actions/runs/49450421899)
put all six proof jobs on azure-x64. GitHub's job timestamps give the wait
from creation to start and wall time from start to completion. The HOL Light
jobs were created after `keys` finished.

| Job | Wait | Wall time | Result |
| --- | ---: | ---: | --- |
| keys | 76m05s | 1m09s | passed |
| bytes | 77m26s | 17m07s | passed |
| cosim | 77m15s | 8m37s | failed |
| hol-light-aarch64 | 30m14s | 10s | passed |
| hol-light-armv7 | 30m26s | 35m50s | passed |
| hol-light-x86_64 | 24m09s | 47m01s | passed |

No runner disappeared or timed out in that run. The [hosted nightly](https://github.com/kixel-ai/rind/actions/runs/49234489183)
queued for 2–3 seconds but failed bytes after 87m18s and timed out x86 VG.
Pushes reuse proof results and omit VG. Size timeouts from uncached runs,
excluding queue wait. On the [next push](https://github.com/kixel-ai/rind/actions/runs/49450657591/job/152222990926)
all four x86 shards again failed because NixOS lacks `/bin/bash`. The failed
CPU probe left the executor at 112 words where AVX-512 required 312.

The shared `async.slice` on azure-x64 peaked at 34,364,260,352 bytes since
activation on Dec 14 UTC, about 4.3 MiB over its 32 GiB `MemoryHigh`, with
reclaim and no OOM kills at 05:26 UTC. That includes other jobs. For x86 VG
use GNU time's maximum process RSS alongside the slice peak.

During proof load, three public merge builds waited
[2 s](https://github.com/kixel-ai/rind/actions/runs/49450425619),
[1 s](https://github.com/kixel-ai/rind/actions/runs/49461108507) and
[1 s](https://github.com/kixel-ai/rind/actions/runs/49468286141), within the
earlier 1–52 s range. They ran 65, 88 and 34 seconds against 41, 83 and 59
before. The diffs selected six tasks including the ledger, 21 including Rust
tests, and three without either, respectively. The waits show no queue
regression in this sample. The builds did different work.

The Dec 15 [lint dispatch](https://github.com/kixel-ai/rind/actions/runs/49470909612)
passed powerset after 44m54s queued and 11m05s running. The
[scheduled repeat](https://github.com/kixel-ai/rind/actions/runs/49554670568)
passed after 43s and 2m44s, against [2s and 5m53s on hosted Ubuntu](https://github.com/kixel-ai/rind/actions/runs/49236057197).
During the Dec 16 proofs, [powerset](https://github.com/kixel-ai/rind/actions/runs/49753029066)
again passed after 26m20s queued and 3m28s running.
Raising the powerset limit from 12 to 25 minutes on all runners allows
more than twice the longest measured execution. Proof limits stay unchanged.

The [proof dispatch](https://github.com/kixel-ai/rind/actions/runs/49470909634)
preceded the interpreter fix. The [scheduled run](https://github.com/kixel-ai/rind/actions/runs/49553580273/attempts/1)
checked it without reading push caches. Times below are wait / wall time.
A stop means the runner reported shutdown, not a job timeout.

| public-async job | Dispatch | Scheduled |
| --- | ---: | ---: |
| bytes | 1m14s / 89m51s stopped | 145m50s / 50s stopped |
| keys | 63m33s / 13s | 146m52s / 14s |
| HOL Light aarch64 | 46m21s / 13m55s | 85m31s / 5m21s |
| HOL Light x86_64 | 31m20s / 32m31s stopped | 90m54s / 20m43s |
| HOL Light armv7 | 31m15s / 32m32s stopped | 86m51s / 16m57s |
| cosim | 58m37s / 22m44s failed | 146m48s / 8m46s |
| VG x86_64 | 56m01s / 35m08s stopped | 127m25s / 17m07s |
| spec-server-build | 11m30s / 33m22s | 144m33s / 2m07s stopped |
| spec-tests rest | 39m12s / 7m00s stopped | skipped |
| spec-tests slhdsa | 39m59s / 6m13s stopped | skipped |

The [Dec 16 rerun](https://github.com/kixel-ai/rind/actions/runs/49553580273/attempts/2)
repeated the interrupted jobs on the Dec 15 revision. The
[next nightly](https://github.com/kixel-ai/rind/actions/runs/49752329917)
ran on newer main. Both skipped push caches. Times are wait / wall time.

| Job | Rerun | Next nightly |
| --- | ---: | ---: |
| bytes | 2s / 30m45s failed | 7m24s / 44m41s |
| spec-server-build | 2s / 2m27s | 2m41s / 4m41s |
| spec-tests rest | 15m56s / 4m49s | 41m27s / 7m35s |
| spec-tests slhdsa | 2s / 15m52s | 26m37s / 14m49s |

[Bytes](https://github.com/kixel-ai/rind/actions/runs/49553580273/job/153251445605)
exited 1 when the generated x86 S2nAes.lean differed from the checked-in file.
[Updated imports](https://github.com/kixel-ai/rind/pull/2105) were on main for
the [successful comparison](https://github.com/kixel-ai/rind/actions/runs/49752329917/job/153266523607).
The 60-minute spec build limit covers the 33m22s dispatch with room for a cold
build. Both spec rows keep 60 minutes on all runners. Queue waits do not count.

The uncached [Dec 17 public-async nightly](https://github.com/kixel-ai/rind/actions/runs/50165036128/job/154697868905)
took 34m38s for bytes before the printer speedup. The uncached
[Dec 18 hosted dispatch](https://github.com/kixel-ai/rind/actions/runs/50311225057/job/155189859737)
took 50m25s after it, down from [88 minutes](https://github.com/kixel-ai/rind/actions/runs/49000651237).
Printing took 40m59s and checking took 5m33s on the hosted runner.
Twice the hosted job time rounds up to 105 minutes in five-minute increments.

The other six public-async jobs also passed in that Dec 16 nightly.

| Job | Wait | Wall time |
| --- | ---: | ---: |
| keys | 19m00s | 12s |
| HOL Light aarch64 | 52m47s | 4m47s |
| HOL Light x86_64 | 32m55s | 21m53s |
| HOL Light armv7 | 37m14s | 15m32s |
| cosim | 19m13s | 11m17s |
| VG x86_64 | 1s | 18m58s |

All ten jobs finished in one attempt across two slots while lint also
passed. Neither the rerun nor this nightly lost a runner. The earlier
service stops and long waits still matter when planning more work on
these slots. This sample measures the current workload only.

The [push key lookup](https://github.com/kixel-ai/rind/actions/runs/49540611103)
took 71s including cache access. The 30-minute limit on all runners
leaves room for cold setup. Dispatch and schedule skip the lookups.

The shutdowns match azure-x64's `ci-slot-kx-async.service` stops at
06:56:48, 07:33:18 and 16:07:26 UTC. A longer timeout cannot prevent those.
The [fixed push](https://github.com/kixel-ai/rind/actions/runs/49666023293/job/152977188201)
waited 2s and ran cosim in 9m10s. All four x86 shards exited successfully
after 473–483s. The scheduled run also passed all four.

In the scheduled x86 VG log, GNU time measured 16m46.56s and 2,767,012 KiB
maximum process RSS for `admin/prove vg`. Across 17 batches, 83,573,528
native cases and 150,380 Intel SDE cases (103 instructions requiring SHA512
or AVX-IFMA) matched the model. Another 25,168,857 directed cases faulted
in the model and were skipped. SDE worked inside NixOS without the Ubuntu
sysctl. The [hosted run](https://github.com/kixel-ai/rind/actions/runs/49234489183)
timed out at 90m20s, so x86 keeps 150 minutes on all runners. ARM keeps 90 minutes.

By Dec 16 UTC the shared slice had two active runner slots and a 64 GiB
MemoryHigh. Its peak since activation was 47,905,828,864 bytes (44.6 GiB),
above the old 32 GiB threshold, with zero OOM kills. The peak spans the
change and [overlapping proofs](https://github.com/kixel-ai/rind/issues/2032).
It cannot be attributed to VG or compared directly with process RSS.

#### Strict Lean

[kixel-ai/rind#2157](https://github.com/kixel-ai/rind/pull/2157) landed at
23:38 UTC on Dec 16 and moved `lean` on main to public-async with a
360-minute limit. Wait and wall time come from GitHub's job timestamps.
Check time and peak process RSS come from GNU time around `admin/prove lean`.
Lake build and kernel replay come from the log's phase stamps. Every run
below missed the cache, so each was a full strict check.

| Run | Event | Wait | Wall | Check | Peak RSS | Lake build | Replay |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [A](https://github.com/kixel-ai/rind/actions/runs/49933810317/attempts/1) | push 9978962 | 1h54m16s | 4h18m29s | 4h05m37s | 23.07 GiB | 2h10m27s | 1h29m36s |
| [B](https://github.com/kixel-ai/rind/actions/runs/49934398294) | nightly 9978962 | 2h20m09s | 3h48m55s | 3h48m26s | 22.34 GiB | 1h52m32s | 1h28m58s |
| [C](https://github.com/kixel-ai/rind/actions/runs/49938808148) | push 2882cc849 | 5h49m25s | 1h20m41s stopped | | | | |
| [D](https://github.com/kixel-ai/rind/actions/runs/49939208192) | push 737b4f3c9 | 5h54m38s | 1h13m01s stopped | | | | |
| [E](https://github.com/kixel-ai/rind/actions/runs/49942065940) | push 018b6f3da | 6h52m52s | 1h55m49s | 1h39m23s | 26.25 GiB | 4m08s | 1h18m33s |
| [F](https://github.com/kixel-ai/rind/actions/runs/49943950594) | push a2df2b038 | 6h50m50s | 1h57m24s | 1h50m17s | 23.01 GiB | 4m05s | 1h29m31s |
| [G](https://github.com/kixel-ai/rind/actions/runs/49951898836) | push c0a5c1c20 | 8h34m57s | 2h14m46s | 2h08m13s | 22.90 GiB | 25m57s | 1h30m07s |

The nightly B fired 5h43m after its cron. It read no cache, replayed every
declaration afresh, and audited 6,608 compiled modules (154 pinned
constructs, none unpinned) before saving `lean-2cf4458c…`. A scheduled run
computes no key, so B's wall time is its check plus 29 s of setup. A dispatch on
main runs the same jobs and the same check, so B stands in for one. Push A
missed the same key while B ran and repeated the check. Its save then failed
because B had reserved the key. A push and a nightly on one commit both run
the check whenever both start before either saves.

A and B built Lake cold. The async slot has no artifact cache URL, so
translations and Lake outputs stay in the slot. Once they were warm, a miss
took about two hours, of which kernel replay took 1h19m–1h30m. Peak RSS stayed
under the job's 27 GiB budget.

C and D stopped at 07:20:56 with "The runner has received a shutdown signal".
A NixOS upgrade at 07:18 left `ci-slot-kx-async.service` stale, and the drain
restarted it two minutes later. The drain never waits for async guests'
jobs (kixel-ai/dotfiles `ci-slot/README.md`), so a package change during a
Lean job stops it. Memory did not: azure-x64 logged no OOM kill in the slice.

Push waits grew from 1h54m to 8h35m. Two runners each hold a miss for about
two hours, and main took nine Lean-changing pushes between 23:40 and 10:30.
At 12:28 four more pushes' `lean` jobs were still queued. Strict Lean fits
the time limit and memory, but not one check per push at that rate. So on
Dec 17 the maintainer dropped Lean from pushes to main except a push that
lands a release PR ([kixel-ai/rind#2198](https://github.com/kixel-ai/rind/pull/2198)),
and moved scheduled Lean from daily to weekly on Sunday (`0 18 * * 0`) while
capping local proof memory, workers, and per-user cross-checkout Lean concurrency so
runaway local proofs cannot starve sibling builds on shared hosts.
[Per-module replay verdicts](/quest/m0/proof-speed/verdict-cache-and-streaming-replay.md)
were to remove most of each miss.

On 2026-12-22 the maintainer brought daily Lean back, since PRs now recheck
only what they affect. The queue came from the pushes, which still run no
Lean: one night holds one of the two runners for one check, at an hour no other
schedule uses, and a night with no changed input skips it. So a mistake only
the whole library shows can sit on main for up to a day.

The last full check to pass on main before that,
[run 50165036128](https://github.com/kixel-ai/rind/actions/runs/50165036128)
on Dec 17 with a warm Lake build, took 1h38m and peaked at 27.8 GiB. Kernel
replay took 82 minutes of it, translation with the RindIsa and ArmPilot checks
9.5, the olean audit and LRAT 2, the Lake build 1, and the other checks 3.
Three `--changed` runs on `azure-arm` that week took 63, 65 and 72 minutes for
190 to 1,508 selected modules. Their audit and replay took 12 minutes with 314
uncached modules and 65 with 1,859, which counted imports the diff did not
affect. Those no longer replay.

Since 2026-12-23 the daily check runs in the nightly batch, whose other suites share
the two runners, and reuses `main`'s verdict for each module. A module's verdict
is keyed on `admin/kernel-replay.lean`, the toolchain, and the compiled files of
the module and of all it imports, directly or not, so two PRs that passed alone
but break each other still miss. A hit skips only the kernel replay: every night
that misses the whole key still builds every proof, audits every module's axioms
and compiled files, checks every LRAT certificate, and compares every verdict
with `benchmarks/lean-proofs.json`. Sunday's `full` run reads no verdict and
replays every module.

The first such night to finish,
[Dec 24](https://github.com/kixel-ai/rind/actions/runs/51653317889),
spent 97 minutes building 4,864 modules, though the slot had kept its Lake
cache: the toolchain directory dates from Dec 14, its 36 GB still held the
mappings Dec 14 to 20 wrote, and all of Mathlib and Aeneas came from it. Main had
changed the modules instead. Since the last builds there, Dec 17's and Dec 21's
failed one, 1,608 of them had changed themselves and 2,441 more imported
one that had. 758 were translations or Kraken's, whose pin had moved, and all
but two of the other 57 import one. The edit to
`VerifiedGarbage.Proof.Framework.GetElem` alone reached 2,842.
A night after such an edit builds that long wherever the cache is, and the next
one is warm again.

That run also translated everything twice, in 11 minutes for its key and
again for the check, and cloned Lake's 11 repositories. A miss now checks what
its key translated (`admin/prove lean --reuse-key`), a nightly or a branch
dispatch reads `artifacts.kixel.quest`'s translations without writing any, and
the slot keeps the clones. `full` and `strict` runs translate from source: what
a run reads from there stays out of the slot's own translations.

From the slot restart to 12:28, while E and F overlapped,
`ci-slot-kx-async.service` peaked at 63.8 GiB against `async.slice`'s 64 GiB
MemoryHigh, with a 45.6 GiB zram swap peak. Full memory stall totalled 45 s,
with no OOM kills. Since Dec 14 the slice peaked at 64.0 GiB with 568.6 s of
full stall and no OOM kills. The job limits and MemoryHigh stay unchanged.

Merges now land through Kixel Quest, whose `Queue build / Build` runs on
`public` for each push to `quest-queue/main/candidate`. Before Lean, 20 builds from 20:25 Dec 16 to 01:33 Dec 17
waited 1–32 s and ran 19–288 s. During Lean work, 4 builds at 06:23, 06:48,
07:09 and 10:28 waited 1 s each and ran 90–138 s. Both stay within the
canary's 1–52 s waits.

A release can reuse a scheduled run's Lean verdict. B saved
`lean-2cf4458c…` on main, and A's lookup computed that same key on the same
commit, so a push and a nightly agree on a key. A release PR changes only
crate versions and changelogs, which the key leaves out: it takes only curve25519-dalek's
entries from `Cargo.lock` and `rind/Cargo.toml`, the prove shell builds
nothing from the workspace, and the RindIsa check hashes machine code. So the
release push's `lean` job hits the scheduled run's entry when no Lean input changed
since, and checks strictly otherwise. `sh/release-proved.sh`
then accepts only a run whose `lean` job passed. No push hit the Lean cache
in this window, since each changed the key's inputs. A
[rerun](https://github.com/kixel-ai/rind/actions/runs/49933810317/job/154302552376)
of A's job, which should hit B's entry, was still queued at 14:19.

[Wycheproof]: https://github.com/C2SP/wycheproof
[CCTV]: https://github.com/C2SP/CCTV
[Miri]: https://github.com/rust-lang/miri
[rust-lang/cargo#8531]: https://github.com/rust-lang/cargo/issues/8531
[BINSEC]: https://github.com/binsec/binsec
[arXiv 2501.04183]: https://arxiv.org/abs/2501.04183
