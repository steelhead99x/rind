# Security review guide

Where an outside security reviewer, or an adopter's security team, starts on
rind: what is in scope, the threat model, where the code came from and at
which pin, what each automated check does and does not establish, and where
the checks are thinnest. Each section is a map: it says what holds and
links the document with the detail.

Report a vulnerability as [SECURITY.md](SECURITY.md) says, never in an issue
or pull request. What the formal proofs trust, on one page, is [the TCB & Axiom
Ledger](proofs/README.md#tcb--axiom-ledger).

## Scope

[SECURITY.md](SECURITY.md#what-counts) says which packages are in scope and
what counts as a vulnerability. The code under review:

- The `rind` crate, whose public modules wrap three private layers:
  `low`, the only one that may hold `unsafe`, with one backend per target
  (`x86_64`, `aarch64`, `arm`, or `portable`), then `mid` and `high`, which
  deny `unsafe_code`. [ARCHITECTURE.md](ARCHITECTURE.md) describes them, and
  `admin/structure` fails on a reference from a lower layer to a higher one.
- The `rind-<consumer>` adapter crates, each offering exactly the API of the
  provider its upstream ships. Each README lists what rind cannot back, and
  `admin/adapter-api` fails on a public item that differs from upstream's.
- The language bindings: `rind-dart`, a C ABI for Dart's FFI, and
  `rind-python` (pyrind), on PyO3.
- `rind-openssl`, an OpenSSL 3 provider: a C ABI that OpenSSL loads, backing
  X25519, Ed25519, ML-KEM, and ML-DSA, plus ECDSA and ECDH on P-256, P-384,
  and P-521 when `ec = 1` is set. See the
  [provider's algorithm list](rind-openssl/README.md#algorithms).

[ALGORITHMS.md](ALGORITHMS.md) says whose code runs each algorithm on each
CPU tier, and [PLATFORMS.md](PLATFORMS.md) which CPU features each tier
needs. A backend requires only what its target enables at compile time, so
rind runs on every CPU its target does, and each other feature only picks a
faster path.

[AUDIT-SCOPE.md](AUDIT-SCOPE.md) scopes a phased third-party audit of this
code.

## Threat model

rind assumes an attacker who:

- chooses every input rind parses or computes on: keys, signatures,
  ciphertexts, encodings, peer shares, nonces, and lengths, malformed and
  maximal ones included;
- measures how long rind's operations take, remotely over a network and
  locally from another process or virtual machine on the same host, through
  shared caches, branch predictors, and other microarchitectural state that
  a secret-dependent branch, memory index, or variable-time instruction
  reaches.

rind's defenses are the rules [AGENTS.md](AGENTS.md#required) sets: hostile
input returns an error, never a panic, and its cost is bounded by design;
secret-dependent code runs in constant time, with the [Argon2id addressing
exception](SECURITY.md#what-counts); and a key type wipes its whole
value on drop, with keyed state and heap scratch derived from a private key
([Wiping keys](README.md#wiping-keys)). Wiping is a
second layer against an attacker who later reads freed memory, as in a heap
dump; it does not wipe digest contexts, decrypted messages, or stack
temporaries.

Outside the model:

- Fault injection, such as voltage glitches or Rowhammer. The one
  countermeasure is RSA's: a private-key operation checks its result before
  returning it, as aws-lc does.
- Power, electromagnetic, and acoustic analysis, and physical access.
- Speculative execution beyond what the constant-time rule gives: only
  secret-independent control flow and addresses stand against it. The one
  speculation barrier rind adds follows setting DIT on Apple's platforms, as
  Apple asks, so no instruction after it runs speculatively without DIT. On
  other aarch64 cores, where rind sets DIT too, it adds none and relies on
  the Arm architecture (Arm ARM DDI 0487 M.d, C5.1.3.3 and B1.5.6),
  untested on hardware. The FIPS module's code keeps Apple's barrier on
  every target, its glibc Linux cores included. `admin/dit-disasm` checks
  the emitted sequence per target; benchmarks/apple-dit-barrier.md collects
  the sources.
- A compromised toolchain, build machine, or dependency. `cargo deny`
  checks crates against RustSec's advisories, licenses, and sources, and
  `cargo vet` holds the published crate's dependencies to audits; a release's
  prebuilt libraries and wheels are built twice and must match, but on one
  runner with one toolchain, which a compromise would reach both times
  (see [SECURITY.md](SECURITY.md#supply-chain)).
- A compiler or flags other than CI's: constant time is checked on the
  builds CI makes for Linux, so a user's own toolchain, a non-Linux target,
  or a wasm engine may emit code no check has seen.
- A CPU whose multiplier takes time by its operands, and an Intel CPU whose
  operating system leaves DOITM unset, as Linux does, both of which
  [PLATFORMS.md](PLATFORMS.md) describes. Intel's data-independent list omits
  the `VSHA512` instructions; rind does not run them, and `admin/ct-vartime`
  refuses them. On a Core Ultra 9 275HX (Arrow Lake), SHA-512 takes 2.0 to
  2.2× its former time at 32 and 64 B and 4.4 to 4.7× from 1200 B, still 0.81
  to 0.86× aws-lc-rs's. Intel's MXCSR-dependent timing is in the model: rind
  loads `0x1FBF` around the x86_64 code that reaches an affected multiply, and
  around every call on 32-bit x86.
- The operating system's random source, which rind trusts through
  `getrandom`, and an attacker who reads the process's memory while it runs.
- A caller's misuse the API permits, such as repeating a nonce it passes.

## Provenance

rind began as a copy of [Graviola](https://github.com/ctz/graviola) and no
longer tracks it. [ALGORITHMS.md's Sources table](ALGORITHMS.md#sources)
names every source of rind's code, Graviola and rind itself among them, and
says what rind takes from each, under which license, and what of it is
formally verified. Each file under `rind/src` names its license in an SPDX
comment, which `admin/scan-license` checks, and [LICENSE](LICENSE) holds
every copied source's text.

The pins, as `admin/audit` renders them from the files that hold them, so
`just check` fails when this table and a pin disagree:

<!-- admin/audit pins: begin -->
| Upstream | Pin | Pinned in | What rind takes at it |
|---|---|---|---|
| aws-lc | `d313cb9ce001` | `admin/import-aws-lc` | copied and ported code |
| aws-lc-verification | `797302470c17` | `admin/import-proof-quotes` | SAW and NSym SHA-512 proof excerpts |
| BoringSSL | `a003590712db` | `admin/import-boringssl` | copied code |
| OpenSSL | `2f4e3a5fec05` | `admin/import-openssl` | copied code |
| HACL\* | `f557259007db` | `admin/import-hacl` | Vale's x86_64 AES-GCM and its proof excerpts |
| pyca/verified-garbage | `7768cb5e9729` | `admin/import-vg` | copied code and the Lean ISA models its proofs rest on |
| mlkem-native | `4d69d6b0358e` | `admin/import-mlkem-native` | aarch64 ML-KEM ciphertext compression, and the HOL Light proofs of it and of x86_64's |
| s2n-bignum | `ff331f43baab` | `thirdparty/s2n-bignum/RIND.md` | assembly and the HOL Light proofs of it |
| aws-lc | `c21d40da4bbe` | `admin/prove-bytes` | the routines aws-lc-verification's SHA-384/512 proofs are about |
| ACVP-Server | `975de31eb83d` | `admin/sync-acvp` | test vectors |
| aws-lc | `d313cb9ce001` | `admin/sync-vectors` | test vectors |
| BoringSSL | `a003590712db` | `admin/sync-vectors` | test vectors |
| Wycheproof | `65ca494727a5` | `admin/sync-vectors` | test vectors |
| CAVP | `0220357e399b` | `admin/sync-vectors` | test vectors |
| CCTV | `b88c4b206254` | `admin/sync-vectors` | test vectors |
| RFC 9180 | `b1f7cb0cdeab` | `admin/sync-vectors` | HPKE test vectors |
| RFC 9380 | `664b13592116` | `admin/sync-vectors` | hash-to-curve test vectors |
| blind-rsa-signatures | `910a4d905ba2` | `admin/sync-vectors` | RFC 9474 test vectors |
| RFC 9497 | `5d7d94c8dc75` | `admin/sync-vectors` | OPRF test vectors |
| RFC 9591 | `127452b93acb` | `admin/sync-vectors` | FROST test vectors |
| RFC 9807 | `78597fc81b79` | `admin/sync-vectors` | OPAQUE test vectors |
| draft-connolly-cfrg-xwing-kem | `984c2f7a93b8` | `admin/sync-vectors` | X-Wing test vectors |
| draft-irtf-cfrg-concrete-hybrid-kems | `e76e1939fb5b` | `admin/sync-vectors` | MLKEM768-P256 and MLKEM1024-P384 test vectors |
| draft-ietf-hpke-pq | `6433c8fce0b8` | `admin/sync-vectors` | ML-KEM and hybrid KEM test vectors |
| cfg-if | 1.0.5 | `Cargo.lock` | a macro for `cfg` blocks |
| curve25519-dalek | 5.1.0 | `Cargo.lock` | X25519, Ed25519, ristretto255, and ECVRF's and FROST's edwards25519 arithmetic on armv7 and the portable backend |
| fiat-crypto | 0.3.0 | `Cargo.lock` | the NIST curves' field arithmetic on armv7 and the portable backend |
| getrandom | 0.4.3 | `Cargo.lock` | the operating system's random source |
| libc | 0.2.191 | `Cargo.lock` | `getauxval`, for armv7's crypto extension bits |
| libcrux-hacl-rs | 0.0.7 | `Cargo.lock` | the runtime of the HACL\* ChaCha20 setup and Poly1305 rind copied |
| libcrux-macros | 0.0.4 | `Cargo.lock` | the loop macro in that ChaCha20 setup |
<!-- admin/audit pins: end -->

Code taken once, with no importer to rerun, carries no machine-readable pin:
Graviola, whose aarch64 ChaCha20 and Poly1305 began as cifra's; aws-lc's
C, which rind ported to Rust by hand; mlkem-native at `d1b2fe78` and mldsa-native at v2.0.0 (`834a90d5`), whose C
rind ported to Rust; libcrux 0.0.10's bitsliced AES and HACL\*'s ChaCha20
rounds; libcrux-poly1305 0.0.8's HACL\* Poly1305; curve25519-dalek 5.0.0's AVX2 backend, ported to intrinsics; and the
twisted Edwards group law from ref-impl-simulation at `b02b07f8`.
The recurring [upstream-updates quest](/quest/m2/upstream-updates.md)
reviews every source for changes since its pin every two weeks, since `cargo deny` sees advisories
only for crates.

How copied code is regenerated and checked:

- `admin/import-aws-lc`, `admin/import-boringssl`, `admin/import-openssl`,
  `admin/import-hacl`, `admin/import-vg`, and `admin/import-mlkem-native`
  fetch their upstream at its `REV` and write its assembly under
  `rind/src/low` as Rust naked functions or `global_asm!`.
- `admin/parse-asm` transliterates s2n-bignum's assembly, from rind's fork
  in `thirdparty/s2n-bignum`, into Rust `asm!`. The fork's
  [RIND.md](thirdparty/s2n-bignum/RIND.md) lists every file that differs
  from upstream at its base.
- `admin/regenerate`, nightly in the `regenerate` workflow, reruns every
  importer and generator at its pin and fails if the result differs from the
  committed code, a committed file is one nothing generates, or the fork
  differs from upstream beyond what RIND.md lists.
- `admin/prove bytes`, in the `prove` workflow, checks that rind's release
  build of each proven routine holds the instructions its proof is about,
  with only the differences `admin/prove-bytes` lists.
- [UPSTREAM.md](UPSTREAM.md) lists every workaround for a bug in a tool or
  dependency rind does not own.

## Checks and their limits

[TESTING.md](TESTING.md) says which checks reach each primitive on each CPU
tier, and `admin/testing`, in `just ci`, fails when an export, test, fuzz
target, or vector file is missing from its tables. What each check
establishes, and what it does not:

- **Vectors**: Wycheproof, NIST's CAVP and ACVP samples, CCTV, the RFCs,
  and aws-lc's and BoringSSL's files, run by `cargo test` on each tier
  [TESTING.md's tier table](TESTING.md#tiers) names. They check only the
  cases published, and each tier only where CI runs it, natively, under
  Intel SDE, or under qemu.
- **Differential tests** against aws-lc-rs, where it has the primitive, and
  against the independent oracle [TESTING.md's primitives
  table](TESTING.md#primitives) names, a Rust implementation that shares no
  code with the path rind runs, on the same tiers. Where rind runs aws-lc's
  own routine, as for RSA's RSAZ exponentiation, aws-lc-rs compares that
  routine with itself, so it checks rind's glue around it, and the oracle
  checks the routine. On aarch64 and x86_64 rind runs its own structured
  copies of aws-lc's ChaCha20-Poly1305, which aws-lc-rs's originals check.
  On x86_64 with VAES, AES-GCM uses rind's copies of BoringSSL's update
  kernels, the AVX2 ones from 256 bytes without AVX-512 and the AVX-512 ones
  from 2 KB with it, with selected Zen 5 lengths starting at 256 bytes.
  aws-lc-rs checks both.
  wasm runs none, since aws-lc does not build
  for it.
- **Fuzz targets**, weekly for twenty minutes each against aws-lc-rs,
  replayed on every tier and against the portable backend. The ECVRF, OPRF,
  and blind RSA targets compare rind with itself, so they find panics and
  hangs, not wrong answers. Coverage does not measure what fuzzing reaches.
  [OSS-Fuzz](/quest/m2/confidence/oss-fuzz.md) is not running yet.
- **ctgrind** (`admin/ctgrind`, weekly, in release and debug builds, armv7's
  included) runs the unit tests under valgrind, failing on a branch or address
  that depends on a marked secret. It sees only the paths the tests take,
  with the secrets they mark; it cannot run AVX-512, VAES, the SHA
  extensions, or ARM's crypto extension and SHA3; and it sees no
  variable-time instruction.
- **`admin/ct-sde` and `admin/ct-qemu`** compare execution traces of the
  code valgrind cannot run under two secrets, so they see only a difference
  between those two.
- **`admin/ct-binsec`** has BINSEC check each `ct_binsec_...` region for
  every value of its secrets at once, on x86_64, aarch64, and the portable
  backend. Its public inputs are fixed, it cannot decode AES-NI, VAES,
  AVX-512, or aarch64's crypto extension and SHA3, it
  does not run on armv7, and its lifter misses a secret branch whose two
  sides are empty.
- **`admin/ct-vartime`**, in the nightly `just ci --all`, scans the release builds of every
  Linux target rind builds for divisions and floating point, against an
  allowlist of public operands. On the x86_64 backend it also fails on a
  multiply whose timing depends on MXCSR that an export reaches on a path
  that has not entered `rind::low::Mcdt`, the mitigation, or has left it; on
  32-bit x86 and the portable backend,
  that every call enters it is unchecked. It takes the integer multiplier to
  run in constant time, and on x86 it refuses `vsha512*`.
- **s2n-bignum's `_SAFE` theorems** prove the routines
  [ALGORITHMS.md](ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists
  constant time for every input, variable-time instructions included, but
  not the Rust that calls them.
- **The Marvin timing test** (`admin/timing`, weekly on GitHub's runners) runs
  the Marvin toolkit against RSA-OAEP decryption. It is statistical, on shared
  hardware, and times nothing else: rind runs no dudect, whose noise on
  shared runners outweighed what the constant-time checks above leave.
- **Proofs**: s2n-bignum's, HACL\*'s, Vale's, fiat-crypto's, and
  aws-lc-verification's published proofs, and rind's own HOL Light and Lean
  proofs in [`proofs/`](proofs/README.md), checked nightly by `admin/prove`.
  [BENCHMARKS.md's verified code](BENCHMARKS.md#verified-code), from
  `benchmarks/verified.toml`, marks the operations whose whole computation a
  proof covers. Lean's proofs are about Charon and Aeneas's translation of
  the Rust and rest on hand models of what the Rust quotes and on
  restatements of the imported proofs as axioms, which
  [the trust base](proofs/README.md#trust-base) lists; libcrux's Rust is
  compiled from HACL\*'s verified C by an unverified step.
- **Zeroing**: `rind/tests/zeroing.rs` drops each value holding a secret and
  fails on any byte left nonzero, and `rind/tests/heap_scratch.rs` fails on a
  freed heap block that differs between two keys, or, for a randomized
  protocol step, that holds one of its secrets. Both see only the value
  itself and the heap blocks it frees.
- **Bounds**: `low::guard_pages` runs each kernel that takes a caller's
  slice against `PROT_NONE` pages, at lengths up to 1100 bytes and, for the
  AEADs, 2000 to 2600, on Unix. It is the only bounds check on the assembly
  valgrind cannot run, since AddressSanitizer, nightly in `sanitizers`, does not
  instrument assembly.
- **Calling convention**: `low::abi` calls every assembly routine through a
  trampoline that fails when a register its ABI preserves, the stack
  pointer, or x86_64's direction flag comes back changed, and
  `admin/prove-bytes clobbers` checks each s2n-bignum block declares what
  its proof says it may change.
- **Miri**, weekly, runs the portable backend's unit tests on x86_64,
  big-endian s390x, and 32-bit i686, failing on undefined behavior. It runs
  no assembly, and skips the slow tests `sh/miri.sh` lists.
- **Sanitizers**, nightly in `sanitizers`: AddressSanitizer and
  ThreadSanitizer run the native backends' tests and rind-fips's module,
  failing on an out-of-bounds or freed access or a data race in Rust code.
- **Coverage** (`admin/coverage`, nightly on x86_64 and aarch64 Linux,
  macOS, the portable backend, and armv7) fails on a published function no
  test runs on any tier, under `cargo test`, `dart test`, and pyrind's tests,
  unless `admin/coverage.allow` says why, and on a file whose uncovered
  regions, branches, or monomorphization gaps rise past
  `admin/coverage.baseline`, which leaves out the regions and branches of
  rind's backends (`rind/src/low/`), as they vary with the runner's CPU;
  fuzzing doesn't count.
- **Adapter fuzz targets**, for rind-rustls, rind-dimpl, and rind-str0m,
  feed a hostile peer's bytes and whole handshakes edited in flight, against
  upstream's aws-lc-rs provider, and rind-openssl's calls its C ABI as
  OpenSSL does, with parameters and buffers of any shape, against rind's own
  API. The other adapters have none.

## Where the checks are thinnest

Built from TESTING.md's tables, ALGORITHMS.md's ✓ marks,
`benchmarks/verified.toml`, and the nightly coverage gate's
`admin/coverage.allow`. Every primitive has a differential test and vectors, but for
random bytes, which have neither, and the constant-time compare, which has
no published vectors. These are the places where a check is weak, and what
still reaches each.

Hand-written arithmetic no proof covers, by where it came from:

- **aws-lc's, BoringSSL's, and OpenSSL's assembly** that rind runs without a
  ✓, such as RSAZ, the exponentiation's
  `bn_power5` and `bn_powerx5`, the AVX2 and SHA512-instruction SHA-2, VAES AES-GCM on macOS, and all of
  armv7's but its NEON GHASH, its NEON AES's `vpaes_set_encrypt_key`,
  `vpaes_encrypt_key_to_bsaes`, `vpaes_encrypt`,
  `vpaes_ctr32_encrypt_blocks`, and bsaes's in-place
  `bsaes_ctr32_encrypt_blocks` from eight blocks on, its
  integer and NEON ChaCha20 (proven correct
  and constant-time for rind's in-place calls), its NEON Poly1305 (proven
  correct and constant-time), its SHA-256 (functional and constant-time
  proofs on every tier), its SHA-384/512 (functional proofs on every tier,
  and a constant-time proof of the integer routine), its AES and GHASH with the
  crypto extension (proven correct and constant-time, its decryption
  shown in Lean to be FIPS 197's equivalent inverse cipher), and BoringSSL's NEON
  X25519. Vectors and fuzzing reach each on its tier; aws-lc-rs, which runs
  that code too, checks only the glue, and the independent oracle checks the
  routine. rind's structured copy of aws-lc's aarch64 ChaCha20-Poly1305 is
  proven correct and constant-time for the Linux build's bytes, which
  `admin/apple-bytes` checks Apple's build holds too, through the trusted
  restatements `seal_aws_lc_spec` and `open_aws_lc_spec`, whose claim that
  the wrappers meet the proofs' `Pre` is the point to read. Its
  copies of aws-lc's x86_64 seal and open are proven constant-time but not
  correct, and aws-lc-rs's originals check them. Its copies of BoringSSL's AVX2
  and AVX-512 AES-GCM update kernels are proven correct and constant-time for
  the Linux build's bytes through the trusted restatements `avx2_update_spec`
  and `avx512_update_spec`, whose claim that `VaesKernel::cipher` passes the
  pointers and length the proofs' `Call` names is the point to read.
- **Graviola's** code under AES, GHASH, SHA-256, HMAC, P-256, P-384,
  ML-KEM, and RSA, wherever ALGORITHMS.md names it. Vectors, differential
  tests independent of it, and fuzzing reach each.
- **rind's own**, which ALGORITHMS.md marks ⚡, such as its parts of P-384 and
  P-521, x86_64 SHA-256, the portable RSA multiplication (its Montgomery
  products on 64-bit limbs too, whose proof is parked until
  quest/m4/verified/rsa-verify-portable-four-product.md), and armv7 Ed25519, whose Lean proof holds only
  on CPUs with NEON, since a CPU without it hashes with aws-lc's unproven
  integer 32-bit ARM SHA-384/512, and so earns no ✓. Vectors, independent differential tests, and fuzzing reach each,
  and each Montgomery routine's unit tests compare it with proven or
  portable arithmetic on edge-case limbs, as
  [TESTING.md](TESTING.md#vector-suites) describes.
- **Ports to Rust**: mlkem-native's and mldsa-native's C, outside their CBMC
  proofs; curve25519-dalek's AVX2 backend, for edwards25519's constant-time
  multiplication on x86_64 without ADX and on Zen 3 (`proofs/` proves the
  port's multi-scalar multiplication, which Ed25519 verification runs there
  and on Coffee Lake U0); and aws-lc's
  constant-time SSE2 AES and integer GHASH. armv7's no-NEON ports of the
  integer AES and GHASH have functional proofs in Lean but still lack a
  constant-time proof.
  `low::generic::mldsa_poly::backend_matches_port` checks the ML-DSA port
  against the AVX2 and Neon routines.
- **curve25519-dalek's serial backend**, ristretto255 and ECVRF's and
  FROST's edwards25519 arithmetic on armv7 and the portable backend, and
  X25519 and Ed25519 on the portable backend; armv7's
  X25519, with BoringSSL's NEON ladder, which rind's HOL Light proof covers,
  earns its ✓. Beneficial AI Foundation's Lean proofs, which `proofs/`
  restates as axioms, cover the functions armv7's X25519 and Ed25519 call,
  and armv7's Ed25519, whose proof covers every armv7 CPU, earns its ✓. Nothing
  checks that the portable backend's 64-bit build is the code those proofs
  are about. On both, ristretto255's differential test compares dalek with
  itself, so beside RFC 9496's and RFC 9497's vectors only the textbook
  reference in `rind/src/test/reference.rs` checks it.
- **x86_64 P-256's mixed addition on macOS**, aws-lc's: rind's HOL Light
  proofs check the Linux build's object, and Apple's text can place the
  routines' helpers at other offsets.

Primitives whose reference is weak: ECVRF, OPRF, VOPRF, blind RSA, SPAKE2+,
FROST, OPAQUE, and HPKE have no aws-lc-rs counterpart, so their differential
tests and fuzz targets compare with other Rust crates, HPKE's fuzz target with
rustls's aws-lc-rs provider: `akd_core` and `vrf-rfc9381` for ECVRF, `voprf`,
`blind-rsa-signatures`, `pakery-spake2plus` for RFC 9383's SPAKE2+ suite only
(Matter's differs in its key schedule, which its vectors check), the Zcash
Foundation's `frost-*`, which share no code with rind on x86_64 and aarch64,
and `opaque-ke`. Where such a crate runs rind's own arithmetic, as `voprf`'s
group operations do on armv7 and the portable backend, only the textbook
reference in `rind/src/test/reference.rs` checks it. The OPAQUE fuzz target
runs rind's client with the identity function in place of Argon2id, as the
shipped suites' 2 GiB makes a call take seconds (`rind::opaque::fuzzing_suite`,
built only under `cfg(fuzzing)`), so its Argon2id is checked by
`high::opaque::tests::matches_opaque_ke`'s small one and the Argon2id row's
own fuzz target.

Constant time is checked by no tool on:

- wasm, whose engine compiles rind again;
- builds for macOS, iOS, Windows, and Android, and any toolchain but CI's:
  every constant-time check runs on CI's Linux builds, so what carries over
  is the assembly those builds share and the proofs about its instructions;
- the paths whose instructions BINSEC cannot decode and no proof covers,
  which ctgrind, `admin/ct-sde`, and `admin/ct-qemu` cover for one or two
  secrets.

Functions no test runs: the nightly `coverage` workflow fails on a
published function that no tier runs, unless `admin/coverage.allow` gives
a reason. It allows the unpublished rind-fips and rind-openssl and rind's
FIPS code, which only rind-fips runs; the decryption keys' wipes that drop
glue never reaches; error arms for failures no test can cause; rind-rustls's
ML-KEM constructor, which only constant evaluation runs, and its error builder
for a rustls without `std`, which no test builds; and the ignored test helpers
`admin/ct-qemu` runs.

## `unsafe`

`unsafe` appears only in `low`, the FIPS build's DRBG handle, rind-aws-lc-rs's
KEM keys, the bindings, rind-openssl, and test code. Every block in `rind`,
rind-dart, and rind-openssl carries a `SAFETY:` comment, which clippy's
`undocumented_unsafe_blocks` lint enforces in CI.
CI's `admin/audit check` fails when `unsafe` (outside comments and literals)
appears in an area the table does not name, or an area it names holds none.
`admin/audit unsafe` prints each area's current count; the table leaves the
counts out, since nearly every change to `low` moves them:

<!-- admin/audit unsafe: begin -->
| Area | What it is | What justifies it |
|---|---|---|
| `rind/src/low/x86_64` | `asm!`, naked functions, and intrinsics | [`rind::doc::inline_assembly_safety`](rind/src/low/inline_assembly_safety.rs), with the calling-convention, bounds, and `admin/prove bytes` checks above |
| `rind/src/low/aarch64` | the same | the same |
| `rind/src/low/arm` | `global_asm!` and the calls into it | the same |
| `rind/src/low/generic` | SSE2 intrinsics in `aes_nohw`, Argon2's memory of blocks set one at a time, `ReuseCache`'s and `WaitOnce`'s one-time initialization, the volatile wipe, the link section that puts SHA-256's constants in ESP-IDF's internal RAM, and MD5's empty `asm!` barrier | each block's `SAFETY:` comment; Miri checks `ReuseCache`, `WaitOnce`, and the wipe |
| `rind/src/low/portable` | volatile writes and reads for the wipe and the constant-time compare, and Xtensa `asm!` in SHA-256 for ESP-IDF | the same |
| other `rind/src/low` files | test harnesses (`abi`, `guard_pages`, `ct_binsec`, `vartime_planted`), the `asm_call!` macro, and `Mcdt`'s MXCSR loads and `cpuid` | test code, but for the macro and `Mcdt`, which `SAFETY:` comments and `admin/ct-vartime` cover |
| `rind/src/mid` | a test's call into aws-lc | test code |
| `rind/src/high/opaque` | a test's read-back of a dropped key's bytes | test code, with its `SAFETY:` comment |
| `rind/src/fips_rng.rs` | the FIPS build's DRBG handle and its test's `fork` | `SAFETY:` comments |
| `rind/src/test.rs` | a test helper | `SAFETY:` comments |
| `rind-aws-lc-rs/src` | `Send` and `Sync` for the KEM keys, bounded as aws-lc-rs bounds them | `SAFETY:` comments, and a compile-time check that what the keys hold is `Send` and `Sync` |
| `rind-signature/src` | a cast that lends rind's public key, inside its key pair, as the `repr(transparent)` wrapper `VerifyingKey`, so `KeypairRef`'s `AsRef` borrows the copy the pair wipes on drop | `SAFETY:` comments, and `rind-signature/tests/it/zeroing.rs` |
| `rind-kem/src` | a cast that lends rind's encapsulation key as its `repr(transparent)` wrapper | `SAFETY:` comment and `rind-kem/tests/it/zeroing.rs` |
| `rind-dart` | the C ABI Dart's FFI calls | `SAFETY:` comments, `dart test`, and ctgrind over its exports |
| `rind-python` | Python's buffer protocol | `SAFETY:` comments |
| `rind-openssl` | the C ABI OpenSSL's core calls, and the `OSSL_PARAM` arrays it passes | `SAFETY:` comments, `fuzz::openssl`, and OpenSSL's own tests with it loaded |
| `rind-fips` | the unpublished FIPS module's C ABI | out of scope until published |
<!-- admin/audit unsafe: end -->

The rest, in each crate's `tests`, the fuzz targets, `admin`, and the
unpublished ACVP, bench, timing, and cpuid crates, is test code or tooling.
