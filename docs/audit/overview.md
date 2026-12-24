# Security review guide

Where an outside security reviewer, or an adopter's security team, starts on
rind: what is in scope, the threat model, where the code came from and at
which pin, what each automated check does and does not establish, and where
the checks are thinnest. Each section is a map: it says what holds and
links the document with the detail.

Report a vulnerability as [SECURITY.md](../../SECURITY.md) says, never in an issue
or pull request. What the formal proofs trust, on one page, is [the TCB & Axiom
Ledger](../../proofs/docs/ledger.md#tcb--axiom-ledger).

## Scope

[SECURITY.md](../../SECURITY.md#what-counts) says which packages are in scope and
what counts as a vulnerability. The code under review:

- The `rind` crate, whose public modules wrap three private layers:
  `low`, the only one that may hold `unsafe`, with one backend per target
  (`x86_64`, `aarch64`, `arm`, or `portable`), then `mid` and `high`, which
  deny `unsafe_code` but for the [`zeroable!` claims](#unsafe). [docs/architecture.md](../architecture.md) describes them, and
  `admin/structure` fails on a reference from a lower layer to a higher one.
- The `rind-<consumer>` adapter crates, each offering exactly the API of the
  provider its upstream ships. Each README lists what rind cannot back, and
  `admin/adapter-api` fails on a public item that differs from upstream's.

[ALGORITHMS.md](../../ALGORITHMS.md) says whose code runs each algorithm on each
CPU tier, and [docs/platforms.md](../platforms.md) which CPU features each tier
needs. A backend requires only what its target enables at compile time, so
rind runs on every CPU its target does, and each other feature only picks a
faster path.

[docs/audit/scope.md](scope.md) scopes a phased third-party audit of this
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

rind's defenses are the rules [AGENTS.md](../../AGENTS.md#required) sets: hostile
input returns an error, never a panic (which Lean proves of the entry points
[Panic freedom](../../proofs/docs/panic-freedom.md#panic-freedom) lists), and its cost is
bounded by design;
secret-dependent code runs in constant time, with the [Argon2id addressing
exception](../../SECURITY.md#what-counts); and a key type wipes its whole
value on drop, with keyed state and heap scratch derived from a private key
([Wiping keys](../../README.md#wiping-keys)). Wiping is a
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
  Apple asks, so no instruction after it runs speculatively without DIT;
  rind sets DIT on other aarch64 cores too, where Arm asks for no barrier.
- A compromised toolchain, build machine, or dependency. `cargo deny`
  checks crates against RustSec's advisories, licenses, and sources, and
  `cargo vet` holds the `rind` crate's dependencies, not its adapters', to an
  audit, a trusted publisher, or an exemption. LLMs wrote rind's own audits.
  An exemption accepts a version without one, as for curve25519-dalek,
  getrandom, libc, and libcrux-hacl-rs.
  See [SECURITY.md](../../SECURITY.md#supply-chain).
- A compiler or flags other than CI's: constant time is checked on the
  builds CI makes for Linux, so a user's own toolchain, a non-Linux target,
  or a wasm engine may emit code no check has seen.
- A CPU whose multiplier takes time by its operands, and an Intel CPU whose
  operating system leaves DOITM unset, as Linux does, both of which
  [docs/platforms.md](../platforms.md) describes. Intel's data-independent list omits
  the `VSHA512` instructions; rind does not run them, and `admin/ct-vartime`
  refuses them. On a Core Ultra 9 275HX (Arrow Lake), SHA-512 takes 2.0 to
  2.2× its former time at 32 and 64 B and 4.4 to 4.7× from 1200 B, still 0.81
  to 0.86× aws-lc-rs's. Intel's MXCSR-dependent timing is in the model: rind
  loads `0x1FBF` around the x86_64 code that reaches an affected multiply, and
  around every call on 32-bit x86.
- The random source rind trusts through `getrandom`: the operating
  system's by default, or the one the application builds getrandom with
  ([Supplying randomness](../../README.md#supplying-randomness)).
- An attacker who reads the process's memory while it runs.
- A caller's misuse the API permits, such as repeating a nonce it passes.

## Provenance

rind began as a copy of [Graviola](https://github.com/ctz/graviola) and no
longer tracks it. [ALGORITHMS.md's Sources section](../../ALGORITHMS.md#sources)
names every source of rind's code, Graviola and rind itself among them, and
says what rind takes from each, under which license, and what of it is
formally verified. Each file under `rind/src` names its license in an SPDX
comment, which `admin/scan-license` checks, and [LICENSE](../../LICENSE) holds
every copied source's text.

The pins, as `admin/audit` renders them from the files that hold them, so
`just check` fails when this table and a pin disagree:

<!-- admin/audit pins: begin -->
| Upstream | Pin | Pinned in | What rind takes at it |
|---|---|---|---|
| aws-lc | `3368c472b359` | `admin/import-aws-lc` | copied and ported code |
| aws-lc-verification | `797302470c17` | `admin/import-proof-quotes` | SAW and NSym SHA-512 proof excerpts |
| Rattle | `3237c1496bb7` | `admin/import-proof-quotes` | Lean definitions of `vpmadd52` and the AES rounds, to compare rind's model with |
| BoringSSL | `a6b31b98e6b8` | `admin/import-boringssl` | copied code |
| BAIF's curve25519-dalek fork | `f6351dfe59cd` | `admin/import-dalek` | Lean translation, specs and proofs |
| OpenSSL | `e6d19b7ea820` | `admin/import-openssl` | copied code |
| HACL\* | `f557259007db` | `admin/import-hacl` | Vale's x86_64 AES-GCM, its proof excerpts, and the AES and CTR specs |
| pyca/verified-garbage | `c692639e134f` | `admin/import-vg` | copied code and the Lean ISA models its proofs rest on |
| sail-arm | `329d5009fe33` | `admin/import-sail` | Armv9.4-A, translated from Arm ASL 2023-03 |
| Sail | `60695b1ea377` | `admin/sail-snapshot` | Lean backend for the AArch64 pilot |
| fiat-crypto | `67316f05d771` | `admin/import-fiat` | the NIST curves' field arithmetic on armv7 and the portable backend |
| mlkem-native | `e03f864b922a` | `admin/import-mlkem-native` | aarch64 ML-KEM ciphertext compression, and the HOL Light proofs of it and of x86_64's |
| s2n-bignum | `aa59eba476b9` | `thirdparty/s2n-bignum/RIND.md` | assembly and the HOL Light proofs of it |
| aws-lc | `c21d40da4bbe` | `admin/prove-bytes` | the routines aws-lc-verification's SHA-384/512 proofs are about |
| ACVP-Server | `c719d09ba78c` | `admin/sync-acvp` | test vectors |
| aws-lc | `aadfbaa4c5d9` | `admin/sync-vectors` | test vectors |
| BoringSSL | `a6b31b98e6b8` | `admin/sync-vectors` | test vectors |
| Wycheproof | `c0cfeee06548` | `admin/sync-vectors` | test vectors |
| CAVP | `0220357e399b` | `admin/sync-vectors` | test vectors |
| CCTV | `b88c4b206254` | `admin/sync-vectors` | test vectors |
| RFC 9180 | `b1f7cb0cdeab` | `admin/sync-vectors` | HPKE test vectors |
| draft-connolly-cfrg-xwing-kem | `984c2f7a93b8` | `admin/sync-vectors` | X-Wing test vectors |
| draft-ietf-hpke-pq | `6433c8fce0b8` | `admin/sync-vectors` | ML-KEM and MLKEM768-X25519 test vectors |
| cfg-if | 1.0.5 | `Cargo.lock` | a macro for `cfg` blocks |
| curve25519-dalek | 5.1.0 | `Cargo.lock` | X25519 and Ed25519 arithmetic on armv7 and the portable backend |
| getrandom | 0.4.4 | `Cargo.lock` | the random source: the operating system's by default |
| libc | 0.2.191 | `Cargo.lock` | `getauxval`, for armv7's crypto extension bits |
| libcrux-hacl-rs | 0.0.7 | `Cargo.lock` | the runtime of the HACL\* ChaCha20 setup and Poly1305 rind copied |
| libcrux-macros | 0.0.4 | `Cargo.lock` | the loop macro in that ChaCha20 setup |
<!-- admin/audit pins: end -->

Code taken once, with no importer to rerun, carries no machine-readable pin:
Graviola, whose aarch64 ChaCha20 and Poly1305 began as cifra's; aws-lc's
C, which rind ported to Rust by hand; mlkem-native at `d1b2fe78` and mldsa-native at v2.0.0 (`834a90d5`), whose C
rind ported to Rust; libcrux 0.0.10's bitsliced AES and HACL\*'s ChaCha20
rounds; libcrux-poly1305 0.0.8's HACL\* Poly1305; and the
twisted Edwards group law from ref-impl-simulation at `b02b07f8`.
The recurring [upstream-updates quest](/quest/m1/upstream-updates.md)
reviews every source for changes since its pin every two weeks, since `cargo deny` sees advisories
only for crates.

How copied code is regenerated and checked:

- `admin/import-aws-lc`, `admin/import-boringssl`, `admin/import-openssl`,
  `admin/import-hacl`, `admin/import-vg`, and `admin/import-mlkem-native`
  fetch their upstream at its `REV` and write its assembly under
  `rind/src/low` as Rust naked functions or `global_asm!`.
- `admin/parse-asm` transliterates s2n-bignum's assembly, from rind's fork
  in `thirdparty/s2n-bignum`, into Rust `asm!`. The fork's
  [RIND.md](../../thirdparty/s2n-bignum/RIND.md) lists every file that differs
  from upstream at its base.
- `admin/regenerate`, nightly in the `regenerate` workflow, reruns every
  importer and generator at its pin and fails if the result differs from the
  committed code, a committed file is one nothing generates, or the fork
  differs from upstream beyond what RIND.md lists.
- `admin/prove bytes`, in the `prove` workflow, checks that rind's release
  build of each proven routine holds the instructions its proof is about,
  with only the differences `admin/prove-bytes` lists. x86_64
  `bignum_mul_p521` runs a rewrite that `admin/prove lean` checks instead.
- [UPSTREAM.md](../../UPSTREAM.md) lists every workaround for a bug in a tool or
  dependency rind does not own.

## Checks and their limits

[TESTING.md](../../TESTING.md) says which checks reach each primitive on each CPU
tier, and `admin/testing`, in `just ci`, fails when an export, test, fuzz
target, or vector file is missing from its tables. What each check
establishes, and what it does not:

- **Vectors**: Wycheproof, NIST's CAVP and ACVP samples, CCTV, the RFCs,
  and aws-lc's and BoringSSL's files, run by `cargo test` on each tier
  [TESTING.md's tier table](../../TESTING.md#tiers) names. They check only the
  cases published, and each tier only where CI runs it, natively, under
  Intel SDE, or under qemu.
- **Differential tests** against aws-lc-rs, where it has the primitive, and
  against the independent oracle [TESTING.md's primitives
  table](../../TESTING.md#primitives) names, a Rust implementation that shares no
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
  replayed on every tier and against the portable backend. Coverage does
  not measure what fuzzing reaches.
  [OSS-Fuzz](/quest/m2/confidence/oss-fuzz.md) is not running yet.
- **Lean spec fuzzing** runs the compiled specs and rind on the same
  generated cases, independently of assembly that rind shares with
  aws-lc-rs. A disagreement can expose a bug in either implementation.
  The weekly job runs the native x86_64 backend and checks results and
  refusal verdicts. See [TESTING.md](../../TESTING.md#lean-spec-fuzzing).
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
- **`admin/ct-vartime`**, in the nightly check, scans the release builds of every
  Linux target rind builds, and `thumbv6m-none-eabi`, for divisions and
  floating point, against an allowlist of public operands; on `thumbv6m`
  it also reads the 64-bit multiply routine, and every conditional branch in
  the ciphers, hashes, and arithmetic, against a list of those on public
  values
  ([TESTING.md](../../TESTING.md#running-the-tools) has each row). On the x86_64 backend it also fails on a
  multiply whose timing depends on MXCSR that an export reaches on a path
  that has not entered `rind::low::Mcdt`, the mitigation, or has left it; on
  32-bit x86 and the portable backend,
  that every call enters it is unchecked. It takes the integer multiplier to
  run in constant time, and on x86 it refuses `vsha512*`.
- **s2n-bignum's `_SAFE` theorems** prove the routines
  [ALGORITHMS.md](../../ALGORITHMS.md#s2n-bignums-constant-time-theorems) lists
  constant time under their hypotheses, except for the `_VARIABLE_TIME`
  rejection samplers, whose theorems prove only memory bounds. The theorems
  do not cover the Rust callers.
- **Post-quantum assembly** on the hot x86_64 and aarch64 tiers has
  constant-time proofs for every assembly routine used by ML-KEM, ML-DSA,
  X-Wing and SHA-3 except those variable-time samplers. Where the `_SAFE`
  theorems are absent or require disjoint
  inputs that rind allows to overlap, verified-garbage's or rind's Lean
  proofs cover the branch and memory-address traces. Inferring constant
  time from the traces requires data-independent instruction timing.
  [TESTING.md](../../TESTING.md#primitives) lists the separate BINSEC checks
  of the Rust wrappers by primitive.
- **The Marvin timing test** (`admin/timing`, weekly on GitHub's runners) runs
  the Marvin toolkit against RSA-OAEP decryption. It is statistical, on shared
  hardware, and times nothing else: rind runs no dudect, whose noise on
  shared runners outweighed what the constant-time checks above leave.
- **Proofs**: s2n-bignum's, HACL\*'s, Vale's, fiat-crypto's, and
  aws-lc-verification's published proofs, and rind's own HOL Light and Lean
  proofs in [`proofs/`](../../proofs/README.md). `admin/prove lean` replays compiled
  declarations in a fresh kernel and checks their transitive axioms. This
  includes [rind's VG registrations](../../proofs/docs/vg.md#verified-garbages-models).
  For each assembly root Lean binds the verified code to the program the
  printer uses for the assembly check. Both the Lean and ArmPilot replays check every
  `bv_decide` LRAT certificate of `Rind` and
  `ArmPilot` with cake_lpr, CakeML's verified checker, against the CNF Lean
  regenerates, so Lean's compiled bit-blaster and CNF generator stay trusted
  but its LRAT checker does not
  ([`bv_decide` certificates](../../proofs/docs/ledger.md#bv_decide-certificates)). A weekly
  workflow has nanoda independently check Rind roots outside the VG registration audits
  and their importers. It has con-leche also check each export that uses only
  standard Lean axioms.
  [docs/benchmarks.md's verified code](../benchmarks.md#verified-code), from
  `benchmarks/verified.toml`, marks the operations whose whole computation a
  proof covers. [Release Rust proofs](../../proofs/docs/release-rust.md#release-rust)
  check the output and branch and address traces of the 32-byte conditional
  copy and ML-KEM message decoding, including its inlined select, on Linux
  x86_64 and aarch64. Coverage ends at the standalone release symbols.
  Copies inlined elsewhere in the crate are outside the proof.
  The proofs use the shared ISA models and check stack and
  callee-saved register restoration. They assume ELF binding, linking,
  and the ABI. The [calibration](../../proofs/docs/release-rust.md#calibration)
  measured 9.94 s wall time and 2,133,672 KiB peak RSS with warm imports
  for 89 lines of programs and 885 lines of Lean proofs. The source proofs use
  Charon and Aeneas's translation of
  the Rust and rest on hand models of what the Rust quotes and on
  restatements of the imported proofs as axioms, many of them generated by
  `admin/hol-axioms`, itself LLM-written and unaudited;
  [the trust base](../../proofs/docs/trust-base.md#trust-base) lists them all. libcrux's Rust is
  compiled from HACL\*'s verified C by an unverified step.
- **Zeroing**: `rind-tests/tests/zeroing.rs` drops each value holding a secret and
  fails on any byte left nonzero, and `rind-tests/tests/heap_scratch.rs` fails on a
  freed heap block that differs between two keys, or, for a randomized
  protocol step, that holds one of its secrets. Both see only the value
  itself and the heap blocks it frees. The [release ELF certificates](../../proofs/docs/release-rust.md#release-drop-glue)
  cover all 68 entries and `rind::KeyPair`'s tag dispatch on Linux x86_64
  and aarch64, each compiled with optimizations, aborting panics and no LTO.
  They rest on `admin/drop-glue`'s own model of each instruction, but for
  [`rind::KeyPair`'s 20 accessors, 66 of the entries and the frees that HPKE's key
  tables point to](../../proofs/docs/release-rust.md#drops-proven-on-audited-isas), which
  are proven on Arm's Sail model and on Kraken. Those proofs take
  `__rust_dealloc`'s contract and a table of the blocks each type may own, read by
  hand from the Rust. Only `rind::hpke::PrivateKey` and `rind::KeyPair` itself still
  rest on the Python model.
  The boxed entries cover the freed block. The others cover the whole value
  and any blocks it frees. `admin/drop-manifest` checks that they name every
  type `zeroing.rs` checks, and `admin/prove vg` runs every entry on the CPU
  and under SDE or qemu-aarch64 and matches each drop to a lifted path.
- **Bounds**: `low::guard_pages` runs each kernel that takes a caller's
  slice against `PROT_NONE` pages, at lengths up to 1100 bytes and, for the
  AEADs, 2000 to 2600, on Unix. It is the only bounds check on the assembly
  valgrind cannot run, since AddressSanitizer, nightly in `sanitizers`, does not
  instrument assembly.
- **Calling convention**: In `abi-check`, `low::abi` calls every assembly routine through a
  trampoline that fails when a register its ABI preserves, the stack
  pointer, or x86_64's direction flag comes back changed, and
  `admin/prove-bytes clobbers` checks each s2n-bignum block declares what
  its proof says it may change.
- **Miri**, weekly, runs the portable backend's unit tests on x86_64,
  big-endian s390x, and 32-bit i686, failing on undefined behavior. It runs
  no assembly, and skips the slow tests `sh/miri.sh` lists.
- **Kani**, daily in `kani` on x86_64 Linux, model-checks the `#[kani::proof]`
  harnesses beside the ASN.1 reader, PKCS#1, PKCS#8, SEC 1, SPKI, the
  RSA, X25519, Ed25519, HPKE, and ECDSA key loaders, ECDSA's
  DER signatures, and the ML-KEM and X-Wing ciphertexts HPKE takes, on the
  portable backend:
  no panic, overflow, or out-of-bounds index on any input up to each
  harness's stated bound, which stops short of the curve and RSA arithmetic.
  Planted bugs check that it catches each kind. Bounded, it supplements the
  Lean `PanicFree` theorems, which stay the requirement, and proves nothing
  past its bounds.
- **Sanitizers**, nightly in `sanitizers`: AddressSanitizer and
  ThreadSanitizer run the native backends' tests,
  failing on an out-of-bounds or freed access or a data race in Rust code.
- **Coverage** (`admin/coverage`, nightly on x86_64 and aarch64 Linux,
  macOS, the portable backend, and armv7) fails on a published function no
  test runs on any tier, under `cargo test`,
  unless `admin/coverage.allow` says why, and on a file whose uncovered
  regions, branches, or monomorphization gaps rise past
  `admin/coverage.baseline`, which leaves out the regions and branches of
  rind's backends (`rind/src/low/`), as they vary with the runner's CPU;
  fuzzing doesn't count.
- **Adapter fuzz targets**, for rind-rustls, rind-dimpl, and rind-str0m,
  feed a hostile peer's bytes and whole handshakes edited in flight, against
  upstream's aws-lc-rs provider. The other adapters have none.

## Where the checks are thinnest

Built from TESTING.md's tables, ALGORITHMS.md's ✓ marks,
`benchmarks/verified.toml`, and the nightly coverage gate's
`admin/coverage.allow`. Every primitive has a differential test and vectors, but for
random bytes, which have neither, and the constant-time compare, which has
no published vectors. These are the places where a check is weak, and what
still reaches each.

Hand-written arithmetic no proof covers, by where it came from:

- **aws-lc's, BoringSSL's, and OpenSSL's assembly** that rind runs without a
  ✓, such as all of armv7's but its NEON GHASH, its NEON AES's `vpaes_set_encrypt_key`,
  `vpaes_set_decrypt_key`, `vpaes_encrypt_key_to_bsaes`,
  `vpaes_decrypt_key_to_bsaes`, `vpaes_encrypt`, `vpaes_decrypt`,
  `vpaes_ctr32_encrypt_blocks`, and bsaes's in-place
  `bsaes_ctr32_encrypt_blocks` and `bsaes_cbc_encrypt` from eight blocks
  on (CBC decryption with remainder 0, 6, or 7 modulo eight and a
  writable IV), its
  integer and NEON ChaCha20 (proven correct
  and constant-time for rind's in-place calls), its NEON Poly1305 (proven
  correct and constant-time), its SHA-256 (functional and constant-time
  proofs on every tier), its SHA-384/512 (functional proofs on every tier,
  and a constant-time proof of the integer routine), its AES and GHASH with the
  crypto extension (proven correct and constant-time, its decryption
  shown in Lean to be FIPS 197's equivalent inverse cipher), and BoringSSL's NEON
  X25519. Vectors and fuzzing reach each on its tier; aws-lc-rs, which runs
  that code too, checks only the glue, and the independent oracle checks the
  routine. For the Linux aarch64 fallback, Aeneas translates the VPAES and
  NEON GHASH wrappers, and [VpaesBinding](../../proofs/Rind/Aarch64/VpaesBinding.lean)
  binds each raw-pointer call to its assembly entry state under the
  `aapcs64_call.vpaes` and `aapcs64_call.ghashneon` axioms, which read runs on
  Arm's Sail model. The vpaes rule, like the seven `aapcs64_call.vg*` rules, covers a
  link whose calls to its helpers use no veneer, which `admin/linked-words` checks of
  rind's own link. CTR takes a
  block count, while CBC and GHASH take byte counts, each below Rust's
  object bound of 2^63 bytes. With the crypto extension, AES's blocks, key
  schedules, CTR and CBC, GHASH, and AES-GCM of short messages are rind's own
  assembly, proven correct and constant-time in Lean. The 21 AES calls are
  generated `AssemblyLinked` entries under `aapcs64_call.aes`. CTR and CBC take
  a count of chunks or blocks, and a key expansion's output is uninitialized on
  entry.
  [GhashPmullBinding](../../proofs/Rind/Aarch64/GhashPmullBinding.lean) binds
  its two calls under `aapcs64_call.ghashpmull`; its update takes a block count.
  [AesGcmShortBinding](../../proofs/Rind/Aarch64/AesGcmShortBinding.lean) binds
  the six one-pass calls under `aapcs64_call.aesgcmshort`; both lengths are in
  bytes, each below 2^61, and the tag returns in x0 and x1.
  Both aarch64 SHA-1 routines are proven correct and constant-time on Arm's Sail
  model for the Linux build's words.
  [Sha1Binding](../../proofs/Rind/Aarch64/Sha1Binding.lean) binds their calls
  under `aapcs64_call.sha1`, each with a count of 64-byte blocks, at least one.
  So are the three SHA-256 block functions, whose generated wrapper axioms take
  a slice below 2^63 bytes, or four below 2^61 for the four-way routine.
  rind's structured copy of aws-lc's aarch64 ChaCha20-Poly1305 is
  proven correct and constant-time for the Linux build's bytes, which
  `admin/apple-bytes` checks Apple's build holds too. Check `Rind/Aarch64/ChaCha20Poly1305Binding.lean`
  and the generated `AssemblyLinked` calls against the Rust entry layout
  and returned bytes. The wrapper theorems apply `aapcs64_call.chacha20poly1305` to
  `seal_sail` and `open_sail`, which lift the proofs to Arm's Sail model,
  within Rust's object bounds. Its
  copies of aws-lc's x86_64 seal and open have functional and constant-time
  proofs for SSE4.1 and AVX2. Compare the four generated `AssemblyLinked` calls and `OnePassBinding`
  with the SysV calls, the in-place slice, the key block and the returned tag. The Linux byte
  check and Apple comparison cover all four bodies. Its copies of BoringSSL's AVX2
  and AVX-512 AES-GCM update kernels are proven correct and constant-time for
  the Linux build's bytes, which `admin/apple-bytes` also checks in Apple's build.
  The trusted restatements `avx2_update_spec` and `avx512_update_spec`
  assume that `VaesKernel::cipher` passes the
  pointers and length the proofs' `Call` names.
- **Graviola's** code under AES, GHASH, SHA-256, HMAC, P-256, P-384,
  ML-KEM, and RSA, wherever ALGORITHMS.md names it. Vectors, differential
  tests independent of it, and fuzzing reach each.
- **rind's own** unverified code includes parts of portable P-384 and
  P-521, and portable RSA multiplication except for its
  Montgomery products on 64-bit limbs and, as the MCU translation runs them,
  on 32-bit limbs. Vectors, independent differential tests, and fuzzing reach each,
  and each Montgomery routine's unit tests compare it with proven or
  portable arithmetic on edge-case limbs, as
  [TESTING.md](../../TESTING.md#vector-suites) describes.
- **Ports to Rust**: mlkem-native's and mldsa-native's C, outside their CBMC
  proofs; and aws-lc's integer GHASH. The bitsliced AES beside it is rind's
  own around aws-lc's S-box circuit. Lean proves both functionally correct on
  x86_64 and armv7, and the AES's keys and block modes on the portable backend,
  but none of it constant-time.
  `low::generic::mldsa_poly::backend_matches_port` checks the ML-DSA port
  against the AVX2 and Neon routines.
- **curve25519-dalek's serial backend**, X25519 and Ed25519 on armv7 and the portable backend.
  rind [vendors and checks](../../proofs/docs/curve25519-dalek.md#curve25519-daleks-proofs)
  Beneficial AI Foundation's Lean proofs for X25519 and Ed25519 on armv7
  and the portable backend. The [portable X-Wing proof](../../proofs/Rind/X86_64/XWingApi.lean)
  uses those X25519 contracts with portable ML-KEM-768, SHAKE256 and SHA3-256
  for key generation, encapsulation and decapsulation. rind compares the translated definitions with
  the crates.io release at both word widths. A HOL Light proof covers
  armv7's NEON ladder.

Primitives whose reference is weak: HPKE has no aws-lc-rs counterpart, so its
differential tests compare with `hpke-rs`, another Rust crate, and its fuzz
target with rustls's aws-lc-rs provider and `hpke-rs`.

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
a reason. It allows the decryption keys' wipes that drop glue never
reaches; error arms for failures no test can cause; and rind-rustls's error
builder for a rustls without `std`, which no test builds.

## `unsafe`

Every `unsafe` block in `rind` carries a `SAFETY:` comment,
which clippy's `undocumented_unsafe_blocks` lint enforces in CI.
CI's `admin/audit check` fails when `unsafe` (outside comments and literals)
appears in an area the table does not name, or an area it names holds none.
`admin/audit unsafe` prints each area's current count; the table leaves the
counts out, since nearly every change to `low` moves them:

<!-- admin/audit unsafe: begin -->
| Area | What it is | What justifies it |
|---|---|---|
| `rind/src/low/x86_64` | `asm!`, naked functions, and intrinsics | [`rind::doc::inline_assembly_safety`](../../rind/src/low/inline_assembly_safety.rs), with the calling-convention, bounds, and `admin/prove bytes` checks above |
| `rind/src/low/aarch64` | the same | the same |
| `rind/src/low/arm` | `global_asm!` and the calls into it | the same |
| `rind/src/low/generic` | Argon2's memory of blocks set one at a time, `ReuseCache`'s and `WaitOnce`'s one-time initialization, the volatile wipe, and MD5's empty `asm!` barrier | each block's `SAFETY:` comment; Miri checks `ReuseCache`, `WaitOnce`, and the wipe |
| `rind/src/low/portable` | volatile writes and reads for the wipe and the constant-time compare | the same |
| other `rind/src/low` files | test harnesses (`abi`, `guard_pages`, `ct_binsec`, `ct_qemu`, `vartime_planted`), the `asm_call!` macro, and `Mcdt`'s MXCSR loads and `cpuid` | test code, but for the macro and `Mcdt`, which `SAFETY:` comments and `admin/ct-vartime` cover |
| `rind/src/mid/chacha20poly1305/test.rs` | a test's read-back of a dropped key's bytes | test code, with its `SAFETY:` comment |
| `rind-aws-lc-rs/src` | `Send` and `Sync` for the KEM keys, bounded as aws-lc-rs bounds them | `SAFETY:` comments, and a compile-time check that what the keys hold is `Send` and `Sync` |
| `zeroable!` in `rind`'s other layers | claims that a type's all-zero bytes are a valid value, which a wipe leaves in it | each claim's `SAFETY:` comment, and `zeroise_value`'s compile-time check of the types it wipes |
<!-- admin/audit unsafe: end -->

The rest, in each crate's `tests`, the fuzz targets, `admin`, and the
unpublished bench, timing, and cpuid crates, is test code or tooling.
