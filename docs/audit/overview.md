# Security review guide

Where an outside security reviewer, or an adopter's security team, starts on
rind: what is in scope, the threat model, where the code came from and at
which pin, what each automated check does and does not establish, and where
the checks are thinnest. Each section is a map: it says what holds and
links the document with the detail.

Report a vulnerability as [SECURITY.md](../../SECURITY.md) says, never in an issue
or pull request. See what the formal proofs trust in the [TCB & Axiom
Ledger](https://rind.kixel.me/rigor/ledger) and [Foundations & Axioms](https://rind.kixel.me/foundations).

## Scope

[SECURITY.md](../../SECURITY.md#what-counts) says which packages are in scope and
what counts as a vulnerability. The code under review:

- The `rind` crate, whose public modules wrap three private layers:
  `low`, the only one that may hold `unsafe`, with one backend per target
  (`x86_64`, `aarch64`, or `portable`), then `mid` and `high`, which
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
secret-dependent code runs in constant time; and a key type wipes its whole
value on drop, with keyed state, RSA-OAEP plaintexts, and heap scratch derived
from a private key ([Wiping keys](../../README.md#wiping-keys)). Wiping is a
second layer against an attacker who later reads freed memory, as in a heap
dump; it does not wipe digest contexts, other decrypted messages, or stack
temporaries.

Outside the model:

- Fault injection, such as voltage glitches or Rowhammer. The one
  countermeasure is RSA's: a private-key operation checks its result before
  returning it, as aws-lc does.
- Power, electromagnetic, and acoustic analysis, and physical access.
- Speculative execution beyond what the constant-time rule gives: only
  secret-independent control flow and addresses stand against it. The one
  speculation barrier rind adds follows setting DIT, so no instruction after
  it runs speculatively without DIT. Apple asks for one, so Apple cores run
  it as `sb`, under Linux and Android too. Linux and Android fail closed when
  `MIDR_EL1` cannot identify a non-Apple core (`0x00` or no `HWCAP_CPUID`),
  using `dsb nsh; isb sy` where `sb` is unavailable. Identified non-Apple
  aarch64 cores skip the barrier, while rind still sets DIT where Arm asks.
- A compromised toolchain, build machine, or dependency. `cargo deny`
  checks crates against RustSec's advisories, licenses, and sources, and
  `cargo vet` holds the `rind` crate's dependencies, not its adapters', to an
  audit, a trusted publisher, or an exemption. LLMs wrote rind's own audits.
  An exemption accepts a version without one, as for getrandom and libc.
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
| aws-lc | `99ba05918ab9` | `admin/import-aws-lc` | copied and ported code |
| aws-lc-verification | `797302470c17` | `admin/import-proof-quotes` | SAW and NSym SHA-512 proof excerpts |
| BoringSSL | `f24cd3cd5e22` | `admin/import-boringssl` | copied code |
| OpenSSL | `e6d19b7ea820` | `admin/import-openssl` | copied code |
| HACL\* | `f557259007db` | `admin/import-hacl` | Vale's x86_64 AES-GCM, its proof excerpts, and the AES and CTR specs |
| pyca/verified-garbage | `c692639e134f` | `admin/import-vg` | copied code and the Lean ISA models its proofs rest on |
| sail-arm | `329d5009fe33` | `admin/import-sail` | Armv9.4-A, translated from Arm ASL 2023-03 |
| Sail | `60695b1ea377` | `admin/sail-snapshot` | Lean backend for the AArch64 pilot |
| fiat-crypto | `67316f05d771` | `admin/import-fiat` | the NIST curves' and Curve25519's field and scalar arithmetic on the portable backend |
| mlkem-native | `7665bc06b6a3` | `admin/import-mlkem-native` | aarch64 ML-KEM ciphertext compression, and the HOL Light proofs of it and of x86_64's |
| s2n-bignum | `8426974d94b1` | `thirdparty/s2n-bignum/RIND.md` | assembly and the HOL Light proofs of it |
| aws-lc | `c21d40da4bbe` | `admin/prove-bytes` | the routines aws-lc-verification's SHA-384/512 proofs are about |
| ACVP-Server | `3adf0837732e` | `admin/sync-acvp` | test vectors |
| aws-lc | `99ba05918ab9` | `admin/sync-vectors` | test vectors |
| BoringSSL | `f24cd3cd5e22` | `admin/sync-vectors` | test vectors |
| Wycheproof | `cb2308fa39a7` | `admin/sync-vectors` | test vectors |
| CAVP | `0220357e399b` | `admin/sync-vectors` | test vectors |
| CCTV | `b88c4b206254` | `admin/sync-vectors` | test vectors |
| ring | `2723abbca9e8` | `admin/sync-vectors` | RSA-PSS test vectors and fuzzing seeds |
| aws-lc-rs | `e322e42f8a70` | `admin/sync-vectors` | rind-aws-lc-rs's test keys |
| RFC 9180 | `b1f7cb0cdeab` | `admin/sync-vectors` | HPKE test vectors |
| draft-connolly-cfrg-xwing-kem | `984c2f7a93b8` | `admin/sync-vectors` | X-Wing test vectors |
| draft-ietf-hpke-pq | `6433c8fce0b8` | `admin/sync-vectors` | ML-KEM and MLKEM768-X25519 test vectors |
| getrandom | 0.4.4 | `Cargo.lock` | the random source: the operating system's by default |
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
  with only the differences `admin/prove-bytes` lists.
- [UPSTREAM.md](../../UPSTREAM.md) lists every workaround for a bug in a tool or
  dependency rind does not own.

## From source to a ✓

A [benchmark ✓](../benchmarks.md#verified-code) covers the operation on the
indicated platform. Rectangles show machine checks and rounded boxes show
trusted inputs. The assembly checks apply only to routines the operation uses.

```mermaid
flowchart TD
    rust[Rust source] --> translation["Regenerate the Lean translation with admin/prove lean"]
    tools(["Charon and Aeneas"]) --> translation
    rust --> build[Linux release build]
    asm[Assembly source] --> build
    compiler(["Compiler, assembler and linker outside the checked bytes"]) --> build
    build --> bytes["Compare ELF bytes with the proof program via admin/prove-bytes"]
    bytes --> apple["Compare Mach-O with ELF via admin/apple-bytes"]
    bytes --> audit
    translation --> kernel["Replay theorems in the Lean kernel"]
    hol["HOL Light proofs (Rind's and forked ones replayed in CI, upstream's not rerun)"] --> restate(["HOL theorems restated as Lean axioms and call bindings"])
    restate --> kernel
    kernel --> audit["Check theorem dependencies, allowlist and open hypotheses in admin/bench-report"]
    upstream(["Audited upstream foundations + footnotes ¹–⁶"]) --> audit
    axioms(["Allowlisted Lean axioms in proofs/allowed-axioms.jsonl"]) --> audit
    audit --> mark["✓ / ✓¹–⁶"]
    apple -->|macOS coverage| mark
    build -. separate zeroing proof .-> drop["Check release ELF drop glue in admin/prove lean"]
```

- [Upstream foundations](../../proofs/docs/trust-base.md#upstream-foundations)
  lists each foundation's pin and the file that records it. `admin/lean_foundations.py`
  defines the mechanical trust-base footnotes (`¹–⁶`), and every reached Lean
  axiom is published verbatim on [Foundations & Axioms](https://rind.kixel.me/foundations).
- Source proofs trust rustc to compile the translated Rust correctly.
  [Release Rust proofs](../../proofs/docs/release-rust.md#release-rust) check
  selected compiled routines directly. The weekly rechecks and drop-glue
  proofs are separate from the functional verdict.
- Windows PE/COFF objects have no byte check or drop-glue proof, and no mark
  covers them. A Linux-only mark does not extend to macOS.

## Checks and their limits

See [Running the tools](../../CONTRIBUTING.md#running-the-tools) for local commands.

- **Vectors**: Wycheproof, NIST's CAVP and ACVP samples, CCTV, the RFCs,
  and aws-lc's and BoringSSL's files, run on the tiers in
  [build.yml](../../.github/workflows/build.yml) and the SDE tiers in
  [x86-cpu.yml](../../.github/workflows/x86-cpu.yml). They check only the
  cases published, and each tier only where CI runs it, natively or under
  Intel SDE.
- **Differential tests** against aws-lc-rs, where it has the primitive, and
  against an independent Rust implementation that shares no
  code with the path rind runs, on the same tiers. Where rind runs aws-lc's
  own routine, as for RSA's RSAZ exponentiation, aws-lc-rs compares that
  routine with itself, so it checks rind's glue around it, and the oracle
  checks the routine. On aarch64 and x86_64 rind runs its own structured
  copies of aws-lc's ChaCha20-Poly1305, which aws-lc-rs's originals check.
  On x86_64 with VAES, AES-GCM uses rind's copies of BoringSSL's update
  kernels, the AVX2 ones from 256 bytes without AVX-512 and the AVX-512 ones
  from 2 KB with it, or from 256 bytes on Zen 5.
  aws-lc-rs checks both.
  wasm runs none, since aws-lc does not build
  for it.
- **Fuzz targets**, weekly for twenty minutes per parser or protocol target
  and twenty minutes shared by the primitives in `symmetric_kdf`, against
  aws-lc and independent Rust implementations where available. Every CPU tier
  replays the native corpus. The portable backend also replays its own corpus
  and fuzzes `kx`, `sign`, `verify`, `kem` and `symmetric_kdf` for three minutes each.
  The weekly suite also replays the portable backend with 32-bit limbs, covering
  the `limb32` curves while they remain outside the Lean proof target set
  ([#3140](https://github.com/kixel-ai/rind/issues/3140)).
  [OSS-Fuzz](https://github.com/google/oss-fuzz/pull/16607) is not running yet.
- **ctgrind** (`admin/ctgrind`, in release builds, nightly on x86_64 and aarch64
  Linux, and weekly on their denied CPU tiers and the other targets) runs the
  unit tests under valgrind, failing on
  a branch or address that depends on a marked secret. It sees only the paths
  the tests take, with the secrets they mark; it cannot run AVX-512, VAES, the
  SHA extensions, or ARM's crypto extension and SHA3; and it sees no
  variable-time instruction.
- **`admin/ct-sde` and `admin/ct-qemu`** compare execution traces of the
  code valgrind cannot run, and of the portable backend on i686, under two
  secrets, so they see only a difference between those two, in the calls their
  tests mark.
- **`admin/ct-binsec`** has BINSEC check each `ct_binsec_...` region for
  every value of its secrets at once, nightly on x86_64 and aarch64, and weekly
  on the portable backend. No pull request runs it. Its public inputs are
  fixed, it cannot decode AES-NI, VAES, AVX-512, or aarch64's crypto extension
  and SHA3, and its lifter misses a secret branch whose two
  sides are empty. Under `#[cfg(all(test, not(rind_ctgrind)))]`,
  `rind/src/low/{x86_64,aarch64}/mldsa.rs`'s `rej_eta!` macro also declassifies
  `buf` via `into_public(*buf)`, leaving `mldsa_rej_uniform_eta{2,4}_vartime`
  checked by ctgrind's `Public!` marks rather than BINSEC.
- **`admin/win64-stack`**, for a change to the x86_64 assembly, disassembles
  the release build for Windows, which has no red zone, and fails on an access
  below the stack pointer or a fixed frame that skips a guard page. It cannot
  judge an indexed address or one through another register.
- **`admin/ct-vartime`**, in the nightly check, scans the release builds of every
  Linux target rind builds, and `thumbv6m-none-eabi`, for divisions and
  floating point, against an allowlist of public operands; on `thumbv6m`
  it also reads the 64-bit multiply routine, and every conditional branch in
  the ciphers, hashes, and arithmetic, against a list of those on public
  values (see [the scan rules](../../admin/ct-vartime.toml)). On the x86_64 backend it also fails on a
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
  `admin/ct-binsec --check` checks the wrapper contracts.
  `admin/check-vg-traces` checks trace coverage and SDE shard assignments.
- **The constant-time manifest** (`COVERED` in `admin/constant_time.py`), on
  every pull request that changes rind, names the check of each item `rind`
  exports and each module of `rind/src/{high,aead}`, or that it takes no
  secret. A new one with no entry fails, and so does a deleted harness. It
  shows that a check exists, not that it reaches every path: a new path in a
  listed primitive still needs review.
- **The Marvin timing test** (`admin/timing`, by hand on a quiet host) runs
  the Marvin toolkit against RSA-OAEP decryption. It is statistical and times
  nothing else: rind schedules no dudect, whose noise on
  shared runners outweighed what the constant-time checks above leave.
  `admin/timing dudect` runs it by hand, on dedicated cores.

  It has run once: the contributor
  [steelhead99x](https://github.com/steelhead99x) timed rind at
  [`2fdf3054`](https://github.com/kixel-ai/rind/commit/2fdf30546bc4b43d18f0d424c6d8843e0b93ecdb),
  with this test added, on 2026-12-24, on their own AMD Ryzen AI 9 HX 470 under
  Linux 6.12. We have not repeated it. It used one Zen 5 core and one Zen 5c
  core, each reserved with its SMT sibling idle. No case and no control crossed dudect's threshold of 4.5,
  and the planted leak was found every time. A clean result on this one CPU
  guarantees nothing for any other, or for code changed since, as the portable
  X25519 and Ed25519 have: those cells timed curve25519-dalek, not the
  fiat-crypto arithmetic that replaced it. Each cell gives
  |t| in the case's two runs, then the highest |t| of its four A/A controls,
  where both classes are the same secret:

  | Case | Zen 5, x86_64 | Zen 5c, x86_64 | Zen 5, portable | Zen 5c, portable |
  |---|---|---|---|---|
  | `aes-128-gcm/seal-1347` | 2.30, 0.98 (2.01) | 1.18, 2.12 (2.50) | 1.93, 1.72 (2.29) | 2.76, 1.08 (2.59) |
  | `aes-128-gcm/open-1347` | 1.87, 2.79 (1.86) | 1.73, 1.60 (2.18) | 2.29, 3.83 (1.95) | 1.71, 1.60 (2.16) |
  | `aes-128-gcm/seal-9216` | 2.11, 3.03 (2.16) | 1.45, 1.58 (1.87) | 2.74, 1.68 (2.18) | 1.43, 2.59 (2.61) |
  | `aes-128-gcm/open-9216` | 2.04, 1.82 (2.09) | 1.97, 2.73 (2.27) | 2.28, 2.25 (3.40) | 1.51, 2.52 (2.09) |
  | `aes-256-gcm/seal-1347` | 1.57, 1.77 (1.76) | 2.68, 1.07 (1.40) | 1.77, 1.45 (2.34) | 1.89, 2.80 (2.47) |
  | `aes-256-gcm/open-1347` | 1.07, 1.05 (2.75) | 1.71, 2.21 (2.54) | 1.57, 1.78 (2.34) | 3.09, 1.56 (3.33) |
  | `aes-256-gcm/seal-9216` | 1.74, 2.44 (2.48) | 1.85, 1.59 (3.13) | 1.73, 1.44 (2.52) | 2.23, 2.00 (2.24) |
  | `aes-256-gcm/open-9216` | 1.23, 2.31 (2.26) | 1.32, 2.07 (2.61) | 1.43, 2.05 (3.13) | 4.18, 1.63 (2.13) |
  | `chacha20-poly1305/open-1347` | 2.44, 1.67 (1.89) | 2.93, 1.22 (2.90) | 1.89, 2.17 (2.05) | 2.22, 2.78 (2.14) |
  | `x25519/agree` | 1.50, 1.69 (2.75) | 3.26, 2.93 (2.83) | 2.02, 1.50 (2.48) | 1.50, 2.62 (2.70) |
  | `ed25519/sign` | 2.25, 1.84 (3.33) | 1.81, 1.88 (2.35) | 2.75, 1.62 (2.54) | 1.53, 2.08 (2.78) |
  | `rsa-2048/sign` | 2.19, 1.24 (2.66) | 2.82, 2.07 (2.92) | 2.79, 1.98 (2.77) | 1.99, 1.00 (2.28) |
  | `ml-kem-768/decapsulate-ciphertext` | 2.41, 1.75 (2.82) | 2.52, 1.60 (3.14) | 3.06, 1.98 (2.12) | 3.39, 1.54 (3.00) |
  | `ml-kem-768/decapsulate-z` | 1.77, 2.37 (2.16) | 3.46, 1.53 (2.95) | 1.51, 1.41 (2.30) | 2.19, 1.96 (2.36) |

  The x86_64 columns take the VAES and IFMA paths that
  `rind-timing/src/cases.rs` names, but for the 9216-byte rows, which timed
  verified-garbage's AES-GCM on x86_64, since removed. They also ran Marvin's RSA-OAEP test at
  2048, 3072 and 4096 bits on the same two cores. It reported no side channel:
  its lowest Friedman p-value was 0.024, and it reports one below 0.00001. That
  test is coarse here, with 95% intervals on the mean difference as wide as
  ±0.24 µs.
- **Proofs**: s2n-bignum's, HACL\*'s, Vale's, fiat-crypto's, and
  aws-lc-verification's published proofs, and rind's own HOL Light and Lean
  proofs in [`proofs/`](../../proofs/README.md). `admin/prove lean` replays compiled
  declarations in a fresh kernel and checks their transitive axioms. This
  includes [rind's VG registrations](../../proofs/docs/vg.md#verified-garbages-models).
  On x86_64, P-256 agreement uses s2n-bignum for scalar multiplication.
  VG still provides P-256 public key derivation and ECDSA verification on
  supported CPUs. For each assembly root Lean binds the verified code to the program the
  printer uses for the assembly check. Both the Lean and ArmPilot replays check every
  `bv_decide` LRAT certificate of `Rind` and
  `ArmPilot` with cake_lpr, CakeML's verified checker, against the CNF Lean
  regenerates from a formula the kernel confirms is the axiom's, so Lean's
  compiled bit-blaster and CNF generator stay trusted but its LRAT checker does
  not
  ([`bv_decide` certificates](../../proofs/docs/ledger.md#bv_decide-certificates)).
  A formula that passes is plain data, so it is no assumption of the theorems
  whose proofs use it. [docs/benchmarks.md's verified code](../benchmarks.md#verified-code), from
  `benchmarks/verified/`, marks the operations whose whole computation a
  proof covers. [Release Rust proofs](../../proofs/docs/release-rust.md#release-rust)
  check the output and branch and address traces of the 32-byte conditional
  copy and ML-KEM message decoding, including its inlined select, on Linux
  x86_64 and aarch64. Coverage ends at the standalone release symbols.
  Copies inlined elsewhere in the crate are outside the proof.
  The proofs use the shared ISA models and check stack and
  callee-saved register restoration. They assume ELF binding, linking,
  and the ABI. The source proofs use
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
  cover every entry in `admin/drop-glue.rs` on Linux x86_64
  and aarch64, each compiled with optimizations, aborting panics and no LTO.
  They are [proven from the release machine code](../../proofs/docs/release-rust.md#drops-proven-from-machine-code)
  on the `ArmPilot` model and on Kraken, along with `rind::KeyPair`'s variant accessors and the
  frees that HPKE's key tables point to. The proofs take `__rust_dealloc`'s and
  `detect_once`'s contracts and tables of the blocks each type may own, read by
  hand from the Rust. `admin/drop-glue`, which reads the machine code from the ELF
  and decodes none of it, is trusted.
  The boxed entries cover the freed block. The others cover the whole value
  and any blocks it frees. `admin/drop-manifest --fix` generates the entries
  from the zeroize registry, key pair variants and zeroing tests. The default
  `--check` mode compares the committed file with that output.
  `admin/prove vg` runs every entry on the CPU
  and under SDE or qemu-aarch64 and matches each drop to a certified path.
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
- **Miri** runs the portable backend's unit tests weekly on x86_64,
  big-endian s390x, and 32-bit i686. On x86_64 it also runs the `OnceBox`
  tests in `rind-aws-lc-rs`. Miri fails on undefined behavior, runs no
  assembly, and skips the slow tests `sh/miri.sh` lists.
- **Sanitizers**, nightly in `sanitizers`: AddressSanitizer and
  ThreadSanitizer run the native backends' tests,
  failing on an out-of-bounds or freed access or a data race in Rust code.
- **Adapter fuzz targets**, for rind-rustls, rind-dimpl, and rind-str0m,
  feed a hostile peer's bytes and whole handshakes edited in flight, against
  upstream's aws-lc-rs provider. The other adapters have none.

## Where the checks are thinnest

Built from ALGORITHMS.md's [Sources](../../ALGORITHMS.md#sources) and
`benchmarks/verified/`. Every primitive has a differential test and vectors, but for
random bytes, which have neither, and the constant-time compare, which has
no published vectors. These are the places where a check is weak, and what
still reaches each.

Hand-written arithmetic that no proof covers, or only in part, by where it came
from:

- **aws-lc's, BoringSSL's, and OpenSSL's assembly**, imported or in rind's
  structured copies. [ALGORITHMS.md](../../ALGORITHMS.md) marks each path that
  runs it, and `benchmarks/verified/` says what each proof covers and
  assumes. Vectors and fuzzing reach each on its tier; aws-lc-rs, which runs
  aws-lc's code too, checks only the glue, and the independent oracle checks
  the routine. [The audit's scope](scope.md#where-phase-1-should-spend-its-time)
  says how to check the calls into the proven routines.
- **Graviola's** code under AES, GHASH, SHA-256, HMAC, P-256, P-384,
  ML-KEM, and RSA, wherever ALGORITHMS.md names it. Vectors, differential
  tests independent of it, and fuzzing reach each.
- **rind's own** unverified code includes parts of portable P-384 and
  P-521, all of its P-256, P-384, and P-521 on 32-bit limbs
  (`low::generic::limb32`) but fiat-crypto's field arithmetic, and portable RSA multiplication except for its
  Montgomery products on 64-bit limbs and, as the MCU translation runs them,
  on 32-bit limbs. Vectors and independent differential tests reach each, fuzzing
  reaches each, with the 32-bit limbs covered by corpus replay only, and each Montgomery routine's unit tests compare it with proven or
  portable arithmetic on edge-case limbs.
- **Ports to Rust**: mlkem-native's and mldsa-native's C, outside their CBMC
  proofs; and aws-lc's integer GHASH. The bitsliced AES beside it is rind's
  own around aws-lc's S-box circuit. Lean proves both functionally correct on
  x86_64, and the AES's keys and block modes on the portable backend,
  but none of it constant-time.
  `low::generic::mldsa_poly::backend_matches_port` checks the ML-DSA port
  against the AVX2 and Neon routines.
- **rind's Curve25519 over fiat-crypto's arithmetic**, X25519 and Ed25519 on the
  portable backend: the Edwards comb, half-size double-scalar multiplication, Montgomery ladder,
  decompression and scalar reduction. Lean proves them, from the APIs down,
  over fiat-crypto's Coq synthesis lemmas, restated as axioms: Ed25519 at both limb widths, X25519
  on 64-bit limbs only. The
  [portable X-Wing proof](../../proofs/Rind/X86_64/XWingApi.lean) uses the X25519 theorems with
  portable ML-KEM-768, SHAKE256 and SHA3-256 for key generation, encapsulation and
  decapsulation.

Primitives whose reference is weak: HPKE has no aws-lc-rs counterpart, so its
differential tests compare with `hpke-rs`, another Rust crate, and its fuzz
target with rustls's aws-lc-rs provider and `hpke-rs`.

Constant time is checked by no tool on:

- wasm, whose engine compiles rind again;
- builds for macOS, iOS, Windows, and Android, and any toolchain but CI's:
  every constant-time check runs on CI's Linux builds, so what carries over
  is the assembly those builds share and the proofs about its instructions.
  Windows x86_64 does not share the AVX2 SHA-256 and SHA-512: OpenSSL's Win64
  flavor has the ELF one's rounds, but its own prologue, epilogue, and stack
  handling;
- the paths whose instructions BINSEC cannot decode and no proof covers,
  which ctgrind, `admin/ct-sde`, and `admin/ct-qemu` cover for one or two
  secrets.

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
| `rind/src/low/generic` | `ReuseCache`'s and `WaitOnce`'s one-time initialization, the volatile wipe, and MD5's empty `asm!` barrier | each block's `SAFETY:` comment; Miri checks `ReuseCache`, `WaitOnce`, and the wipe, and `admin/loom` every order two threads can take through `ReuseCache` |
| `rind/src/low/portable` | volatile writes for the wipe | the same |
| other `rind/src/low` files | test harnesses (`abi`, `guard_pages`, `ct_binsec`, `ct_qemu`, `ctgrind`, `vartime_planted`), the `asm_call!` macro, and `Mcdt`'s MXCSR loads and `cpuid` | test code, but for the macro and `Mcdt`, which `SAFETY:` comments and `admin/ct-vartime` cover |
| `rind/src/mid/aes.rs` | the AES-CTR stream cursor's `Zeroable` state claim | its `SAFETY:` comment and the compile-time check in `zeroise_value` |
| `rind/src/mid/chacha20poly1305/test.rs` | a test's read-back of a dropped key's bytes | test code, with its `SAFETY:` comment |
| `rind-aws-lc-rs/src` | `Send` and `Sync` for the KEM keys, bounded as aws-lc-rs bounds them, and `OnceBox`'s one-time initialization | `SAFETY:` comments, and a compile-time check that what the keys hold is `Send` and `Sync`; Miri checks `OnceBox` |
| `zeroable!` in `rind`'s other layers | claims that a type's all-zero bytes are a valid value, which a wipe leaves in it | each claim's `SAFETY:` comment, and `zeroise_value`'s compile-time check of the types it wipes |
<!-- admin/audit unsafe: end -->

The rest, in each crate's `tests`, the fuzz targets, `admin`, and the
unpublished bench, timing, and cpuid crates, is test code or tooling.
