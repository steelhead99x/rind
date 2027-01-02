# Verified code inventory

The shards in `benchmarks/verified/*.toml` record the code each library runs
that a published formal proof covers, which [docs/benchmarks.md](../../docs/benchmarks.md)
marks with `✓`, `?`, or `◐` by each entry's status. `admin/bench-report render`
reads them and refuses an entry that names no library, operation, or CPU feature
it knows, or one short of a `✓` for no reason that its theorems' evidence or a
note gives.

## Proof marks and foundation rules

The marks hold for every library alike:

| Status | Mark | Meaning |
| --- | :---: | --- |
| `full` | ✓ | End-to-end machine-checked proof covering all the code computing the operation on that host, with zero `sorry`, zero open hypotheses, and every reached Lean axiom allowlisted in `proofs/allowed-axioms.jsonl` and published verbatim on `rind.kixel.me` alongside mechanical trust-base footnotes (`¹–⁶`). |
| `assumed` | ? | A proof with an open/undischarged hypothesis (`open_assumptions`), a historical coverage caveat, or (for external libraries) unaudited assumptions. |
| `partial` | ◐ | A proof of a whole part of the code and not the rest, such as a verified routine under unverified glue, or verified glue over an unverified routine. |

### Axioms and trust-base footnotes

Rind does not require manual maintainer signing for `✓`. Instead, `admin/lean_dependencies.py`
and `admin/bench-report` enforce mechanical gates and disclose the exact trust
base on `rind.kixel.me`:

- `admin/bench-report` refuses any `full` (`✓`) rind entry if any pinned Lean
  theorem reaches an axiom outside `proofs/allowed-axioms.jsonl` or assumes a
  hypothesis that no theorem pinned beside it proves (`open_assumptions`). It
  also refuses an axiom of no known kind, and a statement over a module that
  `admin/lean_foundations.py` does not classify.
- Every reached non-standard Lean axiom is recorded in
  `benchmarks/lean-proofs/shared.json` and rendered verbatim on
  `rind.kixel.me/verified/<id>` and `rind.kixel.me/foundations`.
- Non-upstream trust-base dependencies are tagged mechanically via
  `TRUST_FOOTNOTES` in `admin/lean_foundations.py`: Arm ASL via Sail (`¹`),
  cosimulated x86-64 ISA (`²`), ABI calling-convention axioms (`³`),
  unaudited specifications that Rind maintains (`⁴`), Rind or forked HOL Light
  proofs (`⁵`), and SIMD/Rust hand models, which `models_rust` finds by their
  names and the Rust they quote (`⁶`). A plain `✓` with no
  footnote rests solely on Lean, Mathlib, Aeneas/Charon, and unmodified
  `AUDITED_FOUNDATIONS` ([upstream foundations](../../proofs/docs/trust-base.md#upstream-foundations)).
- `admin/prove lean` checks `benchmarks/lean-proofs/` against kernel replay.
  See [CONTRIBUTING.md](../../CONTRIBUTING.md#benchmark-proof-marks) for the
  rules and refresh procedure.

### End-to-end scope and composites

An entry earns its `✓` when a machine-checked proof shows that all the code
computing the operation gives the specified result for every input, in the
version that library ships, on that architecture and CPU: the cipher and its
mode, the hash over every block with its padding, the whole scalar
multiplication or modular exponentiation, and the glue around them, such as
clamping, byte conversion, and point encoding. Randomness and the message hash a
signature takes (its own row) are left out; a hash inside the scheme, as in
Ed25519, is not, nor is parsing a DER key container (SPKI, PKCS#8, PKCS#1,
SEC 1) or decoding the DER signature a `-der` row verifies.

Pieces smaller than that—such as field arithmetic under unverified point
formulas—and proofs of memory safety, panic freedom, or secret independence
alone earn no mark. Trusting a CPU check's result or a compiler is documented on
`/rigor#foundations` and in [proofs/docs/trust-base.md](../../proofs/docs/trust-base.md).
Where entries of different status cover the same operation on a host, the report
shows the strongest. A composite lists exact operation names in `needs`: its
mark is the weakest of its own and those operations' marks for the same library
on the same host, and a missing component leaves it unmarked.

s2n-bignum's proofs check its own object code and HACL\*'s its C, so code copied
from s2n-bignum or compiled from HACL\* counts, as [ALGORITHMS.md](../../ALGORITHMS.md#sources)
states.

No entry covers Windows, not even one without an `os`. `admin/prove-bytes` reads
rind's object code in Linux ELF builds, `admin/apple-bytes` in Mach-O ones, and
the drop-glue proofs in Linux ELF alone. Nothing compares a PE/COFF build with
the proofs, and its AVX2 SHA-256 and SHA-512 are OpenSSL's Win64 flavor rather
than the one proven.

## Entry schema

Each `[[verified]]` entry accepts:

- `library`: `rind`, `aws-lc-rs`, `ring`, `rustcrypto`, `graviola`, `libcrux`,
  `openssl`, or `verified-garbage`.
- `status` (optional): `full` (default), `assumed`, or `partial`.
- `note`: why the entry falls short of a `✓`, for a partial one or where its
  theorems' evidence (which otherwise writes it) does not say.
- `operations`: report rows from `OPERATIONS` or weekly-only rows, without the
  library; `*` matches any message size.
- `arch` (optional): `x86_64`, `aarch64`, or `portable` (the portable
  backend), unless the code is the same on all. An `arch` of `portable` names
  rind's portable backend (the report's portable tier): it takes no `cpu`, and
  no host's row shows it.
- `cpu` (optional): features the host has, or lacks with a leading `!`, as
  `rind-cpuid` names them; requires `arch`.
- `os` (optional): `linux` or `macos`, where the code differs by OS, or `linux`
  where `admin/apple-bytes` cannot show that the macOS build holds the bytes the
  proof is of. For rind's x86_64 rows it checks the Linux routines against the
  Apple build, including their relocations and the constants they read.
- `since` (optional): the commit on `main` the proven code first ran at; a
  result whose `main` (the newest commit on `main` its timed commit contains)
  does not descend from it gets no `✓`. When the proof changes the code,
  `{ added = "path" }` names the commit that adds a proof file in the same
  squash.
- `proof`: whose proof, of which routines, and any restriction.
- `revision` (optional): the library revision the proof was audited at, as
  `benchmarks/data` records it (such as a git SHA prefix); a host whose data
  records another shows no mark from it.
- `link`: the proof itself.
- `copy`: required when the linked proof is a template for another target. Name
  the module generated by `admin/lean-copies`, or a sorted list of modules when
  the entry covers several copies.
- `theorems`: required for `rind` only, fully qualified Lean roots for this
  claim.
- `id`: required only for Rind and forbidden elsewhere. This permanent coverage
  anchor uses lowercase kebab case (`^[a-z0-9]+(?:-[a-z0-9]+)*$`). Keep it
  when moving or renaming a row or changing its mark. Never renumber or reuse
  an ID, even after removing its row.
- `_order`: private migration order preserving the former monolithic file's
  proof numbers and first-entry tie-breaks; new rows may use an unused integer
  to insert before an existing overlap, or omit it to append by shard order.

## External libraries

- **ring, RustCrypto + dalek, and OpenSSL** have no entries: for ring and
  OpenSSL at most their field arithmetic is verified, under unverified point
  formulas or ladders; Beneficial AI Foundation proves `curve25519-dalek`'s
  serial 32-bit and 64-bit point formulas and ladders, but the benchmarked
  RustCrypto + dalek rows are not proven end to end on the builds and backends
  they run.
- **graviola** has no `✓`. Its X25519 and Ed25519 run only s2n-bignum's verified
  routines, but convert between bytes and limbs in unverified Rust (`◐`).
- **verified-garbage** has no `✓`. Every operation the benchmarks time against
  it, on every CPU tier they dispatch, runs whole routines its Lean proofs show
  compute the operation, but its Rust API around them is unproven (`◐`).

## Rind coverage notes

These notes summarize the main design points behind rind's entries; they are not
exhaustive, and the `benchmarks/verified/*.toml` shards are authoritative for
every operation, architecture, CPU tier, OS, and status mark. Where a note below describes a proof as covering an operation, the
shard entry's `status` gives its actual mark.

- **Hashes, MACs, and KDFs:** SHA-1 and HMAC-SHA1 on aarch64 Linux and
  portable; SHA-256, HMAC-SHA256, and HKDF-SHA256 on aarch64, portable,
  and every x86_64 tier; SHA-512 (plus HMAC and HKDF over SHA-384 and SHA-512
  wherever SHA-512 is covered) on aarch64, portable, and all x86_64 CPUs
  (CPUs with the SHA512 instructions run the proven AVX2 routine when they have
  its whole feature set); SHA3-256 and SHA3-512 via SymCrypt's Lean FIPS 202
  spec and s2n-bignum's Keccak-f theorems; and MD5 on every architecture via
  rind's portable Rust proven against RFC 1321.
- **AES and ChaCha:** AES header protection and AES-GCM on x86_64, aarch64,
  and portable:
  - on x86_64: bitsliced AES and integer GHASH without SSSE3 (functional proofs,
    with no constant-time proof), VPAES and SSSE3 GHASH with leakage contracts,
    and AES-NI/AVX/MOVBE against Vale's specs and theorems;
  - on aarch64: VPAES + NEON GHASH and the crypto extension;
  - on portable (64-bit and 32-bit targets over bitsliced AES and integer
    GHASH, with no constant-time proof): `aes.toml` also registers AES-CTR,
    AES-CBC, and AES key wrap (AES-KW and AES-KWP).
  - ChaCha20 header protection on all three architectures via RFC 8439 (HACL\*
    rounds included). ChaCha20-Poly1305 and XChaCha20-Poly1305 cover x86_64
    (VG's one-pass proofs with AVX-512 IFMA at dispatcher-selected lengths,
    rind's proven copies of aws-lc's routines with SSE4.1, and HACL\* + Graviola
    without SSE4.1) and aarch64 (VG's SVE2/NEON one-pass proofs alongside rind's
    proven copy of aws-lc's NEON routine, checked on macOS by
    `admin/apple-bytes`). `Rind/Mcu/ChaCha20Poly1305Api.lean` proves both AEADs over the
    26-bit Poly1305 on 32-bit targets, where one-shot AEADs run HACL\*'s
    instead, so no portable entry cites it.
- **Elliptic curves:** X25519 and Ed25519 on x86_64, aarch64, and
  portable (Ed25519 over both fiat-crypto limb widths, X25519 over 64-bit limbs
  only); P-256, P-384, and P-521 ECDH and ECDSA on x86_64 and aarch64 only (`nist.toml` has no portable
  entries). On x86_64 with AVX-512 IFMA, X25519 and Ed25519 run VG's whole
  operations (from the VG pin in #1253). A CPU with AVX-IFMA but not AVX-512
  IFMA runs X25519's ladder on VG's routine re-encoded by `admin/avx-ifma`
  (#1597), proven in Lean to meet VG's contract from VG's proof. Ed25519
  verification on x86_64 CPUs with AVX2 and without AVX-512 IFMA uses the
  generic Straus loop over s2n-bignum's proven point routines.
- **Post-quantum (ML-KEM, X-Wing, ML-DSA):** ML-KEM-768's VG routines and
  rind's fallback earn coverage together: a bounded success witnesses
  termination of all nine samples, and if a sample diverges VG reports its bound
  and the fallback diverges without failing or panicking. ML-KEM-512 and
  ML-KEM-1024 encapsulation, and aarch64 `!sha3` ML-KEM-768 and X-Wing
  encapsulation, stay at `?` on results timed before #1740 checked the modulus
  before sampling. Portable ML-KEM keygen, encaps, and decaps (and X-Wing) are
  proven over the portable polynomial routines and sponge. ML-DSA keygen,
  signing, public key loading, and verification on aarch64, every x86_64 CPU,
  and portable are proven against rind's FIPS 204 spec where FIPS 204's
  loops finish—with signing's loop bounded at 65535/ℓ attempts per FIPS 204
  Appendix C and invalid signature length or out-of-range `z` refused before
  sampling; otherwise rind runs forever too.
- **RSA:** `rsa.toml` covers x86_64, aarch64 (every CPU on Linux, and
  CPUs with AES, PMULL, and SHA-256 elsewhere), and portable (RSA-2048 verification and SPKI loading). RSA-2048 verification on x86_64 includes
  loading the PKCS#1 key and is proven on every x86_64 CPU (s2n-bignum's
  Karatsuba products and VG's precompute with BMI2 and ADX, and rind's proven
  Montgomery routines and Rust precompute without them). The `since` commits
  exclude measurements before lazy public-key encoding for verification and
  before the proven signing code landed for signing. PSS includes the SHA-256
  route (except the salt draw for signing). Loading from SPKI is proven on every
  x86_64 CPU. PKCS#8 loading and signing use the benchmark key's two 1024-bit
  primes, whose 16-word Montgomery products are proven on BMI2 and ADX.
- **VG registrations:** rind registers selected VG proofs individually, replays
  them in Lean's kernel, audits their compiled axioms, and generates FFI
  contracts for its spec bridges. Hardware, SDE, and QEMU cosimulation check the
  instruction models.
