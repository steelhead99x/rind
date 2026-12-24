### The spec tests

From `proofs/`, `lake -d spec build` checks every module under
`Rind/Exec/` with only the Lean toolchain. The server build runs this check
before fetching proof dependencies. Both workspaces compile the same source
files. Keep equivalence proofs requiring Mathlib or Aeneas outside this
directory. The rest of the server still needs the proof workspace.

`admin/spec-tests` tests the transliterations above against what they
transliterate. `admin/prove spec-tests` builds the specs into an executable,
`Rind/SpecTest/Server.lean`'s `spec-server`, and the driver runs each on its
algorithm's published vectors in `thirdparty/vectors/` (CAVP's, Wycheproof's,
CCTV's, aws-lc's, and the RFCs' own), the ACVP vectors in `thirdparty/acvp/`,
and rind-ring's NIST RSA-PSS signing vectors. It also runs on random inputs from a fixed seed
compared with rind's output, and fails on any disagreement. The seed
reproduces every random input but those rind draws itself, having no seeded
API for them (RSA and ML-KEM keys, ML-KEM and X-Wing encapsulations, ML-DSA signatures,
ECDSA nonces, RSA-PSS salts, XChaCha20-Poly1305 nonces, and SLH-DSA keys and
signatures), which the module
documentation of `admin/spec-tests/src/lib.rs` lists. RFC 6979's nonce,
which rind computes only hedged with randomness of its own, is compared
instead with RustCrypto's `rfc6979` on every curve under SHA-256, SHA-384,
and SHA-512, so a P-521 candidate spans two or three HMAC outputs. By default
`admin/prove spec-tests` runs a sample: a vector file
of more than 400 cases runs every k-th, the specs too slow for that fewer (PBKDF2's 4096-iteration vectors, SymCrypt's
ML-KEM, and rind's ML-DSA, as `admin/spec-tests/src/cases.rs` says of each), and a budget of 8 random cases a test from seed 1. The
`prove` workflow's weekly `spec-tests` job samples nothing: it runs every
vector the filters in `cases.rs` admit, and a budget of 64 random cases a
test from the run's own seed, each of the driver's groups of sections on a
runner of its own (`SPEC_TESTS_GROUP`), all against one `spec-server` that
the workflow's `spec-server-build` job links with `admin/prove spec-server`
and hands each row as `SPEC_TESTS_SERVER`. Most filters keep a spec to the domain its
theorems pass it; one is a runtime limit, PBKDF2's vectors past 100,000
iterations (RFC 6070's 2^24), which would take hours. A case may send more than one request, ML-KEM's and ML-DSA's sampled runs
spend a quarter of the budget, SLH-DSA's specs, which hash 1,000 to 2,000 times a
second, run a handful of each set's ACVP vectors, and a few random cases
whatever the budget, as `slhdsa` in `cases.rs` lists, and the specs `NO_RANDOM` in
`admin/spec-tests/src/lib.rs` lists run on no random inputs; the driver's
table prints what each ran.

The separate weekly `model-check` job runs `admin/prove model-check`.
It translates the Rust the models call, links `model-check`, `portable-check`
and `mcu-check`, and runs the same driver with `SPEC_TESTS_GROUP=models`. The
driver starts each executable at its first request, and finds the last two
beside `model-check`: every target's translation names some instances alike, so
no two of x86_64's, Portable's and MCU's link into one. All use
`Rind.SpecTest.Framing` for line and binary requests.

The sections named `-model`, `reuse-cache`, `ct-compare-bytes` and
`ct-compare-16` run rind's hand-modelled Rust.
[Hand models](hand-models.md#run-against-the-compiled-rust) lists what each
covers, and what none does.

The `clmul` section compares the executable PCLMULQDQ model
with a Rust polynomial product. It covers every immediate byte on distinct
lanes, zero and random inputs. `admin/spec-fuzz` drives the same comparison
through the binary server.

The `shuffle` section tests the byte selectors. The `gcm-kernels` section
seals with rind's `Sealer` in two updates, including a split inside a block and
input spanning the 192-block loop, and checks AES-NI and bitsliced seal and open
with a PCLMUL table against the result.

The `argon-block` section compares scalar and SIMD compression with a Rust
implementation of RFC 9106 §3.5. The `mcu` section checks SHA-256 instruction
RAM accessors against Rust slice operations and the Poly1305 word cast against
rind's own, whose file the driver includes. The others use independent Rust
references. GCM calls rind directly. Linking the server translates the imported Rust families.
Running a supplied server needs no translator.

The `core` section tests the standard-library models
the translations call, `Rind/Core.lean`'s, against a Rust oracle in
`admin/spec-tests/src/core_models.rs`, which the release profile builds with
`overflow-checks = true` so that a model's panic must match Rust's, on fixed
and random inputs.
`admin/spec-tests/check-core-models` reads the models from the `.olean` files
the build wrote, so no Lean syntax hides one. Its `coverage` check, which
`admin/prove spec-server` runs, fails unless the oracle registers every
executable model, and exempts by name those with no behaviour to compare
(`NON_EXECUTABLE`), such as type aliases and the `Clone` of
`NonZeroU32Inner`, an alias of `Std.U32`. `admin/prove lean` runs the other,
`placement`, after the build. It keeps every standard-library model in
`Rind.Core`, refusing one in any other hand-written module but the intrinsic
models and the target-local `opaque`s `TARGET_LOCAL` lists. It refuses a
native-endian one (`_ne_bytes`, `to_be`, and the like) anywhere, since the
portable backend runs on targets of either byte order. Neither check reads
names under `Aeneas.Std`, so `placement` does not classify such a
model: one in any hand-written module other than `Rind.Core` is trusted, not
checked, while one in `Rind.Core` still needs an oracle registration to pass
`coverage`.

A spec Lean cannot run fast enough, or at all, runs through an executable
twin in `Rind/SpecTest/`, proven equal to it on the inputs the proofs pass
it:

- `nist.inv`, `nist.add`, and `nist.pow`, which `Classical.choose` and a
  recursion once per unit of the scalar define, through `invC`, `addC`, and
  the double-and-add `powC` on points of the curve, and ECDSA's signing and
  verification over them (`Nist.lean`);
- `edDecode`, a choice, through `decodeC`, RFC 8032's square root, which
  `decodeC_spec` proves picks the point a valid encoding names and refuses
  every encoding that names none (`Ed25519.lean`);
- `rsavp1` and `rsasp1Crt`, which raise before they reduce, by
  square-and-multiply mod `n` and mod each prime, RSASSA-PKCS1-v1_5's and
  RSASSA-PSS's verifications, propositions with existential witnesses,
  decided, PSS's computing MGF1's mask once, and their signings over
  `rsasp1Crt`'s twin. RSAES-OAEP encryption and decryption use the same
  twins in `oaepEncryptC` and `oaepDecryptC` (`Rsa.lean`);
- Vale's `gf128MulLE`, a product of Mathlib polynomials, through
  `Rind/Gf128.lean`'s bitwise multiplication, and GHASH and AES-GCM over it
  (`Gcm.lean`);
- Vale's and FIPS 197's S-boxes, opaque to proofs, which run as tables that
  `sboxFast_eq` and `invSboxFast_eq` prove are the bodies they evaluate;
- SymCrypt's `K_PKE.KeyGen` and `K_PKE.Encrypt`, whose loops update `Â`, a
  function, which Lean's compiler eta-expands so that each read of an entry
  samples the matrix again, through twins that sample it once into a table,
  which `sampleMatrix_eq` proves is the loop's, and ML-KEM's key generation,
  encapsulation, and decapsulation over them (`MlKem.lean`);
- X-Wing's functions, compiled calling SymCrypt's ML-KEM and SHA-3 before
  the permutation's compiled twin, through twins over the ones above
  (`XWing.lean`);
- s2n-bignum's SHA-512 `hashBlocks`, whose transliterated message schedule
  recurses without sharing, through `hashBlocksC`, which reads FIPS 180-4's
  schedule list, which `schedule_getElem` proves holds the same words, and
  keeps s2n-bignum's rounds (`Rind/Exec/S2nSha512Test.lean`, proven in `Rind/SpecTest/S2nSha512.lean`);
- SHA-256, SHA-384, and SHA-512 through compression on arrays of machine
  words. The spec server uses these twins for HMAC, HKDF, PBKDF2, and RSA
  signing and verification. The equalities hold for every message (`Sha2.lean`).

`rfcx25519` runs directly on the RFC 7748, Wycheproof, and ACVP
Curve25519 vectors and against rind on random scalars and coordinates.
The tests exercise both settings of bit 255 of every non-canonical
coordinate in the masked range, small-order inputs, and scalar clamping.
X-Wing's spec tests call the same ladder.

The Ed25519 tests use the executable group operations in
`Rind/SpecTest/Upstream.lean` to exercise hashing, clamping, and encodings.
Those group operations compute `edwards_add` and double-and-add scalar
multiplication, since `edPow`'s transliteration of HOL Light's `group_pow`
adds the point once per unit of the scalar.

Run through a spec proven equal to them rather than themselves:
`Rind/Exec/S2nSha256.lean`'s SHA-256 runs on short messages only, as HOL Light's
message schedule, transliterated, recurses without sharing, while FIPS
180-4's, which it is proven equal to, runs on every vector; `Rind/S2nMlKem.lean`'s specs, which its bridges prove are FIPS
203's NTT, NTT⁻¹, and products, with no executable whole; `Rind/S2nGcm.lean`'s
AES and GHASH and `Rind/S2nGcmAe.lean`'s GCM and key schedules, which their
bridges prove are Vale's; and VG's specs,
which the bridges in `Rind/Vg*.lean` relate to rind's. Not run: `hkeysReqsPub`
and the P-256 and P-384 representation predicates, preconditions on a
routine's state rather than functions of inputs that vectors exercise.
