# ML-KEM

ML-KEM's polynomial arithmetic, against FIPS 203 as SymCrypt's Lean spec
(`Rind/SymCrypt/MlKem.lean`, MIT) states it, and of rind's Rust the coding
below it and, on portable, armv7, aarch64 and x86_64 with AVX2 or without, the construction
above it for ML-KEM-512, ML-KEM-768, and ML-KEM-1024: the matrix sampling,
K-PKE, the key encapsulation, the decapsulation key parsing, and the API, with
ML-KEM-1024's eight-way matrix sampling on x86_64 with AVX-512 VBMI and VBMI2:

- `NTT_get`, `NTTInv_get` (`Rind/MlKem.lean`): Algorithms 9 and 10 compute
  the residues FIPS 203's Equations (4.12) and (4.13) define, and back;
- `forwardNtt_eq`, `inverseNtt_eq`, `mulcache_eq`, `basemul2Even_eq`,
  `basemul2Odd_eq` and their rank-3 and rank-4 kin, and `tomont3329_eq`
  (`Rind/S2nMlKem.lean`): the specs
  s2n-bignum's aarch64 ML-KEM routines' theorems state are FIPS 203's `NTT`,
  its `NTTInv` times 2^16, and its `MultiplyNTTs` times 2^-16;
- `avx2ForwardNtt_eq`, `avx2InverseNtt_eq`, `avx2Mulcache_eq`, and
  `pmulaccred0K3_eq` and its siblings: the same for the x86_64 routines, which
  keep FIPS 203's coefficients in the AVX2 order.

`admin/prove` translates ML-KEM in a pass of its own on each target, into
`Rind/<Arch>/MlKem/{Types,Funs}.lean`, in the namespace `rind.<arch>.mlkem`
under the target's, so an edit to it rebuilds only the proofs below, which
`open` that namespace, and not every proof of the target. That pass leaves
the rest of rind opaque, and reaches the target's translation for it, as the
HKDF and PBKDF2 pass does. It translates the error types, whose constructors it
builds, too. `admin/prove` drops the shared declarations after checking
that they match without doc comments and the proved slice inequality default.
`Rind/<Arch>/MlKem/FunsExternal.lean` gives SHAKE's padding byte, which the
target reads as a value, as the computation this pass calls.
On x86_64 and aarch64, `MlKem/AssemblyExternal.lean` keeps the opaque
polynomial routines beside the translated family types they use. The portable
family translates those operations directly. armv7 runs the portable backend's
ML-KEM Rust over its own Keccak-f, so `admin/prove` translates the same family
for armv7 and writes `Rind/Armv7/`'s boundary, routines, layout, and dispatch
proofs, and its entry guards' `Runs` (`Entry.lean`), from portable's by renaming
the target. Its copies of the shared proofs keep x86_64's SHA-3 dispatch
hypotheses (`RunsSha3`, with armv7's NEON check) and add the 32-bit length bound
armv7's constant-time compares take. The generated ARMv7 Keccak-f and compare
contracts rest on the unaudited AArch32 model, so its coverage is `?`.

ML-KEM's decompression, message coding, and CBD sampling, in
`Rind/X86_64/MlKemCoding.lean`, which `admin/prove` also writes for aarch64,
armv7, and portable. They are the same Rust for ML-KEM-512, 768, and 1024, and rest
on no axiom:

- `decompress_spec`: `mid::mlkem::decompress::<D, L>` writes FIPS 203's
  `Decompress_D(ByteDecode_D(bytes))`, each coefficient in `[0, q)`, for
  every `D` from 1 to 11 and `L = 32 * D` bytes, so for the 4, 5, 10, and 11
  bits a ciphertext's halves take;
- `from_message_bits_spec`: K-PKE's message, as a polynomial, is
  `Decompress_1(ByteDecode_1(m))`;
- `to_message_bits_spec`: the message K-PKE decrypts is
  `ByteEncode_1(Compress_1(f))` of a polynomial `f`, given Rust coefficients
  each in `[0, q)` and equal to `f`'s modulo `q` (`Holds 0 3328`), so its
  caller must show the coefficients canonical, not only congruent: `-1`
  stands for the same element as 3328 but does not meet it;
- `sample_cbd2_spec`, `sample_cbd3_spec`: `mid::mlkem::sample_cbd2` and
  `sample_cbd3` write FIPS 203's `SamplePolyCBD_2` and `SamplePolyCBD_3` of
  their bytes, each coefficient in `[-η, η]` (`Holds (-η) η`). Each sums
  bits with masked adds: `sample_cbd2` adds a byte's even bits to its odd
  bits, which `cbd2_byte` checks for all 256 bytes by `decide`, and
  `sample_cbd3` sums each field of a word at once, which `cbd3_field` shows
  carries nothing into the next field, by arithmetic rather than
  `bv_decide`.

`Rind/X86_64/MlKemGeneric.lean` proves that `low::generic::mlkem::compress`
writes FIPS 203's `ByteEncode_D(Compress_D(f))` for `D = 4, 5, 10, 11` and
coefficients in `[0, q)`, and, as aarch64's below, that `mlkem_frombytes`
writes each raw 12-bit field. The x86_64 extraction covers the Rust shared by
x86_64 without AVX2, armv7, and the portable backend.

On aarch64, where s2n-bignum has no routine for it, rind runs
`low::generic::mlkem`'s Rust for 12-bit unpacking, which
`Rind/Aarch64/MlKemGeneric.lean` proves, on no axiom: `mlkem_frombytes`
writes each raw 12-bit field, in `[0, 4096)`, so each coefficient is
`ByteDecode_12`'s modulo `q` but not yet reduced (`Holds 0 4095`); the
`mlkem_reduce` after it makes it canonical.
Ciphertext compression there is mlkem-native's NEON assembly, which HOL Light
proves, and `admin/prove bytes` checks rind's build of it, and of x86_64's
AVX2 compression, against the code those proofs list, and the constant table
statics it configures against the proofs' tables; which table a wrapper passes
is not part of that check.

`Rind/{Aarch64,X86_64}/MlKemCompressCt.lean` proves `VG.ConstantTime` for
each of the eight bodies in `verified-garbage/RindIsa/{AArch64,X86_64}/MlKemCompress.lean`
using the target's `Taint.lean` checker. Two completed runs agree on every
branch and memory address given the same input and output pointers, table
pointer where present, and on AArch64 the same stack pointer. All memory
bytes and vector registers may differ. Only NEON's 4- and 5-bit routines
branch, both on a counter initialized to four.

As in VG, the model faults if a doubling multiply saturates, which requires
both inputs to be the most negative signed lane value. The 4-, 10- and
11-bit routines build their multipliers (`0x09d8`, `0x275f6ed0`, `0x4ebedda0`)
from immediates. The 5-bit routine loads its multiplier from the table
at X2. Rind's `COMPRESS_D5_TABLE` supplies `0x013b` in every lane. The
theorem excludes faulting runs with other tables.

The traces end before the ABI return to the caller's public address.
`admin/prove lean` compares the release bytes including that return and
AVX2's preceding `vzeroupper`. `admin/prove vg` cosimulates the instructions
and branch conditions registered through `RindIsa/Proven.lean`. BINSEC
checks the Rust calls in `decaps_rind`'s re-encryption through
`kpke_encrypt` on both targets.

`Rind/Aarch64/MlKemRoutines.lean` derives its contracts from one generated
axiom per wrapper in
`low::aarch64::mlkem`: s2n-bignum's NTT, inverse NTT, mulcache, base
multiplication for ranks 2, 3, and 4, reduction, Montgomery conversion, 12-bit
packing, and rejection sampling, and mlkem-native's compression to 4, 5, 10,
and 11 bits, the widths a ciphertext's halves take. The zeta tables the
theorems assume are not trusted: `admin/prove` writes s2n-bignum's from its HOL Light sources into `MlKemTables`, and the
kernel checks rind's against them. The rejection sampler's 4096-byte table,
too long a literal for Lean, is the exception: its wrapper stays opaque, and
`admin/prove` checks the table's text is s2n-bignum's. The specs after the
axioms state each routine in FIPS 203's terms.

`Rind/X86_64/MlKemRoutines.lean` does the same for x86_64 with AVX2
(`HasAvx2`), where `low::x86_64::mlkem`'s dispatching wrappers are translated
and each generated axiom covers the AVX2 routine a wrapper calls, including s2n-bignum's NTT,
inverse NTT, mulcache, base multiplication for ranks 2, 3, and 4, reduction,
12-bit packing and unpacking, and reordering, and mlkem-native's compression
to 4, 5, 10, and 11 bits.
The rejection sampler's axiom is about s2n-bignum's routine called with its
table, which stays opaque. The kernel checks rind's `Q_DATA` against s2n-bignum's
`qdata_full`, which `admin/prove` writes into `X86_64/MlKemTables`, and
`admin/prove` checks the rejection table's text as on aarch64. Each routine
takes its arrays as `MlkemPoly`, `MlkemMulCache`, or `QData`, whose types
align them to 32 bytes, so the axioms' alignment premise holds for every safe
call. The AVX2 routines keep a polynomial in the NTT
domain in their own order, so the specs state it in the layout `avx2Layout`
(`LHolds`): the forward NTT writes it, the inverse NTT reads it, and 12-bit
packing and unpacking read and write it, which is FIPS 203's `ByteEncode_12`
and `ByteDecode_12` because s2n-bignum's reordering is the same permutation
(`avxUnorder_eq`).

`Rind/X86_64/MlKemPortable*.lean` prove, on no axiom, the Rust port of
mlkem-native's portable C arithmetic in `low::generic::mlkem_poly`, which
x86_64 runs when the AVX2 check returns no token, as armv7 and the portable
backend do, keeping FIPS 203's coefficient order: the Barrett and Montgomery
reductions and scaled field multiplication over FIPS 203's field, the
polynomial reduction and Montgomery conversion, `mlkem_ntt_spec` (FIPS 203's
`NTT`, each coefficient within 22327 of 0, inside s2n-bignum's 23594, by a
bound that grows each layer), `mlkem_intt_spec` (its `NTTInv` of coefficients
times 2^-16), `mlkem_mulcache_compute_spec`, `mlkem_basemul_k2_spec`,
`mlkem_basemul_k3_spec`, and `mlkem_basemul_k4_spec` (two, three, or four
`MultiplyNTTs` summed, times 2^-16, through one loop whose `i32` sums of at
most eight products stay below 2^30), `mlkem_tobytes_spec` (`ByteEncode_12`),
and `mlkem_rej_uniform_vartime_spec`, which keeps the candidates s2n-bignum's
routine keeps (`rejOut`). The loops are counted rather than zipped or
chunked, which Aeneas's translation takes. Each NTT layer runs its blocks a
chunk at a time and each block's butterflies a tile at a time, so LLVM
vectorizes it within blocks, which made decapsulation faster than the zipped
loops did on x86_64, without AVX2 and on the portable backend (armv7 is
unmeasured); the layer proofs hold for any chunk of whole blocks (a multiple of
twice the block's half) dividing 256 and any tile dividing the block's half.

`Rind/<Arch>/MlKemLayout.lean` gives every target's routines one set of names:
`Simd`, what the CPU needs (on x86_64 that the AVX2 check returns, with AVX2
or without, and nothing on aarch64 or portable); `lay`, where a coefficient in the NTT
domain sits (`avx2Layout` on x86_64 with AVX2, and otherwise FIPS 203's own
order); `NHolds` and its kin, the specs in that order; and a `poly_*_spec` per
routine. So the construction's proofs above it are written once, in
`Rind/X86_64/`, and `admin/prove` writes aarch64's, armv7's, and portable's copies, dropping the lines
between `-- BEGIN x86_64` and `-- END x86_64` that only x86_64's translation
needs, and x86_64's hypothesis that its AVX-512 probe answers for a rank-4
matrix (`Probes8x`). Each proof is over a parameter set `ps`, and unrolls
FIPS 203's loops over the rank `k` by cases. `Rind/X86_64/MlKemPoly.lean` lifts the routines to `mid::mlkem`'s
vectors: the NTT, mulcache, inverse NTT, dot product, reduction, 12-bit
coding, and coefficient-wise sums and differences. The following proofs use
the contracts of the routines and sponge on each backend. On x86_64 and
aarch64 these include axioms for the assembly they call. On portable, Lean
proves the contracts over the Rust translation with no additional axioms.

`kpke_decrypt_fips` (`Rind/X86_64/MlKemPke.lean`): on all four targets,
`DecapKey::kpke_decrypt` is FIPS 203's `K-PKE.Decrypt` (Algorithm 15) for
each parameter set. Aeneas does not translate a set's
`Params` impl, so the theorem takes it as a parameter, and `IsSet` states what
the set's is: its constants, and its types' `FixedArray` impls those of
arrays.

`sample_poly_cbd_spec` (`Rind/X86_64/MlKemCbd.lean`, which `admin/prove` also
writes for aarch64, armv7, and portable): `mid::mlkem::sample_poly_cbd` with η of 2 or 3 writes
FIPS 203's `SamplePolyCBD_η(PRF_η(σ, N))` into each polynomial it fills, `N`
counting up from its first, each coefficient in `[-η, η]`, hashing up to eight
inputs at once, through `shake256_batch_spec` for η = 2 and the eight-lane
`shake8x_squeeze_spec` for η = 3.

`kpke_encrypt_fips` (`Rind/X86_64/MlKemEncrypt.lean`): on all four targets,
`Decoded::kpke_encrypt` is FIPS 203's `K-PKE.Encrypt` (Algorithm 14) for
each parameter set, given a `Decoded` whose `t̂` and transposed matrix are those the
encapsulation key encodes (`DecodedHolds`). `kpke_encrypt_spec` states the ciphertext from rind's side, and
`encrypt_eq` unrolls the spec's loops to the same terms.

`decoded_new_spec` (`Rind/X86_64/MlKemSample.lean`): on all four targets,
`Decoded::new` of an encapsulation key decodes `t̂` and samples the
transposed matrix as `DecodedHolds` states, so `kpke_encrypt_fips` holds of
the key's bytes. With AVX2 or on aarch64 it also uses s2n-bignum's rejection
sampling axiom. It returns `DecodedHolds` when FIPS 203's `SampleNTT` finishes on every matrix
input (`Halts`), and diverges without failing or panicking otherwise. `sample_ntt_spec`
covers `sample_ntt` for every rank: on x86_64 a rank-4 matrix runs the
eight-way sampler `sample_ntt_fips` below proves where the CPU has AVX-512
with VBMI/VBMI2, eight-way SHAKE128 squeezing (`shake128_8x_squeeze_spec`)
followed by separate rejection sampling where it has AVX-512 F and VL without
VBMI/VBMI2, and the four-way sampler on each half where it does not
(`samples8x_fallback`), so there it assumes the CPU's AVX-512 probe answers
(`Probes8x`). The four-way
sampler hashes four polynomials at a time through `shake128x4_squeeze_spec` and the
rest one at a time, takes each one's first three blocks through the rejection
sampler and then a block at a time through `tail_case`, and writes SHAKE128's
first 256 12-bit candidates below `q`. `sampleNTT_eq` (`Rind/MlKemSample.lean`)
shows, with no Rust, that those are `SampleNTT`'s, through the spec's
incremental sponge. `tail_case`'s proof and the inputs' layout are in
`Rind/X86_64/MlKemTail.lean`, which `admin/prove` also writes for aarch64, armv7, and portable,
since x86_64's eight-way sampling below runs them too.

`sample_ntt_fips` (`Rind/X86_64/MlKemSample8x.lean`): on x86_64 with AVX-512
F, BW, VL, VBMI, and VBMI2 (`RunsMlKem8x`) and with the SHA-3 entry guard and
dispatch hypotheses (`RunsSha3`), `sample_ntt` writes ML-KEM-1024's matrix or
its transpose. Polynomial `4i + j` is FIPS 203's `SampleNTT(ρ ‖ j ‖ i)`, or
`SampleNTT(ρ ‖ i ‖ j)` for the transpose, when `SampleNTT` finishes on every
input, and diverges without failing or panicking otherwise. The
proof uses s2n-bignum's Keccak-f axiom for the tails. It samples eight
polynomials at a time on
`low::x86_64::mlkem_sample_poly_ntt_8x`, which `sample_poly_ntt_8x_avx512_spec`
proves: it lays each padded input into the eight-way Keccak-f's rows,
whose proof `Rind/X86_64/KeccakLanesProof.lean` gives, and of each of three
blocks keeps the 12-bit candidates below `q`, 32 at a time, through
`VPERMB`, `VPSRLVW`, `VPCMPUW`, and `VPCOMPRESSW` over `Rind/X86_64/Simd.lean`'s
models and `Rind/X86_64/MlKem/AssemblyExternal.lean`'s hand models of its load and
stores, then hands back each tail's state, from which `tail_case` fills the
rest. Without VBMI/VBMI2 it falls back to eight-way SHAKE128 squeezing on
AVX-512 F and VL and four at a time otherwise, over s2n-bignum's AVX2
rejection sampling, whose HOL Light theorem
`Rind/X86_64/MlKemRoutines.lean` restates, or without AVX2 the proved
portable Rust sampler, and `samples8x_any`
(`Rind/X86_64/MlKemSample.lean`) composes the two.

`kpke_keygen_fips` (`Rind/X86_64/MlKemKeygen.lean`): on all four targets,
`DecapKey::kpke_keygen` is FIPS 203's `K-PKE.KeyGen` (Algorithm 13) for
each parameter set, and the encapsulation key it returns holds its bytes,
their hash, and the decoded form `kpke_encrypt_fips` takes (`EkHolds`). It uses
the same sampling contracts, returning `K-PKE.KeyGen` when `SampleNTT` finishes
on every matrix input and diverging without failing or panicking otherwise. `mul_add_spec` and `transpose_spec` state
`Coeffs::mul_add` and `Coeffs::transpose`, and `keygen_eq` unrolls the spec's
loops to the same terms. On x86_64 and aarch64 it covers both of `kpke_keygen`'s bodies
for ML-KEM-768: a CPU with AVX2 but not AVX-512 VL (`HaveAvx512Vl`) on x86_64,
or with SHA3 instructions (`HaveSha3::check`) on aarch64, runs
`kpke_keygen_interleaved`, which squeezes each matrix row's three SHAKE128
lanes beside the noise's SHAKE256 and `H(ek)`'s SHA3-256. Apple runs the
four lanes as two SHA3 pairs. `kpke_keygen_interleaved_spec`
shows it returns what the plain body does, over
`Rind/X86_64/MlKemKeygenRow.lean`'s specs (copied to aarch64) for each row's
lanes.

`Rind/X86_64/MlKemKem.lean` composes them to FIPS 203's internal functions
for each parameter set on all four targets, where rind's arithmetic runs:
`encaps_rind_fips` and `decaps_rind_fips` state `EncapKey::encaps_rind` as
`ML-KEM.Encaps_internal` (Algorithm 17) and `DecapKey::decaps_rind` as
`ML-KEM.Decaps_internal` (Algorithm 18), the latter over the constant-time
compare's contracts (derived from generated axioms in `Rind/X86_64/CtEqual.lean`,
`Rind/Aarch64/CtEqualBindings.lean`, and `Rind/Armv7/CtEqual.lean`, and
`Rind/Portable/CtEqual.lean`'s proof over hand models) and
`ct_copy_spec`; and the
entry points each `Params` method calls reach them: `decaps_mitigated_fips`,
for a key that holds its decoded form, as every key rind's arithmetic makes
does, and, on every CPU whose VG check returns (`VgEncapsChecks`), where x86_64's
AVX2 check returns (`Simd`), `encaps_mitigated_fips` and `MlKemKem.parse_mitigated_fips`, which accepts a key exactly when FIPS
203's encapsulation key check (`Encaps.KeyCheck`, section 7.2) does. Where
VG's encapsulation runs, for ML-KEM-768 on every x86_64 CPU and on Apple's
aarch64 cores, the two compose VG's contracts in
`Rind/<Arch>/VgMlKem.lean` with `Rind/VgMlKemSpec.lean`, which proves VG's
FIPS 203 spec SymCrypt's at ML-KEM-768 (`ekCheck_eq`, `encapsInternal_eq`),
and encapsulation falls back to rind's arithmetic where VG's `SampleNTT`
reaches its bound; elsewhere they run rind's (`parse_rind_fips`). Over rind's
own arithmetic, `parse_mitigated` refuses a key failing the modulus check
before sampling, whether or not `SampleNTT` would finish, and returns a key
passing it exactly when `SampleNTT` finishes on every matrix input (diverging
without failing or panicking otherwise). VG's check samples nothing.
For encapsulation, `sampleNTT_halts` takes the bounded loop's iteration count
as a witness for `Halts`. `sampleMatrix_halts` lifts this to every matrix entry
and `encapsInternal_halts` to the transpose sampled from the key. If any
sample diverges, VG cannot return a ciphertext and rind's fallback diverges
without failing or panicking.

`Rind/X86_64/MlKemDecapKey.lean` covers a decapsulation key from outside
rind, FIPS 203's encoding `dk`: `MlKemDecapKey.parse_mitigated_fips` states
that `DecapKey::parse_mitigated`, which `Params::parse_decap_key` runs,
accepts it exactly when it passes the decapsulation input check
(`Decaps.KeyCheck`, section 7.3), the encapsulation key check on the `ek` it
holds, and the same modulus check on `dkPKE`, which FIPS 203 does not ask for
but Wycheproof holds such a key to (`Accepted`); `from_bytes_mitigated_fips`,
that `DecapKey::from_bytes_mitigated`, the input check alone that rind's
ACVP unit tests check, accepts it exactly when `Decaps.KeyCheck` does; and
`decaps_parsed_fips`, that `decaps_mitigated` of the key either returns is
FIPS 203's `ML-KEM.Decaps` (Algorithm 21) on `dk`. `from_bytes_mitigated` checks
`H(ek)` before sampling the matrix, returning `None` on a bad hash
unconditionally; `parse_mitigated` runs its two modulus checks first and then
calls `from_bytes_mitigated`, returning `Err(MismatchedPublicKey)` on a bad
hash before sampling. Both return the decoded key when `SampleNTT` finishes on
every matrix input, and diverge without failing or panicking otherwise.
`encode_spec` states that `DecapKey::encode`, which `as_bytes` runs, writes
`dkPKE ‖ ek ‖ H(ek) ‖ z`. Key generation and decapsulation, which
`DecapKey::decode` serves, are here too, on every CPU whose check for VG's
`KeyPair` returns: `MlKemDecapKey.keygen_mitigated_fips` states
`keygen_mitigated` as `ML-KEM.KeyGen_internal` (Algorithm 16, from the seed
`d ‖ z`), through VG's key generation where it runs, for ML-KEM-768 on x86_64
with AVX-512, whose key `decode … false` splits into fields with no decoded
form (`decode_any_spec`), and through rind's arithmetic elsewhere or where
VG's `SampleNTT` reaches its bound. `decaps_undecoded_fips` states
`decaps_mitigated` of a key without its decoded form as
`ML-KEM.Decaps_internal` on its encoding: through VG's decapsulation where it
runs, and otherwise through `decode … true` and rind's arithmetic, returning
`Decaps_internal` when `SampleNTT` finishes on every matrix input and diverging
without failing or panicking otherwise. Both compose VG's contracts with
`keyGenInternal_eq` and `decapsInternal_eq`. As for encapsulation,
`keyGenInternal_halts` and `decapsInternal_halts` show that VG can return a
result only if all nine samples finish, even for implicit rejection. `decaps_parsed_fips` covers
either kind of key that holds `dk` (`DkHolds`, whose encapsulation key holds
its decoded form or none, `EkHas`).

Aeneas translates the layer above those entry points, `mid::mlkem`'s key
methods and `high::kem`'s API, generic over their `Params` or `Algorithm`
impl. It cannot translate the impls: `mid::mlkem`'s `FixedArray`, `Vector`,
and `Params` impls, whose `algorithms!` methods hold the MXCSR mitigation, and
`Algorithm`'s for them all require auto traits whose built-in impls it cannot
translate. `Rind/X86_64/KemModel.lean`, which `admin/prove` also writes for
aarch64, armv7, and portable, models those impls by hand and quotes them.
`admin/prove` checks the quote, and `admin/lean_kem_params.py` that no
translated `_mitigated` function reaches a `Params` method.
`Rind/X86_64/MlKemApi.lean` proves the API over it on all four targets,
for each set's impl (`params ps`):
`DecapsulationKey::from_seed`, `generate`, and `new` return a key that holds
the decapsulation key it encodes (`KeyHolds`), and `decapsulate` is
`ML-KEM.Decaps` on it (`decapsulate_fips`), where x86_64's AVX2 check returns, with AVX2 or without
(`Simd`), on
every CPU whose check for pyca/verified-garbage's key generation and
decapsulation returns (`VgKeyPairChecks`), through VG's routines where they
run. The API refuses invalid inputs before sampling. Whenever a matrix must
be sampled, including for decapsulation with no decoded form, it returns
FIPS 203's result exactly when every `SampleNTT` finishes and diverges without
failing or panicking otherwise. The public key a generated key holds
keeps its bytes and hash, and its decoded form only where VG's encapsulation
does not run: `DecapKey::encapsulation_key` drops it where VG encapsulates,
and decapsulation reads only the key's own. `EncapsulationKey::new`,
`encapsulate`, and `Message::encapsulate` are the encapsulation key check and
`ML-KEM.Encaps` on every CPU whose VG check returns (`VgEncapsChecks`), for
each parameter set; a key VG's check parsed holds neither its hash nor its
decoded form (`EkHas`).

`Rind/MlKemCoding.lean` states what they need of the spec, with no Rust:
`ByteEncode_bit`, `ByteDecode_get`, and `SamplePolyCBD_get` give each bit or
coefficient of FIPS 203's `ByteEncode`, `ByteDecode`, and `SamplePolyCBD`,
which the spec writes as loops, and `Compress_val` and `Decompress_val` give
`Compress` and `Decompress`, which it writes as rounded rationals, as
quotients of naturals. K-PKE calls them, and so do x86_64's routine specs.
