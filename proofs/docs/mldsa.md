# ML-DSA

For ML-DSA-44, ML-DSA-65, and ML-DSA-87, `Rind/MlDsaRounding.lean` proves
that the coefficient functions in s2n-bignum's AVX2 and NEON postconditions
for decomposition and hint use agree with FIPS 204 Algorithms 36 and 40.
`Rind/<Arch>/MlDsaRoutines.lean` composes these results with the extracted
NEON and AVX2 wrappers, including aarch64's copy before in-place hint use. The scalar
lemmas also cover the integer rounding formula in key generation (Algorithm
35) and the endpoint tests for making a hint in signing (Algorithm 39).
`pointwiseAcc_spec` there proves each multiply-accumulate dispatch, for
the 4, 5, or 7 rows of each parameter set, writes the rows' summed pointwise
products times `2^-32` mod `q`, within `q - 1` in magnitude, when the first
input's coefficients are within `q - 1` and the second's within `9q - 1`.
Both targets allow the two shared inputs to overlap.
The accumulation theorems and the x86_64 pointwise product instantiate
`aapcs64_call.mldsa` or `sysv_x86_64_call.mldsa` in `Rind/<Arch>/Abi.lean`.
`Generated/AssemblyLinked.lean` gives each call a `CallDesc`, which lists the
operands and clobbers read from the Rust. `Rind/CallDesc.lean`, with
`Rind/X86_64/SysV.lean` or `Rind/Aarch64/Aapcs64.lean`, says what every
description means, and `MlDsaPointBridge.lean` and `MlDsaAccBridge.lean` turn
that into the proofs' own entry state and Rust's result.
Each ABI rule takes a closed relation for one
family on one architecture. Lean follows every constructor of that relation
when collecting dependencies, so the ML-DSA rule covers all row counts
without reaching unrelated bindings. The generated VG families and manual
extern families have their own relations. Each rule stays unaudited until
its layouts and linkage have been audited on that architecture.
The execution proof supplies the frame and arithmetic result. Only coefficients
inside each borrow are related to machine memory, as `accSum_congr` suffices
to transfer the sum without assumptions about adjacent memory.
`Rind/X86_64/MlDsaPointAsm.lean` and `Rind/Aarch64/MlDsaAccAsm.lean`
prove the three blocks on each target with one induction over the rows
inside a 16-iteration loop. Each iteration writes 16 coefficients
and preserves the completed prefix, the memory outside the destination and
every register outside the Rust clobbers. `Rind/Aarch64/MlDsaAccSail.lean`
lifts aarch64's three to Arm's Sail model. `Rind/S2nMlDsa.lean` proves the
signed bound and Montgomery residue of the high word after reduction.

The AVX2 pointwise product uses ten batches of 24 coefficients and a tail
of 16, with both inputs bounded by `9q - 1`. Its result has the same scale
and bound. The four AVX2 proofs require 32-byte alignment, preserve RCX
and write only the 1024-byte output. `admin/assembly-wrapper-bindings`
reads the registers and alignment from Rust, and `MlDsaPointBridge.lean`
derives the entry state the proofs assume. The product loads all of
`POINTWISE_QDATA` and the accumulations load the first 64 bytes of `QDATA`,
with the two vectors reversed. `registered_tables` there
checks the registered words against s2n-bignum's constants, and
`MlDsaRoutines.lean` checks the translated arrays. `admin/prove lean`
compares the instructions and table prefixes against the Linux release
object. `admin/apple-bytes` compares both statics with the Apple build.

`MlDsaRoutines.lean` also restates
s2n-bignum's theorems for the NTTs, aarch64's pointwise product, `caddq`, the norm check, `z`'s unpacking, and the rejection sampling
of `ExpandA`'s first 840 bytes and `ExpandS`'s first block, and on x86_64 for
the reduction and `nttunpack`, whose order the AVX2 NTTs keep, with the
kernel checking the tables rind passes against s2n-bignum's, x86_64's
rejection table through the `const fn` that builds it; `Rind/S2nMlDsa.lean`
transliterates their postconditions and bridges the NTTs' to FIPS 204's
Algorithms 41 and 42, which `Rind/MlDsaNtt.lean` puts in closed form.
The shared proofs in `Rind/X86_64/MlDsa*.lean` read NTT-domain coefficients
through `MlDsaRoutines.layout` and `nttPoly`. On x86_64, `RunsSha3` already
says the AVX2 probe returns. With a token, the wrappers use the AVX2
permutation. Without one, they use natural order. Both paths meet the same
bounds and rejection sampling contracts, including the generic loops that
finish short assembly batches. `admin/prove` copies the API proofs to
aarch64, armv7 and Portable, which call their routines directly. Portable uses
its own `--cfg rind_portable` translation and `Rind/Portable/Keccak.lean`.
armv7 runs the portable backend's ML-DSA Rust over its own Keccak-f, so
`admin/prove` translates the same family for armv7 and writes
`Rind/Armv7/MlDsaRoutines.lean` and the family's boundary from Portable's by
renaming the target. Its copies use `Rind/Armv7/KeccakDispatch.lean`'s
`RunsSha3`, which includes the NEON check, and add the 32-bit length bound
armv7's constant-time compares take.

`Rind/X86_64/MlDsaPortable.lean` proves, on no axiom, the Rust port of
mldsa-native's portable C in `low::generic::mldsa_poly`, which x86_64 runs
when the AVX2 check returns no token, in natural coefficient order, against
the statements the AVX2 wrappers' specs make: the Montgomery reduction and
pointwise product, `mldsa_pointwise_acc_spec` (the multiply-accumulate, through
`i64` sums of at most seven products), the reduction, `caddq`, the norm check,
`nttunpack` (the identity), the decompositions and hint uses (s2n-bignum's
`mldsa_decompose_32`/`_88` and `mldsa_use_hint_32`/`_88` HOL definitions,
for canonical coefficients and hint bits), and `z`'s unpacking (`2^17` or
`2^19` less each 18- or 20-bit field of the bytes' little-endian number).

`Rind/X86_64/MlDsaPortableNtt.lean` proves the two counted transforms on the
same translation. The kernel checks all 255 Montgomery roots. Each block
implements the corresponding fold of FIPS 204 Algorithm 41 or 42, with a
bound that grows only on coefficients already written. From inputs of
magnitude below `q`, the forward output stays below `9q`. The inverse's final
multiply includes both `256⁻¹` and the Montgomery factor `2^32`, and its output
stays below `q`. Portable and armv7 share both arithmetic proofs and
`MlDsaNatural.lean`, which relates signed coefficients to the rounding,
hint and pointwise product specifications.

`Rind/X86_64/MlDsaCt.lean` and `Rind/Aarch64/MlDsaCt.lean` prove
`VG.ConstantTime` for the three multiply-accumulates on each target and
x86_64's pointwise product, forward and inverse NTTs, and reduction.
The taint checks treat all memory as secret. Two completed executions agree
on branches and addresses given the same argument pointers (and on
aarch64 the same stack pointer). This requires neither separation of the
two shared inputs nor bounds on the operands. The BINSEC regions
`ct_binsec_mldsa_44`, `_65`, and `_87` exercise the Rust wrappers during key
generation and signing.

`RindIsa/Proven.lean` lists these `asm!` blocks in `provenBlocks`.
`admin/prove lean` compares their encodings, including the loop branches,
with the entire block extracted from each Linux release function and rejects
relocations. `admin/prove vg` cosimulates their instructions and conditions,
including the signed widening multiplies on both targets, NEON's post-indexed
vector accesses, and AVX2's memory forms of VPBROADCASTD and VPERMQ.

`Rind/X86_64/MlDsaVerifyFips.lean` proves ML-DSA verification on each target
for each parameter set: `verify_mu_44`, `verify_mu_65`, and `verify_mu_87`
show `mid::mldsa::verify_internal`, given `μ`, accepts exactly when the public
key and signature have their encoded lengths and `verifyMu` (Algorithm
8 from `μ` on) returns `some true`; `verify_internal_44`, `_65`, and `_87`
state the same against `verifyInternal`, for `μ` computed from the public
key and the formatted message. Each holds for any bounds within which
`ExpandA` and `SampleInBall` finish, since rind's rejection loops read
SHAKE's unbounded output, and whatever the bounds for a signature of the
wrong length or one that fails the checks needing no sampling (`SigShapeOk`:
hints that decode and `‖z‖∞ < γ₁ - β`), which rind refuses before sampling.
Each takes as hypotheses that the CPU runs the
SHA-3 routines (`RunsSha3`) and that `Mcdt::enter` returns. The guard
sets the MXCSR mitigation where needed on x86 and x86_64, including
portable builds, and does nothing on other architectures. They take a
key whose cache keeps only the expansion of its encoded bytes for its
parameter set (`Owned`), which `MlDsaApi.new_spec` and the key pair
constructors give the key they make. `MlDsaVerify.lean` alone defines `Owned`
and proves that a new cache has it (`Owned.new`) and that `get_or_build` then
returns nothing or what that build returns (`kept_of_owned`, and
`kept_div_of_owned` for a build that may diverge), from
`Rind/ReuseCache.lean`'s proofs of the translated `ReuseCache`.
`verify_internal_44_returns` through `verify_internal_87_returns` assume no
bounds: whenever `verify_internal` returns, some bounds make `verifyInternal`
return its verdict, or it refused, before sampling, a signature of the wrong
length or one that fails `SigShapeOk`, which `verifyInternal` rejects within
every bound that lets it finish (`VerifyReturns`). So rind refuses such a
signature even where FIPS 204's `ExpandA` or `SampleInBall` never finishes,
and otherwise does not return when no bounds let them finish. Beneath
them, for any parameter set whose constants meet their hypotheses,
`Rind/X86_64/MlDsaVerify.lean` proves
`verify_internal`, `verify_expanded`, and `expand_public`;
`MlDsaExpand.lean` `ExpandA` (Algorithm 32), over `Rind/MlDsaSample.lean`'s
closed form of `RejNTTPoly`; `MlDsaPack.lean` `pkDecode`'s `t1` and
`sigDecode`'s `z`, over `Rind/MlDsaCoding.lean`'s bitwise packings;
`MlDsaHints.lean` `HintBitUnpack`, over `Rind/MlDsaHints.lean`'s closed form;
`MlDsaW1.lean` `UseHint` and `w1Encode`; and `MlDsaBall.lean`
`SampleInBall`.

`Rind/X86_64/MlDsaApi.lean` proves the signature API above them:
`verify_44`, `verify_65`, and `verify_87` show `rind::ml_dsa::PublicKey::verify`
of a key holding its bytes and `tr = H(pk, 64)`, which `new_spec` shows
`PublicKey::new` returns for an encoding of the parameter set's length, is
FIPS 204's `ML-DSA.Verify` (Algorithm 3): it accepts exactly when the
context has at most 255 bytes (`formatPure`, proved equivalent to VG’s `formatMessage` in `Rind/VgMlDsa.lean`), the signature its length,
and `verifyInternal` of the formatted message accepts. Aeneas cannot
translate a parameter set's `Params` impl, so each theorem takes it as an
argument that `IsSet` and `IsImpl` describe, a hand model of the `params!`
macro and of the arrays' `ByteArray` impl, which the file quotes and
`admin/prove` checks are unchanged; each also takes as a hypothesis that
the entry guard returns. `verify_44`, `verify_65`, and `verify_87` take a
key whose cached expansion matches its encoding (`Owned`), which `new_spec` and
the key pair constructors conclude. `verify_44_returns`, `verify_65_returns`,
and `verify_87_returns` state the same with no bounds, as
`verify_internal_*_returns` do. For the API theorems, `‖z‖∞ < γ₁ - β` stands in
for `SigShapeOk`, since `verifyInternal` rejects hints that do not decode
within any bounds.

`Rind/X86_64/MlDsaKeygen.lean` proves ML-DSA key generation:
`keygen_44`, `keygen_65`, and `keygen_87` show `mid::mldsa::keygen` writes
exactly the public and private keys `keyGenInternal` (Algorithm 6)
returns for the seed `ξ`, for any bounds within which its `ExpandA` and
`ExpandS` finish, taking `RunsSha3`, `Mcdt::enter` returning, and `IsSet` as
hypotheses. Beneath them, `keygen_spec` holds for any parameter set whose
constants meet its hypotheses, over `MlDsaExpandS.lean` `ExpandS` (Algorithm
33), over `Rind/MlDsaSample.lean`'s closed form of `RejBoundedPoly`;
`MlDsaKeyPack.lean` `BitPack` of `s₁`, `s₂`, and `t₀`, `SimpleBitPack` of
`t₁`, and `Power2Round` (Algorithm 35); and `MlDsaComputeT.lean`
`t = NTT⁻¹(Â ∘ NTT(s₁)) + s₂`.

`Rind/X86_64/MlDsaKeyPair.lean` proves the key pair API above `keygen`:
`from_seed_44`, `from_seed_65`, and `from_seed_87` show
`rind::ml_dsa::KeyPair::from_seed` of a 32-byte seed `ξ` keeps `ξ` and the
private key `keyGenInternal` returns, a public key holding its public key
and `tr = H(pk, 64)`, as `MlDsaApi`'s `verify_*` take it, and the expanded
polynomials `MlDsaSignApi`'s `sign_*` read (`Holds`), and refuses a seed of
another length; `generate_44`, `generate_65`, and `generate_87` show
`KeyPair::generate` is the same of the 32 bytes the system random source
draws (`ML-DSA.KeyGen`, Algorithm 1), and refuses a failed draw. For each
candidate key pair, `Generates` proves both directions. A successful draw
produces that pair exactly when some rejection bounds suffice for Algorithm 6
to produce it. Its stored expansion satisfies `Holds` at every bound because
any two completed matrix samplers read the same first 256 coefficients.
A failed draw returns `RngFailed` even if the unused bytes would never finish
sampling. The witness leaves the draw arbitrary. Each theorem takes
`IsKeygen`, the hand model of the `params!` macro's `keygen` that `MlDsaApi`
quotes, as a hypothesis. `from_seed_44_returns` through `generate_87_returns`
assume no bounds: whenever `from_seed` or `generate` returns a key pair, some
bounds make `keyGenInternal` return its keys, so rind returns no key pair that
FIPS 204's unbounded loops would not. They rest on `keygen_diverges`: `keygen`
does not return when no bounds let `ExpandA` and `ExpandS` finish, from each
sampler's own such lemma, proved by fixpoint induction (`dspec_induction`).

`Rind/X86_64/MlDsaSignFips.lean` proves ML-DSA signing:
`sign_mu_44`, `sign_mu_65`, and `sign_mu_87` show `mid::mldsa::sign_internal`,
given `μ` and `rnd`, succeeds and writes exactly the signature `signMu`
(Algorithm 7 from `μ` on) returns, for a private key whose expanded
polynomials `keygen` stored (`Holds`: `Â`, and `ŝ₁`, `ŝ₂`, and `t̂₀` in the
NTT routines' domain), for any bounds within which its `ExpandA`,
`SampleInBall`, and signing loop finish, the last within `κ`'s 16 bits; and
returns `Fault` when, within bounds whose signing bound is rind's own limit,
`signAttempts`, the `65535 / ℓ` attempts rind's `MAX_KAPPA` limit (`κ + ℓ ≤ 65535`) allows, past FIPS 204
Appendix C's minimum of 814 (`minBounds_le_signAttempts`), every attempt
rejects (`SignMuOutcome`). Given the expanded matrix, `SignsExactly` proves
the converse too, for every candidate outcome. It equates a return with
that outcome to the existence of fitting sampler and loop bounds. Neither
direction assumes that signing terminates. The witnesses for the expanded
keys use Algorithm 6 on a zero seed. The kernel checks the accepted sample
counts for each parameter set in `Rind/MlDsaSeed{44,65,87}.lean`, from a
module per matrix row and one for the secret vectors, leaving the key bytes
symbolic.
`sign_mu_44_returns` through `sign_mu_87_returns` assume bounds only for
`ExpandA` and state the loop at `signAttempts` (`SignsOrRejects`): whenever
`sign_internal` returns `Ok`, some `SampleInBall` bound makes `signMu`, with
that many attempts, return its signature, and otherwise it returns `Fault`
and some bound makes every one of those attempts reject, where `signMu`
returns `some none`: it is `none` only when a sampler overruns its bound. An
attempt whose `SampleInBall` finishes within no bound does not return
(`attempt_diverges`), and `SampleInBall` returns the same within any larger
bound, so one bound serves every attempt the loop ran. Beneath them,
`MlDsaSign.lean` proves one iteration of the signing loop: `w` row by row,
`Decompose`, `w1Encode`, and `c̃`; `z = y + c s₁` and its norm check;
`w₀ - c s₂` and its check, which `Rind/MlDsaSigning.lean` shows are
Algorithm 7's `LowBits(w - c s₂)` and its check; the hints, with
`HintBitPack` and the `ω` check; and the signature's layout, `sigEncode`.
`MlDsaMask.lean` proves `ExpandMask` (Algorithm 34) and `MlDsaPackZ.lean`
`BitPack` of `z`. `Rind/X86_64/MlDsaSignApi.lean` proves the API above
them: `sign_44`, `sign_65`, and `sign_87` show `rind::ml_dsa::KeyPair::sign`
of a key pair holding what `sign_internal` reads of its private key (`Signs`),
as `from_seed`, `generate`, and loading an expanded private key leave it, is
FIPS 204's hedged `ML-DSA.Sign` (Algorithm 2). It refuses a context over 255
bytes, then a failed draw of `rnd` from the system random source, and
otherwise returns `signInternal` of the formatted message and `rnd`, or
`Fault` where every attempt at rind's limit rejects. The draw
is a hypothesis, and `IsSign` is the hand model of the `params!` macro's
`sign`. `sign_44_returns`, `sign_65_returns`, and `sign_87_returns` show
that whenever `KeyPair::sign` returns, it refused as above, returned a
signature that `signInternal` of the formatted message `M′` and `rnd` returns
at rind's attempt limit within some `SampleInBall` bound, or returned `Fault`
where every attempt rejects within one (`SignReturns`), for a key pair whose `ExpandA` finishes within the bounds it holds `Signs`
for, as one from `from_seed` or `generate` does (`keyGen_expandA`), and one
`from_secret_key` loads (`from_secret_key_*_returns`).

On every target, `MlDsaStream.lean` proves
`KeyPair::signer` and `PublicKey::verifier` reject contexts over 255 bytes
with `WrongLength` (one-shot verification uses `BadSignature`).
For every list of chunks, including empty chunks, `sign_mu` and `verify_mu`
show that `Signer::sign` and `Verifier::verify` after those updates pass
`μ = H(tr ‖ M′, 64)` for the concatenated message to the same internal
operations. The concatenation need not fit in a slice. When it does,
`sign_eq` and `verify_eq` prove equality with the one-shot results for the
same random draw and a valid context. The key pair invariant `Valid` ties
the public key hash the signer absorbs to the private key's stored `tr`.

`Rind/X86_64/MlDsaLoad.lean` proves loading an expanded private key:
`from_secret_key_44`, `from_secret_key_65`, and `from_secret_key_87`
show `mid::mldsa::KeyPair::from_secret_key` refuses a key of the wrong length
and one that fails mldsa-native's `mld_sign_pk_from_sk` checks (`SkValid`:
`skDecode`'s `s₁` and `s₂` within `η`, and its `t₀` and `tr` those
`t = NTT⁻¹(Â ∘ NTT(s₁)) + s₂` and the public key `pkEncode(ρ, t₁)` give),
and otherwise keeps it with the expanded polynomials `Holds` describes,
which `sign_*` take, and returns that public key, for any bounds within
which `ExpandA(ρ)` finishes. `from_secret_key_44_returns` through
`from_secret_key_87_returns` assume no bounds: whenever `from_secret_key`
returns, it refused a key of the wrong length or some bounds within which
`ExpandA(ρ)` finishes give what it returned, as `public_key_from_secret` does
not return when none do (`public_key_from_secret_diverges`). `keyGen_loads`
shows every private key `keyGenInternal` writes passes the checks and gives
back its public key.
Beneath them, `public_key_from_secret_spec` holds for any parameter set whose
constants meet its hypotheses, over `unpack_eta_spec`, `BitUnpack(·, η, η)`
(Algorithm 19). `IsLoad` is the hand model of the `params!` macro's
`public_key_from_secret`.

On every target, `MlDsaPkcs8.lean` proves what `KeyPair::from_pkcs8` returns
for all three parameter sets. It proves the loader returns whenever the
required sampling finishes. Malformed DER and a wrong length for the seed
or standalone expanded key require no sampling. When both fields are present,
the loader checks the expansion's length and contents after key generation.
`Rind/Der/Keys.lean` proves the shared decoder reads
only DER for RFC 9881's seed, expanded key, or sequence of both inside RFC
5958's OneAsymmetricKey. It requires the parameter set's OID and absent
parameters. Attributes remain opaque. `HasOid` links the quote-checked
parameter sets to the constants proved in `Rind/Der/Oid.lean`. The loader
checks an expansion against the seed byte for byte when both are present,
applies `SkValid` when the seed is absent, and checks any v2 public key
against the derived one. All successes establish `Valid`, preserving the
seed exactly when present.

On every target, `MlDsaSpki.lean` proves what `PublicKey::from_spki` returns
for all three parameter sets (`from_spki_44`, `from_spki_65`, `from_spki_87`),
with no sampling, so it always returns. It refuses malformed DER, another
algorithm, present parameters, and a key of the wrong length (`Loads`). A key
it returns is the SPKI's bytes, whose DER is exactly a `SubjectPublicKeyInfo`
naming the parameter set's OID with absent parameters around them
(`loads_der`, over `Rind/Der/Keys.lean`'s `decodeSpki_der`). Its `tr` and
expansion cache meet the key hypotheses of `MlDsaApi`'s `verify_*`
(`holds_verifies`).

## Foundations

`benchmarks/verified.toml` registers key generation, signing and verification
as `assumed` on aarch64, on x86_64 with and without AVX2, on armv7, and on the
portable backend. What holds them short of a ✓:

- Every backend: `Rind.MlDsaSpec`, rind's own FIPS 204 spec. No audited
  FIPS 204 spec covers key generation, signing or verification,
  so [its quest](/quest/m3/verified/mldsa-cold-tiers.md) waits for one.
  `Rind/S2nMlDsa.lean` and `Rind/MlDsaRounding.lean` already prove its NTTs
  and rounding equal to s2n-bignum's HOL Light specs. The lemma modules over
  the spec, `Rind/MlDsa{Coding,Ntt,Rounding,Sample,SeedWitnesses}.lean`, also await review
  for `admin/lean-reviewed`, which the same quest owns.
- aarch64 and x86_64 only: the ABI rules and instruction models under the
  assembly proofs. x86_64's theorems cover both AVX2 probe results at once, so
  a CPU without AVX2 shares them.
- armv7 only: the AArch32 model under the HOL Light proofs of its Keccak-f and
  constant-time compares, in `Rind/Armv7/Generated/HolLight.lean`. rind wrote
  that model. Its polynomial arithmetic is Rust and reaches no assembly.

The portable proofs reach no assembly or instruction model.
