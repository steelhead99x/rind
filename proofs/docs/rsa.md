# RSA

RSASSA-PKCS1-v1_5 and RSASSA-PSS verification on x86_64, from
the signature API's `rsa::PublicKey` to the Montgomery products, in
`Rind/X86_64/RsaDispatch.lean`, against RFC 8017 as `Rind/Rsa.lean`
transliterates it:

- `rsa_signature_from_pkcs1_load_spec`, `rsa_signature_from_spki_load_spec`:
  `PublicKey::from_pkcs1` and `PublicKey::from_spki` in full, as `rsaLoadDer`
  states: refused unless `pkcs1Components` or `spkiComponents` decodes the
  DER, then refused only if the modulus N and exponent E it holds fail
  `KeyOk` or E takes more than eight bytes, and otherwise the key (N, E), of
  1017 to 8192 bits, which meets `KeyOk` with E in at most eight bytes, as
  `ecLoadDer` states EC keys' loading above;
  `rsa_signature_from_pkcs1_spec` and `rsa_signature_from_spki_spec` state the key
  alone;
- `rsa_signature_from_components_spec`: the same for a key
  `PublicKey::from_components` returns, with N and E its components read
  big-endian;
- `rsa_pkcs1_sha256_verify_spec`, `rsa_pss_sha256_verify_spec` and the
  corresponding SHA-384 and SHA-512 theorems cover the six SHA-2 statics.
  `verify` refuses a modulus under 2048 bits. Above that floor it accepts
  exactly the signatures RSASSA-PKCS1-V1_5-VERIFY accepts under (N, E) with
  the selected hash's `DigestInfo`, or RSASSA-PSS-VERIFY with the same hash
  for MGF1 and a 32-, 48- or 64-byte salt matching the digest length.
- `rsa_pss_sha256_any_salt_verify_spec` and its SHA-384 and SHA-512 siblings:
  the same for `verify::PSS_SHA256_ANY_SALT` and theirs, with a salt of any
  length;
- `rsa_pkcs1_sha1_verify_spec`, `rsa_pkcs1_1024_sha256_verify_spec`,
  `rsa_pkcs1_1024_sha512_verify_spec`, `rsa_pkcs1_3072_sha384_verify_spec`:
  the same for the `verify::legacy` algorithms, each with its own hash and
  smallest modulus. `RsaScheme::min_bits` returns the supplied floor unchanged
  for PKCS#1 v1.5. The proofs use `Sha1Blocks` for SHA-1 and `RunsSha512` for SHA-384
  and SHA-512;
- `rsa2048_mont_products`: a 2048-bit modulus's Montgomery products return
  their results on every CPU, s2n-bignum's Karatsuba routines and Montgomery
  reduction with BMI2 and ADX, aws-lc's `bn_mul_mont` routines without.
- `rsa2048_pkcs1_sha256_verify_spec` and `rsa2048_pss_sha256_verify_spec`: the
  SHA-256 theorems for an RSA-2048 key, with that lemma supplying
  `MontProducts`.

Below the API, `Rind/X86_64/RsaKey.lean` proves key loading
(`from_components_spec`): components with no leading zero byte, an odd
modulus of 1017 to 8192 bits, and an odd exponent from 3 to below 2^33 load,
and a loaded key holds them, with an odd modulus of 1017 to 8192 bits, an
odd exponent from 3 to below 2^33 in at most eight bytes, R^2 mod N, and
s2n-bignum's `bignum_negmodinv`'s -N^-1 mod 2^64. R^2 mod N is
`pub_montifier`'s, or, for a modulus of a multiple of four words whose top
bit is set on a CPU with BMI2 and ADX,
pyca/verified-garbage's `vg_rsa_public_precompute_adx`'s, through the generated bridge
`Rind/X86_64/VgRsa.lean` uses for the checked contract.
`Rind/X86_64/RsaPublic.lean` proves the public operation's square-and-multiply,
`Rind/X86_64/RsaIfma.lean` the public operation (`public_op_spec`), which
runs pyca/verified-garbage's AVX-512 IFMA routine for the exponent 65537 and
2048-, 3072-, and 4096-bit moduli on a CPU with it, through the generated bridge
`Rind/X86_64/VgRsa.lean` uses for the checked contract, and its
form on bytes that verification calls (`public_op_bytes_spec`),
`Rind/X86_64/RsaBytes.lean` the conversions between
bytes and words, and `Rind/X86_64/{RsaVerify,RsaPss}.lean`
EMSA-PKCS1-v1_5's encoding check and EMSA-PSS-VERIFY. A signature key encodes its
PKCS#1 DER on first use. OAEP keys encode at load, as described below. The loaders assume
that the entry guard holds and `Runs`, and each `verify`
theorem `Runs`, the selected hash's block assumption (`Sha1Blocks` for
SHA-1, `Sha256Blocks` for SHA-256, `RunsSha512` for SHA-384 and SHA-512),
messages of at most `maxInput` bytes, and
`MontProducts k`, that `low::x86_64::mont`'s products
return their results at the modulus's width of k words, and
`IfmaCheckReturns`, that the CPU check for AVX-512 IFMA returns.
`Rind/X86_64/RsaMont.lean`'s `karatsuba_products` proves it at 16 and 32
words with BMI2 and ADX from s2n-bignum's theorems. Given the result of
`HaveBmi2Adx.check`, `mont_products` covers every width under `MontArgs`,
assuming `LinuxBuild` only when that check finds both features, so
`rsa2048_mont_products` needs no `LinuxBuild`. The scalar
fallback `bn_mul_mont_nohw` handles every width from two words to below
`2^32` for a reduced first operand and the low-word Montgomery inverse.
`MontNohwProof.lean` proves its product, the probed `8k + 1088` byte frame
and register restoration. Its leakage trace depends only on the five
pointers, width and stack pointer. The scalar, four- and eight-way specs
apply `sysv_x86_64_call.rsamont` to the execution theorems in
`MontNohwProof.lean`, `Mul4xProof.lean`, `Mulx4xProof.lean`, `Sqrx8xInternal.lean`,
and `Sqr8xInternal.lean`. `admin/apple-bytes` verifies all these routines
except `bn_mulx4x_mont`, whose Apple object carries an attribution string
after the return that the Linux object lacks.
`MontArgs` bounds all widths below `2^29` words, the most
`bn_mulx4x_mont` and `bn_sqrx8x_mont` take.
Because `mont_products` holds with or without BMI2 and ADX, and
`RsaIfma.public_op_spec` selects VG's IFMA public operation only when its CPU
check returns a token and otherwise proves the square-and-multiply loop directly
over `MontProducts`, public RSA verification never calls `bn_power5` or
`bn_powerx5`. For private exponentiation, `power5_spec` in `RsaExp.lean` covers the
Rust dispatcher and both assembly leaves through `sysv_x86_64_call`.
`mont_exp_by_spec` covers both loops for widths from two words below
`2^29`, with multiples of eight below `2^27` and scratch sizes fitting
`usize`. The translated `power5_table` copies each active row prefix
into one column of the interleaved table. Each fused window preserves
the Montgomery residue. Multiplying with reduced Montgomery one as the
first operand then gives a reduced result, since the second operand fits
the radix and the product is below the modulus times the radix.
The other loop gathers whole padded rows and multiplies their active
prefixes, including at widths indivisible by four.
`Power5Binding.lean` locates the index at the first stack argument. The
trace is independent of the index. For the separate AVX2 RSAZ path,
`RsazMulProof.lean` proves the 36-limb product, including in-place calls,
and `RsazSqrProof.lean`'s `rsaz_1024_sqr_avx2_correct` the square,
repeated `count` times: the destination holds the input squared `count`
times, each an almost Montgomery square below twice the modulus with
every limb within `2^29 + 63`; memory outside the destination and the
frame, the callee-saved registers and the regions are unchanged; and
`constant_time_count` shows its trace depends only on the pointers, the
stack pointer and the count's 32 bits. `RsazSqrSteps.lean`'s `squares`
runs `grande` and the four passes (`RsazSqrBlocks.lean`'s identity),
each of the stack's 72 columns within the bound `colBound` tabulates, so
no lane sum wraps. `RsazSqrReduceRun.lean`'s `reduce_run` runs the
reduction: `reduceHead`, the nine `reduceBody` iterations
(`RsazSqrNine.lean`), the high half's adds (`RsazSqrTailRun.lean`) and
the two carry passes, whose arithmetic `RsazSqrReduce.lean` and
`RsazSqrNormalize.lean` prove. `RsazSqrOuter.lean` runs the counted
loop. `admin/gen-rsaz-sqr` generates the block lemmas, each pass's
identity and the steps between them from the instruction text.

`RsazBinding.lean` links all six RSAZ routines through the System V
`rsamont` rule. `RsazProducts.lean` and `RsazTable.lean` derive their Rust
contracts from the machine proofs. `RsazPowers.lean` follows the odd powers
and their repeated squares to fill all 32 entries. `RsazWindow.lean` tracks
the exponent prefix through five-bit windows. `RsazExp.lean` proves the
translated `mod_exp`, including the change of Montgomery radix, the last
four bits and the final subtraction. The quote-checked page test can return
either Boolean because it only permutes three initially zero buffers.

`PublicKey::verify` reaches each algorithm's verification through a function
pointer, and a key keeps its encoding in a `WaitOnce`, which
`Rind/X86_64/RsaDispatch.lean` models for these algorithms and for key
loading, a load leaving the cell empty. On aarch64 Linux and macOS,
`Rind/Aarch64/RsaMont.lean`'s `mont_products` proves the Montgomery
products for `MontArgs`'s inputs from the Lean `bn_mul_mont_sail` dispatch
proof on Arm's Sail model through `aapcs64_call`. `admin/prove` writes the shared verification,
key loading, private operation, signing and OAEP proofs for aarch64 from the
x86_64 files, omitting x86_64 sections and keeping those
marked `rsa_vg`: every aarch64 CPU loads `R² mod n` with
pyca/verified-garbage's `vg_rsa_public_precompute`. `Rind/Aarch64/VgRsaAudit.lean`
checks the printed program and contract, then supplies its runs on Arm's Sail
model to `Rind/Aarch64/VgRsa.lean` through the closed `aapcs64_call.vgrsa` rule.
Its `rsa_signature_from_{pkcs1,spki}_closed` and
`rsa_key_pair_from_{pkcs1,pkcs8}_closed` are the signature API's DER loaders
with those runs supplied, assuming only `Runs` and the entry guard.
The loader computes `-n⁻¹ mod 2⁶⁴` with s2n-bignum's
`bignum_negmodinv`, whose HOL Light theorem `Rind/Aarch64/S2nRsa.lean`
restates. `Rind/Aarch64/Rsa.lean` composes them with `mont_products` into
the signature API's PKCS#1 v1.5 and PSS SHA-256 verification theorems and
panic freedom of public and private key loading, verification and signing.

On x86_64 and aarch64, `RsaPadding.lean` proves that `encode_pss_sig`
implements RFC 8017's EMSA-PSS-ENCODE for the salt drawn by the random
source. It covers a short output buffer and a failed draw. Both targets
pin SHA-256 witnesses for PSS encoding and OAEP encoding and decoding
in `Axioms.lean`. The encoders use a 32-byte system draw in these witnesses.

On aarch64, `RsaPrivKey.lean` proves which components `RsaPrivateKey::new`
accepts and the CRT relations and Montgomery constants of the returned key.
The constructor requires neither primality nor equal prime widths.
The constructor also uses generated s2n-bignum contracts for `word_recip`,
`bignum_optsub`, `bignum_montifier`, `bignum_montredc`, `bignum_mul` and
`bignum_bitsize`.

`RsaLoad.lean` proves the aarch64 `SigningKey` loaders over the shared
`Rind.Der.Keys` decoders and the constructor above. Given `Runs` and the
entry guard, PKCS#1 and PKCS#8 load exactly when decoding succeeds and
the integers meet `CanLoad`. Raw components also require that neither
public integer starts with a zero byte. `PrivKeyIs` ties every stored
integer to its input. `RsaPrivKey.lean` proves that `public_key` returns
that key's public part and `modulus_len_bytes` gives RFC 8017's octet
length for a key satisfying the public invariant.

On aarch64, `RsaExp.lean` proves the translated `PosInt::mont_exp` over
`MontProducts` and all four s2n-bignum table gathers. `RsaWindow.lean`
shares the bit extraction, table and power lemmas with x86_64. The proof
covers an empty exponent and the initial partial window. Each subsequent
five-bit window runs two pairs of squarings, squares once more and
multiplies by the selected power. The quote-checked model of `zeroise`
returns a zeroed table. The result does not depend on its contents.

`RsaPrivate.lean` proves checked CRT exponentiation for keys satisfying
`PrivKeyInv` with 16- or 32-word factors, covering balanced RSA-2048 and
RSA-4096. It proves the `WrongLength` and `Fault` cases as well as success.
`RsaSign.lean` composes it with PKCS#1 v1.5 and PSS for SHA-256, SHA-384
and SHA-512 under the entry, hash, input and output bounds, and for PSS
the salt draw contract. The SHA-256 witnesses use a 2048-bit key.
The shared `RsaLoad.lean` and `RsaDispatch.lean` proofs cover the signature
API's three `KeyPair` loaders and six signing algorithms. The quote-checked
dispatch uses Aeneas's translation of `Signature::as_ref`. Signing assumes
`RsaKeyPairOf`, 16- or 32-word factors, the entry and hash contracts and
messages of at most `maxInput` bytes. PSS also assumes that `getrandom`
returns on the digest-length salt buffer, including an error return.
`Rind/Aarch64/Rsa.lean` derives panic freedom under the same hypotheses, and
its `rsa2048_pkcs1_sha256_sign_spec` and `rsa2048_pss_sha256_sign_spec` derive
the 16-word factors from a 2048-bit modulus whose factors are primes of at
most 1024 bits.

RSA's private operation on x86_64, in `Rind/X86_64/RsaPrivate.lean`:
`private_op_spec` proves that `RsaPrivateKey::private_op` refuses with
`WrongLength` a c not below N, and otherwise returns RSASP1 of c in its CRT
form, `rsasp1Crt` in `Rind/Rsa.lean`, which raised to E modulo N is c, or
refuses with `Fault` where it is not. It holds for a key meeting `PrivKeyInv`,
the values `RsaPrivateKey::new` computes, given the CPU check results and
`MontProducts` at the modulus's width. Where the key set
pyca/verified-garbage's AVX-512 IFMA CRT up, the CRT is VG's, through the
theorem `ifma_crt_spec`, which `Rind/X86_64/VgRsa.lean` derives from that
project's Lean proof. Otherwise `CrtProducts` supplies the products and the
selected exponentiation rules at the common factor width, two to 64 words.
`private_op_rsa3072_spec` and `private_op_fallback_spec` cover the 24-word
path with and without BMI2 and ADX. `private_op_padded_spec` covers 17-word
factors at a stride of 20 words.
`private_op_rsa2048_spec` discharges the products using
s2n-bignum's Karatsuba routines at 16 and 32 words. `private_op_rsa4096_spec` does the same for RSA-4096 on Linux
with BMI2 and ADX. The fault check uses `mont_products` at 64 words.
On AVX2 without BMI2 and ADX, `private_op_rsaz_spec` proves the same
checked operation for 16-word factors. `RsazPosInt.lean` connects the
fixed arrays to `PosInt`. Key loading proves that reading either exponent
at the common factor width preserves its value.
For 32-word primes and a 64-word modulus, the constructor proves that a
key without VG precomputation has no IFMA token. `Rind/X86_64/RsaExp.lean` proves
`mont_exp`'s fixed-window exponentiation across the CPU tiers, and
`Rind/X86_64/RsaGather.lean` its table gather on both paths `HaveAvx2::check`
picks, using the same AVX2 and scalar routines as the point selects.
`Rind/X86_64/RsaPrivKey.lean`'s `rsa_private_key_new_spec` proves that
`RsaPrivateKey::new` accepts exactly `PrivKeyOk` and returns a key meeting
`PrivKeyInv` that holds the supplied components (`PrivKeyLoaded`).
The public key must meet `KeyOk`, with the modulus at least 2047 bits.
Both primes must be odd, p of 1017 to 4096 bits (128 to 512 bytes), q of
2 to 4096 bits, and d of at most 8192 bits. The components must meet
RFC 8017's `CrtRelations`, from `Rind/RsaCrt.lean`, which imply the reduced
exponents and inverse fit their primes. Primality is unchecked. Unequal widths work because the
exponent checks use each prime's own width and the CRT uses the wider one.
The Montgomery table set by `IfmaCrt::new` satisfies `CrtTable`, which
`CrtTable.toVg` relates to VG's precomputation. `IfmaCrtInv` holds given that
`HaveAvx512ForRsa`'s CPU check returns, for AVX-512 IFMA
(`IfmaCheckReturns`), and `MontProducts` at the wider prime's
width. Below it, the file proves
`exponents_agree` and the `PosInt` routines key loading runs, among them
`fit` and `reduce_even`.

RSA key pairs loaded on x86_64, in `Rind/X86_64/RsaLoad.lean`:
`rsa_key_pair_from_pkcs8_spec` and `rsa_key_pair_from_pkcs1_spec` prove
that `KeyPair::from_pkcs8` and `from_pkcs1`, as `RsaDispatch.lean` models
them over the translated `SigningKey::from_pkcs8_der`, `from_pkcs1_der`, and
`SigningKey::public_key`, return and load exactly when `pkcs8PrivateComponents` or `privateComponents`
respectively decodes the DER and the decoded integers meet `CanLoad`
(`KeyPairLoad`). The exponent must occupy at most eight bytes, and the
big-endian values must meet `PrivKeyOk`. The returned key pair holds those
integers, with its own public key (N, E) (`RsaKeyPairOfV`).
`rsa_key_pair_from_components_spec` also identifies the key pair when
`KeyPair::from_components` succeeds. Below them, `signing_key_from_unsigned_spec`,
`signing_key_from_components_spec`, `signing_key_from_pkcs8_der_spec`, and
`signing_key_from_pkcs1_der_spec` prove `SigningKey`'s loaders, over
`from_secret_bytes_any_spec` and `posint_from_bytes_any_spec`, which read
integers of any length, given `MontProducts` at the wider prime's width.
They assume `Runs`, the entry guard, and `IfmaCheckReturns`; the DER key
pairs' theorems assume `LinuxBuild` for `bn_mulx4x_mont` when the CPU has
BMI2 and ADX. This and `Runs` give `MontProducts` at every width through
`mont_products`.
`rsa2048_key_pair_from_pkcs1_spec` and `rsa2048_key_pair_from_pkcs8_spec`
drop `LinuxBuild` for DER whose decoded primes have 1024 bits, on a CPU
with BMI2 and ADX, whose products at their 16 words are s2n-bignum's Karatsuba routines.

On x86_64, `Rind/X86_64/RsaDispatch.lean` and `Rind/X86_64/RsaSign.lean`
prove the signature API against RFC 8017 for all six SHA-2 signing statics.
`RsaHash` selects SHA-256, SHA-384 or SHA-512, its `DigestInfo`, digest
length, and translated signing methods. For any pair meeting `RsaKeyPairOf`,
whose factors the loader does not test for primality:

- `rsa_pkcs1_sign_spec` returns RSASSA-PKCS1-V1_5-SIGN.
- `rsa_pss_sign_spec` returns RSASSA-PSS-SIGN with the same hash for MGF1
  and the digest-length salt drawn by the system source, or `RngFailed` if
  that draw fails. The stored bit length equals the reconstructed modulus's
  bit length. The private loader's 2047-bit minimum leaves room even for
  SHA-512 and its 64-byte salt.
- Both use RSASP1 by the CRT and return `Fault` if the result raised to
  the public exponent fails the check against the encoded representative.
  The `rsa2048_` and `rsa4096_` variants discharge the products and
  half-width primes on BMI2 and ADX, with `LinuxBuild`
  for RSA-4096. The general theorems take the same product and dispatch
  premises as `private_op_spec`.

Each static's own theorem, such as `rsa_pss_sha256_sign_spec`, also takes
both factors as prime. From the loader's `CrtRelations`, `Rind/RsaCrt.lean`
then proves the CRT operation equal to `m^d mod n` and inverted by `e`, so
the theorem rules `Fault` out and states no CRT. PKCS#1 v1.5 signing returns
`m^d mod n` of its encoding (`Pkcs1SignedValid`), and PSS signing HACL*'s
`rsapss_sign` under `(n, e, d)` (`PssSignedValid`).

The shared lemmas take `RsaHash.Pkcs1Spec` or `RsaHash.PssSpec`, which supply
a `HashSpec` and connect it to the translated method without hash-specific
axioms. They are separate so that PSS does not rest on PKCS#1 v1.5's
`DigestInfo`.
Each per-hash theorem assumes `Runs`, `IfmaCheckReturns`, messages of at
most `maxInput` bytes and the selected hash's dispatch conditions.
For example, `rsa4096_pkcs1_sha256_sign_spec` takes `Sha256Blocks` and
depends only on SHA-256 compression axioms for its hash. The SHA-384 and
SHA-512 variants take `RunsSha512`. PSS also assumes that the system
draw returns on the zeroed salt buffer. The proof tracks the salt through
the padding and separator writes and the signature through `Buffer::from_slice`.

`Rind/X86_64/RsaGenerate.lean` proves what a successful `KeyPair::generate`
or `DecryptingKey::generate` returns for every supported size. The key
meets `RsaKeyPairOf`, including RFC 8017's CRT relations, at the requested
bit length with e = 65537 and each prime fitting half that width.
The proof that d < lcm(p − 1, q − 1) connects the translated word loops to
the arithmetic lemmas in `RsaExponents.lean`. It covers binary GCD, both
exact divisions and inversion modulo 65537. Aeneas translates
the search for the primes, bit forcing, parsing, the masked swap, derivation
of d, dp and dq, and the product and constructor. The proof assumes nothing of
the draws, of `is_prime`, or of the coefficient words from `mod_inverse`, whose
CRT relation the constructor validates. The claim is `Yields` (`Rind/Yields.lean`): of any key the
search returns. It excludes randomness, probabilistic primality, panics and
termination.

OAEP's encoding and decoding on x86_64 and aarch64, in `RsaOaep.lean`,
against `Rind/Rsa.lean`'s `emeOaepEncode` and `emeOaepDecode`, RFC 8017's
EME-OAEP (section 7.1.1 step 2 and section 7.1.2 step 3), over any hash
meeting `HashSpec`, for buffers of at most 1024 bytes:

- `encode_oaep_spec`: `pkcs1::encode_oaep` writes the encoding of the
  message under the label for the seed returned by the length-preserving
  draw on the original seed region. It returns `WrongLength` before the draw
  exactly where the spec refuses, and `RngFailed` when the draw fails.
- `decode_oaep_spec`: `pkcs1::decode_oaep` writes the decoded message to the
  front of its output without resizing it and returns the message, or refuses with `DecryptFailed`
  exactly where the spec refuses. It scans the padding to its end, choosing
  by masks, which the functional spec does not state; it assumes the entry
  guard is held, as `Digest::ct_equal`'s proof does.

On x86_64 and aarch64, `RsaOaepApi.lean` models the OAEP API's algorithm pointers
and their calls on live keys. Aeneas translates the
operations from `high::rsa` down and the returned buffers' `AsRef`.
`RsaOaepLoad.lean` proves the PKCS#1, SPKI and component public loaders
and the PKCS#1 and PKCS#8 private loaders. A key must meet the corresponding
signature loader's conditions and the 2048-bit OAEP minimum. The returned
key binds the supplied algorithm and, for decryption, its own public key.
`RsaDer.lean` proves `to_pkcs1_der_spec` over the translated encoder.
The canonical PKCS#1 public DER fits the 1088-byte buffer even at the
maximum width. Drop is outside the model.

- `rsa_oaep_encrypt_spec` proves that `oaep::EncryptingKey::encrypt` on a
  key meeting `KeyLoaded` returns `rsaesOaepEncrypt` for the seed the system
  source drew. The leading zero octet puts the encoded message below the
  modulus. The length and randomness errors are the encoder's.
- `rsa_oaep_decrypt_spec` proves that `oaep::DecryptingKey::decrypt` on a
  key meeting `RsaKeyPairOf` returns `rsaesOaepDecrypt` by the CRT. It
  reports `Fault` if an in-range ciphertext of the right length fails
  the private operation's check, and `DecryptFailed` for every other
  refusal, including a wrong length or an out-of-range representative.
- `rsa_oaep_decrypt_valid_spec` proves for prime factors that it decodes
  `c^d mod n` and never reports `Fault`.

Both operations assume `Runs`, `HashSpec`, the hash initializers' contracts
and the hash's input bound for the label. Encryption assumes the system
draw returns on a zeroed seed buffer. Decryption assumes the entry guard.
On aarch64, `mont_products` supplies the Montgomery products and decryption
requires 16- or 32-word factors, covering balanced RSA-2048 and RSA-4096.
On x86_64, both operations assume `IfmaCheckReturns` and `MontProducts` at
the modulus width. Without IFMA, decryption takes the same `CrtProducts`
premise as signing at the larger factor's width. The model binds SHA-1, SHA-256, SHA-384 and
SHA-512. The witnesses instantiate the hash hypotheses with SHA-256.
