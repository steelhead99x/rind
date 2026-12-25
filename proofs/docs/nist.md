# P-256, P-384 and P-521

On armv7, `Rind/Armv7/Nist/` proves the P-256 operations on eight
32-bit limbs. `Pack` and `Coordinates` connect them to the 64-bit words of
the shared point representation. `Wide` and `Square` prove the exact
512-bit intermediates. `Prime` bounds the signed columns throughout the
sparse reduction, and `Scalar` proves cancellation a word at a time for
the order. Both use `Montgomery` for the last conditional subtraction.
`Invert` and `ScalarInvert` check the two exponentiation chains, including
every index into the scalar power table. `Jacobian` and `Group` prove
the coordinate formulas against `nist.add`, including the zero Z that
mixed addition returns on equal or opposite finite inputs. `Multiply`
checks the signed Booth windows and variable-base multiplication.
`Row`, `Comb`, `Generator` and `Base` prove the constant-time scan of each
of the 43 generator rows, the signed radix-64 expansion, and fixed-base
multiplication through `p256_scalarmulbase`.
`Rind/Armv7/P256Multiply.lean` uses the variable-base proof and the shared affine
conversion to prove the multiplication called by `p256_agree`.
`P256Scalar` connects the four-word scalar operations to the 32-bit
order proofs. `Mux` covers the mask and the word selection used to
decompress SEC 1 points. The shared key-loading and ECDSA proofs run
over those contracts, the ARMv7 SHA-256 proof and the DER decoders.
`Nist/Axioms` pins the dependencies of the public API theorems below.
The arithmetic relies on the quoted fiat-crypto synthesis lemmas for
32-bit limbs. The Rust printer and the importer's edits are trusted.

On armv7, `Rind/Armv7/Nist/P384/` checks the P-384 operations on twelve
32-bit limbs. `admin/prove` replays the common product, square, scalar
reduction and Jacobian proofs over P-384's translation. `Prime` proves
the sparse reduction for 2³⁸⁴ − 2¹²⁸ − 2⁹⁶ + 2³² − 1. `Invert` checks the
field addition chain. `ScalarInvert` checks all 96 digits of n − 2 against
the Rust exponent, including the use of the Montgomery encoding of one for
zero digits. The order dispatch proves its inputs reduced before calling
fiat-crypto. `Row` proves the scan of both 16-entry tables, with 12 words
per affine point and 18 per Jacobian point. `Precomp` verifies the chain
that builds P through 16P and its packing into the scan table. `Multiply`
proves all 77 Booth windows of variable-base multiplication for a scalar
below n. At a nonzero digit the shifted prefix cannot equal that digit
modulo n, so the incomplete addition formula never has to double.
`P384Keygen` checks the 3,840-word generator table and the comb. The
agreement and signature proofs include PKCS#8 and SEC 1 key loading,
fixed-length and DER signatures, and verification with uncompressed,
compressed and hybrid SEC 1 keys. `P384Decompress` checks the square root
and parity choice. `EcdsaPublicKey` composes it with both verification
algorithms, including the four cached slices of a reused public key.
`Nist/P384/Axioms` pins these dependencies.
`Rind/Armv7/Sha512.lean` proves SHA-384 through the `Hash` trait under
`RunsSha512`, over the same block and context proofs as Ed25519.

On armv7, `Rind/Armv7/Nist/P521/` proves the P-521 backend. Its field
uses 19 Solinas limbs of 27 or 28 bits. `Fiat` quotes the tight and loose
bounds at every position. `Cut` extracts each digit from one or two words,
and `Normalize` proves that subtracting p and conditionally adding it back
produces the canonical nine-word encoding. `Invert` checks the field
addition chain. Scalars use 18 full 32-bit limbs. `Fold` reduces a
576-bit input modulo n in two passes. `Montgomery` checks each product
row and the cancellation of its low word. `ScalarInvert` checks the
four-bit windows of n − 2, including skipped leading zeros.

`Multiply` proves variable-base multiplication, including reflection above
n/2 and the signed Booth windows. The generator comb scans the same
18-word row width as P-384's Jacobian table. `PublicSum` handles infinity,
equal points and inverses in the accumulator shared by the width-5 NAF
walk and the four cached slices. `P521Walk` connects these proofs to
verification. The agreement and SHA-512 ECDSA theorems below also hold
on armv7, including PKCS#8 and SEC 1 key loading, all three SEC 1 point
forms for verification and both signature encodings. The SHA-512 proof
requires each borrowed message slice to fit in 32 bits.
`Nist/P521/Axioms` records the assumptions for each API theorem.

P-256 ECDH on x86_64 and aarch64, from the same `PrivateKey` to s2n-bignum's
routines, in `Rind/X86_64/P256Agreement.lean` and `Rind/X86_64/P256AgreementKeyLoad.lean`, which
`admin/prove` also writes for aarch64. Key generation multiplies the
generator as each target's `Rind/<Arch>/P256Base.lean` states it: aarch64 by
s2n-bignum's `p256_scalarmulbase`, and x86_64 by rind's Booth driver, which
selects each table row's point by rind's Rust select and adds it by aws-lc's
mixed addition, `ecp_nistz256_point_add_affine` or its BMI2 and ADX form,
which `Rind/X86_64/AffineProof.lean` proves. The API proofs cover

- `p256_generate`: the key's scalar is the system source's first draw, read
  big-endian, if that is in [1, n), it holds its public key, and the key is
  refused if that draw fails. After a draw out of range it claims only that
  any key returned has a scalar in [1, n), since the model of
  `getrandom::fill` is a function of its buffer and says nothing of a redraw.
  `drawKey_first` in `Rind/X86_64/Rng.lean` covers redraws for any source: the
  first of up to 64 draws in range is the key's, unless a draw fails first;
- `p256_from_scalar`: a loaded key's scalar is the 32 given bytes, read
  big-endian, refused unless they are 32 bytes and in [1, n), and it holds
  its public key;
- `p256_from_pkcs8`, `p256_from_sec1`: a key loaded from PKCS#8 or SEC 1 is
  refused unless `Rind/Der/Keys.lean`'s `decodeSec1Pkcs8` or `decodeSec1`
  decodes it, below, and then unless the private key it holds, read
  big-endian at any length, is in [1, n) and the public key it may hold is
  the scalar's, X9.62 uncompressed, compressed, or hybrid (`ecLoadDer`, in
  `Rind/X86_64/KeyLoad.lean`); otherwise the key's scalar is that private
  key, and it holds its public key;
- `p256_public_key`: the public key a key holds is the X9.62 uncompressed
  encoding of the scalar times G;
- `p256_agree`: a peer key is refused unless it is a 65-byte uncompressed
  point whose coordinates are below p and on the curve, and otherwise the
  secret is the 32 big-endian bytes of the x-coordinate of the scalar times
  that point, or a fault unless that is a finite point on the curve;
- `p256_shared_secret`: the secret's bytes are those.

On those two targets every P-256 API theorem, ECDSA's below included, covers pyca/verified-garbage's
P-256 too, which rind takes on x86_64 with BMI2, ADX, AVX, and AVX2 and on
every aarch64 CPU. Verification switches to rind's four-slice path once
the key's table is ready. Each theorem assumes `RunsP256`, that VG's checks return, which
read no input (on aarch64 also that VG's routines compute rind's spec, which
`Rind/Aarch64/VgCurveAudit.lean` proves), and proves both what rind's own code and what VG's routine
computes, the latter from `Rind/<Arch>/VgP256.lean`'s theorems, which use
VG's theorems, and `Rind/VgP256.lean`, which proves VG's spec of P-256 is
the one stated here. `p256_agree` takes a scalar below n, as every key
`p256_generate`, `p256_from_scalar`, `p256_from_pkcs8`, and `p256_from_sec1`
make has, since VG's ECDH refuses any other.

The P-256 encodings, public keys, compressed-point decompression, ECDH and
SHA-256 digest conversion these theorems state are HACL*'s `Spec.P256`, as
`Rind/HaclP256.lean` transliterates it: `Rind/X86_64/P256Hacl.lean`, which
`admin/prove` also writes for aarch64 and armv7, proves which inputs each
accepts and what it gives for them the same. Which error refuses the others is
rind's own, and so is the hybrid form, which HACL* lacks.

HACL* has neither P-384 nor P-521, so theirs, and ECDSA on them, are proven
equal to the [Archive of Formal Proofs' SEC 1](https://github.com/isabelle-prover/mirror-afp-devel/blob/0e7ecfb4006aeae4b694816c1d291a710c4367ab/thys/Crypto_Standards/SEC1v2_0.thy),
as `Rind/AfpSec1.lean` transliterates it. That file proves both curves'
ECDSA in `Rind/Nist.lean` equal to it, and `Rind/X86_64/NistAfp.lean`, copied
the same way, proves the rest as `P256Hacl.lean` does. P-521's digest conversion
equals SEC 1's for a digest of at most 65 bytes, longer than any hash here gives.
The hybrid form stays rind's own here too: `x962Hybrid` states it once for
every curve.

`p256Pow` is HOL Light's `group_pow p256_group`, defined as HOL Light does
once for the NIST curves in `Rind/Spec.lean`, and `Rind/NistGroup.lean`
proves it is multiplication in Mathlib's group of points on such a curve. `Rind/P256Multiples.lean` proves G's order n: the kernel
computes (n - 1)·G by doubling and adding, checking each step's coordinates
against the group law, and finds -G, and `Rind/N256Prime.lean` proves n
prime. So a scalar in [1, n) times G is a finite point. `p256_order` gives
every finite point order n too, by `Rind/NistOrder.lean`'s count of the
curve's points, but `p256_agree` does not yet use it to rule out its fault
case for the peer's point.

P-256 ECDSA with SHA-256 and fixed-length signatures on x86_64 and aarch64,
from the signature API's `ecdsa::KeyPair` and `ecdsa::PublicKey` to s2n-bignum's
routines, in `Rind/X86_64/P256Signature.lean` over
`Rind/X86_64/P256Ecdsa.lean`, which `admin/prove` also writes for aarch64,
over each target's generator multiplication, as for ECDH, and its check of a
key pair's public key, `Rind/<Arch>/P256KeyCheck.lean`: aarch64 compares it
with the key's own encoding, and x86_64 compares an uncompressed one's point
with the generator multiplication's Jacobian result, without encoding it:

- `p256_ecdsa_generate`: the key pair's scalar is in [1, n), it holds the
  public key below, and generation is refused only if the system source's
  draws fail;
- `p256_ecdsa_from_scalar_and_public_key`: a scalar that is not 32 bytes
  is refused, so is one outside [1, n), and so is a public key that is neither
  X9.62 encoding, uncompressed, compressed, or hybrid, of the scalar times G, and
  otherwise the key pair's scalar is the scalar, and it holds the public key
  below;
- `p256_ecdsa_from_pkcs8`, `p256_ecdsa_from_sec1`: a key pair loaded from
  PKCS#8 or SEC 1 is refused as `p256_from_pkcs8`'s key is, and otherwise
  its scalar is the private key the DER holds, and it holds the public key
  below;
- `p256_ecdsa_sign`: a signature signing returns is 64 bytes, the big-endian
  r and s of the ECDSA signature of the message's SHA-256 under the scalar,
  for some nonce in [1, n), neither zero, and signing is refused only if the
  nonce's random input cannot be drawn;
- `p256_ecdsa_key_pair_public_key`: the public key's bytes are the X9.62
  uncompressed encoding of the scalar times G;
- `p256_ecdsa_public_key_new` (in `Rind/X86_64/EcdsaPublicKey.lean`): a
  public key is refused unless it is a 65-byte uncompressed point whose
  coordinates are below p and on the curve, a compressed point SEC 1's
  decompression takes (`P256Decompress.decompress`), or a hybrid point whose prefix
  agrees with its y's parity and whose uncompressed form is such a point
  (`P256.sec1Outcome`), and otherwise its `verify` accepts exactly the
  signatures ECDSA verifies with that point: 64 bytes, r and s in [1, n), and the x-coordinate of
  e/s·G + r/s·Q, a finite point, equal to r mod n;
- `p256_ecdsa_key_pair_verify`: a key pair's public key verifies the same
  way, with its point the scalar times G;
- `p256_ecdsa_public_key_new_asn1` (in `Rind/X86_64/EcdsaPublicKey.lean`): a
  public key for `P256_SHA256_ASN1` is refused the same way, and otherwise
  its `verify` accepts exactly DER's `Ecdsa-Sig-Value` of an r and s ECDSA verifies with that point, each
  INTEGER in its fewest bytes (`derSig`).

The ECDSA signing dispatch is modeled for all 18 exported `sign::*` descriptors in `Rind/X86_64/EcdsaDispatch.lean`. `Rind/X86_64/KeyLoad.lean` and the curve signature modules factor the PKCS#8, SEC 1, and scalar-plus-public-key loaders once per curve. `Rind/X86_64/EcdsaPanicFree.lean` instantiates those facts for every ASN.1 and fixed-width descriptor. `admin/prove` mirrors these modules to aarch64 and armv7 and quote-checks the complete signing matrix.

DER signatures' decoding, `high::ecdsa::der_to_fixed` and the `high::asn1`
parser below it, is the same Rust on every target, generic over no curve, so
`admin/prove` translates it once, into `Rind/Der/{Types,Funs}.lean`, which
each target's `TypesExternal.lean` imports and `FunsExternal.lean` links as
its own `der_to_fixed`. `Rind/Der/EcdsaSig.lean` proves `der_to_fixed_correct`:
with `fixed` two halves of L ≤ 16000 bytes, it accepts exactly `derSig r s`
for r and s below 256^L, a SEQUENCE of two INTEGERs, each length definite and
in its fewest bytes, each INTEGER nonnegative and in its fewest bytes, with
nothing after, and writes r and s big-endian into the halves; any other input
it refuses. A total-correctness statement, it also shows the decoding never
panics; the translation has no loop or recursion, so its work is a fixed
number of slice operations, none longer than the input. `der_verifies_iff` turns that into the verdict
above for any check, such as ECDSA's, that holds only of r and s that fit L
bytes. The decoding translation leaves the ASN.1 encoding methods and
`Debug` opaque. The x86_64 RSA translation includes the encoder for the
public key cached by OAEP. `Rind/Der/FunsExternal.lean`
takes `low::ct::into_public` at `bool`, the identity, since Aeneas writes the
`==` passed to it as a `Prop`.

DER key containers' decoding is translated there too: `sec1::decode` and
`decode_pkcs8`, which load EC keys from SEC 1 and PKCS#8,
`rsa::pkcs1_components` and `spki_components`, which read an RSA public key
from PKCS#1 and `SubjectPublicKeyInfo`, each target's `FunsExternal.lean`
linking them, with the curve OIDs `Rind/Der/Oid.lean` evaluates, and
`rsa::private_components` and `pkcs8_private_components`, which read an RSA
private key's integers from PKCS#1 and PKCS#8 for `SigningKey::from_pkcs1_der`
and `from_pkcs8_der`, both of which x86_64's translation reaches, its
`FunsExternal.lean` linking them. All ML-DSA targets also link
`ml_dsa::decode_pkcs8` and `decode_spki` for RFC 9881 private and public keys.
`Rind/Der/Keys.lean` states each as a pure reader over the input
(`decodeSec1`, `decodeSec1Pkcs8`, `pkcs1Components`, `spkiComponents`,
`privateComponents`, `pkcs8PrivateComponents`, `decodeMlDsa`, `decodeSpki`) with a total-correctness spec
(`sec1_decode_spec`, `sec1_decode_pkcs8_spec`, `pkcs1_components_spec`,
`spki_components_spec`, `private_components_spec`,
`pkcs8_private_components_spec`, `ml_dsa_decode_pkcs8_spec`, `ml_dsa_decode_spki_spec`), so no input panics or
diverges, and its work is a fixed number of steps over the input, the only
loops `ObjectId::is_one_of`'s over the algorithms its caller names and
`Integer::into_usize`'s over at most a usize's bytes. It then states DER of
each container as an encoder and proves that whatever the readers accept is
that encoding of the container they parse, whose fields hold what they return
(`decodeSec1_der`, `decodeSec1Pkcs8_der`, `pkcs1Components_der`,
`readSpki_der`, `decodeSpki_der`, `privateComponents_der`, `pkcs8PrivateComponents_der`, `decodeMlDsa_der`):
minimal lengths and INTEGERs, no trailing octets at any
level, a BIT STRING with no unused bits, an empty NULL, and the algorithm,
its parameters, and the curve compared whole. A PKCS#8 document's
`attributes`, which rind skips as aws-lc does, are opaque octets under their
checked tag and length. One EC key still has several such containers, since
SEC 1's curve and public key are optional and PKCS#8 adds `attributes`.

`ecdsaP256Sign` and `ecdsaP256Verifies` in `Rind/Spec.lean` are FIPS 186-5's,
over `p256Pow` and `p256Add`. `Rind/P256Multiples.lean` proves, from
`Rind/NistGroup.lean`'s group, the group laws used to prove that both the
windowed twin multiplication and the four-slice sum compute e/s·G + r/s·Q,
and `Rind/N256Prime.lean` that n is prime, so
every nonzero scalar has an inverse. The sum also needs Q's order n. A key
pair's Q is its scalar times G, whose order follows from G's. A parsed public
key's is any point on the curve, whose order n is `p256_order`, HOL Light's
`P256_GROUP_ELEMENT_ORDER`: Mathlib has no Hasse bound to count the curve's
points, so `Rind/NistOrder.lean` counts them elementarily. Each x gives at
most two points, so the group has at most 2p + 1 < 3n; n divides its order,
as G has order n; and an order of 2n would give a point of order 2 by Cauchy,
whose x would be a root of x³ - 3x + b mod p, which the kernel checks has
none. So the order is n, a prime. The message's
SHA-256 is FIPS 180-4's (`sha256E`), through the SHA-256 proof below, so
signing and verification take its `Sha256Blocks` and messages of at most
`maxInput` bytes. Signing draws nonces until r and s are both
nonzero, with no bound, so `p256_ecdsa_sign` says what a returned signature
is, not that one returns. The nonces come from RFC 6979's HMAC-DRBG, hedged
with 16 bytes from the system source. `drbg_sha256` in
`Rind/X86_64/Rfc6979.lean` proves what signing needs of the translated
wrapper, `Drbg`, so the theorem does not assume it. Instantiation and
each draw preserve the digest length, including the deferred update before
each draw after the first. Signing uses only `Drbg`'s
`DrawsAt` contract. It rules out a panic and preserves the invariant, allows
an inner `RngFailed` error and makes no distribution claim. The system source need only return on the
zeroed buffer the code supplies, 16 bytes for the hedge and 32, 48 or 66
for key generation. The inner result may be an error. `Held` assumes that
the entry guard holds. Each key keeps a value in a lock-free `ReuseCache`,
whose methods `Rind/ReuseCache.lean` proves from
`Rind/ReuseCache/TypesExternal.lean`'s contract for its atomics and cell. A
verifying key's keeps only the four slices of its point (`Caches` in `VKey`),
and a signing key's only a 65-byte uncompressed encoding of its scalar times G
(`KeepsPublicKey` in `SigningKeyOf`). Each is its key type's one invariant,
which only the module defining it can see through. Loaders establish them,
`vk_clone_spec` preserves the verifying key's, and each theorem that may
store a value proves that it satisfies them, as
`Rind/X86_64/P256KeyCheck.lean` does of a checked encoding on x86_64
(`is_public_key_of`). Only the length and the bytes in use matter.

P-384 ECDH's agreement on x86_64 and aarch64, from the same `PrivateKey` to
s2n-bignum's routines, in `Rind/X86_64/P384Agreement.lean`, which `admin/prove` also
writes for aarch64:

- `p384_agree`: a peer key is refused unless it is a 97-byte uncompressed
  point whose coordinates are below p and on the curve, and otherwise the
  secret is the 48 big-endian bytes of the x-coordinate of the scalar times
  that point, or a fault unless that is a finite point on the curve;
- `p384_shared_secret`: the secret's bytes are those.

P-521 ECDH's agreement on x86_64 and aarch64, from the same `PrivateKey` to
s2n-bignum's routines, in `Rind/X86_64/P521Agreement.lean`, which `admin/prove` also
writes for aarch64, over s2n-bignum's `p521_jscalarmul` and
`Rind/X86_64/P521Msm.lean`'s `Field.as_affine_spec`, the conversion of its
Jacobian result to affine coordinates:

- `p521_agree`: a peer key is refused unless it is a 133-byte uncompressed
  point whose coordinates are below p and on the curve, and otherwise the
  secret is the 66 big-endian bytes of the x-coordinate of the scalar times
  that point, or a fault unless that is a finite point on the curve;
- `p521_shared_secret`: the secret's bytes are those.

P-521's key generation on x86_64 and aarch64, in `Rind/X86_64/P521Agreement.lean`
and, from PKCS#8 and SEC 1, `Rind/X86_64/P521AgreementKeyLoad.lean`, which
`admin/prove` also writes for aarch64:

- `p521_generate`: `p256_generate`, at P-521: the scalar is the leftmost 521
  bits of a 66-byte draw, as RFC 6979's `bits2int` reads them;
- `p521_from_scalar`: a scalar that is not 66 bytes is refused, so is one
  outside [1, n), and otherwise the key's scalar is the scalar;
- `p521_from_pkcs8`, `p521_from_sec1`: P-256's, at P-521;
- `p521_public_key`: a key's public key is the X9.62 uncompressed encoding of
  its scalar times G.

rind computes P-521's k·G with its own comb in Rust, P-384's layout: 105
Booth-recoded 5-bit windows added from 27 tables of 1 to 16 times 2^(20j)·G,
with five doublings between the four teeth, by s2n-bignum's `p521_jmixadd`
and `p521_jdouble` on reduced Jacobian coordinates. `Rind/P521Comb.lean`
proves the windows' digits sum to the scalar and that no mixed addition meets
the equal points `p521_jmixadd` excludes, for a scalar below n: the top
window's digit is at most 2, so an equal accumulator would need a scalar of
2^522 - n. `Rind/X86_64/P521Table.lean` has the kernel check the translated
tables against G. `Rind/X86_64/P521Keygen.lean` proves the translated
draw loop above `PrivateKey::from_draw`, which keeps a draw's leftmost
521 bits, and the table lookup is the comb's row select below, which each
target's `Rind/<Arch>/P521Select.lean` states under `Runs`.

P-521 ECDSA with SHA-512 and fixed-length signatures on x86_64 and aarch64,
from the signature API's `ecdsa::KeyPair` and `ecdsa::PublicKey` to
s2n-bignum's routines, in `Rind/X86_64/P521Signature.lean` over
`Rind/X86_64/P521Ecdsa.lean`, which `admin/prove` also writes for aarch64,
over the comb above for k·G and each target's `Rind/<Arch>/P521KeyCheck.lean`:
P-521 has no uncompressed fast path either. The theorems are P-384's, with
66-byte scalars, 133-byte points, 132-byte signatures, and the message's
SHA-512 (`sha512E`), whose 64 bytes ECDSA reads whole:
`p521_ecdsa_generate`, `p521_ecdsa_from_scalar_and_public_key`,
`p521_ecdsa_from_pkcs8`, `p521_ecdsa_from_sec1`, `p521_ecdsa_sign`,
`p521_ecdsa_key_pair_public_key`,
`p521_ecdsa_from_uncompressed`, `p521_ecdsa_key_pair_verify`, and
`p521_ecdsa_from_uncompressed_asn1`, which
`Rind/X86_64/EcdsaPublicKey.lean`'s `p521_ecdsa_public_key_new` and
`p521_ecdsa_public_key_new_asn1` extend to every point form over
`P521.decompress`, SEC 1's decompression, whose root is the right side to
the 2^519 that `FieldElement::sqrt_candidate`'s 519 squarings compute.
`ecdsaP521Sign` and `ecdsaP521Verifies` in
`Rind/Nist.lean` are `Rind/Spec.lean`'s FIPS 186-5 ECDSA at P-521's p, n, and
G. On first use or during cache construction, verification reads
522-digit width-5 NAFs of e/s and r/s over the generator comb's first
table and Q's first eight odd multiples. On reuse, `build_slices_spec`
proves that one batch inversion gives the first four odd multiples of
2^(131j) Q for j from 0 to 3. `Rind/P521Multiples.lean` proves every
finite point has order n, so all 16 entries are finite and each addition
in the build has unequal inputs. `sliced_multiply_spec` splits the
zero-extended 525-digit width-4 NAF of r/s across those rows and adds
the signed comb windows of e/s at offsets 15, 10, 5 and 0. Both walks
compute e/s·G + r/s·Q in Mathlib's group of points, skipping doublings
at infinity and using `public_add_affine`, which `Rind/X86_64/P521Msm.lean`
proves for any points. The theorems assume the same system and
entry checks as P-256, `Drbg` for signing, and the cache invariants for public key encodings
and the four slices.
Loading and cloning preserve the latter, as `Rind/ReuseCache.lean` proves of
the translated cache.

P-384's key generation on x86_64 and aarch64, in `Rind/X86_64/P384Agreement.lean`,
which `admin/prove` also writes for aarch64, as P-256's is on aarch64:

- `p384_generate`: `p256_generate`, at P-384;
- `p384_from_scalar`: a scalar that is not 48 bytes is refused, so is one
  outside [1, n), and otherwise the key's scalar is the scalar;
- `p384_from_pkcs8`, `p384_from_sec1`: P-256's, at P-384, in
  `Rind/X86_64/P384AgreementKeyLoad.lean`;
- `p384_public_key`: a key's public key is the X9.62 uncompressed encoding of
  its scalar times G.

P-384 ECDSA with SHA-384 and fixed-length signatures on x86_64 and aarch64,
from the signature API's `ecdsa::KeyPair` and `ecdsa::PublicKey` to
s2n-bignum's routines, in `Rind/X86_64/P384Signature.lean` over
`Rind/X86_64/P384Ecdsa.lean`, which `admin/prove` also writes for aarch64,
over the comb above for k·G and each target's `Rind/<Arch>/P384KeyCheck.lean`,
which reads its own translation of the public-key check: P-384 has no
uncompressed fast path, so both targets compare a given public key with the
key's own encoding. The theorems are P-256's, with 48-byte scalars, 97-byte
points, 96-byte signatures, and the message's SHA-384 (`sha384E`), through
the SHA-384 proof below, so signing and verification take its `RunsSha512`:
`p384_ecdsa_generate`, `p384_ecdsa_from_scalar_and_public_key`,
`p384_ecdsa_from_pkcs8`, `p384_ecdsa_from_sec1`, `p384_ecdsa_sign`, `p384_ecdsa_key_pair_public_key`,
`p384_ecdsa_from_uncompressed`, `p384_ecdsa_key_pair_verify`, and
`p384_ecdsa_from_uncompressed_asn1`, which
`Rind/X86_64/EcdsaPublicKey.lean`'s `p384_ecdsa_public_key_new` and
`p384_ecdsa_public_key_new_asn1` extend to every point form, as P-256's do.
`ecdsaP384Sign` and `ecdsaP384Verifies` in `Rind/Nist.lean` are
`Rind/Spec.lean`'s FIPS 186-5 ECDSA at P-384's p, n, and G. One-shot
verification in Rust reads width-5 NAFs of e/s and r/s over the comb's
first table and Q's first eight odd multiples. The second verification
builds four rows of 1, 3, 5 and 7 times 2^(96j)·Q in one batch inversion.
`build_slices_spec` proves the invariant that `Caches` requires of a ready
table. `sliced_multiply_spec` splits the 385 digits of the width-4 NAF of
r/s across those rows, including bit 384 in the top row. It interleaves
the four generator teeth at columns 5t, reusing `combAcc` to show their
weights. `Rind/P384Multiples.lean` proves the laws by which the sum is
e/s·G + r/s·Q and that every finite point on the curve has order n
(`p384_order`). Verification adds each term by s2n-bignum's
`p384_montjmixadd` first and compares y's only when the sum's z is zero, which
rind proves for equal or opposite points in Lean on both architectures.
The theorems assume the same system and entry checks as P-256,
and correct cached slices and public key encodings. `drbg_sha384` proves
the nonces' `Drbg`. On x86_64 it takes `RunsHmac512`, since VG keys
SHA-384's HMAC there on CPUs with AVX-512 FP16, and
`Rind/X86_64/P384SignatureAudit.lean`'s `p384_ecdsa_sign_closed` supplies
VG's checked run.

Where pyca/verified-garbage's checks pass, P-384 runs VG's routines: its
`d·G` for key generation and each signature's k·G, on every x86_64 and
aarch64 CPU, and its ECDSA verification until a key's multiples are ready
on x86_64 with AVX2, BMI2 and ADX and on aarch64. `Rind/<Arch>/VgP384.lean` uses
their theorems, as axioms on x86_64 and through the shared ABI rule on aarch64,
and the P-384 theorems assume only `RunsP384`, that the checks return (and on
aarch64 that VG's routines compute rind's spec, which
`Rind/Aarch64/VgCurveAudit.lean` proves), so cover rind's code and VG's alike. VG's contracts state
SEC 1 and FIPS 186-5 over its own transcription, which `Rind/VgNist.lean`
proves rind's for any of its curves that `Matches` one of rind's NIST curves,
and `Rind/VgP384.lean` proves P-384 does, as `Rind/VgP256.lean` does P-256.

rind computes k·G with its own comb in Rust, aws-lc's layout: 77 Booth-recoded
5-bit windows added from 20 tables of 1 to 16 times 2^(20j)·G, with five
doublings between the four teeth. `Rind/P384Comb.lean` proves the windows'
digits sum to the scalar and that no mixed addition meets the equal points
s2n-bignum's `p384_montjmixadd` excludes, for a scalar below n, and
`Rind/X86_64/P384Table.lean` has the kernel check the translated tables
against G. `Rind/X86_64/P384Keygen.lean` proves the translated draw loop, as
`P256.lean` does P-256's. The table lookup is the row select below,
which each target's `Rind/<Arch>/P384Select.lean` states under `Runs`.

`p384Pow` is HOL Light's `group_pow p384_group`, whose group law
`Rind/Spec.lean` defines once for the NIST curves, and `Rind/NistGroup.lean`
proves it is multiplication in Mathlib's group of points on such a curve. `Rind/P384Group.lean` proves p and n prime,
by Pratt certificates that `Rind/Pratt.lean` checks, and G's order n.

The comb's constant-time row select, `bignum_aff_point_select_p384`, on
x86_64 with P-256's and P-521's in `Rind/X86_64/PointSelect.lean`, and on
aarch64 in `Rind/Aarch64/PointSelect.lean`, over the lemmas both share in
`Rind/RowSelect.lean`:

- `bignum_aff_point_select_p256_spec`, `_p384_spec`, `_p521_spec`: x86_64's
  `select`, which Aeneas translates, returns row `index` of a table of 8-,
  12-, or 18-word affine points, counting from 1, or zeros for an index of
  0 or past the last row. It masks the row s2n-bignum's
  `bignum_copy_row_from_table` copies, or for 18-word rows, where
  `HaveAvx2::check` finds AVX2, the AVX2 row copy below, under a branchless
  range mask;
- `bignum_aff_point_select_p384_rows16`: the same on P-384's 16-row comb
  tables, as P-384's key generation takes it.

On x86_64 the table has 64 rows for P-256 and 16 for P-384 and P-521.
The CPU check must return.

On aarch64, Aeneas translates P-384's wrapper, which masks s2n-bignum's
`bignum_copy_row_from_table` under a branchless range mask; its
`bignum_aff_point_select_p384_spec` rests on that routine's HOL Light
contract. P-521's wrapper calls `bignum_aff_point_select_p521_neon`, a
naked NEON routine that loads all 16 rows and keeps the one whose counter
matches the index with BIT. `Rind/Aarch64/PointSelectAsm.lean` proves its
RindIsa program, `RindIsa/AArch64/PointSelect.lean`, returns row `index`
or zeros, keeps x30, and passes the taint check with only X0 and X1
public. `Rind/Aarch64/PointSelectSail.lean` lifts both claims to Arm's Sail
model: whatever the index and table hold, runs with the same pointers fetch
the same PCs and data addresses. `admin/assembly-wrapper-bindings` describes the
call from the Rust wrapper, `Rind/Aarch64/Aapcs64.lean` says what the description
means, and `bignum_aff_point_select_p521_spec` reads the result through
`aapcs64_call.pointselect`, over those Sail runs. Both selects take the exact
table length.

`Rind/X86_64/CopyRow.lean` proves the AVX2 kernel on the program in
`RindIsa/X86_64/CopyRow.lean`. Each 16-word block starts with zero accumulators
and scans every row. The width-18 path takes the last two words in the same
scan. Other tails scan once per word. The program returns zeros when the
zero-based index is out of range. Its entire trace is fixed by the pointers,
stack address and dimensions. The proof uses rind's unaudited x86_64 model.
`admin/assembly-wrapper-bindings` describes the call from the Rust wrapper, and
`CopyRowSpec.lean` reads the result through `sysv_x86_64_call.copyrow`. The scalar fallback uses s2n-bignum's
HOL Light contract. s2n-bignum's row copy alone, for P-521's selects and
RSA's gathers, made P-521 key generation 19% and signing 15% slower, and
RSA-2048 signing 16% and RSA-4096 9% slower, on an Intel Core Ultra 7 270K
Plus (2026-12-20).

Theorems that run an entry guard assume `Runs`: rind's CPU-feature checks
pass, which no input affects. `Rind/<Arch>/P256Table.lean` proves that each
target's generator table holds the multiples of G its generator
multiplication reads, on aarch64 those s2n-bignum's proof of
`p256_scalarmulbase` assumes, and `Rind/<Arch>/P256Base.lean` that its first
row holds G to 32G for one-shot twin multiplication. Its `generator_row`
proves the multiples in every row for four-slice verification. No theorem
assumes anything of the tables.
On x86_64, `Rind/X86_64/P256Base.lean` proves that `base_multiply`, rind's
port of aws-lc's Booth-recoded generator multiplication, computes k·G for k
below n (`base_multiply_spec`, and `jac_base_multiply_spec` before its affine
conversion): `Rind/P256Booth.lean` proves the recoded digits sum to k and that
no addition doubles, and `Rind/X86_64/P256Table.lean` that its 37-row table
holds j·2⁷ⁱ·G. Its table select copies the row with s2n-bignum's
`bignum_copy_row_from_table`, as `Rind/X86_64/PointSelect.lean` proves.
`Runs` also supplies
the result of `HaveBmi2Adx::check` to `p256_point_add_affine_spec` in
`Rind/X86_64/S2nNist.lean`. The two generated bindings connect its in-place
calls to `Rind/X86_64/AffineProof.lean`. For both aws-lc routines (mulq and
BMI2/ADX), Lean proves the four local helpers and all 17 calls. The public
trace tracks the output pointer through XMM0. The System V stack is aligned
to 16 bytes at the call and the 200-byte `POLY` table has the same alignment.
Each Apple routine starts its own section so the helpers' 32-byte alignment
also aligns the entry. `admin/apple-bytes` checks the calls and table against
the Linux objects. The proofs handle either infinity and unequal finite
points, including inverses, by the same field argument as Armv7 in
`Rind/NistJacobian.lean`.
`Rind/<Arch>/Axioms.lean` checks the axioms each theorem rests on.
