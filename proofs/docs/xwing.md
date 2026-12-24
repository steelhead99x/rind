# X-Wing

X-Wing's construction on x86_64, aarch64 and the portable backend, against
draft-connolly-cfrg-xwing-kem as rind pins it, transliterated in
`Rind/XWing.lean` over SymCrypt's FIPS 202 and FIPS 203 specs, in
`Rind/X86_64/XWing.lean`, which `admin/prove` also writes for aarch64 and portable.
Aeneas cannot translate `mid::xwing`'s keys or `impl Algorithm for XWing`,
which are generic over `MlKem768: Params`, so
`Rind/X86_64/XWingModel.lean` models them over the translated combiner,
ciphertext split, SHAKE256 sponge, and X25519 wrappers
(`PrivateKey::from_array`, `PublicKey::from_array`, and
`diffie_hellman_unchecked`, which `Rind/X86_64/X25519.lean` states), and
takes ML-KEM-768's key type and methods as a structure `M`. The theorems take
ML-KEM-768 as contracts on `M`, hypotheses no axiom states, so they hold
whichever backend runs it: `KeygenHolds` (key generation from `d ‖ z` holds
FIPS 203's `ML-KEM.KeyGen_internal`), `PublicHolds` (its encapsulation key
and that key's bytes), `FromBytesHolds` (parsing accepts exactly the keys
`Encaps.KeyCheck` does), `EncapsHolds` (`ML-KEM.Encaps_internal`), and
`CiphertextHolds` and `DecapsHolds` (`ML-KEM.Decaps_internal` of every
1,088-byte ciphertext). All three proofs assume the entry guards in `Runs`
and `RunsSha3`. The assembly targets use `cpuX25519Base o` for key expansion
and encapsulation's `ct_X`, and `cpuX25519 o` for a peer share, under
`CurveIfma o` and `CurveIfmaLadder o` respectively. At both word widths, portable
uses dalek's `mul_base_clamped` for public shares (fixed-base Edwards
multiplication followed by conversion to Montgomery form) and
`mul_clamped` for peer shares (the Montgomery ladder). Both implement
RFC 7748 without a CPU probe.

- `xwing_generate` and `xwing_from_seed`: the key keeps its seed and is the
  draft's `expandDecapsulationKey` of it (`Expands`): ML-KEM-768's key from
  SHAKE256's first 64 bytes, and the X25519 scalar and public key from the
  next 32;
- `xwing_public_key` and `xwing_encapsulation_key_bytes`: its encapsulation
  key's 1,216 bytes are `GenerateKeyPairDerand`'s, `pk_M ‖ pk_X`;
- `xwing_parse_encapsulation_key`: a key of another length than 1,216 bytes
  is refused, and one of that length is accepted exactly when its ML-KEM-768
  half passes FIPS 203's modulus check, with any X25519 half;
- `xwing_encapsulate`: for the 64 bytes the random source drew, the secret
  and ciphertext are `EncapsulateDerand`'s, and a failed draw is refused;
- `xwing_parse_ciphertext`: exactly the 1,120-byte ciphertexts parse;
- `xwing_decapsulate`: every ciphertext decapsulates to the draft's
  `Decapsulate`, small-order X25519 shares included;
- `combiner_spec`: the combiner hashes exactly
  `ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ XWingLabel`, with the transmitted `ct_X` and
  `pk_X` bytes.

`Rind/X86_64/XWingApi.lean`, which `admin/prove` also writes for aarch64 and portable,
discharges the ML-KEM-768 contracts with `MlKemApi`, `MlKemKem` and
`MlKemDecapKey`. All three axiom ledgers pin the five public operations.
The three timed in `rind-bench/benches/xwing.rs` use `rind::kem::XWing`.
TLS's `X25519MLKEM768` concatenates shares and secrets separately.

- `keygen` covers the random draw, SHAKE256 expansion, the X25519 base
  point and construction of the cached public key. A failed draw returns
  before sampling. `from_seed` checks the length and expands the same way,
  preserving even an all-zero seed. Both return the draft's key exactly
  when FIPS 203's nine matrix samples finish, and otherwise diverge without
  failing or panicking. A successful bounded VG key generation witnesses
  all nine finite prefixes. If VG reaches its bound, rind samples from the
  same seed.
- `encapsulate` exports the cached key and reparses the 1,216 bytes before
  drawing randomness. `parse_encapsulation_key` checks length and the ML-KEM
  modulus. VG leaves the key unhashed and undecoded. The other path samples
  the matrix after the checks and diverges if sampling never finishes.
  Encapsulation uses the base point for the ephemeral public key, the ladder
  for the peer share and SHA3-256 for the combiner.
- `decapsulate` exports and reparses the 1,120 ciphertext bytes, uses the
  loaded key and the peer-share ladder, and covers implicit rejection and
  small-order shares. It does not expand the seed again.

The cached key invariant `KeyAs` includes `DecapAs` and `EkAs`. Both carry
`ParseHalts` for the encoded ML-KEM key. Its last 32 bytes are key
generation's matrix seed, and transposing swaps the same nine indices.
Thus neither timed operation on a generated key assumes fresh samples
finish, even if the parser discards the decoded matrix or a bounded VG
call falls back to rind. The timed encapsulation proof is specific to keys
with this invariant. The parser theorem also covers arbitrary received keys.
On the non-VG path its sampling premise and the returned modulus check
supply `ParseHalts` for the parsed key. A VG parse alone establishes no
such fact.

`VgKeyPairChecks` and `VgEncapsChecks` ask that the two selectors return.
Both selectors are opaque on x86_64. The first selects VG with AVX, AVX2
and AVX-512 F, BW and VL.
A decoded key uses rind's arithmetic directly. An undecoded key first tries
VG where available. The second always returns a token for VG's modulus
check and encapsulation on x86_64. `Rind/Aarch64/MlKemLayout.lean`
shows that aarch64 never uses VG for key generation or decapsulation and
selects it for parsing and encapsulation exactly where `HaveSha3::check_fast`
passes, on Apple's cores. Portable asks nothing of the CPU for either. The arithmetic,
Keccak, X25519 and VG contracts have the same object-code and model
boundaries as the individual proofs above.
