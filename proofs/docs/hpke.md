# HPKE

HPKE's key schedule and contexts (RFC 9180), in `Rind/X86_64/Hpke.lean` on x86_64 and
aarch64 (`admin/prove` writes the aarch64 file), against `Rind/HpkeSpec.lean`,
RFC 9180's labeled functions transliterated over HKDF's spec, with its
known-answer tests from RFC 9180's A.1.1 in `Rind/HpkeSpecTest.lean`. The
second pass translates `high::hpke`'s key schedule beside HKDF, with
`high::agreement` and the AEAD opaque below it. The KEM statics supply
constructor tables. `Kdf/TypesExternal.lean` keeps the table type and a
table for each identifier opaque together. The schedule reads the identifier
and never calls the constructors. Every caller-supplied input is
taken to be at most 2^56 bytes, below the hashes' 2^61-byte limit:

- `kdf.shared_secret_dh_spec`, `kdf.shared_secret_kem_spec`:
  `SharedSecret::dh` is DHKEM's `ExtractAndExpand(dh, enc || pk_rm)` under
  the KEM's suite ID, and `SharedSecret::kem` holds a post-quantum KEM's
  shared secret as it is;
- `kdf.exporter_schedule_spec`: export-only base mode's `KeySchedule` yields
  the exporter of `exporter_secret`;
- `kdf.schedule_spec`: base mode's `KeySchedule` yields the AEAD key of the
  suite's `Nk` bytes, the 12-byte `base_nonce`, sequence number zero, and the
  exporter of `exporter_secret`. `HpkeAead.key_spec` applies the key setup
  proofs in `HkdfAead.lean` for AES-128-GCM and AES-256-GCM under
  `RunsAesGcm`, and for ChaCha20-Poly1305. The resulting key satisfies
  `KeyReady` or `ChaChaKeyHolds` for those exact bytes;
- `kdf.sealing_step_spec`: the sequence number is refused at 2^64 − 1.
  Otherwise the nonce is the base nonce XOR the 96-bit big-endian sequence
  number, which `kdf.nonce_spec` proves of the translated
  `Nonce::from_sequence`.
- `kdf.sender_seal_spec` and `kdf.recipient_open_spec` prove the translated
  context operations against AES-GCM and ChaCha20-Poly1305, including tag
  append on a vector with room and counter advancement only after success.
  ChaCha20-Poly1305 requires an AAD shorter than 2^63 bytes and `Seals` or
  `Opens`, discharged by `seals` and `opens` on aarch64 and by the same theorems on x86_64 under
  `RunsSeal` or `RunsOpen` for the selected CPU and message length.
- `kdf.labeled_derive_seed_spec` proves draft-ietf-hpke-pq's labeled SHAKE256
  derivation through the translated sponge, including the KEM ID and seed length.
- `kdf.exporter_export_spec` and `kdf.context_export_spec`: the exporter and
  both context wrappers compute
  RFC 9180's `LabeledExpand(exporter_secret, "sec", exporter_context, L)`,
  and refuse an `L` over `255 * Nh`.

`Rind/X86_64/HpkeSetup.lean` and its aarch64 copy use a separate translation of
the Rust key enums, DHKEM transcript and setup entry points. The results are
conditional on the matching suite and key descriptors and the results of
the underlying agreement or KEM operations.

- `setup.x25519_parse` checks the length and preserves all 32 bytes.
  `setup.p256_parse`, `p384_parse` and `p521_parse` apply the shared SEC 1
  proof to agreement. Compressed and parity-correct hybrid encapsulations
  produce an uncompressed point for agreement. `recipient_length`,
  `recipient_hybrid` and `recipient_parse` cover the stricter DH recipient
  key parser. `dh_encap` and `dh_decap` use the KEM's KDF and hash the
  original encapsulation followed by the recipient's public encoding.
- `setup.dh_derive_x25519` connects the expanded bytes to scalar loading.
  `dh_derive_p256`, `dh_derive_p384` and `dh_derive_p521` connect
  the translated `find_map` to `deriveNist` through `find_map_u8_spec`.
  Each attempt expands the one-byte counter, masks the first octet and
  invokes the curve's scalar loader. The result is the first accepted
  key pair or `ScalarOutOfRange` after all 256 attempts. These statements
  take the selected DH descriptor and KDF as inputs.
- `setup.dh_private` proves scalar serialization, including the P-521 order
  bound. `mlkem_seed` and `xwing_seed` prove serialization of retained seeds.
  `PublicHandle` and `PrivateHandle` associate each concrete variant with
  its live `KemModel` key. `pq_encap` and `pq_decap` transfer the KEM outputs
  to HPKE. Both ciphertext parsers reject incorrect lengths.
- `setup.sender_new` and `recipient_new` establish `Ready` from successful
  KEM operations. `first_seal`, `first_open` and `export_context` consume it.
  `export_sender`, `export_recipient` and `export_only` use AEAD ID 0xffff.
  The ChaCha20-Poly1305 conditions above still apply.

`Rind/X86_64/HpkeConstructors.lean` and its aarch64 copy translate the public
constructors above Setup. `Constructors/FunsExternal.lean` identifies each
static's operation table by its unique KEM ID. The quotes cover those static
definitions, the macros and the calls through the table. As in
`Setup/FunsExternal.lean`, they detect source drift. The mapping from a live
boxed key to its KEM, allocation and drop remain trusted.

- `derive_x25519`, `derive_p256`, `derive_p384` and `derive_p521` apply
  the translated scalar derivations with the corresponding descriptor.
  `load_x25519` and `load_nist` wrap the scalar loaders. `encap_dh` keeps
  the random draw and key-generation outcome, then applies each curve's
  agreement proof. `decap_dh` composes the SEC 1 or X25519 parse,
  agreement and transcript, including rejection.
- `derive_mlkem` covers ML-KEM-512, ML-KEM-768 and ML-KEM-1024.
  `derive_xwing` covers MLKEM768-X25519. Both pass the labeled SHAKE256
  seed to the KEM's proof and preserve its key invariant. `load_pq` and
  `parse_pq` lift the seed loader and public parser contracts through the
  public wrappers. `mlkem_encap`, `mlkem_decap`, `xwing_encap` and
  `xwing_decap` instantiate the KEM operations, including implicit
  rejection, under the primitive CPU and random draw conditions.
  The `_div` theorems propagate nonterminating SampleNTT through the
  constructors, sender and recipient setup and export-only setup. A parsed
  X-Wing key with a decoded matrix needs no new sampler witness.

The `_result` pins bind the inputs shared by the outcomes of each operation.
The original theorems follow by selecting the relevant implication. For
example, `mlkem_encap_result` and `xwing_encap_result` take one random draw
with arbitrary status and bytes. They prove the ciphertext and shared secret
when the draw succeeds and sampling finishes, propagate divergence when
sampling runs forever, and return `RngFailed` when the draw fails.
`HpkeWitnesses.lean` supplies a single set of inputs for each contract.
It need not find a nonterminating sample or assume a successful draw.

The `hpke` section of `admin/spec-tests` runs the schedule, nonce, export
and AEAD specs against RFC 9180 and draft-ietf-hpke-pq, exercises all twelve
Wycheproof HPKE files including retries and replay, and compares random
X25519 and ML-KEM-512 messages and NIST private key derivation with rind.
