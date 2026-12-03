# [M] Speed up the fixed-point products in SPAKE2+ on P-256

## Goal

Reduce the time to complete a P-256 SPAKE2+ exchange through the existing RFC 9383 and Matter PASE APIs, or record the measured cost that rules out the optimization.

## Plan

Each peer computes both `w0 * M` and `w0 * N` in `high/spake2plus.rs`. The points are fixed by the protocol, but `mul_or_identity` uses a general point multiplication each time. On Zen 3 the recorded prover start, verifier response, and prover finish take 43, 152, and 107 µs respectively. Those times cover full protocol steps and give a baseline for measuring how much the four products cost. [Benchmarks](/BENCHMARKS.md)

- Try small read-only tables of public multiples of M and N with constant-time selection. Generate and independently check each entry from the RFC points. Compare with the current multiplier and account for the linked table bytes in a binary that uses SPAKE2+. BoringSSL also identifies the share calculation as a candidate for constant-time two-point multiplication. [BoringSSL's share calculation](https://github.com/google/boringssl/blob/18d1ab4f10edab007a1d297deadef93d38e659b8/crypto/spake2plus/spake2plus.cc#L286)
- Pair the existing `spake2plus` phase rows with main on x86_64 and aarch64. Also time a complete exchange from constructing the prover secrets and loading the verifier record through checking both confirmations. For reused credentials, compare caching `w0 * M` and `w0 * N` in each credential. Include their construction in the fresh-credential timing and wipe the cached points with the credential. Compare the RFC suite with the existing RustCrypto rows. aws-lc-rs has no SPAKE2+ API.
- Check the RFC vectors, the rs-matter differential tests, zero residues and identity differences, and ctgrind with secret scalars. Preserve the point checks and where the handshake reports a bad confirmation. Keep a measured win with its table-size cost, or publish the comparison and close the quest.

## Related

- [SPAKE2+, OPAQUE, and Argon2id are proven](/quest/m4/verified/protocols-spake2plus-opaque-argon2.md) - the table identities and scalar recoding must support the SPAKE2+ proof.
