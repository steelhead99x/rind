# [M] Hash-to-curve's shared message expansion is proven

## Goal

On x86_64 and aarch64, rind's `expand_message_xmd` returns the bytes specified by RFC 9380 for SHA-256, SHA-384, and SHA-512 under the existing hash theorems' preconditions. One theorem serves the NIST curve maps, OPRF's hash-to-group and hash-to-scalar, and FROST's P-256 hash-to-scalar.

## Plan

- Use Aeneas for the hash contexts. Model the Rust expansion loop with a source quote checked by `admin/prove`, following [HKDF's expand loop](/proofs/Rind/X86_64/HkdfExpand.lean). It has the same two translation limits, the nested `&[&[u8]]` message and `zip` over mutable output chunks. Keep the model's iteration and slice bounds faithful to Rust and prove it refines a separate RFC specification. State the spec on the concatenation of the input slices and derive each `Xmd` implementation's block size, digest size, update and finish contracts from the SHA context proofs. Track the hash length bounds on the concatenation and framing as well as on an oversized domain separation tag (DST). No curve arithmetic is needed. [RFC 9380 §§5.3.1, 5.3.3](https://www.rfc-editor.org/rfc/rfc9380.html#section-5.3.1)
- Induct over the output chunks. At iteration `i` the written prefix is the concatenation of the preceding RFC blocks and the live digest bytes hold the preceding block (zero initially). This handles the special first XOR, the one-byte counter through 255, and the partial last block. Prove the 255/256-byte DST transition and the two-byte big-endian output length included in every derivation via `b_0`.
- State rind's boundary behavior explicitly. A zero-length output succeeds for a nonempty DST. An empty DST, a length that does not fit in two bytes, or more than 255 digest blocks returns `WrongLength` before writing. Pin the theorem for each concrete hash in the target axiom ledgers.
- Run the executable Lean spec against the vendored RFC Appendix K expansion vectors, including the long DST. For SHA-384, reduce each half of the expansion as a big-endian integer modulo the P-384 field prime and compare with the two `u` values in each Appendix J vector. Exercise split and empty message parts as well as a final short chunk. [Vendored vectors](/thirdparty/vectors/rfc9380)
