# [M] Connect Argon2id indexing to the Rust memory traversal

## Goal

On x86_64 and aarch64, prove that Argon2id's actual Rust traversal satisfies the geometry and initialized-prefix hypotheses of the existing reference-selection proof. At each call to `Argon2Memory::compress`, both inputs are initialized and neither aliases the destination.

## Plan

- Reuse [`reference_spec` and `traversal_compressReady`](/proofs/Rind/Argon2/Caller.lean), which prove RFC 9106 reference selection for every address word and the compression preconditions relative to the modeled prefixes and geometry bounds.
- Derive the legal cost bounds from a successful `Params::new` and check the two built-in recommended costs. Follow `Params::cost` through `Geometry::new` to discharge the traversal hypotheses, including the minimum segment length, rounded lane length, lane count, and reciprocal.
- Link the actual `Argon2Memory::set` counters to the prefix model. Start from the zero counters returned by allocation, prove that the two `push` calls per lane seed the prefixes, then induct over the Rust pass, slice, lane, and segment-index loops. Show `column == set[lane]` selects the initializing write during pass zero and later passes update initialized destinations. Use `traversal_compressReady` to discharge the read and nonaliasing checks on each actual call.
- Pin the composed theorem in the axiom ledger. Preserve Argon2id's existing address disclosure and constant-time checks.
