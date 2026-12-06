# [L] armv7's scalar SHA-512 is proven

## Goal

The integer SHA-512 block routine and its Rust dispatch are proven against FIPS 180-4. `RunsSha512` covers CPUs without NEON, unblocking Ed25519's proof on that tier. Finish this family first.

## Plan

- Compose `SHA512_SCALAR_MESSAGE_ROUND_CORRECT` for rounds 0–15 and `SHA512_SCALAR_SCHEDULE_ROUND_CORRECT` for rounds 16–79 in `proofs/hol-light/armv7/sha512_armv4.ml`. Track the eight state words, the rolling message schedule, and the stack cursor that moves down eight bytes per round. Prove the loop branches, the transition between the loops, and the exit into `SHA512_SCALAR_FEED_FORWARD_CORRECT`. Represent the input as one memory region with a pure relation to the spec's message words, as in `sha512_neon_input`.
- Prove `sha512_block_data_order_nohw` from entry to return over one or more blocks. Account for the block cursor, frame and saved registers, memory bounds, and the public trace. Use the stack return tactic to rewrite registers initialized by the prologue into the core theorem's precondition.
- Restate the subroutine theorem as `compress_nohw`'s contract in `Rind/Armv7/Sha512Entry.lean`. Compose the empty-input return and the two dispatch arms, retire `RunsSha512`'s NEON assumption, and check the existing SHA-512 context and Ed25519 theorems against the resulting contract. Check the extracted bytes and Lean axioms.

## Related

- [armv7's Ed25519](/quest/m5/verified-armv7/curve25519.md) uses this proof for Ed25519 without NEON and owns its benchmark verification entries.
