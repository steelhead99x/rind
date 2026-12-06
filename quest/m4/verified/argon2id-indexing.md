# [M] Argon2id selects exactly the reference blocks RFC 9106 allows

## Goal

For every legal Argon2id cost on x86_64 and aarch64 and every candidate 64-bit address word, rind selects the RFC 9106 lane and column. At each call to `Argon2Memory::compress`, both inputs are initialized and neither aliases the destination.

## Plan

- Extract `high::argon2::Params::new` and the geometry and reference selection from `mid/argon2.rs` through Aeneas. Isolate the pass/slice/lane traversal from hashing if its nested borrows obstruct extraction. Model the rounded lane geometry and the RFC's ordered reference area in natural numbers. Prove `lane_of(J2) = J2 % lanes` for all 32-bit words using the reciprocal remainder identity, including the wrapped zero reciprocal for one lane. [RFC 9106 §3.4.3](https://www.rfc-editor.org/rfc/rfc9106.html#section-3.4.3) and [Lemire, Kaser and Kurz](https://arxiv.org/abs/1902.01961)
- Show that the two high-half products in `reference_index` choose the RFC position for `J1` in that area. Account for pass zero versus later passes, the same versus another lane, the first index of a segment, wraparound, and the forced current lane in the first slice of pass zero. Prove the intermediate subtractions and narrowing conversions are valid at the minimum two blocks per segment and throughout the supported range.
- Induct on the actual pass, slice, lane and segment-index loops. Track the initialized prefix counted in `low::generic::argon2::Argon2Memory::set` per lane. The first pass extends a prefix after the two seed blocks. Later passes XOR into initialized destinations. Show each previous and reference block is readable and distinct from the destination, including when a later pass wraps to the last column. State this as the precondition the Rust memory wrapper needs from its caller.
- Quantifying over the address word makes the theorem reusable for both sources of Argon2id addresses. The parent proof supplies the address generator for the first half of pass zero and the previous block's first word thereafter. Keep the RFC's permitted address disclosure and current CT checks. Check the reference-area spec against independently enumerated small legal matrices and the extracted lane reducer against direct remainder. Pin the geometry and caller theorems in the axiom ledgers.
