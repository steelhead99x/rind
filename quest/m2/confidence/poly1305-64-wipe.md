# [XS] The 64-bit Poly1305 state is wiped when it is dropped

## Goal

`rind/src/low/generic/poly1305.rs`'s `Poly1305`, which x86_64's separate-pass ChaCha20-Poly1305 and the 64-bit portable backend run, wipes the storage of the dropped value, as its 32-bit sibling does (`poly1305_32.rs`'s `impl Drop`). That clears the clamped key `r`, the pad `s`, the accumulator `h`, buffered message bytes, and the cached powers r² and r⁴ that the value itself holds. It does not clear other copies a seal or open may leave, such as the one-time key buffer or what a by-value `finish` copied out before the drop. AGENTS.md has every keyed type wipe itself.

## Plan

Found 2026-11-28 by #355's review (both reviewers' notes): the state never had a `Drop`, and #355 adds about 400 bytes of key powers to it. Planned as its own quest by the owner rather than fixed in #355.

- `Poly1305` already stores an `Option<Powers>` cache. `Zeroable` promises that all-zero bytes are a valid value, which an `Option` does not guarantee, so convert that cache to a representation whose empty state is all zeros (for example the powers plus a `u64` flag that zero means unset) before adding `Zeroable` or the wipe.
- Then add `impl Drop for Poly1305 { fn drop(&mut self) { zeroise_value(self) } }` and `impl Zeroable for Poly1305 {}`, as `poly1305_32.rs` does. `finish(mut self)` keeps working: it takes the value and drops it after reading the tag, with no destructuring move out of it.
- Test it as `poly1305_32_zeroing.rs` tests the 32-bit state: drop the value in place after a short update and after one long enough to fill the SSE2 cache on x86_64, then check that value's memory is zero. Tag correctness stays with the existing vector tests. The test does not claim the rest of the stack is clear.
- Measure ChaCha20-Poly1305's 32 B, 1350 B, and 16 KB rows against aws-lc-rs on a host without SSE4.1 (or forced, as #355 does) before and after: every seal and open pays the fixed wipe, so the short rows show its cost.
