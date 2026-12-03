# rind's fork of blind-rsa-signatures

This directory is rind's fork of
[blind-rsa-signatures](https://github.com/jedisct1/rust-blind-rsa-signatures),
the RFC 9474 implementation `rind/tests/crosschecks_rsa.rs` and the
`blind_rsa` fuzz target check rind's blind RSA against. rind, rind-bench, and
fuzz take it by path in place of crates.io's 0.19.0, which blinds, signs, and
finalizes to over-long values for a modulus whose size is not a multiple of 64 bits.

Base: `910a4d905ba27267e7b6be96022fac830ea532a2`

Every file here is upstream's at that commit, its tag `0.19.0`, unchanged, except this one,
`.rustfmt.toml`, and those listed under "Changed files", so each change can be
offered upstream. `.rustfmt.toml` keeps `cargo fmt --all`, which formats the
members' path dependencies too, from restyling upstream's code.

## Moving the base

The fork holds upstream's whole tree, so moving the base is a merge: apply
upstream's changes from the base to the new commit, which
`admin/upstream blind-rsa-signatures <commit>` checks out into
`.tmp/upstream/blind-rsa-signatures@<commit>`, resolve them against each change
below, delete a change upstream has made, and set the base above. Once
upstream releases every change below, delete the fork and take the release
from crates.io instead.

## Changed files

Each bullet names one file.

- `src/lib.rs`: `to_bytes_be_padded` trims a `BoxedUint`'s leading zero bytes
  to the length it is asked for. Upstream returns all of them, so a modulus
  whose size is not a multiple of 64 bits, such as 2056 bits, blinded,
  signed, and finalized to values longer than the modulus, which RFC 9474 and
  rind refuse.
