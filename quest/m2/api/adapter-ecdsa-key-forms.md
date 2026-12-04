# [S] rind-rustls and rind-jsonwebtoken take the ECDSA key forms their upstreams take

## Goal

rind-rustls's webpki verifiers and rind-jsonwebtoken's ES256/ES384 verifiers accept and refuse each raw X9.62 ECDSA public key form exactly as their upstream providers do (rustls's `crypto::aws_lc_rs`, through rustls-webpki's `aws_lc_rs` algorithms, and jsonwebtoken's `crypto::aws_lc`), with differential tests against those providers for every form. SPKI framing quirks of aws-lc (bytes after the SPKI, explicit curve parameters) are out of scope.

## Plan

Owner decision, 2026-12-04: turn [#397](https://github.com/steelhead99x/rind/issues/397) into this quest and run it. The adapter rule (`.claude/rules/adapters.md`) makes each adapter match its upstream provider; the divergence predates [#394](https://github.com/steelhead99x/rind/pull/394).

What the upstreams take, read from their sources:

- rustls 0.23's `aws_lc_rs` provider verifies with `webpki::aws_lc_rs`'s algorithms. Their `verify_signature` refuses an EC key whose first byte is not `0x04`, `0x02`, or `0x03` (RFC 5480 section 2.2) before calling aws-lc-rs's `UnparsedPublicKey`. So upstream verifies with a compressed point and refuses a hybrid one and an SPKI; #397's claim that rustls takes hybrid points does not hold.
- jsonwebtoken 12's `aws_lc` backend passes the `DecodingKey`'s bytes to aws-lc-rs's `verify_sig`, which reads an SPKI first and then a raw point, uncompressed, compressed, or hybrid.

Implementation:

- rind-rustls: uncompress a `0x02`/`0x03` point through `agreement::PublicKey::new` on the same curve, as rind-aws-lc-rs's ECDSA verifier does; everything else goes to `ecdsa::PublicKey::new`, which refuses it. This part works on main alone.
- rind-jsonwebtoken: send `0x02`/`0x03`/`0x06`/`0x07` through `agreement::PublicKey::new`, `0x04` to `ecdsa::PublicKey::new`, anything else to `ecdsa::PublicKey::from_spki`. Hybrid points need #394's core change, so this branches from #394 and is retargeted to main once #394 lands.
- Tests: rind-rustls checks all nine webpki ECDSA algorithms, jsonwebtoken ES256 and ES384, each over raw uncompressed, compressed, and hybrid points, SPKIs (with compressed and hybrid points for jsonwebtoken), and malformed neighbours, against the aws-lc-rs-backed upstream.

## Closes

- [#397](https://github.com/steelhead99x/rind/issues/397)

## Related

- [#394](https://github.com/steelhead99x/rind/pull/394) - rind core and rind-aws-lc-rs read EC public keys as aws-lc does; this builds on its branch
