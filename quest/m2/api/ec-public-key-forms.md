# [M] rind reads EC public keys in every form aws-lc-rs reads

## Goal

rind's own parsers of a peer's EC public key, `agreement::PublicKey::new` and the ECDSA public key constructors, accept X9.62 hybrid points as aws-lc-rs does, while rind's `from_spki` stays strict: it keeps taking `id-ecDH` and refusing trailing bytes and explicit parameters. rind-aws-lc-rs reads a `SubjectPublicKeyInfo` as aws-lc does, so its `agreement::ParsedPublicKey` and ECDSA keys match aws-lc-rs with no documented difference, and rind-dimpl stops carrying its own hybrid-point rewrite.

## Plan

Found while making rind-dimpl's key shares match dimpl's aws-lc-rs provider ([kixel-ai/rind#820](https://github.com/kixel-ai/rind/pull/820)). The maintainer settled there, on 2026-11-29, that rind follows aws-lc-rs on which key shares it accepts. #820 applies that only inside rind-dimpl, which carries its own reader (`Exchange::peer` in `rind-dimpl/src/kx.rs`, and `rind-dimpl/src/spki.rs` for a `SubjectPublicKeyInfo` with named or explicit parameters, as aws-lc reads it), since a core change also moves rind-aws-lc-rs, the ECDSA keys, and every other adapter.

Where rind and aws-lc 0.47 differ today:

- X9.62 hybrid points (prefix `0x06` or `0x07`, then both coordinates), which aws-lc's `EC_POINT_oct2point` takes when the prefix's low bit is `y`'s (`crypto/fipsmodule/ec/oct.c`). rind's `high::sec1::uncompressed` refuses them "as BoringSSL does", and rind-aws-lc-rs's README lists that as a difference.
- A `SubjectPublicKeyInfo` followed by more bytes: aws-lc-rs's `parse_rfc5280_public_key` calls `EVP_parse_public_key` and never checks that the input is used up, so it ignores them. rind's `from_spki` refuses them.
- `id-ecDH`, which rind's `agreement::PublicKey::from_spki` takes (WebCrypto uses it) and aws-lc's `EVP_parse_public_key` refuses, since only `id-ecPublicKey` names its EC method. rind-aws-lc-rs's `ParsedPublicKey::new` inherits it.
- Explicit curve parameters matching a named curve, which aws-lc accepts in a `SubjectPublicKeyInfo` (`EC_KEY_parse_parameters_and_type`). rind-aws-lc-rs's README lists them as refused for private keys; they are refused for public keys too.

Decided 2026-11-29 (maintainer, kixelated):

- ✅ rind core accepts hybrid points (rejected: keep refusing them in core). `sec1::uncompressed` takes them, rewritten uncompressed once the parity matches, as rind-dimpl does now; rind-dimpl drops its rewrite and rind-aws-lc-rs its README line.
- ✅ `from_spki` matches aws-lc's looser rules, trailing bytes ignored, `id-ecDH` refused, and explicit parameters matching a named curve taken, only in rind-aws-lc-rs; rind's own `from_spki` stays strict and keeps WebCrypto's `id-ecDH` (rejected: match aws-lc in core too; leave both and list the differences in rind-aws-lc-rs's README). aws-lc's reading, now `rind-dimpl/src/spki.rs`, moves into rind-aws-lc-rs; rind-dimpl, which also matches an aws-lc-rs provider, keeps its own copy only if sharing it would make rind-dimpl depend on rind-aws-lc-rs. Test each against aws-lc-rs, Wycheproof's ECDH suites, and RustCrypto's `p256`/`p384`, as rind-dimpl's `tests/provider.rs` does. The adapter's reader covers explicit P-521 parameters too, whose canonical DER prime and order carry no leading zero, unlike the P-256 and P-384 tables rind-dimpl's reader holds. Before dropping the README line, rind-aws-lc-rs's parity tests also cover a raw hybrid key: accepted by the ECDSA verifier, and reported by ECDH's `format()` as aws-lc-rs reports it.
