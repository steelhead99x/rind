# [XS] rind-openssl fails EC import for a group name OpenSSL does not know

## Goal

With `ec = 1`, `EVP_PKEY_fromdata` under `provider=rind` fails, as it does under `provider=default`, when the `group` names no curve OpenSSL resolves (such as `foo`, `p-256`, `secp256r1`, or `NIST P-256`), instead of returning a key whose every use fails. A name OpenSSL resolves but rind cannot back, such as `secp256k1`, still imports as a key that fails every use with rind's error, so OpenSSL's move of a default-provider key into rind keeps ending in rind's refusal.

## Plan

Decided 2026-12-05 (owner, multiple choice): ✅ turn [steelhead99x/rind#421](https://github.com/steelhead99x/rind/issues/421) into its own quest, failing the import for a name `Curve::from_name` does not resolve, matching the default provider's error behaviour. The default provider fails the import only for names outside its own table, so names it resolves but rind cannot back keep the deferred refusal `rind-openssl/src/ec.rs` documents at `import`. Decided 2026-12-05 (owner, multiple choice, on [steelhead99x/rind#422](https://github.com/steelhead99x/rind/pull/422)): ✅ match the default provider, failing only names outside OpenSSL's curve table (rejected: failing every name `Curve::from_name` does not resolve, which after #420 includes `secp256k1`, an import the default provider accepts).

Start after [steelhead99x/rind#420](https://github.com/steelhead99x/rind/pull/420) lands: it narrows `Curve::from_name` to the names the default provider resolves for P-256, P-384, and P-521, and this edits the same `group` path.

- Check the group name before any other check can return a deferred refusal: `import` reads the point format before `group`, so a `group=foo` import with `point-format=hybrid` would still succeed if the change stayed inside `group`. In `group`'s lookup (`rind-openssl/src/ec.rs`), turn a name absent from OpenSSL's curve-name table (`ossl_ec_curve_name2nid` in `crypto/evp/ec_support.c`: `curve_list` short names folding case, `nist_curves` names exact) into a failed import, and keep `Refusal::Unsupported` for the rest. Read the table for OpenSSL 3.0, 3.5, and master and use the union only if they differ, saying so in a comment; or, if the provider can ask the loading libcrypto to resolve the name, do that instead and say why in the PR.
- Cross-check in `rind-openssl/tests/ec.rs` against the default provider: each unknown name (`foo`, `p-256`, `secp256r1`, `NIST P-256`) fails the import under both providers, as does `foo` with `point-format=hybrid`, and a known curve rind does not back (`secp256k1`) imports under both, with every use under `provider=rind` failing with rind's error.
- Run `cargo nextest run -p rind-openssl` on OpenSSL 3.0, and on 3.5+ (the owner's Alienware nix shell) or leave that run under the PR's `## Waiting`.

## Closes

- [#421](https://github.com/steelhead99x/rind/issues/421)
