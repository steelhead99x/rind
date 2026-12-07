# [S] ECVRF-P256 verify hashes SEC 1 identity at infinity per RFC 9381 and earns verified.toml ✓

## Goal

`rind::vrf::PublicKey::verify` for `ECVRF-P256-SHA256-TAI` hashes SEC 1's single-byte identity encoding (`0x00`) when `U` or `V` is the point at infinity, matching RFC 9381 §5.3 and §5.5, and `VrfP256.lean` is re-proven on x86_64 and aarch64 so all three `vrf-p256-verify` rows earn `benchmarks/verified.toml`'s strict `✓`.

Non-goals: changing `ECVRF-EDWARDS25519-SHA512-TAI` (which already handles identity via `to_bytes()`) or completing P-521 OPRF in [protocols-vrf-oprf-frost](/quest/m4/verified/protocols-vrf-oprf-frost.md).

## Plan

Follow-up from [kixel-ai/rind#1533](https://github.com/kixel-ai/rind/pull/1533), which proved ECVRF-P256 end to end except for the infinity refusal documented in `proofs/Rind/X86_64/VrfP256.lean:99-111` and omitted `vrf-p256-verify` from `benchmarks/verified.toml:555-583`.

- In `rind/src/high/vrf.rs:446-460` (`Public::P256`), instead of `.ok_or(Error::BadSignature)?` on `u` and `v`, hash `&p.to_compressed()[..]` when `Some(p)` and `&[0x00]` when `None` (SEC 1 §2.3.3 step 1, matching RFC 9381 §5.4.3 / §5.5). Add a unit/differential test exercising a crafted proof where `U = O` or `V = O`.
- Update `proofs/Rind/X86_64/VrfP256.lean` (and its auto-generated aarch64 copy) to remove the `if U = 0 ∨ V = 0 then none` departure from `vrfCheck` and re-prove `PublicKey::verify` against exact RFC 9381.
- Run `admin/prove lean`, add `vrf-p256-verify` to all three ECVRF-P256 `[[verified]]` entries in `benchmarks/verified.toml:555-583`, update `proofs/README.md`, and regenerate the report via `admin/bench-report render`.

## Closes

- [#1613](https://github.com/kixel-ai/rind/issues/1613)

## Related

- [ECVRF, OPRF/VOPRF, and FROST are proven](/quest/m4/verified/protocols-vrf-oprf-frost.md) - sibling protocol proof quest (now only waiting on P-521 OPRF)
