# [S] Discharge open theorem assumptions on HPKE and x86_64 RSA-4096 rows

## Goal

Every pinned Lean theorem behind the remaining 6 non-TLS-1.3 entries held at `?` (`status = "assumed"`) across `benchmarks/verified/hpke.toml` (5 entries: `hpke-x25519-setup-x86-64`, `hpke-x25519-aes-gcm-{seal,open}-{x86-64,aarch64}`) and `benchmarks/verified/rsa.toml` (1 entry: `rsa4096-pkcs1-sha256-sign-x86-64-bmi2-adx-linux`) leaves zero `open_assumptions` under `admin/lean_dependencies.py`, upgrading all 6 entries from `?` to `✓` without loosening the checker.

Non-goals: loosening `open_assumptions` or expanding `ENVIRONMENT` with computing code, proving HPKE suites beyond X25519+AES-128-GCM (tracked in [hot-tier-hpke-and-x86-rsa-oaep](/quest/m2/verified/hot-tier-hpke-and-x86-rsa-oaep.md)), or discharging ML-DSA and X-Wing open assumptions (split into [discharge-pq-open-assumptions](/quest/m1/foundations/discharge-pq-open-assumptions.md)).

## Plan

Decided 2027-01-01 (maintainer, `/quest-plan` vision backlog audit): ✅ split the 6 HPKE and x86_64 RSA-4096 open-assumption entries into this parallel `[S]` quest alongside [discharge-pq-open-assumptions](/quest/m1/foundations/discharge-pq-open-assumptions.md) so none of the 19 entries outside [PR #3279](https://github.com/kixel-ai/rind/pull/3279)'s TLS 1.3 scope stay orphaned at `?`.

Measured open assumptions in `benchmarks/lean-proofs/` on `main`:

1. **`hpke-x25519-setup-x86-64` (`benchmarks/verified/hpke.toml`):**
   - Discharge `rind.x86_64.RunsHmacVg` (already bridged via `hmacVg`, which leaves a self-referential leaf) and `rind.x86_64.Sha1Blocks` (which X25519+HKDF-SHA256 setup does not even execute—eliminate the unused SHA-1 hypothesis from `HpkeHacl.{sender,recipient}_x25519` or tie it to the concrete SHA-256 path, matching `hpke-x25519-setup-aarch64` which is already `full`).
2. **`hpke-x25519-aes-gcm-{seal,open}-{x86-64,aarch64}` (4 entries in `benchmarks/verified/hpke.toml`):**
   - Discharge `rind.<arch>.kdf.Cipher` by pinning the setup/constructor theorem that establishes `kdf.Cipher` alongside `kdf.sender_seal_spec` and `kdf.recipient_open_spec` (or proving `kdf.Cipher` from `HpkeHacl.{sender,recipient}_x25519`).
3. **`rsa4096-pkcs1-sha256-sign-x86-64-bmi2-adx-linux` (1 entry in `benchmarks/verified/rsa.toml`):**
   - Discharge `rind.x86_64.RsaKeyPairOf` (established by `rsa4096_key_pair_from_pkcs8_spec` / `rsa_key_pair_from_pkcs8_spec`) and the open `build.isLinuxGnu` + companion claim by stating the Linux-GNU build condition consistently with how `rsa2048-pkcs1-sha256-sign-x86-64-bmi2-adx` and `rsa4096-pkcs1-sha256-sign-aarch64-linux` already earn `full`.
4. **Verify:**
   - Remove `status = "assumed"` from all 6 entries in `benchmarks/verified/hpke.toml` and `benchmarks/verified/rsa.toml`.
   - Run `just prove lean --changed`, `admin/bench-report check`, `admin/audit fix`, and `just ci`.

## Hosts

- linux - Aeneas extraction, Lean proofs, and `admin/prove lean --changed` run on Linux (`azure-x64` or `azure-arm`)

## Related

- [#2512](https://github.com/kixel-ai/rind/issues/2512) - original open-assumption tracking issue narrowed to TLS 1.3
- [Discharge open theorem assumptions on ML-DSA and X-Wing rows](/quest/m1/foundations/discharge-pq-open-assumptions.md) - parallel quest covering the 13 ML-DSA and X-Wing open-assumption entries
- [Prove remaining hot-tier HPKE suites and x86_64 RSA-OAEP / RSA-3072/4096](/quest/m2/verified/hot-tier-hpke-and-x86-rsa-oaep.md) - extends HPKE and x86_64 RSA proofs beyond the rows already registered
