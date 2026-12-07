# Can a Cargo patch move a RustCrypto dependency tree to rind?

rind supports explicit RustCrypto trait adapters. The maintainer dropped the
general-purpose Cargo patch product after the three consumer trials below.
[Maintainer decision](https://github.com/kixel-ai/rind/pull/1443#issuecomment-7395269311)

One patch entry moved SHA-512 signing in ed25519-dalek to rind. Another
moved all the AES-GCM in rust-hpke, including its RFC 9180 test vectors.
Patching both crates in rust-hpke stopped compilation. In RustCrypto SSH,
Cargo accepted both entries and selected neither shim.

## Consumer results

These projects exercise signing, hybrid encryption and encrypted SSH keys.
Counts are upstream unit and integration tests run offline on Windows x86-64.
Each patched result below counts only after checking the selected package
source with `cargo tree -i`. In separate patched doctest runs, dalek passed
17 with one ignored, and rust-hpke passed both with AES-GCM alone.

| Consumer and configuration | Registry control | With the 0.11 patches |
| --- | --- | --- |
| [ed25519-dalek 3.0.0](https://github.com/dalek-cryptography/curve25519-dalek/tree/07bef73ff85998a206cd2cea7f2605c801d0d1c9/ed25519-dalek), all features, registry dependencies | 40/40 passed | SHA-2 selected, 40/40 passed, including reference vectors and prehashed signatures. This tree uses no AES-GCM. |
| [rust-hpke](https://github.com/rozbb/rust-hpke/tree/3f72e3d7753a0988eb2bcd59aa332bb9909eac1f), all features | 162/162 passed | Both selected, zero tests ran. HKDF requires `EagerHash` for SHA-256, SHA-384 and SHA-512. With AES-GCM alone, 162/162 passed, and the `agility` example completed its encryption/decryption round trips. |
| [RustCrypto SSH](https://github.com/RustCrypto/SSH/tree/a0a6fe71b8acccfb3237a6bc1b04ab85079f2747), `ssh-key --features encryption,ed25519` | 129/139 passed. Four failures concern the maximum Windows timestamp and six compare serialized OpenSSH keys with fixtures. | Neither selected. Forcing AES-GCM fails resolution on `ssh-cipher`'s `zeroize` feature request. Forcing SHA-2 fails on `rsa`'s `sha2/zeroize` in the workspace lock resolution. No tests exercised either shim here. |

The dalek control uses the unmodified `ed25519-dalek/` directory from the
linked Git tag, including its test vectors. Running it outside its parent
workspace uses registry curve25519-dalek 5.1.0. In the tag's own
workspace, the root patches curve25519-dalek to its local 5.0.0, which
conflicts with rind's portable dependency on 5.1. With the tag's workspace
patches and registry SHA-2, the default features plus `rand_core` passed
10/10. Forcing rind SHA-2 stopped dependency resolution. The
[later workspace](https://github.com/dalek-cryptography/curve25519-dalek/tree/d0d2dd7863decd4db8e05d7c575c16cdca94b83b)
has 5.1.0 and passed 41/41 with all features, but its default feature set now
requests `sha2/zeroize`, which the shim cannot supply.

## What changes speed

| Upstream Criterion benchmark | Registry | rind | Result |
| --- | ---: | ---: | --- |
| ed25519-dalek, sign an empty message | 16.05 µs | 15.57 µs | No difference detected (p = 0.79) |
| ed25519-dalek, verify the signature | 34.92 µs | 36.41 µs | No difference detected (p = 0.28) |
| rust-hpke, AES-128-GCM seal, 64-byte message and 64-byte AAD | 93.03 ns | 54.11 ns | 1.72× throughput |
| rust-hpke, AES-128-GCM open, same sizes | 97.49 ns | 50.39 ns | 1.93× throughput |

These are Criterion's time point estimates on one Intel Core Ultra 7 260K
with rustc 1.100.1 (`x86_64-pc-windows-msvc`). The HPKE rows time record
processing on an established context, with registry SHA-2 in both runs.
SSH has no benchmark target at the tested commit.

## Reproducing the comparison

Extract the [measured rind source archive](https://github.com/kixel-ai/rind/archive/413d782c54a97d88de8b683dc1cc4b08111ffee1.tar.gz).
Use its `patch/sha2` and `patch/aes-gcm` directories for the absolute paths
below. Start each consumer from the linked upstream commit and its lockfile.
For standalone dalek, copy the tag's `ed25519-dalek/` and its root lockfile
outside the workspace, then run `cargo update -p digest --precise 0.11.3`.
For both standalone dalek and HPKE, run
`cargo update -p curve25519-dalek --precise 5.1.0` before the control.
Save the control lockfile and restore it for each experiment.

```toml
[patch.crates-io]
sha2 = { path = "/absolute/path/to/rind/patch/sha2" }
aes-gcm = { path = "/absolute/path/to/rind/patch/aes-gcm" }
```

Put the relevant entries in the consumer's root manifest or
`.cargo/config.toml`. Run `cargo update -p NAME --precise 0.11.999` for
each patched name, then `cargo tree -i NAME` with the tested package and
features. Cargo can keep a registry version when a requested feature is
missing or an older version is locked. A passing build alone proves nothing
about which implementation ran. Cache dependencies with `cargo fetch` and
run `cargo nextest run --locked --offline --no-fail-fast` with the features
in the table.

Use `cargo bench --features rand_core --bench ed25519_benchmarks` with
filter `Ed25519 (signing|signature verification)` or
`cargo bench --all-features --bench benches` with filter
`Classical-NIST.*(seal|open)_inout`. Pass the filter after `--`, then
`--noplot --sample-size 30 --measurement-time 2 --warm-up-time 1`. Use
`--save-baseline matched` for the registry and `--baseline matched` for rind.

## Compatibility limits

- **Version selection.** None of the three main test snapshots locked SHA-2
  0.10. The [ssh-key 0.6.7 release](https://github.com/RustCrypto/SSH/tree/6ae2c0850c0febb485fa53678cd622aa0e5f3db5)
  still resolved registry sha2 0.10.8 and aes-gcm 0.10.3 with both patch
  entries present. A mixed 0.10/0.11 tree needs two independently versioned
  shims per affected name and two entries (Cargo allows an alias with
  `package = "sha2"`). The older trait adapters already live on
  [rustcrypto-prev](https://github.com/kixel-ai/rind/tree/70366e40043aab18d20a7932cca08cb00584fd23).
- **SHA-2.** The shim re-exports whole-message hash contexts.
  `digest::block_api::CoreProxy` must split and reassemble a hash core and
  its partial block for HMAC/HKDF. rind's public digest context exposes
  neither. SHA-224, SHA-512/224, serializable state and upstream's
  `zeroize` contract are also outside the adapter's surface.
- **AES-GCM.** The adapter backs the AES-128/256 aliases with 12-byte
  nonces and 16-byte tags. Code spelling the equivalent generic
  `AesGcm<Aes128, U12>` already needs a missing public type. Other ciphers,
  nonce/tag sizes and `hazmat` expand the work further. rind wipes keys on
  drop, but the alias types lack upstream's optional `ZeroizeOnDrop` impl.
  Advertising an empty `zeroize` feature would hide this incompatibility.
- **Bare metal.** Both shim libraries built for `x86_64-unknown-none` with
  defaults disabled (`aes` enabled on AES-GCM), using the repository's
  `getrandom_backend="custom"` and `curve25519_dalek_backend="serial"`
  cfgs. This checks compilation. A final binary still supplies its RNG and
  allocator.
