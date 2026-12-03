# rind-kem

[RustCrypto](https://github.com/RustCrypto)'s [`kem`](https://crates.io/crates/kem) 0.3 traits on [rind](https://github.com/kixel-ai/rind), so code generic over `Kem`, `Encapsulate` and `Decapsulate` runs on rind by naming a different type. It keeps the names, paths, and re-exports of RustCrypto's [`ml-kem`](https://crates.io/crates/ml-kem) 0.3: `MlKem512`, `MlKem768` and `MlKem1024` in the `ml_kem_512`, `ml_kem_768` and `ml_kem_1024` modules with their aliases, generic `DecapsulationKey` and `EncapsulationKey` with `ml-kem`'s inherent methods, the `DecapsulationKey768`-style aliases, `B32`, `Seed`, `SharedKey`, and the `kem` traits and `array` re-exports, with its `getrandom` and `hazmat` features. `tests/upstream.rs` builds `ml-kem`'s example with only the crate swapped. Each type is a thin wrapper that calls rind: this crate adds no primitive and no encoding.

The adapter's version follows the breaking part of `kem`'s version. A breaking release of `kem` bumps the corresponding version of `rind-kem` alone.

The first crates.io release requires rind 0.5.

```toml
[dependencies]
rind-kem = { version = "0.3", features = ["getrandom"] }
```

```rust
use rind_kem::{
    MlKem768,
    kem::{Decapsulate, Encapsulate, Kem},
};

let (dk, ek) = MlKem768::generate_keypair();
let (ct, k_send) = ek.encapsulate();
let k_recv = dk.decapsulate(&ct);
assert_eq!(k_send, k_recv);
```

Keys wipe themselves on drop, as rind's do. With the `zeroize` feature, decapsulation keys implement `ZeroizeOnDrop` and exported seed and shared-key arrays implement `Zeroize`. `Generate` draws the seed in two 32-byte requests, matching `ml-kem`. Cloning a decapsulation key rebuilds it from its seed.

## What rind cannot back

- `ParameterSet`'s `K`, `Eta1`, `Eta2`, `Du` and `Dv`: a set here names rind's algorithm and its encodings' sizes instead, so the `Kem` sizes are plain `typenum` sizes, not `ml-kem`'s arithmetic over those.
- The adapter uses seed-based decapsulation keys and omits the deprecated expanded-key API.
- The `alloc`, `pkcs8`, and `pem` features are unavailable.
