# [M] Ship BoringSSL-compatible libcrypto hot-path drop-in backed by rind-c

## Goal

Ship `rind-libcrypto` (`staticlib` + `cdylib`, `publish = false`), a thin BoringSSL-ABI-compatible `libcrypto` hot-path drop-in sitting strictly on `rind-c` and verified against `boring-sys 5.7.2`'s pinned BoringSSL headers so C/C++ crypto and QUIC/TLS stacks targeting BoringSSL's crypto headers can link against `rind`'s formally verified implementations:

- **Scoped BoringSSL 5.7.2 hot-path symbol surface (100% backed by `rind-c`):**
  - **AEAD & ciphers / QUIC HP:** `EVP_AEAD_CTX_{zero,new,free,init,cleanup,seal,open,seal_scatter,open_gather,aead}` (`EVP_aead_aes_{128,192,256}_gcm`, `EVP_aead_chacha20_poly1305`), `EVP_CIPHER_CTX` (`EVP_aes_{128,192,256}_{ctr,cbc,ecb}` encrypt), `CRYPTO_chacha_20`, `AES_{wrap,unwrap}_key` and `AES_{wrap,unwrap}_key_padded`.
  - **Digests, MAC, KDF:** `SHA{1,256,384,512}*` / `EVP_MD_CTX_{init,new,cleanup,cleanse,free,copy_ex,move,reset}` / `EVP_Digest{Init_ex,Update,Final_ex}` (`EVP_sha{1,256,384,512}`, `EVP_sha512_256`, `EVP_sha3_{256,384,512}`), `HMAC` / `HMAC_CTX_{init,new,cleanup,cleanse,free,copy_ex,reset}` / `HMAC_{Init_ex,Update,Final,size}`, `HKDF`, `HKDF_extract`, `HKDF_expand`, `PKCS5_PBKDF2_HMAC`, `PKCS5_PBKDF2_HMAC_SHA1`.
  - **Classical asymmetric:** `X25519`, `X25519_keypair`, `X25519_public_from_private`, `ED25519_{keypair,keypair_from_seed,sign,verify}`, `EC_KEY` / `ECDH_compute_key` / `ECDSA_{sign,verify,sign_p1363,verify_p1363}` (P-256/P-384/P-521; prehashed sign/verify per the settled `Maintainer:` decision in [rind-additive-api](/quest/m4/c-abi/rind-additive-api.md)), `RSA_{generate_key_ex,sign,verify,sign_pss_mgf1,verify_pss_mgf1,private_key_from_bytes,public_key_from_bytes,marshal_private_key,marshal_public_key,size}`, RSA-OAEP via `EVP_PKEY_encrypt`/`decrypt`, plus the minimal `CBS`/`CBB` slice-cursor helpers required by BoringSSL's `parse_*`/`marshal_*` functions.
  - **Post-quantum & HPKE (exact `boring-sys 5.7.2` `mlkem.h`, `mldsa.h`, `hpke.h` symbols):**
    - `MLKEM{768,1024}_{generate_key,private_key_from_seed,public_from_private,encap,decap,marshal_public_key,parse_public_key}`.
    - `MLDSA{44,65,87}_{generate_key,private_key_from_seed,public_from_private,sign,verify,marshal_public_key,parse_public_key}` (BoringSSL's external-`mu` streaming API `MLDSA*_prehash_{init,update,finalize}` + `MLDSA*_{sign,verify}_message_representative` is **explicitly omitted** per the epic's no-external-`mu` policy; callers wanting constant-memory pure ML-DSA streaming use `rind-c` or `rind-openssl-provider`).
    - `EVP_HPKE_{KEY,CTX}_*` (base mode over `EVP_hpke_{x25519_hkdf_sha256,p256_hkdf_sha256,xwing,mlkem768,mlkem1024}`, `EVP_hpke_hkdf_{sha256,sha384}`, `EVP_hpke_{aes_128_gcm,aes_256_gcm,chacha20_poly1305}`).
  - **Utilities:** `RAND_bytes`, `CRYPTO_memcmp`, `EVP_has_aes_hardware`.
- **Exact per-struct ABI layout, heap-vs-inline storage, and wiping contract (checked via C `_Static_assert` against `boring-sys 5.7.2`):**
  - `EVP_MD_CTX` (`md_data[240]`, align 8, has `cleanup`): stores `rind::digest::Context<H>` inline with internal 16-byte alignment (`<= 224 B`, checked by `const` assert; zero `malloc`); any context exceeding 224 B falls back to a heap handle freed on `EVP_MD_CTX_cleanup`.
  - `HMAC_CTX` (3 × `EVP_MD_CTX`, has `cleanup`): stores `rind::hmac::Context<H>` inline (or heap handle if larger on a target) wiped and freed on `HMAC_CTX_cleanup`.
  - `EVP_AEAD_CTX` (`opaque[560]`, align 8, has `cleanup`): stores `aead::Key<ChaCha20Poly1305>` (32 B) inline with zero `malloc`; stores a heap-allocated `rind_aead_key_t*` pointer for `AES-*-GCM` (whose x86_64 VAES/AVX-512 key exceeds 560 B / align 8), wiped and freed on `EVP_AEAD_CTX_cleanup` (zero per-packet `malloc`).
  - `EVP_CIPHER_CTX` (`cipher_data`, has `cleanup`), `EVP_HPKE_CTX` (has `cleanup`), and `EVP_HPKE_KEY` (has `cleanup`): store a heap `rind-c` handle pointer wiped and freed on `*_cleanup` (matching BoringSSL's own `cipher_data` model; zero per-message `malloc`).
  - `MLKEM{768,1024}_{private,public}_key` (7,776 B / 12,384 B private; 6,208 B / 10,304 B public; align 2; **no cleanup function**) and `MLDSA{44,65,87}_{private,public}_key` (16,512 B / 23,680 B / 31,872 B private; 4,192 B / 6,240 B / 8,288 B public; align 4; **no cleanup function**): store **pure POD bytes inline with zero heap pointers** (64-byte FIPS 203 seed / expanded `dk` and raw `ek` for ML-KEM; 32-byte FIPS 204 seed / raw `sk` and raw `pk` for ML-DSA), re-expanding into a temporary `rind` key inside `decap`/`sign` that wipes on return. Because BoringSSL defines no destructor on these value structs, `rind-libcrypto` **cannot auto-wipe the caller's stack struct on scope exit** (callers own calling `OPENSSL_cleanse`, matching upstream BoringSSL; callers wanting guaranteed auto-wiping and zero per-call re-expansion use `rind-c`'s `rind_{mlkem,mldsa}_key_t*`).
- **Symbol hygiene, differential verification, CT/sanitizers, and benchmarks:**
  - Linker version script exporting **only** the declared BoringSSL symbol allowlist (plus an optional prefixing config `RIND_LIBCRYPTO_PREFIX` for binaries that co-link another `libcrypto`), verified by `nm -D`.
  - Explicit `rind-libcrypto/README.md` documenting unsupported BoringSSL APIs (`X509`, `BIO`, `SSL`, `ASN1`/`PEM`, arbitrary `BIGNUM`, `RSA_PKCS1_PADDING`, weak curves, `MLDSA*_prehash_*` / `*_message_representative`, and no auto-wipe on BoringSSL's destructor-less `MLKEM*_private_key`/`MLDSA*_private_key` structs) per [the adapter rule in AGENTS.md](/AGENTS.md#required).
  - Single C differential test suite compiled against pinned `boring-sys 5.7.2` headers and run against both real BoringSSL and `librind_libcrypto`, plus C-caller `ctgrind`, ASan/UBSan (`detect_leaks=1`), and `swole` benchmarks comparing `rind-libcrypto` vs native BoringSSL (`rind-bench-boring`) — explicitly measuring any ML-KEM/ML-DSA value-struct re-expansion cost.

Non-goals: reimplementing BoringSSL's `libssl`, `X509`, `BIO`, `PEM`, `CMS`, or arbitrary-precision `BIGNUM` APIs, supporting caller-nonce `EVP_aead_xchacha20_poly1305`, `RSA_PKCS1_PADDING`, or external-`mu` `MLDSA*_prehash_*` / `*_message_representative`, or duplicating crypto outside `rind-c`.

## Plan

1. **Crate scaffold & BoringSSL 5.7.2 ABI verification (`rind-libcrypto/`):**
   - Create `rind-libcrypto` (`crate-type = ["staticlib", "cdylib"]`, `publish = false`, depending on `rind-c` as an `rlib`, inheriting `rind-c`'s strict panic-free lints).
   - Add a C ABI layout test (`tests/abi_layout.c`) compiling against `boring-sys 5.7.2`'s pinned BoringSSL headers with `_Static_assert` verifying struct sizes, alignments, and exact function prototypes for every exported symbol so header drift fails loudly.
   - Add linker version script (`libcrypto.map`) + optional symbol prefixing (`RIND_LIBCRYPTO_PREFIX`) and `nm -D` exact-allowlist check.
2. **Symmetric, hash, MAC, and KDF shims (`src/{aead.rs, cipher.rs, digest.rs, hmac.rs, hkdf.rs, pbkdf2.rs, util.rs}`):**
   - Implement `EVP_AEAD_CTX` (inline `ChaCha20Poly1305`, heap `rind_aead_key_t*` for `AES-*-GCM` wiped on `EVP_AEAD_CTX_cleanup`, `seal_scatter` with non-empty `extra_in` routed through `rind_aead_sealer`, `open_gather` through `rind_aead_open_detached`), `EVP_CIPHER_CTX` (heap `cipher_data`), `CRYPTO_chacha_20`, `EVP_MD_CTX`/`SHA*`, `HMAC_CTX`, `HKDF*`, `PKCS5_PBKDF2_HMAC`, `RAND_bytes`, `CRYPTO_memcmp`, and `EVP_has_aes_hardware` over `rind-c`.
3. **Asymmetric, PQ, and HPKE shims (`src/{x25519.rs, ed25519.rs, ec.rs, rsa.rs, mlkem.rs, mldsa.rs, hpke.rs, cbs_cbb.rs}`):**
   - Map `X25519*`, `ED25519_*`, `EC_KEY` / `ECDH_compute_key` / `ECDSA_*`, `RSA_*` / OAEP, `EVP_HPKE_*`, and minimal `CBS`/`CBB` cursor operations onto `rind-c`.
   - Implement `MLKEM{768,1024}_*` and `MLDSA{44,65,87}_*` strictly with pure inline POD bytes inside BoringSSL's destructor-less value structs (zero heap pointers, zero memory leaks on scope exit), wiping temporary expanded keys on return from `decap`/`sign`.
   - Ensure BoringSSL `1` (success) / `0` (error) return conventions, output-length pointer semantics, and zero-on-`cleanup`/`free` guarantees for every destructor-bearing type match BoringSSL and `rind`'s zeroing contract.
4. **Differential tests, CT/sanitizers, and `swole` benchmarks:**
   - Run the shared C differential test suite against both real BoringSSL (`boring-sys 5.7.2`) and `librind_libcrypto` (covering valid vectors, Wycheproof edge cases, hostile inputs, and documented refusals).
   - Run C-caller `ctgrind`, ASan/UBSan (`detect_leaks=1`, verifying zero leaks when `MLKEM*_private_key`/`MLDSA*_private_key` structs go out of scope without cleanup), `nm -D` symbol-allowlist checks, and paired `swole` benchmarks in `rind-bench-boring` comparing `rind-libcrypto` vs native BoringSSL; record deltas (including ML-KEM/ML-DSA POD re-expansion overhead vs `rind-c`) in the PR body.

## Hosts

- linux - runs pinned BoringSSL ABI checks, differential tests, `ctgrind`, ASan/UBSan, ELF symbol audits, and `swole` benchmarks

## Required

- [Add asymmetric, post-quantum, and HPKE APIs to rind-c](/quest/m4/c-abi/rind-c-asymmetric-pq.md) - provides the complete `rind-c` core ABI backing every BoringSSL shim symbol

## Related

- [Proven C ABI, OpenSSL 3 provider, and BoringSSL drop-in](/quest/m4/c-abi/README.md) - epic defining the drop-in layering and boundaries
- [Ship OpenSSL 3.5+ OSSL_PROVIDER backed by rind-c](/quest/m4/c-abi/openssl-3-provider.md) - parallel Wave 3 OpenSSL 3 provider
- [Verify rind-c drop zeroing, CT/sanitizers over C callers, and swole C-API benchmarks](/quest/m4/c-abi/rind-c-ci-verification-and-bench.md) - parallel Wave 3 `rind-c` verification and benchmarks
