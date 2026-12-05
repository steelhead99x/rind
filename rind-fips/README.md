# rind-fips

**Not FIPS 140-3 validated.** The module has no CMVP certificate, so neither
it nor anything built on it may claim FIPS 140-3 validation or compliance.
It is built to pass validation, ready for an accredited lab to test;
validation waits for a sponsor to fund that lab's testing and the CMVP
submission.

rind's approved algorithms from a cryptographic module built to FIPS 140-3
Level 1's requirements.

The module is a shared library, `librind_fips_module.so`, which this
crate's build script builds from rind's source with pinned flags and links.
Its API is rind's, less what FIPS 140-3 does not approve, so code that uses
only approved algorithms switches with `use rind_fips as rind`.

## What the module does

- **Integrity.** As it loads, it runs the HMAC-SHA-256 and SHA-256
  self-tests, then compares an HMAC-SHA-256 over its code, constants, and
  relocated data with the value the build wrote into it.
- **Self-tests.** Each algorithm's known-answer test runs before its first
  use, and a pairwise consistency test follows every key pair generation.
  [`self_test`] runs them all on demand.
- **Error state.** A failed test prints its name and aborts the process.
- **Approved services only.** A successful call is the service indicator:
  what is not approved, such as X25519, ChaCha20-Poly1305, SHA-1 hashing,
  or a PBKDF2 salt under 16 bytes, is absent or refused.
- **Zeroization.** Keys live only behind the module's handles and never
  move. Every service that handles a secret zeroes the stack it used, and
  the module's allocator zeroes every block it frees. So a thread calling
  the module needs up to 160 KiB of stack free beyond its own: what RSA,
  ML-DSA, and the self-tests reach, which Rust's 2 MiB default and glibc's
  8 MiB leave room for.
- **Random.** Every random value comes from an SP 800-90A HMAC_DRBG seeded
  from the OS, outside the module's boundary: one per thread, which wipes
  itself as its thread exits, and as the process exits, the module wipes
  those of threads still running. A forked child wipes its copies of the
  DRBGs of its parent's other threads, which it does not run. Every draw
  reseeds from the OS first, so a child never repeats its parent's output,
  even one forked by a raw `clone` that skips the module's fork handlers.
- **AES-GCM IVs.** The module seals only under IVs it generates (IG C.H).
  A `RandomizedNonceKey` draws each 96-bit IV whole from the DRBG
  (scenario 2) and seals at most 2^32 messages. A `TlsRecordSealingKey`
  is TLS 1.3's (scenario 5, RFC 8446): it seals a record only if its
  sequence number, the nonce XORed with the first nonce, is above the last
  and below 2^64 - 1, so the caller must rekey before it wraps. Keys live
  only in memory, so after a restart a new key is established, as IG C.H
  requires. A seal that fails zeroes its buffer, as aws-lc's does.

## Running

A program that depends on `rind-fips` links `librind_fips_module.so`
dynamically. `cargo run` and `cargo test` find it in the build's output;
a program deployed elsewhere needs the library on its loader's path, such
as beside it with an `$ORIGIN` run path.

The module builds only for glibc Linux on x86_64 and aarch64, its tested
environments' kind. On x86_64 it requires AES-NI, PCLMULQDQ, and the AVX2
generation's integer instructions (BMI1, BMI2, ADX, MOVBE), and on aarch64
the crypto extension; it refuses to load without them, naming the first
missing. `RIND_CPU_DISABLE_<feature>` masks a feature at load, which is how
each CPU path is reached for its ACVP run.

## ACVP

[rind-acvp](../rind-acvp/README.md) answers ACVP's test sets for the module,
as aws-lc's `acvptool` asks. The hidden `__acvp` feature builds it a module
with one more symbol, `rind_fips_acvp`: the deterministic forms of the
randomized services, which FIPS 203 and 204 allow only for testing. Nothing
else may turn it on.

## What it does not offer

These are in `rind` but not here, since FIPS 140-3 does not approve them:

- X25519, ChaCha20-Poly1305, XChaCha20-Poly1305, and ChaCha20
- MD5 and SHA-1 hashing; SHA-1 remains for HMAC, HKDF, PBKDF2, and
  verifying legacy signatures
- HPKE, RSA-OAEP, RSA blind signatures, and ECVRF
- RSA-PSS with a salt of another length than the hash's (`rsa::PssSaltLength`),
  or verification of any salt length (`rsa::verify::PSS_*_ANY_SALT`)
- AES-GCM sealing with a caller's nonce (`aead::Key` and `aead::gcm::Key`
  only open): FIPS 140-3 approves sealing only under an IV the module
  generates, so `aead::RandomizedNonceKey` seals under random 96-bit nonces
  from the DRBG, rather than XChaCha20-Poly1305 as rind's does, and
  `aead::TlsRecordSealingKey` seals TLS 1.3 records

Nor is there a `TlsRecordOpeningKey`, as aws-lc-rs has: opening a TLS 1.3
record checks nothing that opening any AES-GCM message doesn't, so
`aead::Key` opens them, and a FIPS build of rind-aws-lc-rs wraps it to back
aws-lc-rs's type.
