# [M] Prove PBKDF2-HMAC-SHA256's SHA-extension rounds loop on x86_64

## Goal

`low::x86_64::sha256::sha256_pbkdf2_rounds_shaext`, the asm block that runs PBKDF2-HMAC-SHA256's rounds after the first on CPUs with the SHA extensions, has a HOL Light proof of the object code rind's build emits, as its neighbours `sha256_compress_blocks_shaext` and `sha256_finish_shaext` do, and `proofs/Rind/X86_64/Pbkdf2.lean` proves `Rind::block`'s SHA-256 branch from that theorem.

## Plan

- The block runs `rounds!` twice per round, the inner then the outer keyed state loaded in ABEF/CDGH order from a stack array, the digest's last two lanes from the static `PAD`, and accumulates the XOR in xmm5 and xmm6, so `x86_64/sha256_shaext_rounds.ml`'s `SHA256_SHAEXT_ROUNDS_CORRECT` covers each compression. State it against s2n-bignum's FIPS 180-4 spec as HMAC over a 32-byte message after one key block, iterated `rounds` times with the XOR sum, and add the block and `PAD` to `admin/prove`'s `hol_light_proofs` and `hol_light_data`.
- Restate the theorem as an axiom about the Rust wrapper, as `Rind/X86_64/Sha256Shaext.lean` restates the finish's, and prove `Rind::block`'s SHA-256 branch, `Pbkdf2.lean`'s `pbIter` over HMAC-SHA256, from it, replacing the temporary `rind.x86_64.kdf.sha256_pbkdf2_rounds_spec` contract.
- Time the same paired PBKDF2-HMAC-SHA256 cases on a SHA-capable AMD host, with aws-lc-rs and the pinned verified-garbage implementation as controls. Cover one and two iterations, one block and a partial second block, reuse of one `Secret`, and full-length verification. The Intel run covers the Alienware P-core.
