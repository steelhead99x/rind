# [L] The HOL Light generator has one translation path

## Goal

`admin/hol-axioms` translates every x86_64 theorem through its general reader and the manifest's `[[vocab]]` entries, with no method or branch written for one routine. Each HOL constant's Lean meaning is a manifest line with its `why`, and the next rind-owned routine costs a manifest entry and a HOL Light corollary, not a generator method.

## Plan

Found by review on [kixel-ai/rind#1807](https://github.com/kixel-ai/rind/pull/1807). That PR's `aes`, `sha` and `sampler` methods, `call_condition`, `frame_size`, and the `chacha20_ctr32_ssse3_4x`, `bn_mul_mont_nohw` and `mldsa_chknorm` branches (about 43 routine-name conditionals, roughly 500 lines) match one theorem's shape and write the axiom's conclusion from a Python string. `Wrapper.sysv`, `Wrapper.shaext` and `key_layout` compare whitespace-stripped Rust against literal strings for eight functions, so refactoring those wrappers breaks `admin/prove bytes`.

- **rind-owned theorems** (AES, SHA, ChaCha20, `nohw`, `ct_compare`, `ecp_nistz256`): prove a corollary in the same `.ml`, in the binding forms the general reader already takes (`wordlist_from_memory` and `bignum_from_memory` binds, `pointwise` indexed reads), checked by the real `admin/prove hol-light x86_64` run. The samplers use the `frame =` key's rind corollaries over unchanged s2n-bignum blocks.
- **Spec constants**: list `cbc_enc`, `cbc_dec`, `aes_hw_encrypt`, `aes_ctr32_block`, `sha256_hash_blocks`, `sha256_shaext_finish_blocks`, `sha512_hash_blocks` and the `REJ_SAMPLE` functions as `[[vocab]]` entries with a `why`, and drop their paragraph from `proofs/README.md`'s trust base.
- **Naked-call wrappers**: give them [kixel-ai/rind#1732](https://github.com/kixel-ai/rind/pull/1732)'s shape, a checking wrapper around a `<name>_unchecked` whose body is only `asm_call!(...)`, so one reader replaces the per-name prefix and alias tables.

## Waiting

- Maintainer: Should the generator's per-routine translators move into HOL Light corollaries and vocabulary entries? kixel-ai/rind#1807 landed them as Python methods, which work, but they are a second translation mechanism that nobody audits as vocabulary.
  - Unify the paths (Recommended) - the reshaping becomes machine-checked in HOL Light, and the trust base shrinks to the vocabulary.
  - Keep the per-routine methods - no proof rework, and the trust base keeps naming them.
