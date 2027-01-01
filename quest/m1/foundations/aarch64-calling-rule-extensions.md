# [M] Name the CPU extensions each aarch64 calling rule may use

## Goal

Every aarch64 assembly calling rule names the CPU extensions its routine may use, taken from what the Rust has checked before the call. A routine that uses any other has no proof.

Non-goals: x86_64's rules, changing how rind detects features or picks a backend, or changing the statement of a published theorem.

## Plan

Decided 2026-12-25 (maintainer, `/quest-import` of [#2689](https://github.com/kixel-ai/rind/issues/2689)): ✅ state each call's extension bounds in the aarch64 calling rules once [#2779](https://github.com/kixel-ai/rind/pull/2779) lands.

The old model gave every CPU SHA-3, SHA-512, SVE2 and the rest. #2779 narrowed that: `OnSail` in `proofs/sail-trial/Trial/Relation.lean` assumes the CPU has the extensions that the run's own instructions need (`Supported`, by the table `extended`). No rule bounds them, so a routine that used AES without rind having checked for it would keep its proof. #2779 closed the same gap for memory by naming the addresses a call may use; do the same for extensions, as its `LANDING.md` suggests.

### The rule

- `OnSail` takes the extensions a run may use, and assumes only that the CPU has those, in place of the premise on `Supported`. The user of the claim fixes them, never the proof, as with `loads` and `stores`.
- `Running` in `Rind/Aarch64/Machine.lean` gains the extensions the process may use, which `Code.Runs` passes on. `CallDesc` in `Aapcs64.lean` gains `features`, empty by default, and `Entry` says that the process may use those, and nothing about more.
- Prove beside `stays` in `Trial/Model.lean` that a run through a word whose extension is not named has no proof, and keep `pinned`.

### Where `features` comes from

`admin/assembly-wrapper-bindings`, and the generator of the `Vg*` descriptions, write it from the Rust, never by hand:

| Token in `rind/src/low/aarch64/cpu.rs` | Extensions |
|---|---|
| `HaveCryptoExt` | `FEAT_AES`, `FEAT_PMULL`, `FEAT_SHA1`, `FEAT_SHA256` |
| `HaveSha3` | `FEAT_SHA3`, `FEAT_SHA512`, both of which Rust's `sha3` covers |
| `HaveSve2` | `FEAT_SVE2` |

- A wrapper that takes a token gets that row, as SHA-1's, SHA-256's, SHA-512's and the SVE2 ChaCha20's do.
- Some take none, such as AES's block functions, whose key type only a token builds. There the `# Safety` section must name the token as what the caller promises, which the generator matches word for word, as `allowed` already does for SHA-1's block count. This leaves the key types' layout alone.
- With neither, `features` stays empty. The proof then fails if the code uses an extension, so a forgotten check cannot pass.
- The table is trusted text. Keep it in one place, and have the generator refuse a token `cpu.rs` does not define.

### The proofs

- Each bridge owes that its code's words need only the named extensions. The release words are data, so a decidable check over `Code` settles it in the kernel, and `Confined` in `Rind/Aarch64/Sail.lean` is the pattern for carrying it along a run.
- Entry-state witnesses (`Aapcs64Possible.lean`, `VgWitness.lean`) choose a process with every extension.
- The bound sits inside the calling rules, so no published theorem gains a hypothesis. Add no axiom and no unaudited module.

The maintainer accepted the current text of the calling rules and asks for a new answer on any change (`LANDING.md`, step 4). Show the changed trusted text under the PR's `## Waiting`. Land before the maintainer signs `Trial/Relation.lean` if possible, since a signature covers its hash.

### Verify

- Drop one row from a generated description, such as `sha1HwCall`'s, and see its proof fail.
- `just prove lean --changed`, `admin/ledger check` and `just ci`. No mark in `benchmarks/verified.toml` changes.
- Update `TRUST.md`'s and `LANDING.md`'s text on extensions.

## Hosts

- linux - Lean builds and kernel replay run on Linux (`azure-x64` or `azure-arm`)

## Waiting

- kixel-ai/rind: https://github.com/kixel-ai/rind/pull/2779 lands on `main`, bringing the calling rules this changes. Check with `gh pr view 2779 --repo kixel-ai/rind --json state`.

## Related

- [Check Sail's output in CI and let exactly seven CPU-state definitions be signed](/quest/m1/foundations/sail-ci-drift-and-signable-cpu-state.md) - the other leftover of [#2689](https://github.com/kixel-ai/rind/issues/2689), which it closes
