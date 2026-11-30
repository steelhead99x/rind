rind is a pure-Rust cryptography library for [MoQ](https://github.com/moq-dev/moq), derived from [graviola](https://github.com/ctz/graviola), which it no longer tracks.
This is one Rust workspace: the `rind` library, its `rind-<consumer>` adapter crates such as `rind-rustls`, and the unpublished `rind-fips` module, ACVP wrapper (`rind-acvp`), bench, cpuid, timing, and fuzz crates.
[ARCHITECTURE.md](ARCHITECTURE.md) covers the `low`/`mid`/`high` layering, [PLATFORMS.md](PLATFORMS.md) the CPU requirements, and [CONTRIBUTING.md](CONTRIBUTING.md) how to run the tests.

# Required

- Exactly one backend compiles per target, the portable one where rind has no assembly, and it requires only the CPU features its target enables at compile time.
- Keys, signatures, ciphertexts, and encodings are hostile input: a malformed one is an error, never a panic, and its cost is bounded by design.
  Clippy's panic lints hold `rind` and its adapters except `rind-ring` to this: rewrite an index, unwrap, or overflow so it cannot panic, or state the bound that rules it out in a targeted `#[expect(lint, reason = "...")]`. Tests may panic.
- Secret-dependent code runs in constant time: no branch, memory index, or variable-time instruction depends on a secret. New secret-handling paths get a ctgrind test (`admin/ctgrind`). The one exception is Argon2id's data-dependent addressing, everything after its first pass's first half, which picks the memory it reads from password-derived values: the cost of its memory hardness, which RFC 9106 and RFC 9807 accept. It declassifies each such index, so ctgrind still checks the rest.
- Pick the fastest permissively licensed source for each primitive on each backend. Take a formally verified one (s2n-bignum, libcrux/HACL*, pyca/verified-garbage, fiat-crypto) only where it measures as fast at every size; otherwise run the fastest and plan its proof. New arithmetic states where its correctness argument comes from.
- The long-term goal is every path proven in Lean, functional correctness and the assembly's constant time, with upstream theorems imported as axioms. Speed still wins: until then a path keeps whatever proofs it has, scattered across HOL Light, F*, or Coq, or weaker ones, decided case by case.
- Test every primitive against Wycheproof where vectors exist, and differentially against aws-lc-rs (a dev-dependency only), and against a Rust implementation that shares no code with the path rind runs, such as RustCrypto's or libcrux's. Where aws-lc-rs lacks the algorithm, the latter alone, and follow the standard and its LAMPS or IETF profile for behavior.
- Give the API one way to do each job. Borrow an aws-lc-rs or ring name only when it is as clear; the migration guide maps theirs to rind's.
- When in doubt about behavior (what to accept, refuse, or wipe), follow aws-lc-rs: it is the library rind would use if it didn't require C.
- A key type wipes its whole value on drop, public parts included: FIPS 140-3 requires zeroising public security parameters too, and a whole-value wipe lets `rind/tests/zeroing.rs` check every byte. An enum that only carries such key types, such as `rind::KeyPair`, wipes nothing itself: its variants wipe their whole values, and a `Drop` of its own would stop callers moving the key out. Wipe keyed state and heap scratch derived from a private key before they are freed, since that scratch can be as good as the key, through `low::zeroise` or `low::zeroise_value`. Wipe nothing else: digest contexts, decrypted messages, stack temporaries, other scratch, and copies inside a call stay unwiped. Safe Rust cannot read them, so wiping them costs speed for nothing. The exception is an imported routine whose upstream builds such a wipe into the code it proves and offers no variant without it: rind keeps that wipe, since editing proven code would void the proof, and the routine's measured speed includes its cost.
- The FIPS module also wipes the SSPs that live only inside a call, such as ECDSA's nonce or HMAC's padded key blocks, by zeroing each service's stack and every heap block it frees, so that cost stays in `rind-fips`.
- Benchmark performance-sensitive changes against aws-lc-rs. A dispatched `bench` or `ctgrind` run names only what the change reaches, since without it the run covers everything: `bench` the bench targets, as `gh workflow run bench --ref <branch> -f benches='aes_gcm sha2'`, and `ctgrind` the jobs and their rows, as `-f jobs='x86_64-sde:rsa4096 armv7:no-neon'` (see `sh/select-jobs.sh`), and `prove` the jobs, as `-f jobs='hol-light-armv7 cosim'`.
- An adapter for a third-party crate lives in its own `rind-<consumer>` crate, so that crate's major bump never forces one in `rind`. It offers exactly the API of the provider its upstream ships, adding nothing, so swapping one for the other changes no other code; its README lists what rind cannot back. A divergence is a bug, fixed in a patch release.

# Development

PRs target `main`.

Agents may post in the kixel-ai, kixelated, and moq-dev orgs; anywhere else, ask the maintainer first, with no standing approval.

Quests: before any work, run `quest context` and follow it, unless this session already holds its rules.
