# [L] HOL Light theorems generate their Lean axioms

## Goal

`admin/prove` has HOL Light read the statement of each HOL Light theorem a Lean axiom cites, translates it into a generated Lean axiom about the Rust wrapper, and fails if the committed generated files differ from its output or if it meets a construct it cannot translate soundly. x86_64's four X25519 axioms and `bignum_montmul_p256_spec` move onto it as the pilot: each generated axiom replaces the hand-written one, and the hand-written statement becomes a theorem proven from it that keeps its name and `@[step]`, so no proof using it changes.

## Plan

- **Reading the statement.**
  - For s2n-bignum's theorems, load the cited proof file from `thirdparty/s2n-bignum` with `prove`, `time prove`, and `prove_steps` replaced by a stub that admits each goal. HOL Light then parses and type-checks every statement exactly as the real proof does, in seconds rather than the proof's run time.
  - For mlkem-native's theorems, do the same from its `proofs/hol_light` tree at the revision `admin/import-mlkem-native` pins, which `admin/upstream mlkem-native` fetches. Check that revision as s2n-bignum's is checked.
  - For rind's own proofs in `proofs/hol-light/`, print each theorem's conclusion during the real `admin/prove hol-light` run rather than loading the file a second time.
  - The stub is safe because the output is only a statement: whether it is proven stays with upstream's published proof, or with `admin/prove hol-light` for rind's own.
  - The fork's base is the revision the axioms cite, and `admin/regenerate` already checks every unlisted file matches upstream there. The generator fails if a cited file is one of the fork's changed files and the citation doesn't name the fork.
  - The generator prints each cited theorem's conclusion fully parenthesized, with types.
- **Translating.** A theorem `!vars. A1 /\ ... ==> ensures <arch> pre post frame`, or several such theorems for one wrapper, become one axiom over the wrapper's arguments and result:
  - **Outer antecedents.** Each antecedent outside `ensures` stays a hypothesis unless a rule below discharges it. An example is `bn_mul_mont_nohw`'s width bounds and Montgomery-inverse condition.
  - **Dropped machine conjuncts.** These come from a fixed, reviewed list, each with its reason:
    - the PC, stack pointer, return address, and `C_ARGUMENTS`;
    - the ABI's alignment;
    - `bytes_loaded`, only for the builds whose bytes `admin/prove bytes`, `admin/prove lean`, or one of rind's own HOL Light proofs checks (such as armv7 `ct_compare_bytes.ml`'s `define_assert_word_list` over the block `admin/prove hol-light` extracts), each recording the build it covers. Where only some targets' objects are checked, such as GNU/Linux's for the AES-CTR, AES-CBC, and SSSE3 ChaCha20 proofs, the axiom keeps a hypothesis naming that build.
  - **`nonoverlapping` conjuncts.** The generator resolves both ranges to their allocation, offset, and length. A conjunct drops only when the two are then provably disjoint: distinct allocations where one is a `&mut` argument, the routine's code, or its stack, or disjoint offsets within one allocation. Two shared `&` inputs may alias, and one pointer passed in two positions, as `p256_point_add_affine` passes `p1`, is not disjoint from itself, so either stays a hypothesis. A theorem whose `nonoverlapping` premise no call can meet is then visible as an unsatisfiable hypothesis, as [the witness quest](/quest/m4/verified/hypothesis-witnesses.md) checks.
  - **Value conjuncts.** `bignum_from_memory (x,k) s = n` and the like bind the theorem's variables to the wrapper's arguments. Each read is translated with its exact offset and word count, the whole array only when the extent matches it. `bignum_emontredc_8n`, for example, reads the low and high halves separately. Every read must fit its argument, through a fixed-size array type or a length hypothesis on the axiom that the translated wrapper around the call discharges. A 15-word `x` passed to `bignum_kmul_16_32`'s call, which reads 16, then cannot satisfy the axiom.
  - Any other `pre` conjunct becomes a hypothesis.
  - **Results.** `post`'s value conjuncts become the result, read the same way.
  - **Frame.** `MAYCHANGE` drops only after it is checked: every memory it may write must be a `&mut` argument's buffer or the routine's own stack, and every register it may change must be one the ABI or the call's clobber list lets it change. Anything else fails the run.
  - **Inline blocks.** Where rind inlines a routine as an `asm!` block without its final `ret`, as for `bignum_montmul_p256`, the theorem's return conjuncts (the return address, `RSP` advanced by eight) are accounted for by an explicit rule for the stripped `ret`. The resulting frame is then checked against the block's own clobbers and its duty to restore `RSP`. A `*_SUBROUTINE_CORRECT` frame allows every register the ABI lets a callee change, the vector registers included, which an `asm!` block declaring only general-purpose clobbers cannot. For an inline block, use the routine's core theorem (`BIGNUM_MONTMUL_P256_CORRECT` for the pilot) where it exports one, whose frame names only the registers its body writes; otherwise the subroutine theorem's frame stands for memory. Each register that frame lets change but the clobbers leave out needs sound evidence that the block preserves it: the prologue and epilogue save and restore it, a checked register-effect analysis of the assembled block (its local calls and implicit writes included) shows it is never written, or a narrow frame proven for that block excludes it. `admin/prove-bytes`' `LOOSE` name scan is not such evidence, since it misses implicit writes and does not run for blocks without a core frame, such as x86_64 `bignum_kmul_32_64`.
  - **Vocabulary.** A table maps each HOL Light constant to its Lean counterpart: `bignum_from_memory (x,k)` to `wordsNat x.val`, `rfcx25519` to `rind.spec.rfcx25519` (concrete once [concrete-rfcx25519](/quest/m2/confidence/concrete-rfcx25519.md) lands, with that HOL-to-Lean definition equivalence recorded in the trust base), and so on. An unlisted constant or term shape fails the run.
  - **Several theorems.** One wrapper can rest on several theorems, as `p256_montjmixadd`'s does on upstream's theorem for unequal points and rind's own for the zero-Z result. Its axiom is then the conjunction of their translations, each cited.
- **Binding arguments.** The generator reads which wrapper argument each `C_ARGUMENTS` position names from the Rust, never from a hand table:
  - from an inline `asm!` block's operands (`in("rdi") res.as_mut_ptr()`);
  - from an `asm_call!` or naked function's `extern` signature and the ABI's argument-register order;
  - from an output register operand, such as `out("xmm2")`, for a result left in a register.
  - Every call the wrapper can reach needs a theorem. A wrapper that dispatches to two routines, as `ecp_nistz256`'s does, binds each.
  - The opaque item an axiom is about must be the call alone. A check the wrapper makes in Rust before it, such as `bignum_kmul_16_32`'s length assertion, moves out of the opaque item so Aeneas translates it. Otherwise the generator fails rather than emit an axiom claiming the wrapper returns where it panics.
- **Output.**
  - Generated axioms go in `proofs/Rind/<Arch>/Generated/`, one file per source. They are committed, so `admin/prove lean` checks them on any host.
  - The HOL Light step runs in the `hol-light` dev shell beside `admin/prove hol-light`, and fails on any diff from the committed files, as `admin/neon-vectors.rs`'s output does.
  - The printed conclusions are cached with the proof's result key. The comparison with the committed files runs on every run, a cache hit included, so a push that edits a generated axiom without touching its proof or bytes is still checked.
  - Each PR moving axioms onto the generator also moves the `Axioms.lean` `#guard_msgs` pins to the generated names, and updates `admin/ledger`'s groups and rows, so the ledger passes at every step.
- **Tests.** Negative tests show the check fails on each of:
  - a hand-edited generated file;
  - a theorem citing the wrong routine;
  - a constant missing from the table;
  - a dropped `nonoverlapping` between two `&` inputs;
  - a frame that writes an input;
  - a hand-written theorem that no longer follows from its generated axiom.
- Document the generator, the table, and the dropped-conjunct list in [`proofs/README.md`](/proofs/README.md#trust-base)'s trust base, since each is trusted from here on.
- The arch children add the binding forms and vocabulary their families need. The rules above hold for every child.
