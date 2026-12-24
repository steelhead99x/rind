### Generated axioms

`admin/hol-axioms` generates the axioms its TOML manifests list from
the statements of the HOL Light theorems they cite, so a restatement cannot
say more than its theorem. `admin/prove bytes` runs it, in the `hol-light`
dev shell, and fails if a committed file under `Rind/<Arch>/Generated/` with
its header differs from its output. The hand-written statement each replaces
stays a theorem, under its old name and `@[step]`, proven from the generated
axiom, so a hand-written statement stronger than its theorem fails to build,
as `admin/test-hol-axioms.lean` checks.

armv7's cited theorems are all rind's own, on the fork's AArch32 model, which
`Axiom`'s readers do not cover, so `admin/hol-axioms-armv7` translates them,
from the statements `admin/prove hol-light armv7` checks are the proven ones
in `proofs/hol-light/armv7/statements.json`. It reads each Rust wrapper's one
`asm_call!` structurally against the routine's `extern "C"` declaration,
through any `unsafe fn` helper it delegates to, and binds each argument
register or stack word, in the AAPCS order, to what the Rust passes: a
borrowed slice, array, or struct, a local it reads back or discards (the crypto
extension's CBC IV copy), a literal, a length, or a table of a key's length such as
`key_bits`. Struct layouts and alignments are C's, read from the Rust
`repr(C)` types, so an `AES_KEY` is its 244 bytes with `repr(align(16))`. It
checks the routine's bytes against the object the proof asserts, its entry
offset against the proof's symbol check, and the code alignment against the
source's `.align`, which `admin/prove hol-light armv7` checks rind's object
keeps; every memory access against the borrowed objects, the
code, and the callee's frame below sp, whatever size the theorem gives it;
and the register frame against the AAPCS. `DROPPED` lists each premise a
rule discharges; a premise no rule meets, such as bsaes's minimum of eight
blocks or CBC's allowed remainders, stays a hypothesis. So does a premise
that a slice's byte length fits below 2^32, since Lean's `usize` has no such
bound, though Rust keeps every object below `isize::MAX` bytes. For two mutable borrows the generated result uses Aeneas's
parameter order. In `cbc_decrypt_bsaes` the first projection is the updated
IV and the second is the decrypted slice. When a wrapper
narrows the return word, the theorem must bound the word before the
narrowing. The prefix comparison's axiom keeps the premise that the length
fits the 32-bit argument register, since Lean's `usize` is 64 bits wide;
`Rind/Armv7/CtEqual.lean` states it as a hypothesis of
`ct_compare_bytes_spec`, `ct_equal_word_spec`, and `ct_equal_spec`, which
each caller discharges from its tag's length of at most 16 bytes, or HMAC's
`verify` from its digest's of at most 64. A variable the theorem leaves free,
such as AES's round keys `ks`, becomes the axiom's argument with its
preconditions as hypotheses; `Rind/Armv7/AesHw.lean` and `AesNeon.lean`
instantiate it with the round keys the key's `AES_KEY` fields hold.

The SHA-1, SHA-256 and SHA-512 wrappers pass the routine `blocks.len() / 64`
(or `/ 128`) blocks. Each generated axiom requires a nonempty slice of whole
blocks shorter than 2^32 bytes. The dispatch theorems take the byte bound
per slice from their callers. This lets a streaming context process a larger
total across updates. The axioms bind the message
blocks by the theorems' quantified big-endian word reads, and state what the
routine writes to the state array once Lean proves the spec's output has the
same length.

ChaCha20's wrappers point into one state array, at `state[4..12]` and
`state[12..]`. A read through either pointer is of the array's words at the
pointer's offset plus the read's, and must stay in the range the wrapper
borrowed; `admin/test-hol-axioms` moves both ranges and checks that the words
the axiom names move with them.

`rind/src/low/arm/axiom_vectors.txt` holds calls of the ChaCha20 and GHASH
wrappers with nonzero keys, counters, nonces, and accumulators, and the
results an independent implementation gives. The tests beside the wrappers
run the assembly on them, as `just armv7` does.
`admin/test-hol-axioms-armv7.lean`, which `admin/prove lean` checks, takes
each axiom's own statement at the same calls and evaluates it: every premise
and the postcondition must be true, and the postcondition false of a result
with one bit flipped.

The x86_64 and AArch64 rules rely on the following.

- **Reading the statement.** HOL Light loads s2n-bignum's base and then each
  cited proof file, with the printing program's `prove` admitting each goal,
  so it parses and type-checks every statement as the real proof does,
  without the proof's run time, and prints each cited theorem's conclusion as
  JSON, fully parenthesized and typed, with the frame's ABI abbreviations
  rewritten to their definitions. That proves nothing, so whether a statement
  is proven stays with upstream's published proof, except for each axiom a ✓ in
  `benchmarks/verified.toml` reaches, whose proof [runs
  here](hol-light.md#replayed-upstream-proofs). Each object a proof file asserts its bytes
  against is assembled from the fork's source, so `define_assert_from_elf`
  checks the bytes as in s2n-bignum's own build. A cited file must be the one
  `admin/prove-bytes` checks the wrapper's block against, unchanged from
  upstream at the fork's base, as `admin/prove bytes` checks of the whole
  fork before it runs, comparing it with upstream's tree, or one the fork's
  `RIND.md` lists as changed, with its routine source or not. The axiom then
  cites the fork's file, whose proof `admin/prove hol-light` checks, since
  upstream's CI checks only upstream's. A `RIND.md` bullet that names no file
  in backticks on its first line fails the run, since that is all
  `fork_unchanged` reads of it. The definitions and
  decoder the statements load are the fork's: its `x86/proofs/x86.ml`,
  `decode.ml`, and `instruction.ml`, which `RIND.md` lists as changed only
  to add instructions, so the ABI frame lists the frame check expands and the
  decoding of each prologue and epilogue instruction are trusted as theirs. The statements are cached under a key that hashes
  the printing program with every file it loads, the fork, and the dev shell;
  the comparison runs on a cache hit too.
  For rind's own proofs, each HOL Light worker prints the cited statements
  after proving them. `admin/prove hol-light` compares successful workers'
  statements with the committed `proofs/hol-light/<arch>/statements.json`,
  which `admin/prove bytes` reads. Each cited unit's cache key includes that
  snapshot. To refresh it, run `admin/prove hol-light <arch>` for all cited
  units, then copy `.tmp/prove/hol-light/<arch>-statements.json` to the
  committed path. Only real proof runs write these statements.
  Separate print sessions isolate the Edwards base multiplication definitions
  that clash with the other x86_64 proofs, and the compression theorems
  from the mlkem-native revision pinned by `admin/import-mlkem-native`.
- **Dropped machine conjuncts.** `DROPPED` in `admin/hol-axioms` lists each
  with its reason: the entry and return address, the stack pointer, the
  return address's slot, `C_ARGUMENTS`, the routine's bytes and its constant
  table's (which `admin/prove bytes` checks in the Linux build and
  `admin/apple-bytes` in Apple's; the axiom takes `LinuxBuild` for a routine
  `admin/apple-bytes` lists as unchecked), and a table's RIP-relative reach,
  which the linker guarantees. For s2n-bignum a table drops only for a
  block with one `sym` operand whose bytes `admin/prove bytes` checks are
  the routine's `_constant`. For rind's own naked functions the generator
  reads the table layout from Rust and checks the relocation offsets in
  the object the HOL Light proof asserts.
- **`nonoverlapping`.** Each range resolves to an allocation, an offset, and
  a length; a range naming an argument must lie inside it, and the code's,
  a number or its own `LENGTH` (`_mc` in the main theorem, `_tmc` in the
  core), measured from wherever it starts, must end within the bytes the proof asserts
  or the wrapper's restores after the block, at least 2 bytes for each
  callee-saved register the block writes (upstream's
  `curve25519_x25519base_alt` theorems state 4 bytes more than the code).
  No range may
  reach 2^63 bytes from its allocation's base, so no two offsets name one
  address by wrapping around the 64-bit address space. A conjunct drops
  only between distinct allocations one of which is a `&mut` argument, the
  routine's code, or its stack, or the constant table against anything but a
  `&` argument, or between disjoint parts of one allocation. Two `&`
  arguments may alias. For aligned x86_64 word arrays a sufficient hypothesis
  is that the arrays have no word in common, since an overlap must include
  a whole word. Overlapping ranges of the same pointer require `False`,
  including parameters bound to the same Rust argument. Other unresolved
  overlaps fail generation.
  `nonoverlapping_modulo (2 EXP 64) (val p,n) (val q,m)`, which defines
  `nonoverlapping (p,n) (q,m)`, reads alike, with the code's address `pc`,
  a number there, standing for `word pc`. `p = q \/ nonoverlapping ...`, in
  the subroutine theorem or its core, drops where its second disjunct would.
- **AArch64 inline blocks.** `aligned_bytes_loaded` requires the bytes
  checked by the Linux and Apple builds and the instruction alignment
  AArch64 guarantees. The generator binds `PC` to the block entry and
  `C_ARGUMENTS` to the wrapper's operands in `X0` through `X7`. The direct
  theorem must end at the routine's return instruction, which the byte
  check matches to the block exit. For a block that calls local subroutines,
  this is the first return instruction. A subroutine theorem gets its arbitrary
  return address from `X30` and its stack from `SP`, aligned to 16 bytes by
  the Rust inline assembly contract and AAPCS64. Its core frame can
  exclude caller-saved registers if the instructions outside its range
  are matched stack saves and restores, and every core precondition holds
  at that entry. Those are pushes of callee-saved pairs and frame
  allocations, undone in reverse, then stores of callee-saved pairs into
  the allocated frame, loaded back in any order before it is freed. A core
  whose local subroutines push below its entry names that stack's base, a
  multiple of 16 bytes further down, which the block's stack then includes.
  The stack ranges the generator drops must fit in the space those
  instructions allocate. Any slice bounds needed by the core frame also
  become hypotheses.
  For wider ABI frames the generator also decodes the proven bytes with
  GNU objdump. It accepts only known instructions, counts every named
  register as potentially written, expands SIMD ranges and includes the link
  register for `BL`. Leaf routines allocate their frame with a single
  aligned `SUB SP, SP, #n`. The reader also accepts eight-way GCM
  decryption's `STP D8, D9, [SP, #-80]!`. The naked compression calls bind
  their C signatures and use the AAPCS64 frame. The Montgomery wrapper is
  generated by `admin/assembly-wrapper-bindings` from the Lean dispatch proof.
- **AArch64 specializations.** P-256's fixed window of six selects 43 rows
  of 32 affine points from the table argument. The GCM reader checks the
  in-place pointers and bit length, preserves the eight-way address premise,
  and matches the GHASH source, round keys, counter and tag. The sampler
  reader checks packed digit widths, input lengths, tables and returned
  prefixes. Separate HOL sessions load the ML-KEM and ML-DSA uniform
  samplers because their constants clash. The ML-DSA eta samplers use
  ML-KEM's table, checked by `admin/prove lean`.
- **Values and results.** `bignum_from_memory (p,k) s = v` binds `v` to the
  `k` words at its offset in the argument `p` names, which they must lie
  inside; in the postcondition, of the result for the `&mut` argument.
  `bignum_pair_from_memory`, `bignum_triple_from_memory`, and
  `bignum_quadruple_from_memory` read two, three, or four such numbers one
  after another, as a tuple; `wordlist_from_memory` reads words as a list,
  of `u8`, `i16`, `i32`, or `u64` as its words are 8, 16, 32, or 64 bits
  wide, and `read (memory :> bytes (p,k))` the number `k` bytes of a `u8`
  array encode, or of a wider array its words, least significant first. A read of a slice must be of all of it, its length the variable
  the block passes the slice's `len()` in, or another slice's: a read of
  `p` at `q`'s length reads all of `p` under the hypothesis
  `p.val.length = q.val.length`, and a range `(p,c * val k)`, `k` `q`'s
  length, lies inside `p` under `c * q.val.length ≤ p.val.length`, only in
  a checking wrapper's `<name>_unchecked` routine, below, whose wrapper
  asserts those lengths. Fixed reads also require the slice to have the
  stated length. Scratch space only needs to cover the range the frame
  writes. These hypotheses precede the theorem's own. Any other wrapper's
  block reads each slice at its own length. `C_RETURN s = w`, or `read RAX s = w`, which defines it, states the
  wrapper's result, which must return the block's `rax` output `ret`
  through one of `RESULTS`' expressions (`ret`, `ret as usize`, `ret == 0`,
  `ret > 0`): `w` is `word n`, `word (bitval b)`, or a `COND` of them, and
  the axiom states the result as that value, opening `Classical` for an
  `if` on a proposition. A `&mut` slice's result keeps its length, which no
  code can change. `read (memory :> bytesN p) s` reads one element of an
  argument's array, its integers `N` bits wide, at a constant offset or at
  `p` plus a constant and multiples of `N/8` times terms, such as `N/8 *
  (32 * j + i)`, every value of each of which a quantifier `!i. i < k ==>
  ...` keeps inside the array, or inside one row of an array of rows. A
  word, read or passed by value, is its `BitVec`. `!i. i < k ==> !j. j < l
  ==> read ... = f i j` binds `f` to the function reading those elements,
  anywhere it is used, applied or not: the theorem holds of every `f` its
  antecedent allows, and that function, whatever it reads past the bounds,
  is one. A row of an array of arrays reads as that row. A theorem
  variable bound in no role, such as `l` in `read (memory :> bytes (a,384))
  s = num_of_wordlist l ==> LENGTH l = 256 ==> ...`, stays a variable: the
  result quantifies it over the hypotheses and conjuncts that mention it,
  which then state nothing of a run for an `l` no run has. Every
  other antecedent and precondition conjunct becomes a hypothesis, and every
  other postcondition conjunct the result. AArch64 signed word results
  (`ival`) use `BitVec.toInt`, and a `u8` result equals the low byte of
  an existentially quantified return word. A quantifier inside one becomes
  Lean's, its variable renamed away from every other name the axiom uses,
  and a `let` its body with the bound term in place of its variable. The postcondition must set RIP to
  the return address and pop it, or leave RSP unstated for a block whose
  core theorem's frame keeps RSP and which runs nothing outside its range
  but the stripped `ret`, so returns with RSP where it found it.
- **Vocabulary.** `admin/hol-axioms.toml` maps each HOL Light constant, at its
  type, or term shape to Lean, each with why the two mean the same; a shape
  may take subterms, which it translates in turn, as
  `if p_256 divides n then 0 else inverse_mod p_256 n` takes `n`. A
  constant defined as a numeral, such as `p_256`, is checked equal in Lean,
  and `inverse_mod p_256 (2 EXP 256)` is checked to be the inverse of
  `2 ^ 256` below `p256`. A shape's `?n` holes match any term, the same
  one at each use, so a term whose meaning depends on its context, such as
  `ed25519_decode n` under `ed25519_validencode n`, translates only in that
  context. An unlisted constant or term shape fails the run.
- **Binding.** The generator reads the wrapper from the Rust: an
  `#[inline(never)]` function, `pub(crate)`, or for a routine whose slices'
  lengths are related the private `unsafe fn <name>_unchecked` its checking
  wrapper calls, whose body is one `asm!` block, and for a
  result, `let ret: u64;` before it and one of `RESULTS` after it, passing
  each `C_ARGUMENTS` position's argument by `as_ptr` or `as_mut_ptr` of an
  array or slice, or of the field `.0` of a struct around an array, a
  slice's `len()`, or a `u64` by value. An array holds
  `u8`, `i16`, `i32`, or `u64`, directly, in rows (an array of arrays, or of
  structs Rust does not pad), or in a `#[repr(C, align(a))]` struct around
  it, whose alignment drops an `aligned n p` antecedent where `n` divides
  it and `p`'s offset. Each argument goes in its System V register, every
  output operand's destination `_` but the result's `ret`.
  AArch64 uses the AAPCS64 registers and reads the output from the register
  assigned to the result. It recognizes conversions to `u8` or `usize`
  and comparisons of the word to zero. It also recognizes the compare
  wrappers' minimum length and the two little-endian limbs of a
  `u128::from_ne_bytes` operand.
  A variable bound in two roles (entry, stack pointer, return address,
  argument, table, or value) fails, as does a second read of RIP or RSP, and
  anything else.
  A checking wrapper, which `admin/parse-asm` emits around every routine
  whose Rust asserts its slices' lengths, holds only those assertions and
  the call; `admin/prove` `--include`s it, so Aeneas translates the
  assertions, and leaves `<name>_unchecked` opaque. Each generated axiom about
  such a routine is about `<name>_unchecked`, and the theorem about the
  wrapper, under its old name, is proven from it through the assertions;
  `bignum_modadd_short` on each target checks a too-short slice fails the
  translated wrapper, as `wrappers_refuse_mismatched_slices` checks it
  panics in Rust.
- **Frame.** Each memory range the frame lets change must be the `&mut`
  argument's or below the stack pointer, where `asm!` without `nostack` may
  write. Each register it lets change must be one the block declares as an
  output, or one the block is shown to keep: `RSP`, which the stripped
  `ret`'s pop would have moved back, flags unless the block says it preserves
  them, and any register neither the core theorem's frame nor the prologue
  and epilogues around its range write. HOL Light decodes those, and each
  must be a `push` of a register, a `pop` in an epilogue, `sub` or `add` of
  a constant to `rsp`, or the `ret` ending each epilogue, which the block
  strips or `admin/prove bytes` checks branches to the block's end, so the
  core starts with the arguments the block passed. A core theorem that
  exits at several offsets, `read RIP s = word (pc + n1) \/ ...`, has an
  epilogue at each, the code after a `ret` before the last one being its
  own. Local subroutines may follow the last `ret`, where `admin/prove
  bytes` checks the block branches past them instead of returning, for a
  block holding their `ret`s and a core theorem: none of those forms
  branches, so only a call inside the core range, whose frame covers what
  they write, reaches them. A core theorem may set RSP to
  `word_add sp (word k)`, placing `sp` `k` bytes lower. The core theorem's own
  antecedents must hold of every run, as above, its stack range lying inside
  the block's own, placed by the prologue's depth, whose `sub` and `add`
  immediates are signed, and its precondition may only bind its variables,
  each in one role (an array's elements under a bounding quantifier, as
  above, or a list of words whose `num_of_wordlist` is a read of bytes,
  which every number is, of any width), and name its arguments, stack pointer, entry, and bytes,
  reading RSP at most once and loading its `_tmc` exactly once. An
  antecedent `LENGTH l = n` of such a list holds of a list whose `n` words
  hold as many bits as the read, so of one in every run. Its entry and exits must be
  `word pc` or `word (pc + n)` of the code's address, `n` a number or the
  length of its `_tmc`, or of all of it but its final `ret`, at the offsets
  HOL Light split the prologue and epilogues at. A subroutine theorem's frame lets every vector register
  change. A bound-free safety theorem may also bind the initial events
  and existentially quantify a trace function used only in its postcondition.
  A core theorem with a value bound cannot supply the frame.
- **Decoded register effects.** Without such a core theorem, HOL Light
  prints the complete decoded x86_64 block. The generator checks every
  instruction boundary against the byte check, including the bodies of
  local routines after the main return. It rejects unknown effects and
  indirect or out-of-block branches. It counts partial writes at full
  register width, both destinations of a multiply or exchange, and implicit
  string and vector writes. Only registers absent from those writes may
  be removed from the subroutine theorem's ABI frame by this check.
- **x86_64 bindings.** The generator reads the register operands and
  results of inline assembly and the System V argument order of naked
  function calls, including CPU tokens in the Lean call. SHA-256
  finalization reads both digest registers.
  System V calls start with an aligned stack and room for the callee's
  frame. Linux and macOS reserve page zero and the upper canonical half
  of the address space, so the SHA address bounds hold on both.

`admin/test-hol-axioms` checks the generator fails on a theorem citing the
wrong routine, a constant missing from the vocabulary, a core theorem assuming
`nonoverlapping` between two `&` inputs, a frame writing an input or a register the block does
not declare, one variable for two arguments or for the return address and
the result pointer, a core theorem whose precondition fixes its code's address or whose range is not where the
prologue and epilogues were split, an exit whose epilogue ends in no `ret`, a postcondition leaving RSP
unstated whose core theorem may move it, a list length whose words hold
fewer bits than the read binding the list, one variable for two slices' lengths, a
slice read for another's length, a postcondition dropping the wrapper's
result, code after the epilogue's `ret` without local subroutines, local
subroutines without frame evidence, a result through an expression outside
`RESULTS`, another register, or another type, and a hand-edited generated
file. It also checks that a subroutine's separation premise on shared word
arrays survives as a hypothesis and that a repeated pointer cannot silently
satisfy it on one P-256 dispatch target.
