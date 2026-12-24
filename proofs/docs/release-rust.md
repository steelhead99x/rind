## Release Rust

Run `just prove lean RindIsa.Rust` for the release
ELF checks, including assembly and drop glue. Use `admin/prove lean Rind.Rust`
for the [SymCrypt bridge](../Rind/Rust.lean). The full Lean run includes both. On Linux x86_64 and
aarch64 the same release rlibs as [drop glue](#release-drop-glue) supply
two complete sections per architecture.

- `ct_copy::<32>` keeps each output byte for a one and copies the
  corresponding input byte for a zero. The trace theorem allows any
  condition word.
- `Coeffs::from_message_bits` writes all 256 coefficients in LSB-first
  order. For bit b, FIPS 203 (4.8) rounds 3329b/2 to the nearest integer,
  ties up. The proof covers the inlined `ct_select_i16(b, 1665, 0)` at
  every lane. There is no general standalone select in these objects.

The optional portable-only comparator is outside this calibration. Its
variable-length loop and x86 tail require different loop invariants.
Extending the calibration beyond these two functions requires an automated
ELF-to-RindIsa decoder.

[The programs](../verified-garbage/RindIsa/Rust.lean) use the same
`Rind.AArch64` and `Rind.X86_64` instructions, encoders and semantics as
the assembly proofs. [The ELF reader](../../admin/drop-glue) requires unique
whole-section definitions. It compares both sections with `rind-asm rust`,
including alignment, return bytes and the x86_64 message's one relocation,
which loads its mask. The message calls nothing. The reader resolves the
mask by the relocation's symbol-table index, checks that
`.rodata.cst16` is allocated and read-only, and compares the selected
16 bytes. Local names can repeat.
[The regression test](../../admin/test-rust-mask) redirects that index between
two same-named locals. All other relocations in these sections fail the check.

[Arm](../Rind/Rust/Arm.lean) and [x86](../Rind/Rust/X86.lean) each prove a
terminating execution, restoration of the stack and callee-saved registers,
and VG's `ConstantTime` for both programs. The loop invariant tracks the
input and all completed 16-byte output rows. VG determinism gives the same
result for every execution. [The bridge](../Rind/Rust.lean) extracts each
little-endian halfword and proves equality to SymCrypt's
`Polynomial.Decompress 1 (ByteDecode B)`. The instruction cases run in
`admin/prove vg` on each architecture.

The proofs assume the shared ISA models, correct ELF extraction and
linking, disjoint valid buffers and stack, ABI alignment and a public
return path. Both x86 programs are leaves that can write their 128-byte
System V red zone. The x86 message destination is 16-byte aligned. Rust
fills it with a vector that is not one repeated byte, so the compiler
emits inline stores instead of a call to the C library's `memset`. The
proof covers the standalone release symbols up to the ABI return. Copies inlined
elsewhere in the crate, call-site binding, downstream LTO and timing outside
VG's leakage model remain out of scope.

### Calibration

On desktop (Linux x86_64, rustc 1.98.1, Lean 4.36.0), before the bridge's
witnesses, checking the five files sequentially with warm imports took
9.94 s wall time and 2,133,672 KiB peak RSS. The shared ISA programs occupy 89 lines. The proof files
total 952 lines including comments, hypothesis witnesses and axiom checks
(142 common, 251 AArch64, 349 x86_64 and 210 for the bridge). This excludes the shared
ISA definitions and release builds. To repeat from `proofs/` after both
scoped checks, run the following in the prove shell.

```sh
lake env /usr/bin/time -f '%e %M' bash -ec '
  (cd verified-garbage && lean RindIsa/Rust.lean)
  lean Rind/Rust/Common.lean
  lean Rind/Rust/Arm.lean
  lean Rind/Rust/X86.lean
  lean Rind/Rust.lean
'
```

Adding `-C opt-level=2` to `build_asm` in place of release's level 3
inlined the copy and scalarized both message loops. Neither architecture
matched. Such changes need a new lift before the gate can pass.

Forcing `#[inline(never)]` on the select cost 2835 instructions per
decapsulation (2560 in the 256 calls alone), so it stays inline.
`sh/subshell.sh bench -- swole sim origin/main -- -p rind-bench --bench mlkem`
on x86_64 measured increases of 3.22%, 2.69% and 2.02% at ML-KEM-512,
768 and 1024, with unchanged aws-lc-rs instruction counts.

## Release drop glue

For Linux x86_64 and aarch64, `admin/prove lean` builds
[one downstream instantiation](../../admin/drop-glue.rs) of
`core::ptr::drop_in_place::<T>` per type with optimizations, aborting panics
and no LTO. The helper exports each target's `size_of::<T>()`. The checked-in
[certificates](../verified-garbage/RindIsa/Drop.lean) cover 68 entries and
the enum `rind::KeyPair`. The table gives each value's size in bytes, excluding
heap allocations. For the `boxed_*` entries the proof covers the freed block,
leaving the pointer itself outside the wipe requirement, and for the rest the
whole value. Every entry must wipe the heap blocks it frees before
deallocation, except ML-DSA's public expansion (below).

| Type | Entry | x86_64 | aarch64 |
|---|---|---:|---:|
| `aead::Key` | `aead_key` | 896 | 512 |
| `aead::RandomizedNonceKey` | `aead_randomized_nonce_key` | 32 | 32 |
| `aead::Sealer<'static>` | `aead_sealer` | 200 | 192 |
| `cipher::Aes` | `aes` | 288 | 272 |
| `cipher::AesCbcDecryptingKey` | `aes_cbc_decrypting_key` | 304 | 288 |
| `cipher::AesCbcEncryptingKey` | `aes_cbc_encrypting_key` | 304 | 288 |
| `cipher::AesCtr` | `aes_ctr` | 304 | 288 |
| `key_wrap::AesKek` | `aes_kek` | 40 | 40 |
| `agreement::Scalar` | `agreement_scalar` | 80 | 80 |
| `argon2::Secret` | `argon2_secret` | 16 | 16 |
| `Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>>` | `boxed_ml_dsa_44` | 8 | 8 |
| `Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>>` | `boxed_ml_dsa_65` | 8 | 8 |
| `Boxed<rind::ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>>` | `boxed_ml_dsa_87` | 8 | 8 |
| `Boxed<rind::rsa::KeyPair>` | `boxed_rsa_key_pair` | 8 | 8 |
| `cipher::ChaCha20` | `chacha20` | 32 | 32 |
| `ecdsa::KeyPair` | `ecdsa_key_pair` | 2864 | 2864 |
| `ecdsa::Scalar` | `ecdsa_scalar` | 80 | 80 |
| `ed25519::KeyPair` | `ed25519` | 304 | 304 |
| `ed25519::Seed` | `ed25519_seed` | 32 | 32 |
| `aead::gcm::Key` | `gcm_key` | 960 | 528 |
| `hkdf::Prk` | `hkdf_prk` | 160 | 160 |
| `hkdf::Salt` | `hkdf_salt` | 160 | 160 |
| `hmac::Key` | `hmac` | 160 | 160 |
| `hmac::Context` | `hmac_context` | 384 | 384 |
| `hpke::Exporter` | `hpke_exporter` | 176 | 176 |
| `hpke::PrivateKey` | `hpke_private_key` | 432 | 432 |
| `hpke::PrivateKeyBytes` | `hpke_private_key_bytes` | 80 | 80 |
| `hpke::Recipient` | `hpke_recipient` | 1152 | 720 |
| `hpke::Sender` | `hpke_sender` | 1152 | 720 |
| `kem::DecapsulationKey<rind::kem::MlKem1024>` | `kem_decapsulation_key_1024` | 4872 | 4872 |
| `kem::DecapsulationKey<rind::kem::MlKem512>` | `kem_decapsulation_key_512` | 2568 | 2568 |
| `kem::DecapsulationKey<rind::kem::MlKem768>` | `kem_decapsulation_key_768` | 3720 | 3720 |
| `kem::DecapsulationKeyBytes<rind::kem::MlKem1024>` | `kem_decapsulation_key_bytes_1024` | 3168 | 3168 |
| `kem::DecapsulationKeyBytes<rind::kem::MlKem512>` | `kem_decapsulation_key_bytes_512` | 1632 | 1632 |
| `kem::DecapsulationKeyBytes<rind::kem::MlKem768>` | `kem_decapsulation_key_bytes_768` | 2400 | 2400 |
| `kem::DecapsulationKey<rind::kem::XWing>` | `kem_decapsulation_key_xwing` | 5000 | 5000 |
| `kem::EncapsulationKey<rind::kem::MlKem1024>` | `kem_encapsulation_key_1024` | 1616 | 1616 |
| `kem::EncapsulationKey<rind::kem::MlKem512>` | `kem_encapsulation_key_512` | 848 | 848 |
| `kem::EncapsulationKey<rind::kem::MlKem768>` | `kem_encapsulation_key_768` | 1232 | 1232 |
| `kem::EncapsulationKey<rind::kem::XWing>` | `kem_encapsulation_key_xwing` | 2480 | 2480 |
| `kem::Message` | `kem_message` | 32 | 32 |
| `kem::Seed<rind::kem::MlKem1024>` | `kem_seed_1024` | 64 | 64 |
| `kem::Seed<rind::kem::MlKem512>` | `kem_seed_512` | 64 | 64 |
| `kem::Seed<rind::kem::MlKem768>` | `kem_seed_768` | 64 | 64 |
| `kem::Seed<rind::kem::XWing>` | `kem_seed_xwing` | 32 | 32 |
| `kem::SharedSecret<rind::kem::MlKem1024>` | `kem_shared_secret_1024` | 32 | 32 |
| `kem::SharedSecret<rind::kem::MlKem512>` | `kem_shared_secret_512` | 32 | 32 |
| `kem::SharedSecret<rind::kem::MlKem768>` | `kem_shared_secret_768` | 32 | 32 |
| `kem::SharedSecret<rind::kem::XWing>` | `kem_shared_secret_xwing` | 32 | 32 |
| `KeyPair` | `key_pair` | 2872 | 2872 |
| `ml_dsa::KeyPair<rind::ml_dsa::MlDsa44>` | `ml_dsa_key_pair_44` | 4016 | 4016 |
| `ml_dsa::KeyPair<rind::ml_dsa::MlDsa65>` | `ml_dsa_key_pair_65` | 6128 | 6128 |
| `ml_dsa::KeyPair<rind::ml_dsa::MlDsa87>` | `ml_dsa_key_pair_87` | 7632 | 7632 |
| `ml_dsa::Seed` | `ml_dsa_seed` | 32 | 32 |
| `pbkdf2::Secret` | `pbkdf2_secret` | 168 | 168 |
| `encoding::Pkcs8` | `pkcs8` | 16 | 16 |
| `agreement::PrivateKey` | `private` | 240 | 240 |
| `aead::quic::HeaderProtectionKey` | `quic_header_protection_key` | 320 | 304 |
| `rsa::DecryptingKey` | `rsa_decrypting_key` | 12528 | 10472 |
| `rsa::KeyPair` | `rsa_key_pair` | 12528 | 10472 |
| `encoding::Sec1` | `sec1` | 336 | 336 |
| `agreement::SharedSecret` | `secret` | 67 | 67 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_128f>` | `slh_dsa_sha2_128f` | 96 | 96 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_192f>` | `slh_dsa_sha2_192f` | 144 | 144 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaSha2_256f>` | `slh_dsa_sha2_256f` | 192 | 192 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake128f>` | `slh_dsa_shake128f` | 96 | 96 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake192f>` | `slh_dsa_shake192f` | 144 | 144 |
| `slh_dsa::KeyPair<rind::slh_dsa::SlhDsaShake256f>` | `slh_dsa_shake256f` | 192 | 192 |

The release check lifts exactly the helper's `glue!` entries and compares
every effect with the certificate for that target. Copies inlined into
downstream callers and stack scratch are outside the proof.

The helper is the manifest. [`admin/drop-manifest`](../../admin/drop-manifest),
which `just ci` runs on any change to it, `rind/src/zeroize_on_drop.rs`,
`rind/src/high/signature/any.rs` or `rind-tests/tests/zeroing.rs`, fails
unless it names every type `zeroing.rs` checks. Under rind's `zeroize`
feature, which CI tests `zeroing.rs` with, each checked type must implement
`ZeroizeOnDrop`, which rind implements only in `zeroize_on_drop.rs`; the
script fails if any other file under `rind/src` names the trait, or if that
file names it anywhere it cannot read as an impl. It
requires a line per type listed there and, for a generic type, one
per parameter set `zeroing.rs` instantiates, with a `Boxed` line, named
`drop_boxed_*`, for each variant `any.rs` boxes. `rind::KeyPair` has no drop
of its own, so a caller can move a key out, and keeps its tag. Its own glue
`drop_key_pair` is lifted with a `variant!` line per variant `any.rs`
declares, which the script also requires: each exports an accessor that
returns the variant's payload or null by rustc's own `match`. Lifting the
accessors gives the tag's offset and width, each variant's tag range and its
payload's offset, so the enum's certificate requires, on every tag value of
a variant, every path taken to wipe exactly that payload, or for a `Boxed`
variant to leave the value and free the payload's block. The precondition
that the value is valid bounds a tag LLVM switches on with no compare
(below). The lifter fails
unless each object exports exactly the entries for its build, each by
its own symbol, so glue LLVM merges into an alias is lifted from the
section that holds it and still listed under its own name and size.

[The lifter](../../admin/drop-glue) runs each entry symbolically, following
direct calls and tail calls through the ELF relocations into the same
release rlib that the byte check uses. Every path is explored: a switch on
an enum discriminant, a null pointer or a single bit (AArch64 TBZ, TBNZ and
TST) forks, pruned only by the outcomes the path already fixed (a constant
wider than the zero-extended field it is compared with never equals it, and
a bit above that width is clear), and each FEATURES test forks once per path. It records
each path's effects in order: calls of the proven wipes and `memset(p, 0,
n)`, stores of zero (immediates, the zero register, or vector registers
cleared by `xorps`, `pxor`, `vxorps`, `vpxor` or `movi`, so unrolled vector loops
count), other stores, and `__rust_dealloc`. Pointers and lengths are
tracked as offsets into the value or into a block whose pointer a field held
on entry, so a length may be such a field.

An indirect transfer is followed only where relocations name its target:
AArch64 BLR, or an x86 CALL or JMP, through a register holding a relocated
symbol's address, including one loaded from a static table's slot; an x86
CALL or JMP through a GOT or static table slot; and a jump table, x86's of
PC32 entries or AArch64's compact ADR, LDRB or LDRH, ADD and BR one, once
per entry its index can select. A compare bounds the index; an enum tag no
compare narrowed is bounded by the table itself, which runs to the next
table the function addresses in its section, as the drop's precondition is
a valid value, whose tag rustc's range metadata gives an entry. Any other
transfer stops its path: a function pointer read from the value or its heap
blocks, or a table slot without its own relocation.

One function pointer from the value is followed: an HPKE key's `ops` table,
in `Key<T, F>::free` only. hpke.rs builds each `#[repr(C)]` `KeyOps` only
through `KeyOps::new`, which sets its first word, `free`, to
`ZeroableBox::<T>::free`, and the lifter checks that text. LLVM merges the
`Key::free` bodies for every `T`, so the call says nothing of which `T`, and
the value's table decides at run time. It prints as one effect, `k.<off>`,
the free of the 8-byte box at `<off>` of the value, which stands for any of
the `box_*` entries: the lifter lifts every `ZeroableBox::free` whose address
a static table in the release rlib takes, and the certificate checks that
each writes only its own box and frees only blocks it owns, each wiped. The
lifter requires the box to sit next to the table pointer it reads, and the
certificate that no write reaches the box or its block before the call and
nothing touches the block after. Which `ZeroableBox::free` functions the
release rlib can call through a key table, and that the box is the key's, are
trusted.

ML-DSA's cached public expansion is public, so its `free_expansion`, which
must stay a call of its own, frees it unwiped: the lifter marks a free within
it `r`, a release, which needs no wipe but is otherwise a free.

Anything else also stops its path: an instruction outside the interpreted
subset, a call into a panic, a read of freed memory or of bytes only partly
stored, a loop on an unknown bound, or a callee-saved register not restored.
The other paths still run, then the lifter fails, listing every stop and
printing no certificate.

The lifter's instruction semantics, the ELF tools, linker, calling conventions
and disjoint stack are trusted. We assume `FEATURES` is disjoint from the value
and selects supported instructions, `detect_once` returns a valid mask,
preserves callee-saved registers and leaves the value untouched, and
`__rust_dealloc` and `memset` keep the ABI and touch only their arguments.

`rind-asm drops <arch>` must match the lifted effects and sizes on each
target. [Drop.lean](../verified-garbage/RindIsa/Drop.lean) checks by `decide`
that each entry of the certificate has a path, and for each path: writes to
the value have constant lengths within it, the last write to every byte is a wipe, and each freed block was
wholly wiped before `__rust_dealloc` (byte by byte for a constant length,
or by one wipe of the same symbolic length after any other write) and is
untouched after. No write to a block freed with a constant length may pass
that length. The check does not bound the earlier writes to a block freed with
a symbolic length, or any write to a block the path never frees. A release
need not be wiped. A box free counts as a clobber of the box. A `Boxed`
wrapper's pointer is no secret, so its entry is marked `block`: every path must instead leave the value unwritten and free
the block its pointer names, which the heap check requires wiped. `run_eq`
covers only the writes to the value: its model applies those and treats
every heap wipe, store and free as leaving memory unchanged. It proves, for
any memory and any bytes the other stores write, that the value's writes on
a covering path leave it wiped (as it was for `block`) and change nothing
outside it. It says nothing of what heap blocks hold afterwards: that each
is wiped before its free rests on the `decide` check of the effect list, with
no theorem about memory. Heap blocks are taken as disjoint from the value and
each other, by the allocator's contract. `admin/drop-glue <arch> ... lean`
prints the certificate entries to commit.

`admin/prove vg` cosimulates the lifter on its host architecture. It links
[a runner](../../admin/drop-cosim.rs) with the same glue object and runs every
entry and every `rind::KeyPair` variant on values built through rind's API,
including keys with their lazily made heap state, on the CPU and under Intel
SDE or qemu-aarch64. An allocator hook records each block freed during the
drop with its bytes. [The checker](../../admin/drop-cosim) requires every drop to
match some lifted path, reading its bases and lengths from the memory before
the drop: the same blocks freed in order with the same sizes, each wiped
byte zero when freed or after the drop, each other byte unchanged, nothing
allocated, and a box free as some path of some box entry. It requires every
entry, variant and box to run, and reports how many lifted paths ran. It
validates the lifter's semantics on the paths values reach; the paths no
value reaches rest on review.

### Drops proven on audited ISAs

[Rind.Drop](../Rind/Drop/) proves 66 of the 68 entries, the 8 `box_*` frees and
`rind::KeyPair`'s 20 accessors on both architectures with none of the lifter's
instruction semantics, on Arm's Sail model (`sail-arm`) and on Kraken. 29 wipe
their value once and return. 16 more (`ed25519`, `hpke_exporter`, `slh_dsa_*f`, `aes`,
`aes_ctr`, `aes_cbc_*`, `pbkdf2_secret`, `quic_header_protection_key` and the two
`rsa_*`) keep a stack frame across that wipe, and all but
`aes` then wipe again, RSA's 15 times in all on aarch64 and 16 on x86_64. The other
21 entries and the boxes free heap blocks. [Moving the last
two](/quest/m4/drop-glue-sail-kraken.md), `hpke_private_key` and `key_pair`, is a quest.

`drops` says that an entry called at its symbol returns to its caller with every
byte of its value zero, or for a `box_*` the pointer it holds, none of the blocks the
value owned still live, the callee-saved registers and stack pointer kept, and
all other memory unchanged but the allocator's own, the stack below the caller's
(up to 80 bytes on aarch64, none of it for 29 entries) and, on x86_64, the cache
`detect_once` writes. It holds on Sail in any image that links the
functions, and on Kraken in any program and layout that holds them, even where
LLVM merged two into one.

The four `boxed_*` entries take a pointer to a box and leave it as it was,
since their value is the block, which they wipe and free.

`finds` says the same of an accessor, but that it returns the address of its
variant's payload if the value's tag is one of the variant's, or null if not, and
leaves the value as it was. The tag's offset and width, the variant's tags and the
payload's offset are the certificate's.

- **Code**. `{Aarch64,X86_64}Code.lean` hold every accessor and every function an entry reaches: on aarch64
  its words, which Sail's own decoder reads, and on x86_64 instructions that
  `Op.directive` gives Kraken's syntax and `Fun.encode` bytes.
  `admin/drop-glue <arch> ... code` prints every function the entries, boxes and accessors reach
  from the ELF, its bytes and relocations, decoding nothing.
  [DropCheck.lean](../DropCheck.lean) requires each proven function to be there
  once and the same, and `FEATURES`'s AVX and AVX2 bits to be the ones proven.
  It then has LLVM disassemble `Fun.encode`'s bytes and Kraken's parser read the
  text back to the same syntax. Kraken's parser takes an indirect jump or call
  without AT&T's `*`, so the check drops LLVM's, and fails unless exactly the
  indirect ones have it. The full Lean run does this,
  and `--changed` when the code or the proofs change; `RindIsa.Rust` alone does not.
- **Paths**. `step` runs one instruction on symbolic registers, flags and stack
  slots, follows a call into the glue's own functions and back, forks on a
  branch or a conditional select, and refuses anything else. `sound` proves
  that Sail's or Kraken's step does what it says, and `explore` follows every
  path within a bound on their steps. `agrees` evaluates it in the
  kernel and finds the effects the lifter found, those of the certificate.
  On x86_64 the paths wait for each other where the code loads `FEATURES`, and
  equal ones go on as one: RSA's glue tests that word before each of its 16
  wipes, which would make 4¹⁶ paths.
  The AES, QUIC and PBKDF2 glue reads its enum's tag after a wipe has reached it, so the tag is
  zero and the path takes that branch alone. An AEAD key's is read as it was on
  entry, so the path forks and each side records what it found of that byte.
  `variants_agree` does so for every variant the certificate lists, on all 256
  values of its one-byte tag.
- **Blocks**. [Blocks.lean](../Rind/Drop/Blocks.lean) lists the blocks each value may
  own: where its pointer is, its size, which ML-DSA's and the byte boxes read from
  the value, its alignment, and the tags of an enum that has it. The table is
  read by hand from the Rust types and is part of the statement. A block at another
  place, size or alignment than the code frees proves nothing, but one that the table
  omits and the drop never touches would go unnoticed.
  A path may free a block only once it has found it there, not null and not
  empty, with its own size and alignment and wiped whole, and must end with
  every block freed or found missing. ML-DSA's public matrix alone is
  marked public, and is freed unwiped.
- **Wipes**. `zero_bytes`, `zero_bytes_sse2` and `zero_bytes_avx2` are not
  contracts but proven on Sail and Kraken, from the same programs as below. A
  path may call the AVX2 one only after finding both feature bits.
- **Premises**. Of the callees only two have contracts. `detect_once` reads CPUID,
  which Kraken lacks: it returns AVX and AVX2, and leaves them in `FEATURES`,
  only on a CPU with AVX2, keeps the ABI, and writes only its stack and cache.
  `__rust_dealloc` (`Frees`) is called with the start, size and alignment of a live
  block, whose bytes are all zero unless it is public. It keeps the ABI, leaves
  that block no longer live and every other one as it was, and writes only
  its stack, the block and the allocator's own memory, all of which must be
  mapped on x86_64. No function an entry or
  box reaches calls `memset`, so it has no contract, and `step` refuses such a call.
  The value's blocks must be live, and they, the value and the stack a drop uses
  apart from each other, and the stack aligned.
  On x86_64 all of them must also be mapped and apart from
  that cache, and each GOT entry resolved and apart from all a drop writes. The
  stack is 128 bytes and what `detect_once` and `__rust_dealloc` need.
  `{Aarch64,X86_64}Witness.lean` meet every premise, for each entry and box, with a
  linked image or program and a machine that has just called into it with a value
  that owns every block in its table.

What stays trusted for these entries is Sail or Kraken, the ELF reader, LLVM's
disassembler on x86_64, the linker and loader, `detect_once`, `__rust_dealloc`
and the tables of blocks.

### Wipes and inline masks

[Zero.lean](../verified-garbage/RindIsa/Zero.lean) proves the loop invariant
for the AVX2, SSE2 and AArch64 programs. For any pointer and 64-bit length,
VG execution succeeds with only that region writable, zeroes its bytes and
preserves the rest of memory. It also preserves the register in which
two-call glue saves `self` across the first field drop (RBX or X19).
`rind-asm` binds the entire Linux routines through
RET, `admin/prove vg` cosimulates their instructions on the host architecture,
and the theorems are in the replay `admin/prove lean` runs.
