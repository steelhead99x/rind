module
public import Aeneas
public import Rind.Hide
public import Rind.Aarch64.DerLink
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The rind functions the aarch64 translation leaves opaque.
No proof assumes anything about them beyond the axioms
`Rind.Aarch64.Axioms` lists for each theorem and what each theorem takes
as a hypothesis. `Rind.Aarch64.RsaMont` states the contract for
`bn_mul_mont`.
-/

namespace rind.aarch64

/-- s2n-bignum's `bignum_copy_row_from_table`, transliterated to inline
assembly, which `Rind.Aarch64.Generated.S2nRsa` states. RSA's gather and
P-384's comb lookup both call it. -/
opaque low.aarch64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked
  : Slice Std.U64 → Slice Std.U64 → Std.U64 → Std.U64 → Std.U64 → Result (Slice Std.U64)

/-- P-521's comb row select, which calls a naked NEON routine.
`Rind.Aarch64.Aapcs64` describes the call. -/
opaque low.aarch64.bignum_point_select.bignum_aff_point_select_p521
    (z : Std.Array Std.U64 18#usize) (table : Slice Std.U64) (index : Std.U8) :
    Result (Std.Array Std.U64 18#usize)

/-- What the system source, `getrandom::fill`, writes to the buffer it is
given on the `i`th draw of one key generation, and whether it failed. Opaque:
the functional spec leaves the draws out. -/
opaque mid.p521.PrivateKey.draw :
    Nat → (s : Slice Std.U8) → Result (getrandom.Draw s.length)

/-- What the system source, `getrandom::fill`, writes to the buffer it is
given on the `i`th draw of one key generation, and whether it failed. Opaque:
the functional spec leaves the draws out. -/
opaque mid.p384.PrivateKey.draw :
    Nat → (s : Slice Std.U8) → Result (getrandom.Draw s.length)

/-- What the system source, `getrandom::fill`, writes to the buffer it is
given on the `i`th draw of one key generation, and whether it failed. Opaque:
the functional spec leaves the draws out. -/
opaque mid.p256.PrivateKey.draw :
    Nat → (s : Slice Std.U8) → Result (getrandom.Draw s.length)

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block that hands the compiler back its operand unseen, so the
value itself, as `core.hint.black_box` is. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::ct::opaque_u32`, `opaque_u64`'s barrier on a 32-bit word: the
identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

/-! s2n-bignum's routines, transliterated to inline assembly. -/

opaque low.aarch64.curve25519_x25519base.curve25519_x25519base
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.aarch64.curve25519_x25519.curve25519_x25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.sha3_keccak_f1600.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.aarch64.sha3_keccak_f1600_alt.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.aarch64.sha3_keccak2_f1600.sha3_keccak2_f1600
  : Array (Array Std.U64 25#usize) 2#usize → Array Std.U64 24#usize →
    Result (Array (Array Std.U64 25#usize) 2#usize)

opaque low.aarch64.sha3_keccak4_f1600.sha3_keccak4_f1600
  : Array (Array Std.U64 25#usize) 4#usize → Array Std.U64 24#usize →
    Result (Array (Array Std.U64 25#usize) 4#usize)

opaque low.aarch64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600
  : Array (Array Std.U64 25#usize) 4#usize → Array Std.U64 24#usize →
    Result (Array (Array Std.U64 25#usize) 4#usize)

opaque low.aarch64.bignum_modsub.bignum_modsub_unchecked :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_add_p521.bignum_add_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_inv_p521.bignum_inv_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_neg_p521.bignum_neg_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_mod_n521.bignum_mod_n521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_mul_p521.bignum_mul_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.bignum_sqr_p521.bignum_sqr_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.aarch64.p521_jadd.p521_jadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.aarch64.p521_jdouble.p521_jdouble :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.aarch64.p521_jscalarmul.p521_jscalarmul :
  Array Std.U64 27#usize → Array Std.U64 9#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.aarch64.bignum_eq.bignum_eq
  : Slice Std.U64 → Slice Std.U64 → Result Bool

opaque low.aarch64.bignum_tomont_p256.bignum_tomont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_demont_p256.bignum_demont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_add_p256.bignum_add_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_montmul_p256.bignum_montmul_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_montsqr_p256.bignum_montsqr_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_mod_n256.bignum_mod_n256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.p256_scalarmul.p256_scalarmul
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 8#usize)

opaque low.aarch64.p256_scalarmulbase.p256_scalarmulbase
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array (Array Std.U64
    256#usize) 43#usize → Result (Array Std.U64 8#usize)

opaque low.aarch64.bignum_inv_p256.bignum_inv_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_neg_p256.bignum_neg_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.p256_montjadd.p256_montjadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 12#usize →
    Result (Array Std.U64 12#usize)

opaque low.aarch64.p256_montjdouble.p256_montjdouble
  : Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64 12#usize)

opaque low.aarch64.p256_montjmixadd.p256_montjmixadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 12#usize)

opaque low.aarch64.bignum_modadd.bignum_modadd_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.aarch64.bignum_montmul.bignum_montmul_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.aarch64.bignum_montsqr.bignum_montsqr_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_demont.bignum_demont_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_modinv.bignum_modinv_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result ((Slice Std.U64) × (Slice Std.U64))

/-! aws-lc's SHA-512 routines, behind their Rust wrappers. -/

opaque low.aarch64.sha512.compress_hw
  :
  low.aarch64.cpu.HaveSha3 → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.aarch64.sha512.aligned.compress_aligned
  : Array Std.U64 8#usize → low.aarch64.sha512.aligned.Aligned → Result (Array Std.U64 8#usize)

/-- Whether a slice starts at an 8-byte-aligned address, which the
translation's slices, lists of their elements, do not record. No proof assumes
anything about it, so each covers both answers. -/
opaque sha512.addressAligned : Slice Std.U8 → Bool

/-- `is_aligned`, which Aeneas cannot translate, modelled by hand: it reads
the slice's address and never fails.

```rust
    fn is_aligned(bytes: &[u8]) -> bool {
        bytes.as_ptr().cast::<u64>().is_aligned()
    }

```
-/
def low.aarch64.sha512.aligned.is_aligned (bytes : Slice Std.U8) : Result Bool :=
  ok (sha512.addressAligned bytes)

/-! s2n-bignum's Ed25519 routines, transliterated to inline assembly. -/

opaque low.aarch64.edwards25519_decode.edwards25519_decode
  :
  Array Std.U64 8#usize → Array Std.U8 32#usize → Result (Bool × (Array
    Std.U64 8#usize))

opaque low.aarch64.edwards25519_scalarmulbase.edwards25519_scalarmulbase
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Result (Array Std.U64
    8#usize)

opaque low.aarch64.bignum_madd_n25519.bignum_madd_n25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_mod_n25519.bignum_mod_n25519
  : Array Std.U64 4#usize → Slice Std.U64 → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_neg_p25519.bignum_neg_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.aarch64.bignum_cmp_lt.bignum_cmp_lt
  : Slice Std.U64 → Slice Std.U64 → Result Std.U64

/-! The point routines and field product Ed25519 verification's half-size
check runs. -/

opaque low.aarch64.bignum_mul_p25519.bignum_mul_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.edwards25519_epadd.edwards25519_epadd
  :
  Array Std.U64 16#usize → Array Std.U64 16#usize → Array Std.U64 16#usize
    → Result (Array Std.U64 16#usize)

opaque low.aarch64.edwards25519_epdouble.edwards25519_epdouble
  :
  Array Std.U64 16#usize → Array Std.U64 12#usize → Result (Array Std.U64
    16#usize)

opaque low.aarch64.edwards25519_pdouble.edwards25519_pdouble
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64
    12#usize)

/-! `Rind.ReuseCache` models the four slices of an ECDSA verification
key, the encoded public key of a signing key and the expansion of an
ML-DSA verification key. The model quotes the Rust source. -/

abbrev low.generic.reuse_cache.ReuseCache.new {T : Type}
    (coredefaultDefaultInst : core.default.Default T) :=
  rind.reuseCache.new coredefaultDefaultInst

abbrev low.generic.reuse_cache.ReuseCache.get_or_build_now {T T1 : Type}
    (_coremarkerCopyInst : core.marker.Copy T) (_coredefaultDefaultInst : core.default.Default T)
    (coreopsfunctionFnOnceT1TupleTInst : core.ops.function.FnOnce T1 Unit T) :=
  rind.reuseCache.get_or_build_now coreopsfunctionFnOnceT1TupleTInst

abbrev low.generic.reuse_cache.ReuseCache.get_or_build {T T1 : Type}
    (_coredefaultDefaultInst : core.default.Default T)
    (coreopsfunctionFnOnceT1TupleTInst : core.ops.function.FnOnce T1 Unit T) :=
  rind.reuseCache.get_or_build coreopsfunctionFnOnceT1TupleTInst

abbrev low.generic.reuse_cache.ReuseCache.Insts.CoreCloneClone.clone {T : Type}
    (_coremarkerCopyInst : core.marker.Copy T) (coredefaultDefaultInst : core.default.Default T) :=
  rind.reuseCache.clone coredefaultDefaultInst

/-! The wipe a drop runs, which no theorem calls. -/

opaque low.generic.zeroise.zeroise
  {T : Type _} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  Slice T → Result (Slice T)

/-- Wiping a value, which no proof observes: the translation ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

/-- `ZeroableRef::new`, as `Rind.Aarch64.Dispatch` models a `ZeroableRef`: its
value. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

/-- `ZeroableRef::get`, which panics only on a wiped value, and only a drop
wipes one: its value. -/
def low.generic.zeroise.ZeroableRef.get {T : Type} (r : low.generic.zeroise.ZeroableRef T) :
    Result T :=
  ok r

/-! The entry guard, the data-independent timing guard, and CPU dispatch,
which read no input. -/

opaque low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt

opaque low.entry.Entry.new_secret : Result low.entry.Entry

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

/-- Whether a secret entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_secret_held : Result Unit

opaque low.aarch64.cpu.HaveSha3.check : Result (Option low.aarch64.cpu.HaveSha3)

opaque low.aarch64.cpu.HaveSha3.check_fast : Result (Option low.aarch64.cpu.HaveSha3)

opaque low.aarch64.cpu.HaveSha3.Insts.CoreCloneClone.clone
  : low.aarch64.cpu.HaveSha3 → Result low.aarch64.cpu.HaveSha3

opaque low.aarch64.cpu.HaveCryptoExt.check : Result (Option low.aarch64.cpu.HaveCryptoExt)

/-! aws-lc's SHA-1 routines, behind their Rust wrappers. `Rind.Aarch64.Sha1Sail`
proves both contracts on Arm's Sail model through `aapcs64_call.sha1`. -/

opaque low.aarch64.sha1.compress_hw
  :
  low.aarch64.cpu.HaveCryptoExt → Array Std.U32 5#usize → Slice Std.U8 → Result
    (Array Std.U32 5#usize)

opaque low.aarch64.sha1.compress_nohw
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

/-! aws-lc's SHA-256 routines, behind their Rust wrappers. `Rind.Aarch64.Sha256Hw`
proves both contracts from the wrapper axioms that `admin/prove lean`
generates from rind's assembly proofs. -/

opaque low.aarch64.sha256x8.compress_x4 :
  low.aarch64.cpu.HaveCryptoExt → Array (Array Std.U32 8#usize) 4#usize →
    Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
    Result (Array (Array Std.U32 8#usize) 4#usize)

opaque low.aarch64.sha256.compress_hw
  :
  low.aarch64.cpu.HaveCryptoExt → Array Std.U32 8#usize → Slice Std.U8 → Result
    (Array Std.U32 8#usize)

opaque low.aarch64.sha256.compress_nohw
  : Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

/-! aws-lc's `bn_mul_mont`, behind its Rust wrapper, whose contract
`Rind.Aarch64.RsaMont` derives from the Lean dispatch proof. -/

opaque low.aarch64.mont.mul_mont
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Std.U64 → Result (Slice Std.U64)

/-! P-384's s2n-bignum routines, its table select, and `bignum_mux`. -/

opaque low.aarch64.bignum_add_p384.bignum_add_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.aarch64.bignum_demont_p384.bignum_demont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_inv_p384.bignum_inv_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_montmul_p384.bignum_montmul_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.aarch64.bignum_montsqr_p384.bignum_montsqr_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_mux.bignum_mux_unchecked
  :
  Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result
    (Slice Std.U64)

opaque low.aarch64.bignum_neg_p384.bignum_neg_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.bignum_tomont_p384.bignum_tomont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.p384_montjdouble.p384_montjdouble
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Result (Array Std.U64
    18#usize)

opaque low.aarch64.p384_montjmixadd.p384_montjmixadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 18#usize)

/-! Whether the CPU runs pyca/verified-garbage's P-384 `d·G`, for key
generation and ECDSA's nonces, and its ECDSA verification, which read no
input, and its routines behind their Rust wrappers, whose contracts
`Rind.Aarch64.VgP384` states. -/

opaque low.aarch64.p384_vg.MulBase.check
  : Result (Option low.aarch64.p384_vg.MulBase)

opaque low.aarch64.p384_vg.MulBase.public_key
  : low.aarch64.p384_vg.MulBase → Array Std.U8 48#usize →
    Result (Option (Array Std.U8 97#usize))

opaque low.aarch64.p384_vg.Verify.check
  : Result (Option low.aarch64.p384_vg.Verify)

opaque low.aarch64.p384_vg.Verify.ecdsa_verify
  :
  low.aarch64.p384_vg.Verify → Array Std.U8 97#usize → Array Std.U8 48#usize →
    Array Std.U8 96#usize → Result Bool

opaque low.aarch64.p384_montjscalarmul.p384_montjscalarmul
  :
  Array Std.U64 18#usize → Array Std.U64 6#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.aarch64.bignum_mod_n384.bignum_mod_n384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.aarch64.p384_montjadd.p384_montjadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

/-! Whether the CPU runs pyca/verified-garbage's P-256, which reads no input,
and its routines behind their Rust wrappers, whose contracts
`Rind.Aarch64.VgP256` states. -/

opaque low.aarch64.p256_vg.P256.check : Result (Option low.aarch64.p256_vg.P256)

opaque low.aarch64.p256_vg.P256.check_public_key : Result (Option low.aarch64.p256_vg.P256)

opaque low.aarch64.p256_vg.P256.public_key
  : low.aarch64.p256_vg.P256 → Array Std.U8 32#usize → Result (Option (Array Std.U8 65#usize))

opaque low.aarch64.p256_vg.P256.ecdh
  :
  low.aarch64.p256_vg.P256 → Array Std.U8 32#usize → Array Std.U8 65#usize → Result (Option
    (Array Std.U8 32#usize))

opaque low.aarch64.p256_vg.P256.verify
  :
  low.aarch64.p256_vg.P256 → Array Std.U8 65#usize → Array Std.U8 32#usize → Array Std.U8
    64#usize → Result Bool

/-- pyca/verified-garbage's PBKDF2 routines, behind their Rust wrapper,
`Pbkdf2::derive`, whose contracts `Rind.Aarch64.VgPbkdf2` states. The
iteration count is the `u32` its `NonZeroU32` holds. -/
opaque low.aarch64.pbkdf2_vg.Pbkdf2.derive
  : low.aarch64.pbkdf2_vg.Pbkdf2 → Slice Std.U8 → Slice Std.U8 → Std.U32 → Slice Std.U8 →
    Result (Slice Std.U8)

/-- `low::generic::hide::hide`, the barrier MD5's steps run, which
`Rind.Hide` models. -/
abbrev low.generic.hide.hide := rind.hide

/-! The constant-time compares behind `low::generic::ct_equal`, whose inline
assembly `Rind.Aarch64.CompareAsm` proves and `CtEqualBindings` uses. -/

opaque low.aarch64.cpu.ct_compare_16
  : Array Std.U8 16#usize → Array Std.U8 16#usize → Result Std.Usize

opaque low.aarch64.cpu.ct_compare_bytes : Slice Std.U8 → Slice Std.U8 → Result Std.U8

/-- x86_64's AVX-512 IFMA X25519 and Ed25519, which no aarch64 CPU runs, and
which the proofs here take as not running. -/
opaque low.aarch64.curve25519_ifma.Curve25519Ifma.check : Result (Option low.aarch64.curve25519_ifma.Curve25519Ifma)

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.ed25519_key_pair
  : low.aarch64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Result (Array Std.U8 64#usize × Array Std.U8 32#usize)

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.ed25519_sign
  : low.aarch64.curve25519_ifma.Curve25519Ifma → Array Std.U8 64#usize → Array Std.U8 32#usize → Slice Std.U8 →
    Result (Array Std.U8 64#usize)

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.ed25519_verify
  : low.aarch64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.Insts.CoreCloneClone.clone : low.aarch64.curve25519_ifma.Curve25519Ifma → Result low.aarch64.curve25519_ifma.Curve25519Ifma

/-- x86_64's AVX-IFMA X25519 and Ed25519 verification, which no aarch64 CPU
runs, and which the proofs here take as not running. -/
opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check : Result (Option low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma)

opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.ed25519_verify
  : low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.Insts.CoreCloneClone.clone : low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma → Result low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma

/-- Map the same RFC 9881 CHOICE between the two translations, preserving
the slices borrowed from the document. -/
def mlDsaOfDer : rind.der.high.asn1.pkix.MlDsaPrivateKey → high.asn1.pkix.MlDsaPrivateKey
  | .Seed ξ => .Seed ⟨ξ.octets⟩
  | .ExpandedKey sk => .ExpandedKey ⟨sk.octets⟩
  | .Both k => .Both ⟨⟨k.seed.octets⟩, ⟨k.expandedKey.octets⟩⟩

/-- ML-DSA links the target-independent SPKI decoder. -/
def high.signature.ml_dsa.decode_spki (der : Slice Std.U8) (oid : high.asn1.ObjectId) :
    Result (core.result.Result (Slice Std.U8) error.Error) := do
  let r ← rind.der.high.signature.ml_dsa.decode_spki der (oidToDer oid)
  match r with
  | .Ok k => ok (.Ok k)
  | .Err e => ok (.Err (errOfDer e))

/-- ML-DSA links the target-independent PKCS#8 decoder. -/
def high.signature.ml_dsa.decode_pkcs8 (der : Slice Std.U8) (oid : high.asn1.ObjectId) :
    Result (core.result.Result (high.asn1.pkix.MlDsaPrivateKey × Option (Slice Std.U8)) error.Error) := do
  let r ← rind.der.high.signature.ml_dsa.decode_pkcs8 der (oidToDer oid)
  match r with
  | .Ok (k, pub) => ok (.Ok (mlDsaOfDer k, pub))
  | .Err e => ok (.Err (errOfDer e))

opaque low.aarch64.p521_jmixadd.p521_jmixadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 18#usize → Result (Array Std.U64 27#usize)

end rind.aarch64
