module
public import Aeneas
public import VerifiedGarbage.TCB.Mem
public import Rind.Hide
public import Rind.Spec
public import Rind.X86_64.DerLink
public import Rind.X86_64.KeccakLanesExternal
public import Rind.X86_64.MlKem.TypesExternal
public import Rind.RowSelect
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The rind functions the x86_64 translation leaves opaque. No proof
assumes anything about them beyond what
`Rind.X86_64.S2nBignum`, `Rind.X86_64.AwsLc`, `Rind.X86_64.ValeAesGcm`,
and `Rind.X86_64.VgChaCha20` state for s2n-bignum's, aws-lc's, Vale's, and
pyca/verified-garbage's routines, what
`Rind.X86_64.CtEqual` states for the constant-time compares, and what each theorem
takes as a hypothesis.
-/

namespace rind.x86_64

/-- Private SysV kernel and its slice length check. The linked call
requires a successful AVX2 check and the exact table dimensions. -/
opaque low.x86_64.bignum_copy_row_from_table_avx2.copy_row
    (z table : Slice Std.U64) (height idx : Std.U64) (token : low.x86_64.cpu.HaveAvx2) : Result (Slice Std.U64)

/-- Whether rind's modeled build targets `x86_64-unknown-linux-gnu`, whose
assembly objects `admin/prove` checks. This is a build fact. -/
opaque build.isLinuxGnu : Result Bool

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

/-! s2n-bignum's routines, transliterated to inline assembly. -/

opaque low.x86_64.curve25519_x25519base_alt.curve25519_x25519base_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.x86_64.curve25519_x25519base.curve25519_x25519base
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.x86_64.sha3_keccak_f1600.sha3_keccak_f1600
  : Array Std.U64 25#usize → Array Std.U64 24#usize → Result (Array Std.U64 25#usize)

opaque low.x86_64.sha3_keccak4_f1600_alt.sha3_keccak4_f1600
  : Array (Array Std.U64 25#usize) 4#usize → Array Std.U64 24#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array (Array Std.U64 25#usize) 4#usize)

opaque low.x86_64.bignum_add_p521.bignum_add_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_inv_p521.bignum_inv_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_neg_p521.bignum_neg_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mod_n521.bignum_mod_n521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mod_n521_alt.bignum_mod_n521_alt :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mul_p521.bignum_mul_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mul_p521_alt.bignum_mul_p521_alt :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_sqr_p521.bignum_sqr_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_sqr_p521_alt.bignum_sqr_p521_alt :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.p521_jadd.p521_jadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jadd_alt.p521_jadd_alt :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jdouble.p521_jdouble :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jscalarmul.p521_jscalarmul :
  Array Std.U64 27#usize → Array Std.U64 9#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jscalarmul_alt.p521_jscalarmul_alt :
  Array Std.U64 27#usize → Array Std.U64 9#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jdouble_alt.p521_jdouble_alt :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.bignum_eq.bignum_eq
  : Slice Std.U64 → Slice Std.U64 → Result Bool

opaque low.x86_64.curve25519_x25519_alt.curve25519_x25519_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_x25519.curve25519_x25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

/-! OpenSSL's and aws-lc's SHA-512 routines, behind their Rust wrappers. -/

opaque low.x86_64.sha512.compress_avx2
  :
  low.x86_64.cpu.HaveAvx2 → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.x86_64.sha512.compress_avx
  :
  low.x86_64.cpu.HaveAvx → Array Std.U64 8#usize → Slice Std.U8 → Result
    (Array Std.U64 8#usize)

opaque low.x86_64.sha512.compress_nohw
  : Array Std.U64 8#usize → Slice Std.U8 → Result (Array Std.U64 8#usize)

/-! HMAC-SHA-384's and HMAC-SHA-512's key setup. The two raw calls are opaque,
and `Rind.X86_64.VgHmac` quotes them. The CPU check returns one of two options,
which no proof tells apart. `admin/prove` fails unless this quote is still that
Rust:

```rust
impl HaveFp16ForVgHmac {
    pub(crate) fn check() -> Option<Self> {
        #[cfg(test)]
        if FORCE_VG_CONTRACTS.get() {
            return Some(Self(()));
        }
        has(AVX | AVX2 | BMI1 | BMI2 | AVX512F | AVX512VL | AVX512FP16).then_some(Self(()))
    }
}

```
-/

/-- VG's streaming state in 64-byte rows: the hash value, then a buffer. -/
abbrev HmacState := Array (Array Std.U64 8#usize) 3#usize

opaque low.x86_64.hmac_vg.init384 : low.x86_64.cpu.HaveFp16ForVgHmac → HmacState → HmacState →
  Slice Std.U8 → Result (HmacState × HmacState)
opaque low.x86_64.hmac_vg.init512 : low.x86_64.cpu.HaveFp16ForVgHmac → HmacState → HmacState →
  Slice Std.U8 → Result (HmacState × HmacState)

opaque hmacVgCpu : Option low.x86_64.cpu.HaveFp16ForVgHmac

/-- The check gives a token exactly when the features are available. -/
def low.x86_64.cpu.HaveFp16ForVgHmac.check : Result (Option low.x86_64.cpu.HaveFp16ForVgHmac) :=
  ok hmacVgCpu

/-! The constant-time compares behind `low::generic::ct_equal`, whose inline
assembly `Rind.X86_64.CompareAsm` proves in Lean. -/

opaque low.x86_64.cpu.ct_compare_16
  : Array Std.U8 16#usize → Array Std.U8 16#usize → Result Std.Usize

opaque low.x86_64.cpu.ct_compare_bytes : Slice Std.U8 → Slice Std.U8 → Result Std.U8

/-- Wiping a value, which no proof observes: the translation ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

opaque low.x86_64.cpu.HaveAvx512Vl.check : Result (Option low.x86_64.cpu.HaveAvx512Vl)

/-! s2n-bignum's Ed25519 routines, transliterated to inline assembly. -/

opaque low.x86_64.edwards25519_decode.edwards25519_decode
  :
  Array Std.U64 8#usize → Array Std.U8 32#usize → Result (Bool × (Array
    Std.U64 8#usize))

opaque low.x86_64.edwards25519_scalarmulbase.edwards25519_scalarmulbase
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Result (Array Std.U64
    8#usize)

opaque low.x86_64.bignum_madd_n25519.bignum_madd_n25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.edwards25519_decode_alt.edwards25519_decode_alt
  :
  Array Std.U64 8#usize → Array Std.U8 32#usize → Result (Bool × (Array
    Std.U64 8#usize))

opaque low.x86_64.edwards25519_scalarmulbase_alt.edwards25519_scalarmulbase_alt
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Result (Array Std.U64
    8#usize)

opaque low.x86_64.bignum_madd_n25519_alt.bignum_madd_n25519_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_mod_n25519.bignum_mod_n25519
  : Array Std.U64 4#usize → Slice Std.U64 → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_neg_p25519.bignum_neg_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.x86_64.bignum_cmp_lt.bignum_cmp_lt
  : Slice Std.U64 → Slice Std.U64 → Result Std.U64

opaque low.x86_64.bignum_mul_p25519.bignum_mul_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_mul_p25519_alt.bignum_mul_p25519_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

/-! s2n-bignum's Edwards point routines, which Ed25519 verification's
multi-scalar multiplication runs. -/

opaque low.x86_64.edwards25519_epadd.edwards25519_epadd
  :
  Array Std.U64 16#usize → Array Std.U64 16#usize → Array Std.U64 16#usize
    → Result (Array Std.U64 16#usize)

opaque low.x86_64.edwards25519_epadd_alt.edwards25519_epadd_alt
  :
  Array Std.U64 16#usize → Array Std.U64 16#usize → Array Std.U64 16#usize
    → Result (Array Std.U64 16#usize)

opaque low.x86_64.edwards25519_epdouble.edwards25519_epdouble
  :
  Array Std.U64 16#usize → Array Std.U64 12#usize → Result (Array Std.U64
    16#usize)

opaque low.x86_64.edwards25519_epdouble_alt.edwards25519_epdouble_alt
  :
  Array Std.U64 16#usize → Array Std.U64 12#usize → Result (Array Std.U64
    16#usize)

opaque low.x86_64.edwards25519_pdouble.edwards25519_pdouble
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64
    12#usize)

opaque low.x86_64.edwards25519_pdouble_alt.edwards25519_pdouble_alt
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64
    12#usize)

/-! The wipe, which writes zeros over a slice through raw pointers, which Aeneas
cannot translate, so this models it: it returns, leaving the zeros `wiped`
stands for. `admin/prove` fails unless this quote is still that Rust:

```rust
pub(crate) fn zeroise<T: Zeroable>(v: &mut [T]) {
    // SAFETY: `v` is `size_of_val(v)` writable bytes, and `T: Zeroable`
    // makes all-zero bytes a valid `T`.
    unsafe { zero_bytes(v.as_mut_ptr().cast(), size_of_val(v)) };
}

```
-/

/-- What `zeroise` leaves in `v`: all-bits-zero, which `Zeroable` makes a
valid `T` but cannot name, so it is opaque, its value `v` only witnessing
that it has one. No proof reads a slice after its wipe. -/
opaque low.generic.zeroise.wiped {T : Type _} (v : Slice T) : Slice T := v

/-- `zeroise`, which returns. -/
def low.generic.zeroise.zeroise {T : Type _} (_ZeroableInst : low.generic.zeroise.Zeroable T)
    (v : Slice T) : Result (Slice T) :=
  ok (low.generic.zeroise.wiped v)

/-- `ZeroableRef::new`, as `Rind.X86_64.Dispatch` models a `ZeroableRef`: its
value. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block that hands the compiler back its operand unseen, so the
value itself, as `core.hint.black_box` is. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::ct::opaque_u32`, `opaque_u64`'s barrier on a 32-bit word: the
identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

/-! The entry guard, the data-independent timing guard, and CPU dispatch,
which read no input. -/

opaque low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt

opaque low.entry.Entry.new_secret : Result low.entry.Entry

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

/-- Whether a secret entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_secret_held : Result Unit

opaque low.x86_64.sha512.path : Result low.x86_64.sha512.Path

opaque low.x86_64.cpu.HaveBmi2Adx.check
  : Result (Option low.x86_64.cpu.HaveBmi2Adx)

/-- The check for what the eight-way ML-KEM sampler needs. -/
opaque low.x86_64.cpu.HaveAvx512ForMlKem.check : Result (Option low.x86_64.cpu.HaveAvx512ForMlKem)

opaque low.x86_64.mlkem768_vg.Encaps.check : Result (Option low.x86_64.mlkem768_vg.Encaps)

opaque low.x86_64.mlkem768_vg.KeyPair.check : Result (Option low.x86_64.mlkem768_vg.KeyPair)

opaque low.x86_64.cpu.HaveAvx2.check : Result (Option low.x86_64.cpu.HaveAvx2)

opaque low.x86_64.cpu.HaveSha256.check : Result (Option low.x86_64.cpu.HaveSha256)

opaque low.x86_64.cpu.HaveAvx2.check_edwards25519 : Result (Option low.x86_64.cpu.HaveAvx2)

opaque low.x86_64.cpu.HaveAvx2.check_ed25519_verify : Result (Option low.x86_64.cpu.HaveAvx2)

opaque low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked
  : Slice Std.U64 → Slice Std.U64 → Std.U64 → Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.cpu.HaveSsse3.check : Result (Option low.x86_64.cpu.HaveSsse3)

/-- The SHA-1 and SHA-256 routines the CPU runs, each picked once. -/
opaque low.x86_64.sha1_mux.path : Result low.x86_64.sha1_mux.Path

opaque low.x86_64.sha256_mux.path : Result low.x86_64.sha256_mux.Path

/-! SHA-1 and SHA-256's block and finishing functions. `Rind.X86_64.ShaBlocks` states SHA-1's
contracts as hypotheses, except `compress_nohw`'s, which `Rind.X86_64.Sha1Bridge` proves of its
assembly, and `Rind.X86_64.Sha256Shaext` SHA-256's as axioms restating their HOL Light proofs.
`finish_padded` is `sha256_finish_shaext`'s `asm!` block, below its padding. -/

opaque low.x86_64.sha1.sha1_compress_blocks_shaext
  : Array Std.U32 5#usize → Slice Std.U8 → low.x86_64.cpu.HaveSha1 →
    Result (Array Std.U32 5#usize)

opaque low.x86_64.sha1.sha1_compress_blocks_avx2
  : Array Std.U32 5#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx2 →
    Result (Array Std.U32 5#usize)

opaque low.x86_64.sha1.sha1_compress_blocks_avx
  : Array Std.U32 5#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx →
    Result (Array Std.U32 5#usize)

opaque low.x86_64.sha1.sha1_compress_blocks_ssse3
  : Array Std.U32 5#usize → Slice Std.U8 → low.x86_64.cpu.HaveSsse3 →
    Result (Array Std.U32 5#usize)

opaque low.x86_64.sha1.compress_nohw
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

opaque low.x86_64.sha1.sha1_compress_padded_shaext
  : Array Std.U32 5#usize → Slice Std.U8 → Array Std.U8 8#usize → low.x86_64.cpu.HaveSha1 →
    Result (Array Std.U32 5#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_shaext
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveSha256 →
    Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.finish_padded
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.sha256.Padded → low.x86_64.cpu.HaveSha256 →
    Result (Array Std.U8 32#usize)

opaque low.x86_64.sha256.compress_avx
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx → Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.sha256_compress_blocks_avx2
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveAvx2 → Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.compress_ssse3
  : Array Std.U32 8#usize → Slice Std.U8 → low.x86_64.cpu.HaveSsse3 →
    Result (Array Std.U32 8#usize)

opaque low.x86_64.sha256.compress_nohw
  : Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

/-! P-384's s2n-bignum routines and `bignum_mux`. -/

opaque low.x86_64.bignum_add_p384.bignum_add_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.x86_64.bignum_demont_p384.bignum_demont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_demont_p384_alt.bignum_demont_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_inv_p384.bignum_inv_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_montmul_p384.bignum_montmul_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.x86_64.bignum_montmul_p384_alt.bignum_montmul_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.x86_64.bignum_montsqr_p384.bignum_montsqr_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_montsqr_p384_alt.bignum_montsqr_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_mux.bignum_mux_unchecked
  :
  Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result
    (Slice Std.U64)

opaque low.x86_64.bignum_neg_p384.bignum_neg_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_tomont_p384.bignum_tomont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_tomont_p384_alt.bignum_tomont_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.p384_montjdouble.p384_montjdouble
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Result (Array Std.U64
    18#usize)

opaque low.x86_64.p384_montjdouble_alt.p384_montjdouble_alt
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Result (Array Std.U64
    18#usize)

opaque low.x86_64.p384_montjmixadd.p384_montjmixadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.p384_montjmixadd_alt.p384_montjmixadd_alt
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 18#usize)

/-! Whether the CPU runs pyca/verified-garbage's P-384 `d·G`, for key
generation and ECDSA's nonces, and its ECDSA verification, which read no
input, and its routines behind their Rust wrappers, whose contracts
`Rind.X86_64.VgP384` states. -/

opaque low.x86_64.p384_vg.MulBase.check
  : Result (Option low.x86_64.p384_vg.MulBase)

opaque low.x86_64.p384_vg.MulBase.public_key
  : low.x86_64.p384_vg.MulBase → Array Std.U8 48#usize →
    Result (Option (Array Std.U8 97#usize))

opaque low.x86_64.p384_vg.Verify.check
  : Result (Option low.x86_64.p384_vg.Verify)

opaque low.x86_64.p384_vg.Verify.ecdsa_verify
  :
  low.x86_64.p384_vg.Verify → Array Std.U8 97#usize → Array Std.U8 48#usize →
    Array Std.U8 96#usize → Result Bool

opaque low.x86_64.p384_montjscalarmul.p384_montjscalarmul
  :
  Array Std.U64 18#usize → Array Std.U64 6#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.p384_montjscalarmul_alt.p384_montjscalarmul_alt
  :
  Array Std.U64 18#usize → Array Std.U64 6#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.bignum_mod_n384.bignum_mod_n384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.p384_montjadd.p384_montjadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.p384_montjadd_alt.p384_montjadd_alt
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

/-! P-256's s2n-bignum routines. -/

opaque low.x86_64.bignum_tomont_p256.bignum_tomont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_tomont_p256_alt.bignum_tomont_p256_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_demont_p256.bignum_demont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_demont_p256_alt.bignum_demont_p256_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_add_p256.bignum_add_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montmul_p256.bignum_montmul_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montmul_p256_alt.bignum_montmul_p256_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montsqr_p256.bignum_montsqr_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montsqr_p256_alt.bignum_montsqr_p256_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_mod_n256.bignum_mod_n256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.p256_scalarmul.p256_scalarmul
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 8#usize)

opaque low.x86_64.p256_scalarmul_alt.p256_scalarmul_alt
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 8#usize)

opaque low.x86_64.bignum_inv_p256.bignum_inv_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_neg_p256.bignum_neg_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.p256_montjadd.p256_montjadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjadd_alt.p256_montjadd_alt
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjdouble.p256_montjdouble
  : Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjdouble_alt.p256_montjdouble_alt
  : Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjmixadd.p256_montjmixadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 8#usize
    → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjmixadd_alt.p256_montjmixadd_alt
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 8#usize
    → Result (Array Std.U64 12#usize)

/-! ECDSA's scalar arithmetic mod n, s2n-bignum's generic routines. -/

opaque low.x86_64.bignum_modadd.bignum_modadd_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.x86_64.bignum_demont.bignum_demont_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_modinv.bignum_modinv_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result ((Slice Std.U64) × (Slice Std.U64))

/-! P-256's generator multiplication uses aws-lc's in-place mixed addition.
`admin/assembly-wrapper-bindings` checks the dispatch and both System V calls.

```rust
pub(crate) fn p256_point_add_affine(p1: &mut [u64; 12], p2: &[u64; 8]) {
    match HaveBmi2Adx::check() {
        Some(token) => affinex_call(p1, p2, token),
        None => affine_call(p1, p2),
    }
}

```
-/

opaque low.x86_64.ecp_nistz256.affine_call
  : Array Std.U64 12#usize → Array Std.U64 8#usize → Result (Array Std.U64 12#usize)

opaque low.x86_64.ecp_nistz256.affinex_call
  : Array Std.U64 12#usize → Array Std.U64 8#usize → low.x86_64.cpu.HaveBmi2Adx → Result (Array Std.U64 12#usize)

def low.x86_64.ecp_nistz256.p256_point_add_affine
    (p1 : Array Std.U64 12#usize) (p2 : Array Std.U64 8#usize) : Result (Array Std.U64 12#usize) := do
  let o ← low.x86_64.cpu.HaveBmi2Adx.check
  match o with
  | some token => low.x86_64.ecp_nistz256.affinex_call p1 p2 token
  | none => low.x86_64.ecp_nistz256.affine_call p1 p2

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

/-! Whether the CPU runs pyca/verified-garbage's P-256, which reads no input,
and its routines behind their Rust wrappers, whose contracts
`Rind.X86_64.VgP256` states. -/

opaque low.x86_64.p256_vg.P256.check : Result (Option low.x86_64.p256_vg.P256)

opaque low.x86_64.p256_vg.P256.check_public_key : Result (Option low.x86_64.p256_vg.P256)

opaque low.x86_64.p256_vg.P256.public_key
  : low.x86_64.p256_vg.P256 → Array Std.U8 32#usize → Result (Option (Array Std.U8 65#usize))

opaque low.x86_64.p256_vg.P256.ecdh
  :
  low.x86_64.p256_vg.P256 → Array Std.U8 32#usize → Array Std.U8 65#usize → Result (Option
    (Array Std.U8 32#usize))

opaque low.x86_64.p256_vg.P256.verify
  :
  low.x86_64.p256_vg.P256 → Array Std.U8 65#usize → Array Std.U8 32#usize → Array Std.U8
    64#usize → Result Bool


/-- `low::generic::hide::hide`, the barrier MD5's steps run, which
`Rind.Hide` models. -/
abbrev low.generic.hide.hide := rind.hide

/-! Shared slice bignum routines of s2n-bignum, used by curves and RSA. -/

opaque low.x86_64.bignum_montifier.bignum_montifier_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result ((Slice Std.U64) × (Slice Std.U64))

opaque low.x86_64.bignum_montmul.bignum_montmul_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.x86_64.bignum_modsub.bignum_modsub_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

/-- Whether the CPU runs pyca/verified-garbage's AVX-512 IFMA X25519 and
Ed25519, and the wrappers of those routines, whose contracts
`Rind.X86_64.VgCurve25519` restates. -/
opaque low.x86_64.curve25519_ifma.Curve25519Ifma.check : Result (Option low.x86_64.curve25519_ifma.Curve25519Ifma)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.x25519
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.x25519_base
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.ed25519_key_pair
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Result (Array Std.U8 64#usize × Array Std.U8 32#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.ed25519_sign
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U8 64#usize → Array Std.U8 32#usize → Slice Std.U8 →
    Result (Array Std.U8 64#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.ed25519_verify
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

/-- Whether the CPU runs the AVX-IFMA re-encoding of pyca/verified-garbage's
X25519 and Ed25519 verification, and those routines, whose contracts
`Rind.X86_64.AvxIfmaCurve25519` restates. -/
opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check : Result (Option low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma)

opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.x25519
  : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma → Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.ed25519_verify
  : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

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

opaque low.x86_64.p521_jmixadd.p521_jmixadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 18#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jmixadd_alt.p521_jmixadd_alt :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 18#usize → Result (Array Std.U64 27#usize)

end rind.x86_64
