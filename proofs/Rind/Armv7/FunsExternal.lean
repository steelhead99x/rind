module
public import Aeneas
public import Rind.Hide
public import Rind.Armv7.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The rind functions the armv7 translation leaves opaque. Proofs use their
explicit hypotheses and the restated contracts of the assembly they call.
-/

namespace rind.armv7

/-- `low::ct::opaque_u64`, the value barrier `low::ct::opaque` runs: an empty
inline assembly block, or `core::hint::black_box` where rind has none, that
hides its operand from the compiler and returns it unchanged, so the identity
here. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::generic::hide::hide`, the barrier MD5's steps run, which
`Rind.Hide` models. -/
abbrev low.generic.hide.hide := rind.hide

/-- Two equal input pointers multiply a lane by itself into a separate output. -/
opaque low.arm.poly1305_arm.square (out x : low.arm.poly1305_arm.Fe1305x2) :
  Result low.arm.poly1305_arm.Fe1305x2

/-- The in-place call aliases the accumulator with the first input. -/
opaque low.arm.poly1305_arm.addmulmod (h y c : low.arm.poly1305_arm.Fe1305x2) :
  Result low.arm.poly1305_arm.Fe1305x2

/-- The assembly call returns the bytes it left and the updated accumulator. -/
opaque low.arm.poly1305_arm.neon2_blocks (h : low.arm.poly1305_arm.Fe1305x2)
    (precomp : Array low.arm.poly1305_arm.Fe1305x2 2#usize) (input : Slice U8) (len : Usize) :
  Result (Usize × low.arm.poly1305_arm.Fe1305x2)

/-! The entry guards, which read no input. -/

opaque low.entry.Entry.new_secret : Result low.entry.Entry

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

/-- Wiping a value, which no proof observes: the translation ignores drops. -/
opaque low.generic.zeroise.zeroise_value {T : Type} (ZeroableInst : low.generic.zeroise.Zeroable T) :
  T → Result T

/-- What `zeroise` leaves in `v`, as `Rind.X86_64.FunsExternal` models it: no
proof reads a slice after its wipe. -/
opaque low.generic.zeroise.wiped {T : Type _} (v : Slice T) : Slice T := v

/-- `zeroise`, which returns, as `Rind.X86_64.FunsExternal` models it. -/
def low.generic.zeroise.zeroise {T : Type _} (_ZeroableInst : low.generic.zeroise.Zeroable T)
    (v : Slice T) : Result (Slice T) :=
  ok (low.generic.zeroise.wiped v)

/-! aws-lc's `sha1-armv4-large` routines, behind their Rust wrappers, which
`Rind.Armv7.Sha1Entry` states. -/

opaque low.arm.sha_armv4.sha1_compress_hw
  : low.arm.cpu.HaveCryptoExt → Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

opaque low.arm.sha_armv4.sha1_compress_neon
  : low.arm.cpu.HaveNeon → Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

opaque low.arm.sha_armv4.sha1_compress_nohw
  : Array Std.U32 5#usize → Slice Std.U8 → Result (Array Std.U32 5#usize)

/-! aws-lc's SHA-256 routines, behind their Rust wrappers, which
`Rind.Armv7.Sha256Entry` states. -/

opaque low.arm.sha_armv4.sha256_compress_hw
  : low.arm.cpu.HaveCryptoExt → Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

opaque low.arm.sha_armv4.sha256_compress_neon
  : low.arm.cpu.HaveNeon → Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

opaque low.arm.sha_armv4.sha256_compress_nohw
  : Array Std.U32 8#usize → Slice Std.U8 → Result (Array Std.U32 8#usize)

/-! aws-lc's `sha512-armv4` routines, behind their Rust wrappers, which
`Rind.Armv7.Sha512Entry` states. -/

opaque low.arm.sha_armv4.compress_neon
  : low.arm.cpu.HaveNeon → Array Std.U64 8#usize → Slice Std.U8 → Result (Array Std.U64 8#usize)

opaque low.arm.sha_armv4.compress_nohw
  : Array Std.U64 8#usize → Slice Std.U8 → Result (Array Std.U64 8#usize)

/-! The in-place integer and NEON assembly calls in `chacha-armv4`. -/

opaque low.arm.chacha_armv4.cipher_nohw
  : Array U32 16#usize → Slice U8 → Result (Slice U8)

opaque low.arm.chacha_armv4.cipher_neon
  : low.arm.cpu.HaveNeon → Array U32 16#usize → Slice U8 → Result (Slice U8)

/-- `ZeroableRef::new`, as `Rind.Armv7.Dispatch` models a `ZeroableRef`: its
value. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

/-! curve25519-dalek's X25519, whose Beneficial AI Foundation theorems
`Rind.Armv7.Dalek` restates, and BoringSSL's NEON ladder, `ladder_neon` below,
whose HOL Light theorem `Rind.Armv7.Curve25519` restates. -/

opaque curve25519_dalek.montgomery.MontgomeryPoint.mul_clamped
  : curve25519_dalek.montgomery.MontgomeryPoint → Array Std.U8 32#usize →
    Result curve25519_dalek.montgomery.MontgomeryPoint

opaque curve25519_dalek.montgomery.MontgomeryPoint.mul_base_clamped
  : Array Std.U8 32#usize → Result curve25519_dalek.montgomery.MontgomeryPoint

/-! curve25519-dalek's Ed25519 arithmetic, whose Beneficial AI Foundation
theorems `Rind.Armv7.Dalek` restates too. -/

opaque curve25519_dalek.edwards.CompressedEdwardsY.decompress
  : curve25519_dalek.edwards.CompressedEdwardsY → Result (Option curve25519_dalek.edwards.EdwardsPoint)

opaque curve25519_dalek.edwards.EdwardsPoint.compress
  : curve25519_dalek.edwards.EdwardsPoint → Result curve25519_dalek.edwards.CompressedEdwardsY

opaque curve25519_dalek.edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg
  : curve25519_dalek.edwards.EdwardsPoint → Result curve25519_dalek.edwards.EdwardsPoint

opaque curve25519_dalek.edwards.EdwardsPoint.mul_base
  : curve25519_dalek.scalar.Scalar → Result curve25519_dalek.edwards.EdwardsPoint

opaque curve25519_dalek.edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint
  : curve25519_dalek.scalar.Scalar → curve25519_dalek.edwards.EdwardsPoint →
    curve25519_dalek.scalar.Scalar → Result curve25519_dalek.edwards.EdwardsPoint

opaque curve25519_dalek.scalar.Scalar.from_bytes_mod_order
  : Array Std.U8 32#usize → Result curve25519_dalek.scalar.Scalar

opaque curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide
  : Array Std.U8 64#usize → Result curve25519_dalek.scalar.Scalar

opaque curve25519_dalek.scalar.Scalar.from_canonical_bytes
  : Array Std.U8 32#usize → Result (subtle.CtOption curve25519_dalek.scalar.Scalar)

opaque curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul
  : curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar → Result curve25519_dalek.scalar.Scalar

opaque curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add
  : curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar → Result curve25519_dalek.scalar.Scalar

/-! Three getters whose bodies the translation does not reach: subtle's two
that its `From<CtOption<T>> for Option<T>`, which the translation reads from
subtle's source, calls, and dalek's `Scalar::as_bytes`. `admin/prove` fails
unless these quotes are still the source Cargo.lock pins:

```rust
    pub fn unwrap_u8(&self) -> u8 {
        self.0
    }

    pub fn is_some(&self) -> Choice {
        self.is_some
    }

    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.bytes
    }

```
-/

/-- `Choice::unwrap_u8`: its byte. -/
def subtle.Choice.unwrap_u8 (c : subtle.Choice) : Result Std.U8 := ok c

/-- `CtOption::is_some`: its `is_some` field. -/
def subtle.CtOption.impl.is_some {T : Type _} (o : subtle.CtOption T) : Result subtle.Choice :=
  ok o.is_some

/-- `Scalar::as_bytes`: its bytes. -/
def curve25519_dalek.scalar.Scalar.as_bytes (s : curve25519_dalek.scalar.Scalar) :
    Result (Array Std.U8 32#usize) :=
  ok s.bytes

opaque low.arm.curve25519.ladder_neon
  : low.arm.cpu.HaveNeon → Array Std.U8 32#usize → Array Std.U8 32#usize →
    Result (Array Std.U8 32#usize)

/-! Agreement key encodings, and the NIST curves, whose fiat-crypto
arithmetic and DER no armv7 proof covers. -/

opaque high.agreement.x25519_from_pkcs8
  : high.agreement.Algorithm → Slice Std.U8 →
    Result (core.result.Result (mid.x25519.PrivateKey × high.agreement.PublicKey) error.Error)

opaque high.sec1.decode
  : Slice Std.U8 → high.asn1.ObjectId → Result (core.result.Result high.sec1.Decoded error.Error)

opaque high.sec1.decode_pkcs8
  : Slice Std.U8 → high.asn1.ObjectId → Result (core.result.Result high.sec1.Decoded error.Error)

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.x25519.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.agreement.X25519Curve.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.x25519.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p256.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P256.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.p256.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p384.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.p384.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_pkcs8
  : mid.p521.PrivateKey → Slice Std.U8 → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.encode_scalar
  : mid.p521.PrivateKey → Slice Std.U8 →
    Result ((core.result.Result (Slice Std.U8) error.Error) × (Slice Std.U8))

opaque high.curve.P521.Insts.RindHighAgreementAgreePrivateKey.load
  : high.agreement.Algorithm → high.agreement.Source →
    Result (core.result.Result (mid.p521.PrivateKey × high.agreement.PublicKey) error.Error)

opaque high.curve.P256.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
  : Result high.asn1.ObjectId

opaque high.curve.P384.Insts.RindHighCurveCurveStaticPrivateKeyVerifyingKeyScalar.oid
  : Result high.asn1.ObjectId

opaque mid.p256.Scalar.BYTES : Result Std.Usize

opaque mid.p256.PrivateKey.from_bytes
  : Slice Std.U8 → Result (core.result.Result mid.p256.PrivateKey error.Error)

opaque mid.p256.PrivateKey.new_random : Result (core.result.Result mid.p256.PrivateKey error.Error)

opaque mid.p256.PrivateKey.public_key_uncompressed : mid.p256.PrivateKey → Result (Array Std.U8 65#usize)

opaque mid.p256.PublicKey.from_x962_uncompressed
  : Slice Std.U8 → Result (core.result.Result mid.p256.PublicKey error.Error)

opaque mid.p256.PrivateKey.diffie_hellman
  : mid.p256.PrivateKey → mid.p256.PublicKey → Result (core.result.Result mid.p256.SharedSecret error.Error)

opaque mid.p384.Scalar.BYTES : Result Std.Usize

opaque mid.p384.PrivateKey.from_bytes
  : Slice Std.U8 → Result (core.result.Result mid.p384.PrivateKey error.Error)

opaque mid.p384.PrivateKey.new_random : Result (core.result.Result mid.p384.PrivateKey error.Error)

opaque mid.p384.PrivateKey.public_key_uncompressed : mid.p384.PrivateKey → Result (Array Std.U8 97#usize)

opaque mid.p384.PublicKey.from_x962_uncompressed
  : Slice Std.U8 → Result (core.result.Result mid.p384.PublicKey error.Error)

opaque mid.p384.PrivateKey.diffie_hellman
  : mid.p384.PrivateKey → mid.p384.PublicKey → Result (core.result.Result mid.p384.SharedSecret error.Error)

opaque mid.p521.PrivateKey.new_random : Result (core.result.Result mid.p521.PrivateKey error.Error)

/-- `p521::PrivateKey::from_draw`, which the agreement dispatch's key
generation model, `Rind.Armv7.P521Dispatch`, names. -/
opaque mid.p521.PrivateKey.from_draw
  : Std.Array Std.U8 66#usize → Result (core.result.Result mid.p521.PrivateKey error.Error)

opaque mid.p521.PrivateKey.public_key_uncompressed : mid.p521.PrivateKey → Result (Array Std.U8 133#usize)

opaque mid.p521.PublicKey.from_x962_uncompressed
  : Slice Std.U8 → Result (core.result.Result mid.p521.PublicKey error.Error)

opaque mid.p521.PrivateKey.diffie_hellman
  : mid.p521.PrivateKey → mid.p521.PublicKey → Result (core.result.Result mid.p521.SharedSecret error.Error)

/-- `TryFromIntError`'s `Debug`, which only the message of a panic
`Hacl::add_bytes` never takes reads. -/
opaque core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt :
    core.num.error.TryFromIntError → core.fmt.Formatter →
      Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-! The CPU feature checks. `Rind.Armv7.AesGcm`'s theorems take as a
hypothesis that each check `AesGcm::new` reaches returns. -/

opaque low.arm.cpu.HaveCryptoExt.check : Result (Option low.arm.cpu.HaveCryptoExt)

opaque low.arm.cpu.HaveNeon.check : Result (Option low.arm.cpu.HaveNeon)

/-! The constant-time compares behind `low::generic::ct_equal`, which call
A32 routines that `proofs/hol-light/armv7/ct_compare_*.ml` prove. -/

opaque low.arm.cpu.ct_compare_16
  : Array Std.U8 16#usize → Array Std.U8 16#usize → Result Std.Usize

opaque low.arm.cpu.ct_compare_bytes : Slice Std.U8 → Slice Std.U8 → Result Std.U8

/-! aws-lc's AES and GHASH assembly for the crypto extension, whose HOL Light
proofs `Rind.Armv7.AesHw` and `Rind.Armv7.GhashV8` restate, and its AES for
NEON, whose HOL Light proofs `Rind.Armv7.AesNeon` restates; `NeonKey::ctr32`,
which splits the blocks between bsaes and vpaes, and `NeonKey::cbc_encrypt`,
which chains `encrypt_block`, are translated. -/

opaque low.arm.aesv8_armx.AesHwKey.Insts.CoreCloneClone.clone
  : low.arm.aesv8_armx.AesHwKey → Result low.arm.aesv8_armx.AesHwKey

opaque low.arm.aesv8_armx.AesHwKey.new
  : Slice Std.U8 → low.arm.cpu.HaveCryptoExt → Result low.arm.aesv8_armx.AesHwKey

opaque low.arm.aesv8_armx.AesHwKey.encrypt_block
  : low.arm.aesv8_armx.AesHwKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.aesv8_armx.AesHwKey.ctr32
  : low.arm.aesv8_armx.AesHwKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

/-! CBC passes the same buffer as input and output and a copy of the IV.
The assembly's next-IV writeback goes to that copy, which dies at return.
`admin/prove` checks the wrapper and both direction selectors:

```rust
    pub(crate) fn cbc_encrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        // SAFETY: only a `HaveCryptoExt` token builds `self`.
        unsafe { cbc(blocks, (self as *const Self).cast(), iv, 1) }
    }

    pub(crate) fn cbc_decrypt(&self, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
        // SAFETY: only a `HaveCryptoExt` token builds `self`.
        unsafe { cbc(blocks, (self as *const Self).cast(), iv, 0) }
    }

unsafe fn cbc(blocks: &mut [[u8; 16]], key: *const u8, iv: &[u8; 16], enc: i32) {
    // The routine leaves the next IV here; CBC callers here start afresh.
    let mut ivec = *iv;
    let io = blocks.as_mut_ptr().cast::<u8>();
    // SAFETY: `io` is `size_of_val(blocks)` readable and writable bytes,
    // which aws-lc allows to alias, and the caller vouches for `key`. The
    // routine returns at once for fewer than 16 bytes.
    unsafe {
        asm_call!(unsafe extern "C" aes_hw_cbc_encrypt(
            io,
            io,
            size_of_val(blocks),
            key,
            &mut ivec,
            enc,
        ))
    }
}

```
-/

opaque low.arm.aesv8_armx.AesHwKey.cbc_encrypt
  : low.arm.aesv8_armx.AesHwKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.aesv8_armx.AesHwDecKey.new
  : Slice Std.U8 → low.arm.cpu.HaveCryptoExt → Result low.arm.aesv8_armx.AesHwDecKey

opaque low.arm.aesv8_armx.AesHwDecKey.decrypt_block
  : low.arm.aesv8_armx.AesHwDecKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.aesv8_armx.AesHwDecKey.cbc_decrypt
  : low.arm.aesv8_armx.AesHwDecKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.ghashv8_armx.GhashTable.Insts.CoreCloneClone.clone
  : low.arm.ghashv8_armx.GhashTable → Result low.arm.ghashv8_armx.GhashTable

opaque low.arm.ghashv8_armx.GhashTable.new
  : Array Std.U8 16#usize → low.arm.cpu.HaveCryptoExt → Result low.arm.ghashv8_armx.GhashTable

opaque low.arm.ghashv8_armx.GhashTable.ghash
  : low.arm.ghashv8_armx.GhashTable → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Array Std.U8 16#usize)

opaque low.arm.vpaes_armv7.NeonKey.Insts.CoreCloneClone.clone
  : low.arm.vpaes_armv7.NeonKey → Result low.arm.vpaes_armv7.NeonKey

opaque low.arm.vpaes_armv7.NeonKey.new
  : Slice Std.U8 → low.arm.cpu.HaveNeon → Result low.arm.vpaes_armv7.NeonKey

opaque low.arm.vpaes_armv7.NeonKey.encrypt_block
  : low.arm.vpaes_armv7.NeonKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.vpaes_armv7.NeonKey.ctr32_bsaes
  : low.arm.vpaes_armv7.NeonKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.vpaes_armv7.NeonKey.ctr32_vpaes
  : low.arm.vpaes_armv7.NeonKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.arm.vpaes_armv7.NeonDecKey.new
  : Slice Std.U8 → low.arm.cpu.HaveNeon → Result low.arm.vpaes_armv7.NeonDecKey

opaque low.arm.vpaes_armv7.NeonDecKey.decrypt_block
  : low.arm.vpaes_armv7.NeonDecKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.arm.vpaes_armv7.NeonDecKey.cbc_decrypt
  : low.arm.vpaes_armv7.NeonDecKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

/-! The modes of the portable tier reached by the backend dispatch. -/

opaque low.portable.aes.AesDecKey.decrypt_block
  : low.portable.aes.AesDecKey → Array Std.U8 16#usize → Result (Array Std.U8 16#usize)

opaque low.portable.aes_ctr.apply
  : low.portable.aes.AesKey → Array Std.U8 12#usize → U32 → Slice U8 → Result (Slice U8)

opaque low.portable.aes_cbc.encrypt
  : low.portable.aes.AesKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

opaque low.portable.aes_cbc.decrypt
  : low.portable.aes.AesDecKey → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Slice (Array Std.U8 16#usize))

/-! aws-lc's GHASH for NEON, whose HOL Light proofs `Rind.Armv7.GhashNeon`
restates. -/

opaque low.arm.ghash_armv4.NeonTable.Insts.CoreCloneClone.clone
  : low.arm.ghash_armv4.NeonTable → Result low.arm.ghash_armv4.NeonTable

opaque low.arm.ghash_armv4.NeonTable.new
  : Array Std.U8 16#usize → low.arm.cpu.HaveNeon → Result low.arm.ghash_armv4.NeonTable

opaque low.arm.ghash_armv4.NeonTable.ghash
  : low.arm.ghash_armv4.NeonTable → Array Std.U8 16#usize → Slice (Array Std.U8 16#usize) →
    Result (Array Std.U8 16#usize)

end rind.armv7
