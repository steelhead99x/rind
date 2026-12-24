module
public import Aeneas
public import Rind.Hide
public import Rind.Armv7.DerLink
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-!
The rind functions the armv7 translation leaves opaque. Proofs use their
explicit hypotheses and the restated contracts of the assembly they call.
-/

namespace rind.armv7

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
inline assembly block, or `core::hint::black_box` where rind has none, that
hides its operand from the compiler and returns it unchanged, so the identity
here. -/
def low.ct.opaque_u64 (x : Std.U64) : Result Std.U64 :=
  ok x

/-- `low::ct::opaque_u32`, `opaque_u64`'s barrier on a 32-bit word, which the
ML-KEM reduction's sign mask runs: the identity. -/
def low.ct.opaque_u32 (x : Std.U32) : Result Std.U32 :=
  ok x

/-- `low::generic::hide::hide`, the barrier MD5's steps run, which
`Rind.Hide` models. -/
abbrev low.generic.hide.hide := rind.hide

/-! The entry guards, which read no input. -/

opaque low.entry.Entry.new_secret : Result low.entry.Entry

opaque low.entry.Entry.new_public : Result low.entry.Entry

/-- The ML-DSA entry guard takes no input. -/
opaque low.mcdt.Mcdt.enter : Result low.mcdt.Mcdt

/-- Whether an entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_held : Result Unit

/-- Whether a secret entry guard is held, which a debug build asserts. -/
opaque low.entry.Entry.assert_secret_held : Result Unit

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

/-! Keccak-f on interleaved words or native lanes. -/

opaque low.arm.keccak1600_armv4.permute_interleaved :
  Array (Array U32 2#usize) 25#usize → Result (Array (Array U32 2#usize) 25#usize)

opaque low.arm.keccak1600_armv4.permute_neon :
  low.arm.cpu.HaveNeon → Array U64 25#usize → Result (Array U64 25#usize)

/-- `ZeroableRef::new`, as `Rind.Armv7.Dispatch` models a `ZeroableRef`: its
value. -/
def low.generic.zeroise.ZeroableRef.new {T : Type} (value : T) :
    Result (low.generic.zeroise.ZeroableRef T) :=
  ok value

opaque low.arm.curve25519.ladder_neon
  : low.arm.cpu.HaveNeon → Array Std.U8 32#usize → Array Std.U8 32#usize →
    Result (Array Std.U8 32#usize)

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

end rind.armv7
