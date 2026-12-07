import Cosim.ProgsX86_64
import AvxIfma.Plan

/-!
# The code rind runs for X25519 and Ed25519 verification with AVX-IFMA

`rind/src/low/x86_64/avx_ifma/` holds pyca/verified-garbage's (VG's) AVX-512
IFMA routines for X25519 and Ed25519 verification as `admin/avx-ifma/convert.py`
re-encodes them for CPUs with AVX-IFMA and no AVX-512. These are that code,
as `Prog`s of VG's model, written from VG's own (`Cosim.ProgsX86_64`):

* `ladder`: VG's IFMA ladder (`Impl.X25519.X86_64.Ifma.vladder`), its loop's
  body re-encoded by the converter's plan (`applyPlan`), in a frame of
  `planFrame` bytes, which the body saves registers in and which is zeroed
  from `ymm planWipe` after the loop.
* `x25519`, `exchange`: `vg_x25519_ifma` and `vg_x25519_exchange_ifma`, VG's
  with that ladder, and the closing wipe at the level `avx`, which leaves out
  the wipe of `zmm16`–`zmm31`, which the code no longer writes.
* `verify`: `vg_ed25519_verify_avx2_ifma`, VG's own term: its code names no
  register of `ymm16`–`ymm31` and no other EVEX instruction, so it is the
  same instructions, of which only `vpmadd52luq` and `vpmadd52huq` are
  encoded otherwise, with VEX, which `vg-print x86_64-vex` marks `{vex}`.

`admin/vg-bytes` checks rind's machine code against the text `vg-print
x86_64-vex` prints of these.
-/

namespace AvxIfma

open VG VG.X86_64 VG.Impl.X25519.X86_64

/-- The frame's wipe after the loop: `ymm planWipe` zeroed and stored to
each of its 32-byte slots. -/
def wipe : List Instr :=
  .vop (.vbin .vpxor .l128 (xr planWipe) (xr planWipe) (xr planWipe)) ::
    (List.range (planFrame / 32)).map fun k => .vmovdquStore .l256 (slot (32 * k)) (xr planWipe)

/-- The loop's body, re-encoded. -/
def vstep : List Instr := applyPlan plan Ifma.vstep

/-- VG's `vladder` with its loop's body re-encoded in its frame. -/
def ladder : Prog isa :=
  .seq (.block Ifma.vsetup) (.seq (.block [.mov32 .rbx (.imm 255)])
    (.seq (.frame (.alloc planFrame) (.seq (.loop (.block vstep) .ne) (.block wipe)) (.free planFrame))
      (.block Ifma.vfinish)))

/-- `vg_x25519_ifma` as rind runs it. -/
def x25519 : Prog isa := x25519Of adx ladder

/-- `vg_x25519_exchange_ifma` as rind runs it, whose contract is
`Spec.X25519.exchangeContract X86_64.abi 120`. -/
def exchange : Prog isa :=
  Impl.Scrub.X86_64.scrubAll .avx 32 24 (Impl.Xdh.X86_64.exchange "vg_x25519_ifma" x25519 32)

/-- `vg_ed25519_verify_avx2_ifma` as rind runs it: VG's. -/
def verify : Prog isa := Cosim.ProgsX86_64.verifyAvx2Ifma

end AvxIfma
