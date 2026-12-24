module

public import VerifiedGarbage.Impl.Ecdh.AArch64
public import VerifiedGarbage.Impl.Ecdsa.P384.AArch64.Cfg
public import VerifiedGarbage.Impl.P384.AArch64.Window
public import VerifiedGarbage.Impl.Scrub.AArch64.Scrub

/-! # ECDH over P-384 on AArch64

`[k]P` by `Impl/P384/AArch64/Window.lean`, whose area is the second half of the
working space: the table's sixteen sums, one inversion for their affine coordinates,
and the main loop, which takes the scalar's odd digits. An invalid scalar
executes as any other, and the final range check rejects it.
-/

@[expose] public section

namespace VG.Impl.Ecdh.AArch64.P384Window

open VG VG.AArch64 VG.Impl.Ecdsa.AArch64 VG.Impl.Weierstrass.AArch64 VG.Impl.Ecdh.AArch64
open VG.Impl.Fe58.AArch64.Area (near)

/-- Slot `n` of the area. -/
def at_ (n : Nat) : Nat := 4096 + 48 * n

/-- The table's sums, of entries 0 to `w`, and the inverse of the last one's `Z` in slot 12. -/
def tableW (w : Nat) (c : Cfg) : Prog isa :=
  .seq (.block (copy 6 (at_ 13) (c.sl ONEP) ++ copy 6 (at_ 14) (c.sl PX) ++ copy 6 (at_ 15) (c.sl PY))) <|
  .seq (near (P384.AArch64.tfwdW w)) <|
  .seq (.block (copy 6 (c.sl RZ) (at_ 12))) <|
  .seq c.pPow (.block (copy 6 (at_ 12) (c.sl ACC)))

/-- The table of eight entries. -/
def table (c : Cfg) : Prog isa := tableW 7 c

/-- `[k]P` up to its sign: its affine `x` is `RX / RZ`. -/
def multiply (c : Cfg) : Prog isa :=
  .seq (tableW 15 c) <|
  .seq (.block (copy 6 (at_ 10) (c.sl K) ++ copy 6 (at_ 11) (c.sl MN))) <|
  .seq (near (.seq (P384.AArch64.tbackW 15) P384.AArch64.mult)) <|
  .block (copy 6 (c.sl RX) (at_ 0) ++ copy 6 (c.sl RZ) (at_ 1))

end VG.Impl.Ecdh.AArch64.P384Window

