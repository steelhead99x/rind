module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import RindIsa.X86_64
public import Rind.HashSpec
@[expose] public section

/-!
# What Rust hands `sha256x8::compress`

The eight chaining values at RDI, the eight blocks at RSI, `TABLE` at RDX,
and the stack below RSP, which `Sha256x8Proof` proves the block against.
-/

open VG VG.X86_64

namespace rind.x86_64.sha256x8

/-- The caller's chaining values. -/
def bufD (e : Rind.X86_64.State) : Region := ⟨e.vg.gpr .rdi, 256⟩
/-- The caller's blocks. -/
def bufB (e : Rind.X86_64.State) : Region := ⟨e.vg.gpr .rsi, 512⟩
/-- `TABLE`. -/
def bufK (e : Rind.X86_64.State) : Region := ⟨e.vg.gpr .rdx, 2080⟩

/-- The `vpshufb` mask that reverses each element's bytes, one 128-bit half. -/
def maskWords : List (BitVec 32) := [0x00010203, 0x04050607, 0x08090a0b, 0x0c0d0e0f]

/-- `TABLE`: the mask in both halves, then each round constant eight times. -/
def table : List (BitVec 32) :=
  maskWords ++ maskWords ++ (List.range 64).flatMap fun t => List.replicate 8 rind.spec.sha256.K[t]!

/-- The 520 words at `a`. -/
def tableAt (mem : Mem) (a : Addr) : List (BitVec 32) :=
  (List.range 520).map fun i => mem.readW (a + BitVec.ofNat 64 (4 * i)) 32

/-- The eight chaining values at `a`, eight words each. -/
def states (mem : Mem) (a : Addr) : List (List (BitVec 32)) :=
  (List.range 8).map fun j => (List.range 8).map fun i => mem.readW (a + BitVec.ofNat 64 (32 * j + 4 * i)) 32

/-- The eight 64-byte blocks at `a`. -/
def blocksAt (mem : Mem) (a : Addr) : List (List VG.Byte) :=
  (List.range 8).map fun j => (List.range 64).map fun k => mem (a + BitVec.ofNat 64 (64 * j + k))

/-- The stack below RSP that the block may reserve: 2304 bytes, and up to
31 more to align them. -/
def tmp (s : Rind.X86_64.State) : Region := ⟨s.vg.gpr .rsp - 2336, 2336⟩

/-- What no instruction of the block writes. -/
def other (s : Rind.X86_64.State) := (s.vg.ymmH, s.vg.zmmHiH, s.vg.mxcsr, s.vg.syms, s.lo, s.k)

end rind.x86_64.sha256x8
