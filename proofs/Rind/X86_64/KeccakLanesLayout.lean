module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.KeccakPermuteLayout
public import Rind.Exec.Keccak
public import Rind.Abi
public import Aeneas
@[expose] public section

/-!
# What Rust hands the blocks of `sha3_keccak_lanes`

Interleaved Keccak states are rows of 64-bit words: word `j` of row `k` is lane `k` of state `j`.
`KeccakLanesProof` and `KeccakWordsProof` prove the blocks against these terms, and
`KeccakLanesBridge` finds them in the buffers Rust passes.
-/

open Aeneas Aeneas.Std VG VG.X86_64

namespace rind.x86_64.keccakLanes

/-- The `n` rows of `c` words at `a`. -/
def rows (mem : Mem) (a : Addr) (c n : Nat) : List (List (BitVec 64)) :=
  (List.range n).map fun i => (List.range c).map fun j => mem.readW (a + BitVec.ofNat 64 (8 * (c * i + j))) 64

/-- The rows a Rust array holds. -/
def bits {c n : Usize} (a : Std.Array (Std.Array U64 c) n) : List (List (BitVec 64)) :=
  a.val.map fun r => r.val.map (·.bv)

/-- State `j` of interleaved rows, whose missing lanes are zero. -/
def state (v : List (List (BitVec 64))) (j : Nat) : List (BitVec 64) :=
  (List.range 25).map fun k => (v[k]!)[j]!

/-- The `c` columns of `v`'s first `n` rows, as rows. -/
def transpose (v : List (List (BitVec 64))) (c n : Nat) : List (List (BitVec 64)) :=
  (List.range c).map fun j => (List.range n).map fun i => (v[i]!)[j]!

/-- Four words, little-endian. -/
def digest (w : Nat → BitVec 64) : Std.Array U8 32#usize :=
  Array.make 32#usize ((List.range 32).map fun i => ⟨(w (i / 8)).extractLsb' (8 * (i % 8)) 8⟩) (by simp)

/-- The first four lanes of each of the first `n` states. -/
def digests (v : List (List (BitVec 64))) (n : Nat) : List (Std.Array U8 32#usize) :=
  (List.range n).map fun j => digest fun i => (v[i]!)[j]!

/-- The `n` digests at `a`. -/
def outputs (mem : Mem) (a : Addr) (n : Nat) : List (Std.Array U8 32#usize) :=
  (List.range n).map fun j =>
    Array.make 32#usize ((List.range 32).map fun i => ⟨mem (a + BitVec.ofNat 64 (32 * j + i))⟩) (by simp)

/-- What no block changes but vector registers, flags, memory and declared general registers. -/
def other (s : Rind.X86_64.State) := (s.vg.rd, s.vg.wr, s.vg.mxcsr, s.vg.syms, s.lo, s.k)

/-- `zmm16`–`zmm31`, which the blocks that only move words leave alone. -/
def high (s : Rind.X86_64.State) := (s.vg.ymmH, s.vg.zmmHiH)

/-- Rust's entry: shared bytes at RSI and exclusive ones at RDI, which are apart. -/
structure Pre (src dst : Nat) (s : Rind.X86_64.State) : Prop where
  rd : s.vg.rd = [⟨s.vg.gpr .rsi, src⟩]
  wr : s.vg.wr = [⟨s.vg.gpr .rdi, dst⟩]
  sep : Region.Disjoint ⟨s.vg.gpr .rsi, src⟩ ⟨s.vg.gpr .rdi, dst⟩

/-- The buffers' addresses are public; their contents and every vector register are not. -/
def Public (s t : Rind.X86_64.State) : Prop :=
  s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi

/-- What a block may change: the general registers `gs`, flags, vector registers, and the `len`
bytes at RDI. -/
structure Frame (gs : List Reg) (len : Nat) (s u : Rind.X86_64.State) : Prop where
  gpr : ∀ g, g ∉ gs → u.vg.gpr g = s.vg.gpr g
  other : other u = other s
  mem : abi.Outside [⟨s.vg.gpr .rdi, len⟩] s.vg.mem u.vg.mem

/-- `CONSTANTS` at RSI. -/
structure PermutePre (dst : Nat) (s : Rind.X86_64.State) : Prop extends Pre 832 dst s where
  table : keccakPermute.words s.vg.mem (s.vg.gpr .rsi) = keccakPermute.constants

/-- The first `o` of `n` rows of `c` states are those of the permuted states. -/
structure Permuted (c n o : Nat) (s u : Rind.X86_64.State) : Prop extends Frame [.rax, .rsi] (8 * (c * n)) s u where
  out : ∀ k < o, (rows u.vg.mem (s.vg.gpr .rdi) c n)[k]! =
    (List.range c).map fun j => (rind.spec.keccak 24 (state (rows s.vg.mem (s.vg.gpr .rdi) c n) j))[k]!

/-- `n` rows of `c` words, transposed. -/
structure Moved (c n : Nat) (s u : Rind.X86_64.State) : Prop extends Frame [.rax] (8 * (n * c)) s u where
  high : high u = high s
  out : rows u.vg.mem (s.vg.gpr .rdi) n c = transpose (rows s.vg.mem (s.vg.gpr .rsi) c n) c n

/-- The first `m` digests of `n` rows of `c` states. -/
structure Wrote (c n m : Nat) (s u : Rind.X86_64.State) : Prop extends Frame [] (32 * m) s u where
  high : high u = high s
  out : outputs u.vg.mem (s.vg.gpr .rdi) m = digests (rows s.vg.mem (s.vg.gpr .rsi) c n) m

theorem rows_get (mem : Mem) (a : Addr) {c n i j : Nat} (hi : i < n) (hj : j < c) :
    ((rows mem a c n)[i]!)[j]! = mem.readW (a + BitVec.ofNat 64 (8 * (c * i + j))) 64 := by
  simp [rows, hi, hj]

end rind.x86_64.keccakLanes
