module
public import RindIsa.AArch64
public import VerifiedGarbage.TCB.AArch64.Print

/-! The release listing runs in the standalone package, without Sail.
`Rind.Aarch64.VgListing` proves that an image holding these words and
relocations holds the program. -/

@[expose] public section
namespace ArmPilot.Routine.Linked.Emission
open VG VG.AArch64
open Rind.AArch64 (Reloc nopWord branchWord jumpWord layoutBlock)

/-- Number of words inserted by .p2align. -/
def alignment (i a : Nat) :=
  let w := 2^(a-2)
  (w - i % w) % w

/-- Locate RET before placing out-of-line arms. The second pass checks
this prediction for each function and each cold arm. -/
def hotEnd (i : Nat) : Prog isa → Nat
  | .block is => is.foldl (fun j ins => match ins with
      | .align a => j + alignment j a
      | .adrSym .. => j+2
      | _ => j+1) i
  | .seq a b => hotEnd (hotEnd i a) b
  | .ite _ (.seq (.seq (.block []) (.block [])) _) e
  | .ite _ (.block []) e => hotEnd (i+1) e
  | .ite _ t e => hotEnd (hotEnd (i+1) e + 1) t
  | .loop b _ => hotEnd i b + 1
  | .call .. | .icall .. => i+1
  | .frame _ b _ => hotEnd (i+1) b + 1

/-- Hot and cold code share a single relocation offset space. -/
structure Fragment where
  hot : List Nat
  cold : List Nat := []
  relocs : List Reloc := []

/-- Place hot code at i and deferred arms at k. A nested cold arm follows
its parent's jump back, and every relocation uses a function-relative offset. -/
def lower (i k : Nat) : Prog isa → Option Fragment
  | .block is => do
    let (ws, rs) ← layoutBlock (is.map .vg) i
    return { hot := ws, relocs := rs }
  | .seq x y => do
    let a ← lower i k x
    let b ← lower (i + a.hot.length) (k + a.cold.length) y
    return ⟨a.hot ++ b.hot, a.cold ++ b.cold, a.relocs ++ b.relocs⟩
  | .loop x c => do
    let a ← lower i k x
    let w ← branchWord (.vg c) (-(a.hot.length : Int))
    return { a with hot := a.hot ++ [w] }
  | .ite c (.seq (.seq (.block []) (.block [])) x) y => do
    let b ← lower (i+1) k y
    let start := k + b.cold.length
    let stop := hotEnd start x
    let a ← lower start (stop+1) x
    guard (start + a.hot.length == stop)
    let w ← branchWord (.vg c) ((start : Int) - i)
    let j ← jumpWord ((i + 1 + b.hot.length : Int) - stop)
    return ⟨w :: b.hot, b.cold ++ a.hot ++ [j] ++ a.cold, b.relocs ++ a.relocs⟩
  | .ite c (.block []) y => do
    let b ← lower (i+1) k y
    let w ← branchWord (.vg c) (b.hot.length + 1 : Nat)
    return { b with hot := w :: b.hot }
  | .ite c x y => do
    let b ← lower (i+1) k y
    let a ← lower (i + b.hot.length + 2) (k + b.cold.length) x
    let w ← branchWord (.vg c) (b.hot.length + 2 : Nat)
    let j ← jumpWord (a.hot.length + 1 : Nat)
    return ⟨w :: b.hot ++ j :: a.hot, b.cold ++ a.cold, b.relocs ++ a.relocs⟩
  | .frame x body y => do
    let [u] ← x.encode | none
    let [v] ← y.encode | none
    let b ← lower (i+1) k body
    return { b with hot := u :: b.hot ++ [v] }
  | .call name _ => return { hot := [0x94000000], relocs := [⟨4*i, "R_AARCH64_CALL26", name, 0⟩] }
  | .icall (.blr reg) .. => do
    let [w] ← (Instr.blr reg).encode | none
    return { hot := [w] }
  | _ => none

/-- Unrelocated release words and their ELF relocation sites. -/
structure Listing where
  words : Array Nat
  relocs : List Reloc
  deriving BEq

/-- Include the real RET, deferred code and final 64-byte alignment. -/
def listing (c : Prog isa) : Option Listing := do
  let stop := hotEnd 0 c
  let a ← lower 0 (stop+1) c
  guard (a.hot.length == stop)
  let ws := a.hot ++ retWord :: a.cold
  return ⟨(ws ++ List.replicate (alignment ws.length 6) nopWord).toArray, a.relocs⟩

end ArmPilot.Routine.Linked.Emission
