module
public import Rind.Aarch64.Sha1NohwInput
public import Rind.Aarch64.Sha1NohwMemory
@[expose] public section

/-!
The Sail decoding of the scalar SHA-1 routine's `words`, grouped as the proofs
compose them.
-/

namespace rind.aarch64.sha1Nohw
open ArmPilot

def revPair (j : Nat) := Fields.rev (reg (slot j)) (reg (slot j)) 2 1
def ldpW (t t2 : R) (imm : BitVec 7) := Fields.ldp (reg t) 0 (reg t2) imm 1 0
def stpW (t t2 : R) (imm : BitVec 7) := Fields.stp (reg t) 0 (reg t2) imm 0 0
def ldrW (t : R) := Fields.ldr (reg t) 0 4 1 2
def strW (t : R) := Fields.str (reg t) 0 4 0 2
def stpX (t t2 : R) (imm : BitVec 7) := Fields.stp (reg t) 31 (reg t2) imm 0 2
def ldpX (t t2 : R) (imm : BitVec 7) := Fields.ldp (reg t) 31 (reg t2) imm 1 2

/-- Save x29, x30 and x19–x28, then load the chaining value. -/
def prologue : List Fields :=
  [.stpPre 29 31 30 0x74 0 2, .add 29 31 0 0 0 0 1, stpX 19 20 2, stpX 21 22 4, stpX 23 24 6,
   stpX 25 26 8, stpX 27 28 10, ldpW 20 21 0, ldpW 22 23 2, ldrW 24]

/-- Load the first two message words, count the block and fold K and W[0] into e. -/
def head : List Fields :=
  [.ldrPost 3 1 64 1 3, .movz 28 0x7999 0 2 0, .subImm 2 2 1 0 0 1 1, .movk 28 0x5a82 1 3 0,
   revPair 0, add 24 24 28, add 24 24 3]

/-- Rounds 2i and 2i+1 with the next pair of message words. -/
def pairCode (i : Nat) : List Fields :=
  [splitPair (2*i), loadPair (2*i)] ++ roundCode (alloc (2*i)) (2*i) ++ [revPair (2*i+2)] ++
    roundCode (alloc (2*i+1)) (2*i+1)

def input : List Fields := (List.range 7).flatMap pairCode

/-- Round 78 needs no further schedule and round 79 no future K or W. The
chaining value is reloaded and added before the state is stored. -/
def tail : List Fields :=
  [ldpW 4 5 0,
   xorW 25 20 23, rot 27 22 27, add 20 20 28, xorW 25 25 24, add 21 21 27, rot 23 23 2,
   add 20 20 19, add 21 21 25,
   ldpW 6 7 2,
   xorW 25 24 22, rot 27 21 27, xorW 25 25 23, add 20 20 27, rot 22 22 2,
   ldrW 8, add 20 20 25,
   add 21 21 5, add 22 22 6, add 20 20 4, add 23 23 7, add 24 24 8,
   stpW 20 21 0, stpW 22 23 2, strW 24]

/-- One block, from the loop head to the CBNZ. -/
def body : List Fields := head ++ input ++ [splitPair 14] ++ middle 64 ++ tail

/-- Restore x19–x28, then x29 and SP. -/
def epilogue : List Fields :=
  [ldpX 19 20 2, ldpX 21 22 4, ldpX 23 24 6, ldpX 25 26 8, ldpX 27 28 10, .ldrPost 29 31 0x60 1 3]

def code : List Fields :=
  prologue ++ body ++ [.cbnz 2 0x7fc18 1 1] ++ epilogue ++ [.ret 0 30 0 0 2 0]

set_option maxRecDepth 100000 in
theorem decodes : words.map dispatch = code.map some := rfl

end rind.aarch64.sha1Nohw
