module
public import Rind.Aarch64.Sha1HwVector
@[expose] public section

/-!
The Sail decoding of the crypto-extension SHA-1 routine's `words`, grouped as
the proofs compose them. Words 2 and 3 are the ADRP and ADD of the
round-constant table with the immediates the linker fills left zero, as the
release object holds them.
-/

namespace rind.aarch64.sha1Hw
open ArmPilot

/-- Message words `4j` to `4j+3` cycle through v4–v7. -/
def slot (j : Nat) : BitVec 5 := .ofNat 5 (4 + j % 4)
/-- K plus the message words of group `g`, alternating v20 and v21. -/
def kwReg (g : Nat) : BitVec 5 := .ofNat 5 (20 + g % 2)
/-- `e` at the start of group `g`: the caller's in v1, then alternating v3 and v2. -/
def eReg (g : Nat) : BitVec 5 := .ofNat 5 (if g = 0 then 1 else 2 + g % 2)
/-- The round constant of group `g`, one of v16–v19. -/
def kReg (g : Nat) : BitVec 5 := .ofNat 5 (16 + g / 5)

/-- Save x29 and x30, address the table, load the chaining value with v1's
upper lanes zero and load the round constants. -/
def prologue : List Fields :=
  [.stpPre 29 31 30 0x7e 0 2, .add 29 31 0 0 0 0 1, .adrp 4 0 0 1, .add 4 4 0 0 0 0 1, vzero 1,
   .ld1Post 0 0 2 7 31 1 1, .ld1S 1 0 0 0 4 0 0 1 0, .subImm 0 0 16 0 0 1 1, .ld1 16 4 2 2 1 1]

/-- Load and byte-reverse the block, count it, save a, b, c and d for the
feed-forward and run group 0. -/
def prelude : List Fields :=
  [.ld1Post 4 1 0 2 31 1 1, .subImm 2 2 1 0 0 1 1, rev32 4 4, rev32 5 5, vadd 20 16 4, rev32 6 6,
   vmov 22 0, vadd 21 16 5, rev32 7 7, .sha1h 3 0, hashOp 0 0 1 20]

/-- Group `g`: add K to the next group's words, finish and start two later
schedule words, then compute the next group's `e` before the four rounds. -/
def seg (g : Nat) : List Fields :=
  (if g ≤ 18 then [vadd (kwReg (g+1)) (kReg (g+1)) (slot (g+1))] else []) ++
  (if 2 ≤ g ∧ g ≤ 17 then [.sha1su1 (slot (g+2)) (slot (g+1))] else []) ++
  (if g ≤ 16 then [.sha1su0 (slot (g+3)) (slot g) (slot (g+1))] else []) ++
  [.sha1h (eReg (g+1)) 0, hashOp g 0 (eReg g) (kwReg g)]

/-- Groups 1 to 19. -/
def groups : List Fields := (List.range 19).flatMap fun i => seg (i+1)

/-- One block, from the loop head to the CBNZ, ending with the feed-forward. -/
def body : List Fields := prelude ++ groups ++ [vadd 1 1 2, vadd 0 0 22]

/-- Store the digest and restore x29 and SP. -/
def epilogue : List Fields :=
  [.st1Post 0 0 2 7 31 0 1, .st1S 1 0 0 0 4 0 0 0 0, .ldrPost 29 31 0x10 1 3]

def code : List Fields :=
  prologue ++ body ++ [.cbnz 2 0x7ff9b 1 1] ++ epilogue ++ [.ret 0 30 0 0 2 0]

set_option maxRecDepth 100000 in
theorem decodes : words.map dispatch = code.map some := rfl

end rind.aarch64.sha1Hw
