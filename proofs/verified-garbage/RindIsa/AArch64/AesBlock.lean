module
public import RindIsa.AArch64
@[expose] public section

/-! Single-block AES. The one-block wrappers take the input in x0 and
schedule in x1. Encryption writes to x2, decryption back to x0. -/

namespace Rind.AArch64.AesBlock
open VG VG.AArch64

/-- Round key i stays in v(16 + i). -/
def slot : Nat → VReg
  | 0 => .v16
  | i + 1 => (slot i).succ

/-- Keys 0 to n from x1, in pairs and then key n alone (n is even). The NOP
keeps the count odd, so callers can start each AESD/AESIMC pair at an even
instruction. -/
def loadKeys (n : Nat) : List Instr :=
  (List.range (n / 2)).map (fun j =>
    Rind.AArch64.Instr.ldpQ (slot (2 * j)) (slot (2 * j + 1)) .x1 ((16 * (2 * j) : Nat) : Int)) ++
  .vg (.ldrq (slot n) .x1 (16 * n)) :: if n = 12 then [] else [.nop]

def roundOp (dec : Bool) (r k : VReg) : Instr := .vg (.vop (if dec then .aesd r k else .aese r k))

def mix (dec : Bool) (r : VReg) : Instr := .vg (.vop (if dec then .aesimc r r else .aesmc r r))

/-- The block in r through all n rounds and the final XOR. -/
def rounds (dec : Bool) (r : VReg) (n : Nat) : List Instr :=
  (List.range (n - 1)).flatMap (fun i => [roundOp dec r (slot i), mix dec r]) ++
  [roundOp dec r (slot (n - 1)), .vg (.vop (.logic .eor r r (slot n)))]

def dest (dec : Bool) : Reg := if dec then .x0 else .x2

def prog (dec : Bool) (n : Nat) : Prog isa :=
  .block (loadKeys n ++ .vg (.ldrq .v0 .x0 0) :: rounds dec .v0 n ++ [.vg (.strq .v0 (dest dec) 0)])

/-- The CTR kernels keep their eight states in v0–v7. -/
def lane : Nat → VReg
  | 0 => .v0
  | i + 1 => (lane i).succ

/-- Round key i of the CTR kernels stays in v(17 + i). Keys 0 and 1 reload
each chunk, into v17 and v18, which then carry its input. -/
def ctrKey (i : Nat) : VReg := slot (i + 1)

/-- The nonce fills lanes 0–2 of v16. Keys 2 to n load once, in pairs,
then key n alone (n is even). -/
def ctrSetup (n : Nat) : List Instr :=
  [.vg (.ldr .x .x5 .x0 0), .vg (.ldr .w .x6 .x0 8),
   .vg (.vop (.ins .d2 .v16 0 .x5)), .vg (.vop (.ins .s4 .v16 2 .x6))] ++
  (List.range ((n - 2) / 2)).map (fun j =>
    Rind.AArch64.Instr.ldpQ (ctrKey (2 * j + 2)) (ctrKey (2 * j + 3)) .x1 ((16 * (2 * j + 2) : Nat) : Int)) ++
  [.vg (.ldrq (ctrKey n) .x1 (16 * n))]

/-- The NOPs `.p2align 6` emits after the setup, `5 + (n - 2) / 2` words
from the 64-byte aligned entry, to start the loop on the next 64-byte
boundary. -/
def ctrPad (n : Nat) : List Instr := List.replicate (16 - (5 + (n - 2) / 2)) .nop

/-- Lane j's counter block: the nonce, then `w4 + j` big-endian. -/
def ctrCounters : List Instr :=
  (List.range 8).flatMap fun j =>
    [.vg (.addImm .w .x5 .x4 j), .vg (.vop (.mov (lane j) .v16)),
     .vg (.rev32 .x5 .x5), .vg (.vop (.ins .s4 (lane j) 3 .x5))]

def ctrRound (k : VReg) (mix : Bool) : List Instr :=
  (List.range 8).flatMap fun j =>
    .vg (.vop (.aese (lane j) k)) :: if mix then [.vg (.vop (.aesmc (lane j) (lane j)))] else []

/-- Load, XOR and store each pair of blocks of the chunk at x2. -/
def ctrStream : List Instr :=
  (List.range 4).flatMap fun j =>
    [Rind.AArch64.Instr.ldpQ .v17 .v18 .x2 ((32 * j : Nat) : Int), .vg (.vop (.logic .eor (lane (2 * j)) (lane (2 * j)) .v17)),
     .vg (.vop (.logic .eor (lane (2 * j + 1)) (lane (2 * j + 1)) .v18)),
     Rind.AArch64.Instr.stpQ (lane (2 * j)) (lane (2 * j + 1)) .x2 (Fin.ofNat 64 (2 * j))]

/-- One chunk: eight counter blocks through n rounds, XORed into it. The decrement comes first so
each AESE/AESMC pair starts at an even instruction, never straddling a fetch block. -/
def ctrBody (n : Nat) : List Instr :=
  [.vg (.subImm .x .x3 .x3 1), Rind.AArch64.Instr.ldpQ .v17 .v18 .x1 0] ++ ctrCounters ++
  (List.range (n - 1)).flatMap (fun i => ctrRound (ctrKey i) true) ++
  ctrRound (ctrKey (n - 1)) false ++
  (List.range 8).map (fun j => .vg (.vop (.logic .eor (lane j) (lane j) (ctrKey n)))) ++
  ctrStream ++
  [.vg (.addImm .x .x2 .x2 128), .vg (.addImm .w .x4 .x4 8)]

/-- x3 chunks from x2, at least one. -/
def ctr8 (n : Nat) : Prog isa :=
  .seq (.block (ctrSetup n ++ ctrPad n)) (.loop (.block (ctrBody n)) (.vg (.nonzero .x .x3)))

/-- AES-128 KeyExpansion. Keep the RotWord shuffle in v1 and zero in v2. -/
def init128 : List Instr :=
  [.vg (.ldrq .v0 .x0 0), .vg (.movz .w .x2 0x0e0d 0), .vg (.movk .w .x2 0x0c0f 1),
   .vg (.vop (.dup .s4 .v1 .x2)), .vg (.vop (.movi0 .v2))]

def rc (i : Nat) : BitVec 16 := [1,2,4,8,16,32,64,128,27,54][i]!

/-- RotWord selects the last word of the preceding four, six or eight words. -/
def firstFour (src : VReg) (i : Nat) : List Instr :=
  [.vg (.vop (.tbl .v3 src .v1)), .vg (.movz .w .x2 (rc i) 0),
   .vg (.vop (.ext .v4 .v2 .v0 12)), .vg (.vop (.dup .s4 .v5 .x2)),
   .vg (.vop (.aese .v3 .v2)), .vg (.vop (.logic .eor .v0 .v0 .v4)),
   .vg (.vop (.ext .v4 .v2 .v0 8)), .vg (.vop (.logic .eor .v0 .v0 .v5)),
   .vg (.vop (.logic .eor .v0 .v0 .v4)), .vg (.vop (.logic .eor .v0 .v0 .v3))]

/-- Store round key i of n, held in `r`. For decryption, `dec`, KeyExpansionEIC's
schedule is written back to front, all but its outer keys through InvMixColumns. -/
def emitKey (dec : Bool) (n : Nat) (r : VReg) (i : Nat) : List Instr :=
  if dec then
    if i = 0 ∨ i = n then [.vg (.strq r .x1 (16 * (n - i)))]
    else [.vg (.vop (.aesimc .v7 r)), .vg (.strq .v7 .x1 (16 * (n - i)))]
  else [.vg (.strq r .x1 (16 * i))]

def expand128 (dec : Bool) : Nat → List Instr
  | 0 => init128 ++ emitKey dec 10 .v0 0
  | i + 1 => expand128 dec i ++ firstFour .v0 i ++ emitKey dec 10 .v0 (i + 1)

def schedule128 (dec : Bool) : Prog isa := .block (expand128 dec 10)

def init256 : List Instr :=
  [.vg (.ldrq .v0 .x0 0), .vg (.ldrq .v6 .x0 16), .vg (.movz .w .x2 0x0e0d 0),
   .vg (.movk .w .x2 0x0c0f 1), .vg (.vop (.dup .s4 .v1 .x2)), .vg (.vop (.movi0 .v2))]

def lastFour : List Instr :=
  [.vg (.vop (.dupE .s4 .v5 .v0 3)), .vg (.vop (.aese .v5 .v2)),
   .vg (.vop (.ext .v4 .v2 .v6 12)), .vg (.vop (.logic .eor .v6 .v6 .v4)),
   .vg (.vop (.ext .v4 .v2 .v6 8)), .vg (.vop (.logic .eor .v6 .v6 .v4)),
   .vg (.vop (.logic .eor .v6 .v6 .v5))]

def pairKeys (dec : Bool) (i : Nat) : List Instr :=
  if dec then emitKey dec 14 .v0 i ++ emitKey dec 14 .v6 (i + 1)
  else [Rind.AArch64.Instr.stpQ .v0 .v6 .x1 (Fin.ofNat 64 i)]

def expand256 (dec : Bool) : Nat → List Instr
  | 0 => init256 ++ pairKeys dec 0
  | i + 1 => expand256 dec i ++ firstFour .v6 i ++ lastFour ++ pairKeys dec (2 * i + 2)

def schedule256 (dec : Bool) : Prog isa :=
  .block (expand256 dec 6 ++ firstFour .v6 6 ++ emitKey dec 14 .v0 14)

def init192 : List Instr :=
  [.vg (.ldrq .v0 .x0 0), .vg (.vop (.movi0 .v6)), .vg (.ldr .x .x2 .x0 16),
   .vg (.vop (.ins .d2 .v6 0 .x2)), .vg (.movz .w .x2 0x0605 0), .vg (.movk .w .x2 0x0407 1),
   .vg (.vop (.dup .s4 .v1 .x2)), .vg (.vop (.movi0 .v2))]

def lastTwo : List Instr :=
  [.vg (.vop (.dupE .s4 .v5 .v0 3)), .vg (.vop (.ext .v4 .v2 .v6 12)),
   .vg (.vop (.logic .eor .v6 .v6 .v4)), .vg (.vop (.logic .eor .v6 .v6 .v5))]

def packLo (dec : Bool) (i : Nat) : List Instr :=
  [.vg (.vop (.perm .zip1 .d2 .v7 .v6 .v0))] ++ emitKey dec 12 .v7 i

def packHi (dec : Bool) (i : Nat) : List Instr :=
  [.vg (.vop (.ext .v7 .v0 .v6 8))] ++ emitKey dec 12 .v7 i

/-- Each pair of six-word steps emits three complete keys. The last
step stops after its first four words, at the end of the schedule. -/
def group192 (dec : Bool) (i : Nat) : List Instr :=
  firstFour .v6 (2 * i) ++ packLo dec (3 * i + 1) ++ lastTwo ++ packHi dec (3 * i + 2) ++
    firstFour .v6 (2 * i + 1) ++ emitKey dec 12 .v0 (3 * i + 3)

def expand192 (dec : Bool) : Nat → List Instr
  | 0 => init192 ++ emitKey dec 12 .v0 0
  | i + 1 => expand192 dec i ++ group192 dec i ++ lastTwo

def schedule192 (dec : Bool) : Prog isa := .block (expand192 dec 3 ++ group192 dec 3)

end Rind.AArch64.AesBlock

namespace Rind.AArch64.AesBlock
open VG VG.AArch64

/-! AES-CBC crypto-extension kernels. Encryption keeps its chained state in v31.
Decryption runs eight blocks, each through all its rounds, then stores them
backwards so ciphertext chaining values remain available without extra state
copies. -/

def encKey : Nat → VReg
  | 0 => .v17
  | i + 1 => (encKey i).succ

def cbcEncSetup (n : Nat) : List Instr :=
  [.vg (.ldrq .v16 .x1 (16 * n)), .vg (.ldrq .v17 .x1 0),
   .vg (.vop (.logic .eor .v17 .v17 .v16))] ++
  (List.range (n - 1)).map (fun i => .vg (.ldrq (encKey (i + 1)) .x1 (16 * (i + 1)))) ++
  [.vg (.ldrq .v31 .x0 0), .vg (.vop (.logic .eor .v31 .v31 .v16)), .nop]

def cbcEncRounds (n : Nat) : List Instr :=
  [.vg (.vop (.aese .v31 .v0)), .vg (.vop (.aesmc .v31 .v31))] ++
  (List.range (n - 2)).flatMap (fun i =>
    [.vg (.vop (.aese .v31 (encKey (i + 1)))), .vg (.vop (.aesmc .v31 .v31))]) ++
  [.vg (.vop (.aese .v31 (encKey (n - 1))))]

def cbcEncBody (n : Nat) : List Instr :=
  [.vg (.ldrq .v0 .x2 0), .vg (.vop (.logic .eor .v0 .v0 .v17))] ++
  cbcEncRounds n ++
  [.vg (.vop (.logic .eor .v0 .v31 .v16)), .vg (.strq .v0 .x2 0),
   .vg (.addImm .x .x2 .x2 16), .subsImm .x3 .x3 1]

def cbcEnc (n : Nat) : Prog isa :=
  .seq (.block (cbcEncSetup n))
    (.ite (.vg (.zero .x .x3)) (.block [])
      (.loop (.block (cbcEncBody n)) (.flags .ne)))

def cbcDecSetup (n : Nat) : List Instr :=
  .vg (.ldrq .v31 .x0 0) :: loadKeys n ++
  [.vg (.lsr .x .x4 .x3 3), Rind.AArch64.Instr.andImm .x5 .x3 3 0]

/-- Reload each predecessor before overwriting it. -/
def cbcDecStores : List Instr :=
  [Rind.AArch64.Instr.ldpQ .v16 .v17 .x2 96, .vg (.vop (.logic .eor .v7 .v7 .v16)),
   Rind.AArch64.Instr.ldpQ .v16 .v17 .x2 64, .vg (.vop (.logic .eor .v6 .v6 .v17)), .vg (.vop (.logic .eor .v5 .v5 .v16)),
   Rind.AArch64.Instr.ldpQ .v16 .v17 .x2 32, .vg (.vop (.logic .eor .v4 .v4 .v17)), .vg (.vop (.logic .eor .v3 .v3 .v16)),
   Rind.AArch64.Instr.stpQ .v4 .v5 .x2 (Fin.ofNat 64 4),
   Rind.AArch64.Instr.ldpQ .v16 .v17 .x2 0, .vg (.vop (.logic .eor .v2 .v2 .v17)), .vg (.vop (.logic .eor .v1 .v1 .v16)), .vg (.vop (.logic .eor .v0 .v0 .v31)),
   .vg (.ldrq .v31 .x2 112),
   Rind.AArch64.Instr.stpQ .v6 .v7 .x2 (Fin.ofNat 64 6),
   Rind.AArch64.Instr.stpQ .v2 .v3 .x2 (Fin.ofNat 64 2),
   Rind.AArch64.Instr.stpQ .v0 .v1 .x2 (Fin.ofNat 64 0)]

/-- The stores leave ciphertext in v16 and v17, so keys 0 and 1 reload. -/
def cbcDec8 (n : Nat) : List Instr :=
  [Rind.AArch64.Instr.ldpQ .v0 .v1 .x2 0, Rind.AArch64.Instr.ldpQ .v2 .v3 .x2 32,
   Rind.AArch64.Instr.ldpQ .v4 .v5 .x2 64, Rind.AArch64.Instr.ldpQ .v6 .v7 .x2 96] ++
  (List.range 8).flatMap (fun j => rounds true (lane j) n) ++
  cbcDecStores ++
  [Rind.AArch64.Instr.ldpQ .v16 .v17 .x1 0, .vg (.addImm .x .x2 .x2 128),
   Rind.AArch64.Instr.subsImm .x4 .x4 1]

def cbcDecOne (n : Nat) : List Instr :=
  [.vg (.ldrq .v0 .x2 0), .vg (.vop (.mov .v1 .v0))] ++ rounds true .v0 n ++
  [.vg (.vop (.logic .eor .v0 .v0 .v31)), .vg (.strq .v0 .x2 0),
   .vg (.vop (.mov .v31 .v1)), .vg (.addImm .x .x2 .x2 16),
   Rind.AArch64.Instr.subsImm .x5 .x5 1]

/-- The last x5 blocks, at least one and at most m + 1, unrolled. -/
def cbcDecTail (n : Nat) : Nat → Prog isa
  | 0 => .block (cbcDecOne n)
  | m + 1 => .seq (.block (cbcDecOne n)) (.ite (.flags .eq) (.block []) (cbcDecTail n m))

def cbcDecPrologue : List Instr := []
def cbcDecEpilogue : List Instr := []

def cbcDec (n : Nat) : Prog isa :=
  .seq (.block cbcDecPrologue)
    (.seq (.ite (.vg (.zero .x .x3)) (.block [])
      (.seq (.block (cbcDecSetup n))
        (.seq (.ite (.vg (.zero .x .x4)) (.block [])
          (.loop (.block (cbcDec8 n)) (.flags .ne)))
          (.ite (.vg (.zero .x .x5)) (.block [])
            (cbcDecTail n 6))))
      )
      (.block cbcDecEpilogue))

end Rind.AArch64.AesBlock
