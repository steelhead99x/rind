module
public import RindIsa.AArch64
@[expose] public section

/-! rind's one-pass AES-GCM of a short message, as
`rind/src/low/aarch64/aes_gcm_short.rs` assembles it. Each definition is the
assembler macro of its name there, `prog dec n` the routine for `n` rounds.
`admin/prove lean RindIsa.Rust` compares the instructions with the release
build, and `admin/prove vg` cosimulates them. -/

namespace Rind.AArch64.AesGcmShort

open VG VG.AArch64

def vop (o : VOp) : Instr := .vg (.vop o)

/-- EOR of whole vectors. -/
def eor (d n m : VReg) : Instr := vop (.logic .eor d n m)

/-- Swaps the 64-bit halves of `n`. -/
def swap (d n : VReg) : Instr := vop (.ext d n n 8)

/-- Every round key but the last, by round. v28 is a block's. -/
def key (i : Nat) : VReg :=
  [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v29, .v30].getD i .v16

/-! ## The hash -/

def reduce : List Instr :=
  [.vg (.movz .x .x9 0xc200 3), vop (.dup .d2 .v31 .x9),
   swap .v3 .v5, vop (.pmull false .v5 .v5 .v31), eor .v6 .v6 .v3, eor .v6 .v6 .v5,
   vop (.pmull false .v5 .v6 .v31), eor .v7 .v7 .v5, swap .v7 .v7, eor .v7 .v7 .v6]

/-- The product's low, high, and two middle terms join the sums. -/
def addHigh (x : VReg) : List Instr := [vop (.pmull false .v31 x .v3), eor .v7 .v7 .v31]
def addLow (x : VReg) : List Instr := [vop (.pmull true .v31 x .v3), eor .v5 .v5 .v31]
def addMiddle (x : VReg) : List Instr := [vop (.pmull false .v31 x .v3), eor .v31 .v31 .v6]
def addMiddle2 (x : VReg) : List Instr := [vop (.pmull true .v6 x .v3), eor .v6 .v6 .v31]

def accumulate (x : VReg) : List Instr :=
  addHigh x ++ addLow x ++ [swap x x] ++ addMiddle x ++ addMiddle2 x

def fold (d : VReg) : List Instr :=
  reduce ++ [eor d d .v7, vop (.movi0 .v5), vop (.movi0 .v6), vop (.movi0 .v7),
    .vg (.addImm .x .x10 .x3 176), .vg (.movz .x .x11 32 0), .vg (.movz .x .x12 8 0)]

def nextPower : List Instr :=
  [.vg (.ldrq .v3 .x10 0), .vg (.sub .x .x10 .x10 .x11), .eorImm .x11 .x11 2 60,
   .vg (.subImm .x .x12 .x12 1)]

/-- `gcm_power d, x`, then `rest`. -/
def power (d x : VReg) (rest : List Instr) : Prog isa :=
  .seq (.block [vop (.rev .rev64b d x)])
    (.seq (.ite (.vg (.nonzero .x .x12)) (.block []) (.block (fold d)))
      (.block (nextPower ++ rest)))

def hash (x : VReg) (rest : List Instr := []) : Prog isa := power x x (accumulate x ++ rest)

/-! ## The cipher -/

def counter (r : VReg) : List Instr :=
  [.vg (.addImm .w .x8 .x8 1), .vg (.rev32 .x9 .x8), vop (.mov r .v4), vop (.ins .s4 r 3 .x9)]

def round (r : VReg) (i : Nat) : List Instr := [vop (.aese r (key i)), vop (.aesmc r r)]

/-- Rounds `a` to `n - 1`, and the last one's AESE. -/
def lateRounds (n a : Nat) (rs : List VReg) : List Instr :=
  (List.range' a (n - 1 - a)).flatMap (fun i => rs.flatMap fun r => round r i) ++
    rs.map fun r => vop (.aese r (key (n - 1)))

def lastKey (n : Nat) (r : VReg) : Instr := .vg (.ldrq r .x2 (16 * n))

/-- `n` rounds over each of `rs` in turn. -/
def encrypt (n : Nat) (rs : List VReg) : List Instr :=
  lateRounds n 0 rs ++ [lastKey n .v3] ++ rs.map fun r => eor r r .v3

def crypt (r : VReg) : List Instr :=
  [.vg (.ldrq .v31 .x6 0), eor r r .v31, .strQPost r .x6 16]

/-! ## Partial blocks -/

def loadBytes (p : Reg) : Prog isa :=
  .seq (.block [.movZero .x15])
    (.ite (.vg (.zero .x .x13)) (.block [])
      (.seq (.block [.cmpImm .x13 4])
        (.ite (.flags .hs)
          (.block [.vg (.ldr .w .x15 p 0), .vg (.subImm .x .x16 .x13 4), .vg (.add .x .x17 p .x16),
            .vg (.ldr .w .x17 .x17 0), .vg (.lsl .x .x16 .x16 3), .lslv .x17 .x17 .x16,
            .vg (.logic .orr .x .x15 .x15 .x17)])
          (.block [.vg (.ldrb .x15 p 0), .vg (.lsr .x .x16 .x13 1), .ldrbReg .x17 p .x16,
            .vg (.lsl .x .x16 .x16 3), .lslv .x17 .x17 .x16, .vg (.logic .orr .x .x15 .x15 .x17),
            .vg (.subImm .x .x16 .x13 1), .ldrbReg .x17 p .x16,
            .vg (.lsl .x .x16 .x16 3), .lslv .x17 .x17 .x16, .vg (.logic .orr .x .x15 .x15 .x17)]))))

def storeBytes : Prog isa :=
  .ite (.vg (.zero .x .x13)) (.block [])
    (.seq (.block [.cmpImm .x13 4])
      (.ite (.flags .hs)
        (.block [.vg (.str .w .x15 .x6 0), .vg (.subImm .x .x16 .x13 4), .vg (.lsl .x .x17 .x16 3),
          .lsrv .x17 .x15 .x17, .vg (.add .x .x16 .x6 .x16), .vg (.str .w .x17 .x16 0)])
        (.block [.vg (.strb .x15 .x6 0),
          .vg (.lsr .x .x16 .x13 1), .vg (.lsl .x .x17 .x16 3), .lsrv .x17 .x15 .x17,
          .vg (.add .x .x16 .x6 .x16), .vg (.strb .x17 .x16 0),
          .vg (.subImm .x .x16 .x13 1), .vg (.lsl .x .x17 .x16 3), .lsrv .x17 .x15 .x17,
          .vg (.add .x .x16 .x6 .x16), .vg (.strb .x17 .x16 0)])))

def cryptWord (dec : Bool) : List Instr :=
  .vg (.ldr .x .x15 .x6 0) ::
  if dec then [.movReg .x14 .x15, .vg (.logic .eor .x .x15 .x15 .x0), .vg (.str .x .x15 .x6 0)]
  else [.vg (.logic .eor .x .x15 .x15 .x0), .vg (.str .x .x15 .x6 0), .movReg .x14 .x15]

/-- Ciphertext shorter than a word, zero-extended, is left in x14. -/
def cryptBytes (dec : Bool) (ks : Reg) : Prog isa :=
  .seq (loadBytes .x6) (.seq
    (.block (if dec then [.movReg .x14 .x15, .vg (.logic .eor .x .x15 .x15 ks)]
      else [.vg (.logic .eor .x .x15 .x15 ks), .vg (.lsl .x .x16 .x13 3), .mvnZr .x17,
        .lslv .x17 .x17 .x16, .mvnReg .x17 .x17, .vg (.logic .and .x .x14 .x15 .x17)]))
    storeBytes)

/-! ## The routine -/

/-- `body` over again until `x14` counts down to zero. -/
def counted (count : List Instr) (body : List Instr → Prog isa) : Prog isa :=
  .seq (.block count)
    (.ite (.vg (.zero .x .x14)) (.block [])
      (.loop (body [.subsImm .x14 .x14 1]) (.flags .ne)))

def loadKeys (n : Nat) : List Instr :=
  (List.range 5).map (fun i => .ldpQ (key (2 * i)) (key (2 * i + 1)) .x2 (32 * i : Nat)) ++
    match n with
    | 10 => [.nop]
    | 12 => [.ldpQ .v26 .v27 .x2 160]
    | _ => [.ldpQ .v26 .v27 .x2 160, .ldpQ .v29 .v30 .x2 192, .nop]

def setup (n : Nat) : List Instr :=
  loadKeys n ++
  [vop (.dup .d2 .v4 .x0), vop (.ins .d2 .v4 1 .x1), .vg (.lsr .x .x8 .x1 32), .vg (.rev32 .x8 .x8),
   vop (.movi0 .v5), vop (.movi0 .v6), vop (.movi0 .v7),
   .vg (.addImm .x .x9 .x5 15), .vg (.lsr .x .x9 .x9 4),
   .vg (.addImm .x .x10 .x7 15), .vg (.lsr .x .x10 .x10 4),
   .vg (.add .x .x9 .x9 .x10), .andImm .x9 .x9 3 0,
   .vg (.addImm .x .x12 .x9 1), .andImm .x11 .x9 1 0, .vg (.addImm .x .x11 .x11 1),
   .vg (.lsl .x .x11 .x11 4), .addLsl .x10 .x9 .x9 1, .vg (.addImm .x .x10 .x10 1),
   .vg (.lsr .x .x10 .x10 1), .addLsl .x10 .x3 .x10 4]

/-- A partial block, in v0, from its low and high words, each of which
`low` or `high` leaves in `w`. -/
def partialBlock (w : Reg) (first : List Instr) (low : Prog isa) (high : Prog isa) : Prog isa :=
  .ite (.vg (.zero .x .x13)) (.block [])
    (.seq (.block (first ++ [vop (.movi0 .v0), .cmpImm .x13 8]))
      (.seq (.ite (.flags .hs)
          (.seq high (.block [vop (.ins .d2 .v0 1 w)]))
          (.seq low (.block [vop (.ins .d2 .v0 0 w)])))
        (hash .v0)))

def aad : Prog isa :=
  .seq (counted [.vg (.lsr .x .x14 .x5 4)] fun next =>
      .seq (.block [.ldrQPost .v0 .x4 16]) (hash .v0 next))
    (.seq (.block [.andImm .x13 .x5 4 0])
      (partialBlock .x15 [] (loadBytes .x4)
        (.seq (.block [.vg (.ldr .x .x9 .x4 0), vop (.ins .d2 .v0 0 .x9),
            .vg (.addImm .x .x4 .x4 8), .vg (.subImm .x .x13 .x13 8)])
          (loadBytes .x4))))

def sealBlocks (n : Nat) : Prog isa :=
  let four := [VReg.v0, .v1, .v2, .v28]
  .seq (counted [.vg (.lsr .x .x14 .x7 6)] fun next =>
      .seq (.block (four.flatMap counter ++ encrypt n four ++ four.flatMap crypt))
        (.seq (hash .v0) (.seq (hash .v1) (.seq (hash .v2) (hash .v28 next)))))
    (counted [.vg (.lsr .x .x14 .x7 4), .andImm .x14 .x14 2 0] fun next =>
      .seq (.block (counter .v0 ++ encrypt n [.v0] ++ crypt .v0)) (hash .v0 next))

/-- A block's products among its first rounds. -/
def openBlock (n : Nat) : List Instr :=
  addHigh .v2 ++ round .v0 0 ++ addLow .v2 ++ round .v0 1 ++ [swap .v2 .v2, lastKey n .v28] ++
  round .v0 2 ++ addMiddle .v2 ++ round .v0 3 ++ addMiddle2 .v2 ++ round .v0 4 ++
  lateRounds n 5 [.v0] ++ [eor .v0 .v0 .v28, eor .v0 .v0 .v1, .strQPost .v0 .x6 16]

def openBlocks (n : Nat) : Prog isa :=
  counted [.vg (.lsr .x .x14 .x7 4)] fun next =>
    .seq (.block (.vg (.ldrq .v1 .x6 0) :: counter .v0)) (power .v2 .v1 (openBlock n ++ next))

def message (dec : Bool) (n : Nat) : Prog isa :=
  .seq (if dec then openBlocks n else sealBlocks n)
    (.seq (.block [.andImm .x13 .x7 4 0])
      (partialBlock .x14
        (counter .v0 ++ encrypt n [.v0] ++ [.vg (.umov .x .x0 .v0 0), .vg (.umov .x .x1 .v0 1)])
        (cryptBytes dec .x0)
        (.seq (.block (cryptWord dec ++ [vop (.ins .d2 .v0 0 .x14),
            .vg (.addImm .x .x6 .x6 8), .vg (.subImm .x .x13 .x13 8)]))
          (cryptBytes dec .x1))))

def finish (n : Nat) : List Instr :=
  [.vg (.lsl .x .x9 .x5 3), .vg (.lsl .x .x13 .x7 3), vop (.dup .d2 .v0 .x9), vop (.ins .d2 .v0 1 .x13),
   .vg (.ldrq .v3 .x3 0)] ++ accumulate .v0 ++ encrypt n [.v4] ++ reduce ++
  [vop (.rev .rev64b .v0 .v7), eor .v0 .v0 .v4, .vg (.umov .x .x0 .v0 0), .vg (.umov .x .x1 .v0 1)]

/-- `aesN_gcm_short_{seal,open}(y0: x0 and x1, round_keys: x2, htable: x3,
aad: x4, aad_len: x5, inout: x6, len: x7)`, the tag in x0 and x1. -/
def prog (dec : Bool) (n : Nat) : Prog isa :=
  .seq (.block (setup n)) (.seq aad (.seq (message dec n) (.block (finish n))))

end Rind.AArch64.AesGcmShort
