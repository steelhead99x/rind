module
public import RindIsa.AArch64
@[expose] public section

/-! rind's PMULL GHASH, as `rind/src/low/aarch64/ghash_pmull.rs` assembles
it. Each list below is the assembler macro of its name there. `admin/prove
lean RindIsa.Rust` compares the instructions with the release build, and
`admin/prove vg` cosimulates them. -/

namespace Rind.AArch64.GhashPmull

open VG VG.AArch64

def vop (o : VOp) : Instr := .vg (.vop o)

/-- EOR of whole vectors. -/
def eor (d n m : VReg) : Instr := vop (.logic .eor d n m)

/-- Swaps the 64-bit halves of `n`. -/
def swap (d n : VReg) : Instr := vop (.ext d n n 8)

def polynomial : List Instr := [.vg (.movz .x .x9 0xc200 3), vop (.dup .d2 .v31 .x9)]

def middle (m x : VReg) : List Instr := [swap m x, eor m m x]

def reduce (out : VReg) : List Instr :=
  [eor .v6 .v6 .v5, eor .v6 .v6 .v7,
   swap .v28 .v5, vop (.pmull false .v5 .v5 .v31), eor .v6 .v6 .v28, eor .v6 .v6 .v5,
   vop (.pmull false .v5 .v6 .v31), swap .v6 .v6, eor .v7 .v7 .v5, eor out .v7 .v6]

def multiply (out a am b bm l h : VReg) : List Instr :=
  [vop (.pmull false l a b), vop (.pmull false .v6 am bm), vop (.pmull true h a b)] ++ reduce out

def square (out a : VReg) : List Instr :=
  [vop (.pmull false .v5 a a), vop (.pmull true .v7 a a),
   swap .v6 .v5, vop (.pmull false .v28 .v5 .v31), eor .v6 .v6 .v28,
   vop (.pmull false .v5 .v6 .v31), swap .v6 .v6, eor .v7 .v7 .v5, eor out .v7 .v6]

def loadPair (off : Int) : List Instr :=
  [.ldpQ .v0 .v1 .x2 off, vop (.rev .rev64b .v0 .v0), vop (.rev .rev64b .v1 .v1)]

def accumulatePair (a m b : VReg) : List Instr :=
  [vop (.perm .zip1 .d2 .v2 .v1 .v0), vop (.perm .zip2 .d2 .v3 .v1 .v0), eor .v2 .v2 .v3,
   vop (.pmull true .v28 .v0 a), vop (.pmull true .v29 .v2 m), vop (.pmull false .v30 .v0 a),
   eor .v5 .v5 .v28, eor .v6 .v6 .v29, eor .v7 .v7 .v30,
   vop (.pmull true .v28 .v1 b), vop (.pmull false .v29 .v2 m), vop (.pmull false .v30 .v1 b),
   eor .v5 .v5 .v28, eor .v6 .v6 .v29, eor .v7 .v7 .v30]

/-- Leaves the shifted key in v16. -/
def twist : List Instr :=
  [.vg (.ldrq .v0 .x1 0), vop (.rev .rev64b .v0 .v0), swap .v0 .v0,
   vop (.movi0 .v1), vop (.ins .d2 .v1 1 .x9),
   vop (.shift .sshr .d2 .v2 .v0 63), vop (.shift .ushr .d2 .v3 .v0 63), vop (.shift .shl .d2 .v0 .v0 1),
   vop (.logic .and .v2 .v2 .v1), swap .v3 .v3, eor .v0 .v0 .v2, eor .v16 .v0 .v3]

/-- H^2 to H^8 in v17 to v23, and every power's middle term. -/
def powers : List Instr :=
  middle .v0 .v16 ++
  square .v17 .v16 ++ middle .v1 .v17 ++
  square .v19 .v17 ++ middle .v3 .v19 ++
  multiply .v18 .v17 .v1 .v16 .v0 .v5 .v7 ++ middle .v2 .v18 ++
  multiply .v20 .v19 .v3 .v16 .v0 .v5 .v7 ++ middle .v24 .v20 ++
  multiply .v21 .v19 .v3 .v17 .v1 .v5 .v7 ++ middle .v25 .v21 ++
  multiply .v22 .v19 .v3 .v18 .v2 .v5 .v7 ++ middle .v26 .v22 ++
  square .v23 .v19 ++ middle .v27 .v23

def storeTable : List Instr :=
  [.v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23].map (fun v => swap v v) ++
  [vop (.perm .zip1 .d2 .v0 .v0 .v1), vop (.perm .zip1 .d2 .v2 .v2 .v3),
   vop (.perm .zip1 .d2 .v24 .v24 .v25), vop (.perm .zip1 .d2 .v26 .v26 .v27),
   .stpQ .v16 .v0 .x0 0, .stpQ .v17 .v18 .x0 2, .stpQ .v2 .v19 .x0 4,
   .stpQ .v20 .v24 .x0 6, .stpQ .v21 .v22 .x0 8, .stpQ .v26 .v23 .x0 10]

/-- `gcm_init_pmull(htable: x0, h: x1)`. -/
def init : Prog isa := .block (polynomial ++ twist ++ powers ++ storeTable)

def setup : List Instr :=
  polynomial ++ [.vg (.ldrq .v4 .x0 0), vop (.rev .rev64b .v4 .v4),
    .vg (.lsr .x .x4 .x3 3), .andImm .x5 .x3 3 0]

def loadTable : List Instr :=
  [.ldpQ .v16 .v17 .x1 0, .ldpQ .v18 .v19 .x1 32, .ldpQ .v20 .v21 .x1 64,
   .ldpQ .v22 .v23 .x1 96, .ldpQ .v24 .v25 .x1 128, .ldpQ .v26 .v27 .x1 160]

def eight : List Instr :=
  [vop (.movi0 .v5), vop (.movi0 .v6), vop (.movi0 .v7)] ++
  loadPair 0 ++ [eor .v0 .v0 .v4] ++ accumulatePair .v27 .v26 .v25 ++
  loadPair 32 ++ accumulatePair .v24 .v23 .v22 ++
  loadPair 64 ++ accumulatePair .v21 .v20 .v19 ++
  loadPair 96 ++ accumulatePair .v18 .v17 .v16 ++
  reduce .v4 ++ [swap .v4 .v4, .vg (.addImm .x .x2 .x2 128), .subsImm .x4 .x4 1]

def one : List Instr :=
  [.vg (.ldrq .v0 .x2 0), vop (.rev .rev64b .v0 .v0), eor .v0 .v0 .v4] ++ middle .v1 .v0 ++
  multiply .v4 .v0 .v1 .v16 .v17 .v7 .v5 ++
  [swap .v4 .v4, .vg (.addImm .x .x2 .x2 16), .subsImm .x5 .x5 1]

def store : List Instr := [vop (.rev .rev64b .v4 .v4), .vg (.strq .v4 .x0 0)]

/-- `gcm_ghash_pmull(xi: x0, htable: x1, input: x2, blocks: x3)`. -/
def prog : Prog isa :=
  .seq (.block setup)
    (.seq (.ite (.vg (.zero .x .x4)) (.block [])
      (.seq (.block loadTable) (.loop (.block eight) (.flags .ne))))
    (.seq (.ite (.vg (.zero .x .x5)) (.block [])
      (.seq (.block [.ldpQ .v16 .v17 .x1 0]) (.loop (.block one) (.flags .ne))))
    (.block store)))

end Rind.AArch64.GhashPmull
