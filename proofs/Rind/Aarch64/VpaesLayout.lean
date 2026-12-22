module
public import Rind.Aarch64.AsmLayout
public import Rind.AesInverse
public import Rind.Lanes
public import RindIsa.AArch64.Vpaes
@[expose] public section

/-! Entry conditions of the VPAES key setup, block and mode calls, and the
basis in which their key schedules are stored. The ABI's closed call table
imports these definitions without the execution proofs. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

/-- A TBL index outside the register, including the inversion tables'
0x80 marker, selects zero. -/
def lookupByte (t : BitVec 128) (x : BitVec 8) : BitVec 8 :=
  if x.toNat < 16 then byte t x.toNat else 0

/-- A linear change of basis given by its eight columns. -/
def basis (x : BitVec 8) : BitVec 8 :=
  (bif x.getLsbD 0 then 0x70 else 0) ^^^ (bif x.getLsbD 1 then 0x2a else 0) ^^^
  (bif x.getLsbD 2 then 0x98 else 0) ^^^ (bif x.getLsbD 3 then 0x08 else 0) ^^^
  (bif x.getLsbD 4 then 0x4d else 0) ^^^ (bif x.getLsbD 5 then 0x7c else 0) ^^^
  (bif x.getLsbD 6 then 0x7d else 0) ^^^ (bif x.getLsbD 7 then 0x81 else 0)

/-- The representation of a key vector between schedule rounds. -/
def encode (x : BitVec 128) := ofVBytes fun i => basis (byte x i)

def splat (x : BitVec 8) := ofVBytes fun _ => x
def tbl (t x : BitVec 128) := ofVBytes fun i => lookupByte t (byte x i)
def perm (j : Nat) (x : Quad32) := tbl x rows[j]!
def rot (x : Quad32) := perm 0 x
def order (n : Nat) := 8 + (4 - n % 4) % 4
def phase (n : Nat) := perm (order n)
def mix3 (x : Quad32) := rot (rot (rot x)) ^^^ (rot x ^^^ rot (rot x))
def middleKey (n : Nat) (k : Quad32) := phase n (encode (mix3 k) ^^^ splat 0x5b)
def finalKey (n : Nat) (k : Quad32) := perm (8 + n % 4) (k ^^^ splat 0x63)

/-- Each entry of the schedule as consumed by both encryption cores. -/
def encKey (n : Nat) (ks : List Quad32) (j : Nat) : Quad32 :=
  if j = 0 then encode ks[0]! else if j ≤ n then middleKey j ks[j]! else finalKey j ks[j]!

def dBasis (x : BitVec 8) : BitVec 8 :=
  (bif x.getLsbD 0 then 0x5f else 0) ^^^ (bif x.getLsbD 1 then 0x54 else 0) ^^^
  (bif x.getLsbD 2 then 0x04 else 0) ^^^ (bif x.getLsbD 3 then 0x1a else 0) ^^^
  (bif x.getLsbD 4 then 0x65 else 0) ^^^ (bif x.getLsbD 5 then 0x05 else 0) ^^^
  (bif x.getLsbD 6 then 0xe6 else 0) ^^^ (bif x.getLsbD 7 then 0x94 else 0)

def dEncode (x : Quad32) := ofVBytes fun i => dBasis (byte x i)
def dMap (x : Quad32) := dEncode (x ^^^ splat 0x63)
def revOrder (n : Nat) := (4 - n % 4) % 4
def dPhase (n : Nat) := phase (revOrder n)
def dState (n : Nat) (x : Quad32) := dPhase n (dMap x)

/-- The equivalent inverse cipher traverses its keys in reverse. The
three column rotations put the middle keys one row ahead of the state. -/
def decKey (n : Nat) (dw : List Quad32) (j : Nat) : Quad32 :=
  if j = 0 then dMap dw[n+1]! else if j ≤ n then dState j (rot dw[n+1-j]!) else dPhase j dw[0]!

/-- FIPS 197 with the key layout used by the corresponding direction. -/
def expanded (dec : Bool) (alg : Algorithm) (ks : List Quad32) :=
  if dec then decKey (nr alg - 1) (eqInvRoundKeys alg ks) else encKey (nr alg - 1) ks

def rowAddr (a : Addr) (j : Nat) := a + BitVec.ofNat 64 (16*j)
def sizeOk (n : Nat) := n = 9 ∨ n = 11 ∨ n = 13

structure Schedule (s : S) (n : Nat) (keys : Nat → Quad32) : Prop where
  size : sizeOk n
  region : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x2) 244
  rounds : s.vg.mem.read (s.vg.gpr .x2 + 240) 4 = BitVec.ofNat 32 n
  key : ∀ j ≤ n+1, s.vg.mem.read (rowAddr (s.vg.gpr .x2) j) 16 = keys j

/-- The 47 rows checked against the release object in address order. -/
structure Constants (s : S) : Prop where
  readable : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms consts) 752
  row : ∀ i < 47, s.vg.mem.read (s.vg.syms consts + BitVec.ofNat 64 (16 * i)) 16 = rows[i]!

abbrev Words := List (BitVec 32)
def keyBits (alg : Algorithm) := BitVec.ofNat 32 (32 * nk alg)
def groupWords (kw : Words) (i : Nat) := mkfour kw[i]! kw[i+1]! kw[i+2]! kw[i+3]!
def baseKey (s : S) := s.vg.gpr .x2
def stackKey (s : S) := s.vg.sp - 48

def frame (s : S) := s.vg.sp - 16
def src (s : S) := s.vg.gpr .x0
def dst (s : S) := s.vg.gpr .x1

/-- `VG.Mem.Sep` unfolded, since VG defines it beside its execution proofs:
the two byte ranges, modulo 2⁶⁴, share no address. -/
def Apart (a : Addr) (n : Nat) (b : Addr) (k : Nat) : Prop :=
  ∀ x, (x - a).toNat < n → ¬ (x - b).toNat < k

structure KeyPre (a : Algorithm) (kw : Words) (s : S) : Prop where
  constants : Constants s
  aligned : (s.vg.syms consts).toNat % 128 = 0
  stack : s.vg.sp.toNat % 16 = 0
  writable : InRegions s.vg.wr (stackKey s) 48
  bits : s.vg.read .w .x1 = keyBits a
  read : InRegions (s.vg.rd ++ s.vg.wr) (src s) (4 * nk a)
  data : ∀ i, i + 4 ≤ nk a →
    s.vg.mem.read (src s + BitVec.ofNat 64 (4*i)) 16 = groupWords kw i
  write : InRegions s.vg.wr (baseKey s) 244
  inputSafe : Apart (src s) (4 * nk a) (stackKey s) 48
  inputKey : Apart (src s) (4 * nk a) (baseKey s) 244
  tablesSafe : Apart (s.vg.syms consts) 752 (stackKey s) 48
  tablesKey : Apart (s.vg.syms consts) 752 (baseKey s) 244
  keySafe : Apart (baseKey s) 244 (stackKey s) 48

structure BlockPre (dec : Bool) (alg : Algorithm) (ks : List Quad32) (s : S) : Prop where
  constants : Constants s
  aligned : (s.vg.syms consts).toNat % 128 = 0
  schedule : Schedule s (nr alg - 1) (expanded dec alg ks)
  stack : s.vg.sp.toNat % 16 = 0
  writable : InRegions s.vg.wr (frame s) 16
  read : InRegions (s.vg.rd ++ s.vg.wr) (src s) 16
  write : InRegions s.vg.wr (dst s) 16
  inputSafe : Apart (src s) 16 (frame s) 16
  outputSafe : Apart (dst s) 16 (frame s) 16
  tablesSafe : Apart (s.vg.syms consts) 752 (frame s) 16
  keySafe : Apart (s.vg.gpr .x2) 244 (frame s) 16

def blockCode (dec : Bool) := if dec then decrypt else encrypt

inductive Mode where
  | ctr | enc | dec
  deriving DecidableEq

def Mode.inverse (m : Mode) := decide (m = .dec)
def Mode.scale (m : Mode) := if m = .ctr then 1 else 16
def Mode.depth (m : Mode) := if m = .enc then 16 else 80
def bottom (m : Mode) (s : S) := s.vg.sp - BitVec.ofNat 64 m.depth

/-- All public information used by a loop, including the stack
pointer after saving the callee-saved registers. -/
structure Layout where
  mode : Mode
  alg : Algorithm
  n : Nat
  data : Addr
  key : Addr
  iv : Addr
  table : Addr
  sp : Addr

def Layout.ptr (l : Layout) (i : Nat) := rowAddr l.data i
def Layout.left (l : Layout) (i : Nat) := BitVec.ofNat 64 (l.mode.scale * (l.n-i))

structure Job extends Layout where
  ks : List Quad32
  start : S

namespace Job

def iv0 (j : Job) := j.start.vg.mem.read j.iv 16
def block (j : Job) (i : Nat) := j.start.vg.mem.read (j.ptr i) 16
def keys (j : Job) := expanded j.mode.inverse j.alg j.ks
def count (j : Job) := nr j.alg - 1

end Job

structure Valid (j : Job) : Prop where
  bound : 16*j.n < 2^64
  write : InRegions j.start.vg.wr j.data (16*j.n)
  safeKey : Apart j.key 244 j.data (16*j.n)
  safeTable : Apart j.table 752 j.data (16*j.n)
  aligned : j.table.toNat % 128 = 0
  table : InRegions (j.start.vg.rd ++ j.start.vg.wr) j.table 752
  row : ∀ i < 47, j.start.vg.mem.read (rowAddr j.table i) 16 = rows[i]!
  key : InRegions (j.start.vg.rd ++ j.start.vg.wr) j.key 244
  rounds : j.start.vg.mem.read (j.key+240) 4 = BitVec.ofNat 32 j.count
  word : ∀ i ≤ nr j.alg, j.start.vg.mem.read (rowAddr j.key i) 16 = j.keys i

structure ModePre (j : Job) : Prop extends Valid j where
  pos : 0 < j.n
  src : j.start.vg.gpr .x0 = j.data
  dst : j.start.vg.gpr .x1 = j.data
  len : j.start.vg.gpr .x2 = j.left 0
  schedule : j.start.vg.gpr .x3 = j.key
  iv : j.start.vg.gpr .x4 = j.iv
  dir : j.mode ≠ .ctr → j.start.vg.read .w .x5 = (if j.mode = .enc then 1 else 0)
  syms : j.start.vg.syms consts = j.table
  sp : bottom j.mode j.start = j.sp
  stack : j.start.vg.sp.toNat % 16 = 0
  writable : InRegions j.start.vg.wr j.sp j.mode.depth
  read : InRegions (j.start.vg.rd ++ j.start.vg.wr) j.iv 16
  update : j.mode ≠ .ctr → InRegions j.start.vg.wr j.iv 16
  ivSafe : Apart j.iv 16 j.data (16*j.n)
  ivKey : j.mode ≠ .ctr → Apart j.iv 16 j.key 244
  ivTable : j.mode ≠ .ctr → Apart j.iv 16 j.table 752
  dataStack : Apart j.data (16*j.n) j.sp j.mode.depth
  ivStack : Apart j.iv 16 j.sp j.mode.depth
  keyStack : Apart j.key 244 j.sp j.mode.depth
  tableStack : Apart j.table 752 j.sp j.mode.depth

def modeCode (m : Mode) := if m = .ctr then ctr else cbc

def EmptyPre (m : Mode) (s : S) : Prop :=
  s.vg.gpr .x2 = 0 ∧ (m = .ctr → s.vg.sp.toNat % 16 = 0 ∧ InRegions s.vg.wr (bottom .ctr s) 80)

end rind.aarch64.vpaes
