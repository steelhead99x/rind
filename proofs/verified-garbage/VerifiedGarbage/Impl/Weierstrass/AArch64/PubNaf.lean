module

public import VerifiedGarbage.Impl.Weierstrass.AArch64.Naf
public import VerifiedGarbage.Impl.Weierstrass.AArch64.TCombJ
public import VerifiedGarbage.Impl.Weierstrass.CoZ
public import VerifiedGarbage.Impl.Weierstrass.CachedJac

/-!
# Public width-five NAF multiplication of any word count

`[k]P` for a public scalar `k` of `n` words, in Jacobian coordinates, for
fields whose products may be calls (`Mont.callOf`): the signed digits of `k`
(width five, `64 n + 1` bytes, `prep`), a table of the eight odd multiples
`[1]P, [3]P, …, [15]P` (`table`), and one doubling per digit, adding the
table's entry for each nonzero digit (`digitR`). The table holds no operand
of a product: `2P` is kept in `E` while the table is built, and an entry is
copied to `E` before it is added, so the table may lie above the products'
offsets. The table is built by co-Z arithmetic, for a `P` whose `z` is one,
and each entry's `Z²` and `Z³` are kept after it (`cache`), so that an
addition of an entry does not compute them (`addC`).
Every branch and address depends
on the digits of `k` and on the points, so only on public values.
-/

@[expose] public section

namespace VG.Impl.Weierstrass.AArch64.PubNaf
open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Impl.Weierstrass
open Jacobian

/-! ## The recoding -/

/-- The registers of the scalar's `n` words (`low`) and its top word (`top`),
then of the constants `2^5 - 1`, `2^4`, `0` and `1` (`cst`), for `n ≤ 9`. -/
def regs : List Reg := [.x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x21, .x22, .x23]

def low (n : Nat) : List Reg := regs.take n
def top (n : Nat) : Reg := regs.getD n .x15
def limbs (n : Nat) : List Reg := low n ++ [top n]
def cst (n i : Nat) : Reg := regs.getD (n + 1 + i) .x15

/-- The scalar's words from `[x0 + src]`, a top word of zero, the constants,
`x19 = 64 n + 1` digits and `x20` at the digits. -/
def prepInit (K : WinCfg) (src : Nat) : List Instr :=
  loads (low K.M.n) src ++
  [.movz .x (top K.M.n) 0 0, .movz .x (cst K.M.n 0) 31 0, .movz .x (cst K.M.n 1) 16 0,
   .movz .x (cst K.M.n 2) 0 0, .movz .x (cst K.M.n 3) 1 0,
   .movz .x .x19 (BitVec.ofNat 16 (64 * K.M.n + 1)) 0, .addImm .x .x20 .x0 K.bits]

/-- `x2` = the digit: for an odd scalar its five low bits as a signed residue
(`-15 … 15`), else zero. -/
def chooseDigit (n : Nat) : Prog isa :=
  .seq (.block [.logic .and .x .x1 .x5 (cst n 3)]) <|
    .ite (.nonzero .x .x1)
      (.block [.logic .and .x .x2 .x5 (cst n 0), .logic .and .x .x3 .x2 (cst n 1),
        .lsl .x .x3 .x3 1, .sub .x .x2 .x2 .x3])
      (.block [.movz .x .x2 0 0])

/-- A right shift of `rs` by one bit. -/
def shrChain : List Reg → List Instr
  | [] => []
  | [r] => [.lsr .x r r 1]
  | r :: r' :: rs => .extr .x r r' r 1 :: shrChain (r' :: rs)

/-- The scalar less the digit (`x2`, sign-extended by `x3`), shifted right
by one bit. -/
def subtractShift (n : Nat) : List Instr :=
  [.lsr .x .x3 .x2 63, .sub .x .x3 (cst n 2) .x3, .subs .x .x5 .x5 .x2] ++
    ((limbs n).drop 1).map (fun r => .sbcs .x r r .x3) ++ shrChain (limbs n)

def prepStep (n : Nat) : Prog isa :=
  .seq (chooseDigit n) (.block (([.strb .x2 .x20 0, .addImm .x .x20 .x20 1] : List Instr) ++
    subtractShift n ++ [decCounter]))

/-- The `64 n + 1` signed digits of the scalar at `src`, as bytes from `K.bits`. -/
def prep (K : WinCfg) (src : Nat) : Prog isa :=
  .seq (.block (prepInit K src)) (.loop (prepStep K.M.n) (.nonzero .x .x19))

/-! ## The table -/

/-- The bytes of an entry. -/
def stride (K : WinCfg) : Nat := 24 * K.M.n

/-- `R` into the entry at `x0 + x20 + K.tbl`. -/
def store (K : WinCfg) : List Instr :=
  (List.range (3 * K.M.n)).flatMap fun i => [ld .x4 (K.R.x + 8 * i), .str .x .x4 .x20 (K.tbl + 8 * i)]

/-- ZADDU's slots (`CoZ`): the addend in `E`, the temporaries, the sum in
`R`, two unused slots and `P`, whose `z` is one. -/
def coZσ (K : WinCfg) (i : Nat) : Nat :=
  [K.E.x, K.E.y, K.S.t0, K.S.t1, K.S.t2, K.S.t3, K.S.t4, K.S.t5, K.R.x, K.R.y, K.R.z,
    K.D.x, K.D.y, K.P.x, K.P.y, K.P.z].getD i K.P.x

/-- DBLU's slots: `2P` into `E` (`x`, `y`), `P` at the same `Z` into `R`, as
ZADDU takes them. -/
def dbluσ (K : WinCfg) (i : Nat) : Nat :=
  [K.S.t4, K.S.t5, K.S.t0, K.S.t1, K.R.y, K.R.x, K.S.t2, K.S.t3, K.E.x, K.E.y, K.R.z,
    K.D.x, K.D.y, K.P.x, K.P.y, K.P.z].getD i K.P.x

def dbluOps (K : WinCfg) : List FOp := CoZ.dblu.map (CoZ.rename (dbluσ K))
def zadduOps (K : WinCfg) : List FOp := CoZ.zaddu.map (CoZ.rename (coZσ K))

/-- Entry `a`'s `Z²` and `Z³`, after the table. -/
def cacheAt (K : WinCfg) (a : Nat) : Nat := K.tbl + 8 * stride K + 16 * K.M.n * (a - 1)

/-- Entry `a = 9 - x19`'s `z` to `t2`, which products may read. -/
def cacheLoad (K : WinCfg) : List Instr :=
  ([.movz .x .x2 8 0, .sub .x .x2 .x2 .x19, .movz .x .x17 (BitVec.ofNat 16 (stride K)) 0,
    .mul .x .x2 .x2 .x17, .add .x .x16 .x0 .x2] : List Instr) ++
  ((List.range K.M.n).flatMap fun i => [.ldr .x .x4 .x16 (K.tbl + 16 * K.M.n + 8 * i), st .x4 (K.S.t2 + 8 * i)])

/-- `t0` and `t1` into the cache at `x20`, and the next entry. -/
def cacheStore (K : WinCfg) : List Instr :=
  ((List.range K.M.n).flatMap fun i => [ld .x4 (K.S.t0 + 8 * i), .str .x .x4 .x20 (cacheAt K 1 + 8 * i)]) ++
  (((List.range K.M.n).flatMap fun i =>
    [ld .x4 (K.S.t1 + 8 * i), .str .x .x4 .x20 (cacheAt K 1 + 8 * K.M.n + 8 * i)]) ++
  [.addImm .x .x20 .x20 (16 * K.M.n), decCounter])

/-- Entry `a = 9 - x19`'s `Z²` and `Z³` into the cache, whose entry `a` is at `x20`, through `t2`
(its `z`), `t0` and `t1`. -/
def cacheStep (K : WinCfg) : Prog isa :=
  .seq (.block (cacheLoad K)) <|
  .seq (fprogB K.M [.mul K.S.t0 K.S.t2 K.S.t2, .mul K.S.t1 K.S.t2 K.S.t0]) <| .block (cacheStore K)

/-- The cache of the eight entries. -/
def cache (K : WinCfg) : Prog isa :=
  .seq (.block [.addImm .x .x20 .x0 0, .movz .x .x19 8 0]) (.loop (cacheStep K) (.nonzero .x .x19))

/-- Entry `x2` (`1 … 8`, of `[2 x2 - 1]P`), into `E`, and first its `Z²` and
`Z³` into `R.y` and `R.z`, which the addition writes only after reading them. -/
def entry (K : WinCfg) : List Instr :=
  [.subImm .x .x2 .x2 1, .movz .x .x17 (BitVec.ofNat 16 (16 * K.M.n)) 0, .mul .x .x17 .x2 .x17,
   .add .x .x16 .x0 .x17] ++
  ((List.range (2 * K.M.n)).flatMap fun i => [.ldr .x .x4 .x16 (cacheAt K 1 + 8 * i), st .x4 (K.R.y + 8 * i)]) ++
  [.movz .x .x17 (BitVec.ofNat 16 (stride K)) 0, .mul .x .x2 .x2 .x17, .add .x .x16 .x0 .x2] ++
  ((List.range (3 * K.M.n)).flatMap fun i => [.ldr .x .x4 .x16 (K.tbl + 8 * i), st .x4 (K.E.x + 8 * i)])

/-- The entry of the digit `x2`'s magnitude, negated for a negative digit. -/
def signedEntry (K : WinCfg) : Prog isa :=
  .seq (.block (Naf.digitIndex ++ entry K)) <|
    .seq (.block (Naf.signRead K)) <|
      .ite (.nonzero .x .x3) (.block (Mont.AArch64.sub K.M K.E.y K.zero K.E.y)) (.block [])

/-- `o = p + q`, as `jacAdd`, with `q`'s `Z²` and `Z³` in `o.y` and `o.z`; `o = 2p` by `p` copied
to `o`, and `dbl`, which doubles `o` in place. -/
def addC (K : WinCfg) (dbl : Prog isa) (p q o : Pt) : Prog isa :=
  .seq (.block (zeroMask K.M.n p.z)) <|
  .ite (.nonzero .x .x2) (.block (copyPt K.M.n o q)) <|
  .seq (.block (zeroMask K.M.n q.z)) <|
  .ite (.nonzero .x .x2) (.block (copyPt K.M.n o p)) <|
  .seq (fprogB K.M (CachedJac.headAt K.S p q o.y o.z)) <|
  .seq (.block (zeroMask K.M.n K.S.t3)) <|
  .ite (.nonzero .x .x2)
    (.seq (.block (zeroMask K.M.n K.S.t5)) <|
      .ite (.nonzero .x .x2) (.seq (.block (copyPt K.M.n o p)) dbl) (.block (infinity K o)))
    (fprogB K.M (jacTail K.S p q o))

/-- `R = R + [d]P` for the digit `d` at `x19`, through `D`; `dbl` is `R = 2R`. -/
def digitR (K : WinCfg) (dbl : Prog isa) : Prog isa :=
  .seq (.block (Naf.digitRead K)) <|
    .ite (.nonzero .x .x2)
      (.seq (.block (copyPt K.M.n K.D K.R)) (.seq (signedEntry K) (addC K dbl K.D K.E K.R)))
      (.block [])

/-- `R` to projective coordinates, through `E`: `(XZ : Y : Z³)`, and
`(0 : 1 : 0)` for the point at infinity. -/
def finish (K : WinCfg) : Prog isa :=
  .seq (.block (copyPt K.M.n K.E K.R)) <|
    .seq (fprogB K.M (fromJ K.S K.E (WinCfg.zeroPt K) K.R)) (.block (WinCfg.ySel K))

end VG.Impl.Weierstrass.AArch64.PubNaf
