module
public import Rind.Mcu.Poly1305Radix
@[expose] public section

namespace rind.mcu.poly

/-- Four little-endian words, split exactly at bit positions 26, 52, 78 and 104. -/
def digits (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  (a &&& 0x3ffffff, ((a >>> 26) ||| (b <<< 6)) &&& 0x3ffffff,
    ((b >>> 20) ||| (c <<< 12)) &&& 0x3ffffff, ((c >>> 14) ||| (d <<< 18)) &&& 0x3ffffff, d >>> 8)

/-- `limbs` neither loses nor duplicates a bit. The high digit leaves room for the one bit. -/
theorem unpack (a b c d : BitVec 32) :
    let (v,w,x,y,z) := digits a b c d
    v < 67108864 ∧ w < 67108864 ∧ x < 67108864 ∧ y < 67108864 ∧ z < 16777216 ∧
      z.setWidth 24 ++ y.setWidth 26 ++ x.setWidth 26 ++ w.setWidth 26 ++ v.setWidth 26 =
        d ++ c ++ b ++ a := by
  dsimp only [digits]
  bv_decide

/-- Applying the key masks to the five digits is the RFC 8439 clamp. -/
theorem clamp (a b c d : BitVec 32) :
    let (v,w,x,y,z) := digits a b c d
    (z &&& 0x00fffff).setWidth 24 ++ (y &&& 0x3f03fff).setWidth 26 ++
      (x &&& 0x3ffc0ff).setWidth 26 ++ (w &&& 0x3ffff03).setWidth 26 ++
      (v &&& 0x3ffffff).setWidth 26 = (d ++ c ++ b ++ a) &&& 0x0ffffffc0ffffffc0ffffffc0fffffff := by
  dsimp only [digits]
  bv_decide

/-- One Xtensa word addition with the carry out for the next word. -/
theorem add_halves (w s c : BitVec 32) (hc : c ≤ 1) :
    let lo := (w &&& 0xffff) + (s &&& 0xffff) + c
    let hi := (w >>> 16) + (s >>> 16) + (lo >>> 16)
    let sum := (w.setWidth 64 + s.setWidth 64 + c.setWidth 64)
    hi >>> 16 ≤ 1 ∧ ((hi >>> 16) ++ ((lo &&& (0xffff : BitVec 32)) ||| (hi <<< 16))) = sum := by
  bv_decide

/-- The four words selected by the mask in `tag`, starting with the low word. -/
def packed (a b c d e : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
    let g0 := a + 5
    let g1 := b + (g0 >>> 26)
    let g2 := c + (g1 >>> 26)
    let g3 := d + (g2 >>> 26)
    let g4 := e + (g3 >>> 26) - 67108864
    let m := (g4 >>> 31) - 1
    let pick := fun (h g : BitVec 32) => (h &&& ~~~m) ||| (g &&& m)
    let v := pick a (g0 &&& 0x3ffffff)
    let w := pick b (g1 &&& 0x3ffffff)
    let x := pick c (g2 &&& 0x3ffffff)
    let y := pick d (g3 &&& 0x3ffffff)
    let z := pick e g4
    (v ||| (w <<< 26), (w >>> 6) ||| (x <<< 20), (x >>> 12) ||| (y <<< 14), (y >>> 18) ||| (z <<< 8))

set_option maxRecDepth 8192 in
/-- The mask from the sign of the subtraction selects the canonical
representative. Repacking drops precisely its two high bits. -/
theorem select_pack (a b c d e : BitVec 32) (ha : a < 67108864) (hb : b < 67108864)
    (hc : c < 67108864) (hd : d < 67108864) (he : e < 67108864) :
    let (u,v,w,x) := packed a b c d e
    let h := e.setWidth 26 ++ d.setWidth 26 ++ c.setWidth 26 ++ b.setWidth 26 ++ a.setWidth 26
    let p : BitVec 130 := 0x3fffffffffffffffffffffffffffffffb
    x ++ w ++ v ++ u = (if h < p then h else h - p).setWidth 128 := by
  dsimp only [packed]
  bv_decide

end rind.mcu.poly
