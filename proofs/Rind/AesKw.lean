module
public import Rind.Exec.AesKw
public import Rind.AesModes
public import Rind.Bytes
meta import Rind.Exec.AesKw
@[expose] public section
open Aeneas Aeneas.Std

/-!
# SP 800-38F's AES key wrap, KW and KWP, on bytes

The wrapping function W and its inverse, as SP 800-38F's algorithms 1 and 2
state them in RFC 3394's index form (section 2.2.1 and 2.2.2): `6n` steps
over the `n` 64-bit semiblocks, step `t = nj + i` ciphering `A | R[i]` and
XORing `t`, big-endian, into the new `A`. KW (algorithms 3 and 4) wraps under
the default ICV1 `A6A6A6A6A6A6A6A6`, and KWP (algorithms 5 and 6, RFC 5649)
under ICV2 `A65959A6` and the plaintext's length, padding it with zeros to a
whole number of semiblocks and ciphering a single padded semiblock with AES
itself. `Rind.CryptolAesKwEq` proves AES-256's equal to cryptol-specs'.
Nothing here is a target's: `Rind.X86_64.AesKw` proves rind's
`key_wrap::AesKek` against it, and `admin/prove` copies that proof to the
other targets.
-/

namespace rind.vale

-- RFC 3394's section 4.1 and 4.6, and RFC 5649's section 6.
private def hex (s : String) : List (BitVec 8) :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List (BitVec 8)
    | a :: b :: rest => BitVec.ofNat 8 (16 * d a + d b) :: go rest
    | _ => []
  go s.toList

#guard kwAE .AES_128 (hex "000102030405060708090a0b0c0d0e0f") (hex "00112233445566778899aabbccddeeff") ==
  hex "1fa68b0a8112b447aef34bd8fb5a7b829d3e862371d2cfe5"
#guard kwAD .AES_128 (hex "000102030405060708090a0b0c0d0e0f")
  (hex "1fa68b0a8112b447aef34bd8fb5a7b829d3e862371d2cfe5") == some (hex "00112233445566778899aabbccddeeff")
#guard kwAD .AES_128 (hex "000102030405060708090a0b0c0d0e0f")
  (hex "1fa68b0a8112b447aef34bd8fb5a7b829d3e862371d2cfe4") == none
#guard kwAE .AES_256 (hex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f")
  (hex "00112233445566778899aabbccddeeff000102030405060708090a0b0c0d0e0f") ==
  hex "28c9f404c4b810f4cbccb35cfb87f8263f5786e2d80ed326cbc7f0e71a99f43bfb988b9b7a02dd21"
#guard kwpAE .AES_192 (hex "5840df6e29b02af1ab493b705bf16ea1ae8338f4dcc176a8")
  (hex "c37b7e6492584340bed12207808941155068f738") ==
  hex "138bdeaa9b8fa7fc61f97742e72248ee5ae6ae5360d1ae6a5f54f373fa543b6a"
#guard kwpAD .AES_192 (hex "5840df6e29b02af1ab493b705bf16ea1ae8338f4dcc176a8")
  (hex "138bdeaa9b8fa7fc61f97742e72248ee5ae6ae5360d1ae6a5f54f373fa543b6a") ==
  some (hex "c37b7e6492584340bed12207808941155068f738")
#guard kwpAE .AES_192 (hex "5840df6e29b02af1ab493b705bf16ea1ae8338f4dcc176a8") (hex "466f7250617369") ==
  hex "afbeb0f07dfbf5419200f2ccb50bb24f"
#guard kwpAD .AES_192 (hex "5840df6e29b02af1ab493b705bf16ea1ae8338f4dcc176a8")
  (hex "afbeb0f07dfbf5419200f2ccb50bb24f") == some (hex "466f7250617369")
#guard kwpAD .AES_192 (hex "5840df6e29b02af1ab493b705bf16ea1ae8338f4dcc176a8")
  (hex "afbeb0f07dfbf5419200f2ccb50bb24e") == none

/-! ## Bytes as Rust's integer conversions write them, for `Rind.X86_64.AesKw` -/

theorem toLEBytes_cast {w w' : Nat} (h : w = w') (x : BitVec w) :
    (x.cast h).toLEBytes = x.toLEBytes := by
  subst h; rfl

theorem toLEBytes_fromLEBytes (l : List (BitVec 8)) : (BitVec.fromLEBytes l).toLEBytes = l := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ h1 hj (by omega),
    BitVec.fromLEBytes_getElem _ _ (by omega)]
  have h8 : (8 * i + j) / 8 = i := by omega
  have h8' : (8 * i + j) % 8 = j := by omega
  simp only [h8, h8', Byte.testBit, BitVec.getElem_eq_testBit_toNat]

theorem toLEBytes_xor {w : Nat} (x y : BitVec w) :
    (x ^^^ y).toLEBytes = xorBytes x.toLEBytes y.toLEBytes := by
  apply List.ext_getElem (by simp [xorBytes])
  intro i h1 h2
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [xorBytes, List.getElem_zipWith, BitVec.getElem_xor]
  have hi : i < x.toLEBytes.length := by simp at h1 ⊢; omega
  have hi' : i < y.toLEBytes.length := by simp at h1 ⊢; omega
  by_cases hw : 8 * i + j < w
  · rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ h1 hj hw, BitVec.getElem_toLEBytes_eq_getElem _ _ _ hi hj hw,
      BitVec.getElem_toLEBytes_eq_getElem _ _ _ hi' hj hw, BitVec.getElem_xor]
  · rw [BitVec.getElem_toLEBytes_eq_false _ _ _ h1 hj (by omega), BitVec.getElem_toLEBytes_eq_false _ _ _ hi hj (by omega),
      BitVec.getElem_toLEBytes_eq_false _ _ _ hi' hj (by omega)]
    rfl

theorem be128_drop (n k : Nat) :
    (be128 n).drop k = (List.range (16 - k)).map fun i => BitVec.ofNat 8 (n / 256 ^ (15 - k - i)) := by
  apply List.ext_getElem (by simp [be128])
  intro i h1 h2
  simp only [be128, List.getElem_drop, List.getElem_map, List.getElem_range, Nat.sub_add_eq]

theorem toBEBytes_64 (x : BitVec 64) : x.toBEBytes = be64 x.toNat := by
  rw [rind.spec.toBEBytes_eq 8 rfl, be64, be128_drop]

theorem toBEBytes_32 (x : BitVec 32) : x.toBEBytes = be32 x.toNat := by
  rw [rind.spec.toBEBytes_eq 4 rfl, be32, be128_drop]

theorem ofBe_foldl (l : List (BitVec 8)) (acc : Nat) :
    l.foldl (fun a b => 256 * a + b.toNat) acc =
      acc * 256 ^ l.length + Nat.ofDigits 256 (l.reverse.map (·.toNat)) := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.map_append, Nat.ofDigits_append]
    simp only [List.length_cons, List.length_map, List.length_reverse, List.map_cons, List.map_nil,
      Nat.ofDigits_singleton, pow_succ]
    ring

theorem toNat_fromBEBytes (l : List (BitVec 8)) : (BitVec.fromBEBytes l).toNat = ofBe l := by
  rw [BitVec.fromBEBytes, BitVec.toNat_cast, rind.spec.toNat_fromLEBytes, ofBe, ofBe_foldl]
  simp

end rind.vale
