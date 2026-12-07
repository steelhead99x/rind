module
public import Aeneas
public import Rind.Vale
public import Rind.AesInverse
public import Rind.Lanes
public import Rind.HashSpec
@[expose] public section
set_option linter.style.nameCheck false
open Aeneas Aeneas.Std Result

/-!
# aarch64's 128-bit vectors and the NEON intrinsics rind's AES, point select, and ChaCha20 call

`core::arch` implements each intrinsic with an LLVM builtin, which Aeneas
cannot translate, so these model them by hand, each as the Arm Architecture
Reference Manual defines its instruction, and as `core::arch` passes its
immediate: masked to the bits the instruction reads. Each vector type is its
128 bits, lane 0 lowest, as a little-endian load lays out its bytes, so a
reinterpretation between them changes nothing.

`AESE` and `AESMC` run FIPS 197's rounds, `Rind.Vale`'s `subBytes`,
`shiftRows`, and opaque `mixColumns`, the functions Vale's AES spec assumes,
and `AESD` and `AESIMC` their inverses in `Rind.AesInverse`, on the state laid
out as x86_64's AES instructions take it. That these models
are what the CPU computes is trusted, as an instruction model is for
s2n-bignum's and Vale's own proofs, and `admin/neon-vectors.rs` tests them on
an aarch64 CPU.
-/

/-- `uint8x16_t`: 128 bits, byte lane 0 lowest. -/
@[reducible] def core.core_arch.arm_shared.neon.uint8x16_t : Type := BitVec 128

/-- `uint32x4_t`: 128 bits, word lane 0 lowest. -/
@[reducible] def core.core_arch.arm_shared.neon.uint32x4_t : Type := BitVec 128

/-- `uint64x2_t`: 128 bits, doubleword lane 0 lowest. -/
@[reducible] def core.core_arch.arm_shared.neon.uint64x2_t : Type := BitVec 128

open rind.simd rind.vale

/-- `uint8x16_t`'s `Clone`. -/
def core.core_arch.arm_shared.neon.uint8x16_t.Insts.CoreCloneClone.clone
    (x : core.core_arch.arm_shared.neon.uint8x16_t) : Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok x

/-- `uint64x2_t`'s `Clone`. -/
def core.core_arch.arm_shared.neon.uint64x2_t.Insts.CoreCloneClone.clone
    (x : core.core_arch.arm_shared.neon.uint64x2_t) : Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok x

/-- `vdupq_n_u8`, `DUP`: `a` in each byte lane. -/
def core.core_arch.arm_shared.neon.generated.vdupq_n_u8 (a : Std.U8) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (ofBytes fun _ => a.bv)

/-- `vdupq_n_u32`, `DUP`: `a` in each word lane. -/
def core.core_arch.arm_shared.neon.generated.vdupq_n_u32 (a : Std.U32) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun _ => a.bv)

/-- `vdupq_laneq_u32::<LANE>`, `DUP` (element): word lane `LANE` of `a` in each
word lane, of the two bits of `LANE` the instruction reads. -/
def core.core_arch.arm_shared.neon.generated.vdupq_laneq_u32 (LANE : Std.I32)
    (a : core.core_arch.arm_shared.neon.uint32x4_t) : Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun _ => lane32 a (LANE.bv.toNat % 4))

/-- `veorq_u8`, `EOR`. -/
def core.core_arch.arm_shared.neon.generated.veorq_u8 (a b : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (a ^^^ b)

/-- `vsetq_lane_u32::<LANE>`, `INS` (general): `v` with word lane `LANE` set
to `a`, of the two bits of `LANE` the instruction reads. -/
def core.core_arch.arm_shared.neon.generated.vsetq_lane_u32 (LANE : Std.I32) (a : Std.U32)
    (v : core.core_arch.arm_shared.neon.uint32x4_t) : Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun i => if i = LANE.bv.toNat % 4 then a.bv else lane32 v i)

/-- `vextq_u8::<N>`, `EXT`: the 16 bytes from byte `N` of `b`:`a`, `a` lowest,
of the four bits of `N` the instruction reads. -/
def core.core_arch.arm_shared.neon.generated.vextq_u8 (N : Std.I32)
    (a b : core.core_arch.arm_shared.neon.uint8x16_t) : Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (((b ++ a) >>> (8 * (N.bv.toNat % 16))).setWidth 128)

/-- `vqtbl1q_u8`, `TBL` of one register: byte `i` is the byte of `t` that byte
`i` of `idx` selects, or zero if it is past 15. -/
def core.core_arch.aarch64.neon.generated.vqtbl1q_u8 (t idx : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (ofBytes fun i => if (byte idx i).toNat < 16 then byte t (byte idx i).toNat else 0)

/-- `vzip1q_u64`, `ZIP1`: the low doublewords of `a` then `b`, `a`'s lowest. -/
def core.core_arch.aarch64.neon.generated.vzip1q_u64 (a b : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok (lane64 b 0 ++ lane64 a 0)

/-- `vaeseq_u8`, `AESE`: the round key XORed, then `SubBytes` and `ShiftRows`. -/
def core.core_arch.arm_shared.neon.generated.vaeseq_u8 (data key : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (shiftRows (subBytes (data ^^^ key)))

/-- `vaesmcq_u8`, `AESMC`: `MixColumns`. -/
def core.core_arch.arm_shared.neon.generated.vaesmcq_u8 (data : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (mixColumns data)

/-- `vaesdq_u8`, `AESD`: the round key XORed, then `InvShiftRows` and `InvSubBytes`. -/
def core.core_arch.arm_shared.neon.generated.vaesdq_u8 (data key : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (invSubBytes (invShiftRows (data ^^^ key)))

/-- `vaesimcq_u8`, `AESIMC`: `InvMixColumns`. -/
def core.core_arch.arm_shared.neon.generated.vaesimcq_u8 (data : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (invMixColumns data)

/-- `vreinterpretq_u8_p128`: the 128 bits, the least significant byte in lane 0. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_p128 (a : Std.U128) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok a.bv

/-- `vreinterpretq_p128_u8`: the 128 bits, lane 0 least significant. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_p128_u8
    (a : core.core_arch.arm_shared.neon.uint8x16_t) : Result Std.U128 :=
  ok ⟨a⟩

/-- `vreinterpretq_u32_u8`: the same bits. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8
    (a : core.core_arch.arm_shared.neon.uint8x16_t) : Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok a

/-- `vreinterpretq_u8_u32`: the same bits. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32
    (a : core.core_arch.arm_shared.neon.uint32x4_t) : Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok a

/-- `vreinterpretq_u64_u8`: the same bits. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u8
    (a : core.core_arch.arm_shared.neon.uint8x16_t) : Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok a

/-- `vreinterpretq_u8_u64`: the same bits. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u64
    (a : core.core_arch.arm_shared.neon.uint64x2_t) : Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok a

/-- `vceqq_u32`, `CMEQ`: each word lane all ones where the lanes are equal, and
zero where not. -/
def core.core_arch.arm_shared.neon.generated.vceqq_u32 (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun i => if lane32 a i = lane32 b i then BitVec.allOnes 32 else 0)

/-- `vaddq_u32`, `ADD`: each word lane's sum, wrapping. -/
def core.core_arch.arm_shared.neon.generated.vaddq_u32 (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun i => lane32 a i + lane32 b i)

/-- Reverse the four bytes in each word of a NEON register. -/
def rind.simd.rev32 (a : BitVec 128) : BitVec 128 :=
  ofBytes fun i => byte a (4 * (i / 4) + (3 - i % 4))

/-- `vrev32q_u8`, `REV32`: reverse the four bytes in each word. -/
def core.core_arch.arm_shared.neon.generated.vrev32q_u8
    (a : core.core_arch.arm_shared.neon.uint8x16_t) : Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (rev32 a)

namespace rind.aarch64.sha256_instr

open rind.spec rind.spec.sha256

/-- One iteration of Arm's SHA256hash pseudocode, with the message and
round constant already added together. -/
def round (s : List (BitVec 32)) (wk : BitVec 32) : List (BitVec 32) :=
  let t := s[7]! + bigSigma1 s[4]! + ch s[4]! s[5]! s[6]! + wk
  [t + (bigSigma0 s[0]! + maj s[0]! s[1]! s[2]!), s[0]!, s[1]!, s[2]!,
    s[3]! + t, s[4]!, s[5]!, s[6]!]

/-- Arm's SHA256hash pseudocode with both halves of its output retained. -/
def hash (abcd efgh wk : BitVec 128) : List (BitVec 32) :=
  let s := (List.range 4).map (lane32 abcd) ++ (List.range 4).map (lane32 efgh)
  ((List.range 4).map (lane32 wk)).foldl round s

/-- The partial sums from the SHA256SU0 pseudocode. -/
def su0 (a b : BitVec 128) : BitVec 128 :=
  ofLanes32 fun i => lane32 a i +
    smallSigma0 (if i = 3 then lane32 b 0 else lane32 a (i + 1))

/-- The SHA256SU1 pseudocode, whose last two outputs use the first two. -/
def su1 (a b c : BitVec 128) : BitVec 128 :=
  let w0 := lane32 a 0 + lane32 b 1 + smallSigma1 (lane32 c 2)
  let w1 := lane32 a 1 + lane32 b 2 + smallSigma1 (lane32 c 3)
  let w2 := lane32 a 2 + lane32 b 3 + smallSigma1 w0
  let w3 := lane32 a 3 + lane32 c 0 + smallSigma1 w1
  w3 ++ w2 ++ w1 ++ w0

end rind.aarch64.sha256_instr

/-- `vsha256hq_u32`, `SHA256H`: return the first half after four rounds. -/
def core.core_arch.arm_shared.neon.generated.vsha256hq_u32 (a b wk : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun i => (rind.aarch64.sha256_instr.hash a b wk)[i]!)

/-- `vsha256h2q_u32`, `SHA256H2`: return the second half, passed as the first operand. -/
def core.core_arch.arm_shared.neon.generated.vsha256h2q_u32 (b a wk : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun i => (rind.aarch64.sha256_instr.hash a b wk)[i + 4]!)

/-- `vsha256su0q_u32`, `SHA256SU0`: add σ0 of the next word to each of four words. -/
def core.core_arch.arm_shared.neon.generated.vsha256su0q_u32 (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (rind.aarch64.sha256_instr.su0 a b)

/-- `vsha256su1q_u32`, `SHA256SU1`: finish SU0's partial sums using the
words nine and fourteen positions ahead of its inputs. The last two words
depend on the first two outputs. -/
def core.core_arch.arm_shared.neon.generated.vsha256su1q_u32 (a b c : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (rind.aarch64.sha256_instr.su1 a b c)

/-- `vandq_u32`, `AND`. -/
def core.core_arch.arm_shared.neon.generated.vandq_u32 (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (a &&& b)

/-- `veorq_u32`, `EOR`. -/
def core.core_arch.arm_shared.neon.generated.veorq_u32 (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (a ^^^ b)

/-! ## The intrinsics rind's PMULL GHASH and one-pass AES-GCM call -/

/-- `int32x4_t`: 128 bits, word lane 0 lowest. -/
@[reducible] def core.core_arch.arm_shared.neon.int32x4_t : Type := BitVec 128

/-- `vextq_u64::<N>`, `EXT`: the two doublewords from doubleword `N` of
`b`:`a`, `a` lowest, of the bit of `N` the instruction reads. -/
def core.core_arch.arm_shared.neon.generated.vextq_u64 (N : Std.I32)
    (a b : core.core_arch.arm_shared.neon.uint64x2_t) : Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok (((b ++ a) >>> (64 * (N.bv.toNat % 2))).setWidth 128)

/-- `veorq_u64`, `EOR`. -/
def core.core_arch.arm_shared.neon.generated.veorq_u64 (a b : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok (a ^^^ b)

/-- `vandq_u64`, `AND`. -/
def core.core_arch.arm_shared.neon.generated.vandq_u64 (a b : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok (a &&& b)

/-- `vandq_u8`, `AND`. -/
def core.core_arch.arm_shared.neon.generated.vandq_u8 (a b : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (a &&& b)

/-- `vaddq_u64`, `ADD`: each doubleword lane's sum, wrapping. -/
def core.core_arch.arm_shared.neon.generated.vaddq_u64 (a b : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok ((lane64 a 1 + lane64 b 1) ++ (lane64 a 0 + lane64 b 0))

/-- `vgetq_lane_u64::<LANE>`, `UMOV`: doubleword lane `LANE` of `v`, of the
bit of `LANE` the instruction reads. -/
def core.core_arch.arm_shared.neon.generated.vgetq_lane_u64 (LANE : Std.I32)
    (v : core.core_arch.arm_shared.neon.uint64x2_t) : Result Std.U64 :=
  ok ⟨lane64 v (LANE.bv.toNat % 2)⟩

/-- `vdupq_n_u64`, `DUP`: `a` in each doubleword lane. -/
def core.core_arch.arm_shared.neon.generated.vdupq_n_u64 (a : Std.U64) :
    Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok (a.bv ++ a.bv)

/-- `vmull_p64`, `PMULL`: the carry-less product of two doublewords. -/
def core.core_arch.aarch64.neon.generated.vmull_p64 (a b : Std.U64) : Result Std.U128 :=
  ok ⟨clmul a.bv b.bv⟩

/-- `vrev64q_u8`, `REV64`: the bytes of each doubleword lane reversed. -/
def core.core_arch.arm_shared.neon.generated.vrev64q_u8 (a : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t :=
  ok (ofBytes fun i => byte a (8 * (i / 8) + (7 - i % 8)))

/-- `vreinterpretq_s32_u64`: the same bits. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_s32_u64
    (a : core.core_arch.arm_shared.neon.uint64x2_t) : Result core.core_arch.arm_shared.neon.int32x4_t :=
  ok a

/-- `vreinterpretq_u64_s32`: the same bits. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_s32
    (a : core.core_arch.arm_shared.neon.int32x4_t) : Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok a

/-- `vgetq_lane_s32::<LANE>`, `MOV`: word lane `LANE` of `v`, of the two bits
of `LANE` the instruction reads. -/
def core.core_arch.arm_shared.neon.generated.vgetq_lane_s32 (LANE : Std.I32)
    (v : core.core_arch.arm_shared.neon.int32x4_t) : Result Std.I32 :=
  ok ⟨lane32 v (LANE.bv.toNat % 4)⟩

/-- `vsetq_lane_s32::<LANE>`, `INS` (general): `v` with word lane `LANE` set
to `a`, of the two bits of `LANE` the instruction reads. -/
def core.core_arch.arm_shared.neon.generated.vsetq_lane_s32 (LANE : Std.I32) (a : Std.I32)
    (v : core.core_arch.arm_shared.neon.int32x4_t) : Result core.core_arch.arm_shared.neon.int32x4_t :=
  ok (ofLanes32 fun i => if i = LANE.bv.toNat % 4 then a.bv else lane32 v i)

/-- `vshrq_n_s32::<N>`, `SSHR`: each word lane shifted right by `N`, from 1
to 32, filling with its sign; `core::arch` shifts by 31 for 32, which fills
the same. -/
def core.core_arch.arm_shared.neon.generated.vshrq_n_s32 (N : Std.I32)
    (a : core.core_arch.arm_shared.neon.int32x4_t) : Result core.core_arch.arm_shared.neon.int32x4_t :=
  ok (ofLanes32 fun i => (lane32 a i).sshiftRight (min N.bv.toNat 31))

/-! ## The intrinsics rind's NEON ChaCha20 calls -/

/-- `uint16x8_t`: 128 bits, halfword lane 0 lowest. -/
@[reducible] def core.core_arch.arm_shared.neon.uint16x8_t : Type := BitVec 128

/-- `vorrq_u32`, `ORR`. -/
def core.core_arch.arm_shared.neon.generated.vorrq_u32 (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (a ||| b)

/-- `vshlq_n_u32::<N>`, `SHL`: each word lane shifted left by `N`, of the five
bits of `N` the instruction reads. -/
def core.core_arch.arm_shared.neon.generated.vshlq_n_u32 (N : Std.I32)
    (a : core.core_arch.arm_shared.neon.uint32x4_t) : Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun i => lane32 a i <<< (N.bv.toNat % 32))

/-- `vshrq_n_u32::<N>`, `USHR`: each word lane shifted right by `N`, from 1
to 32, filling with zeros; `core::arch` returns zero for 32, as the
instruction does. -/
def core.core_arch.arm_shared.neon.generated.vshrq_n_u32 (N : Std.I32)
    (a : core.core_arch.arm_shared.neon.uint32x4_t) : Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun i => lane32 a i >>> N.bv.toNat)

/-- `vrev32q_u16`, `REV32` of halfwords: the two halfwords of each word lane
swapped. -/
def core.core_arch.arm_shared.neon.generated.vrev32q_u16 (a : core.core_arch.arm_shared.neon.uint16x8_t) :
    Result core.core_arch.arm_shared.neon.uint16x8_t :=
  ok (ofLanes16 fun i => lane16 a (2 * (i / 2) + (1 - i % 2)))

/-- `vzip1q_u32`, `ZIP1`: the low two word lanes of `a` and `b`, interleaved,
`a`'s lowest. -/
def core.core_arch.aarch64.neon.generated.vzip1q_u32 (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun i => lane32 (if i % 2 = 0 then a else b) (i / 2))

/-- `vzip2q_u32`, `ZIP2`: the high two word lanes of `a` and `b`,
interleaved, `a`'s lowest. -/
def core.core_arch.aarch64.neon.generated.vzip2q_u32 (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok (ofLanes32 fun i => lane32 (if i % 2 = 0 then a else b) (2 + i / 2))

/-- `vzip2q_u64`, `ZIP2`: the high doublewords of `a` then `b`, `a`'s lowest. -/
def core.core_arch.aarch64.neon.generated.vzip2q_u64 (a b : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok (lane64 b 1 ++ lane64 a 1)

/-- `vreinterpretq_u16_u32`: the same bits. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u16_u32
    (a : core.core_arch.arm_shared.neon.uint32x4_t) : Result core.core_arch.arm_shared.neon.uint16x8_t :=
  ok a

/-- `vreinterpretq_u32_u16`: the same bits. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u16
    (a : core.core_arch.arm_shared.neon.uint16x8_t) : Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok a

/-- `vreinterpretq_u64_u32`: the same bits. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u32
    (a : core.core_arch.arm_shared.neon.uint32x4_t) : Result core.core_arch.arm_shared.neon.uint64x2_t :=
  ok a

/-- `vreinterpretq_u32_u64`: the same bits. -/
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u64
    (a : core.core_arch.arm_shared.neon.uint64x2_t) : Result core.core_arch.arm_shared.neon.uint32x4_t :=
  ok a
