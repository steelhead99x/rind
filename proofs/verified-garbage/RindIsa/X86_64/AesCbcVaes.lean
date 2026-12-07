module
public import RindIsa.X86_64
@[expose] public section

/-!
# AES-CBC decryption on VAES from the equivalent inverse cipher's schedule

rind's naked function `low::x86_64::aes_cbc::aes_cbc_decrypt_vaes`, in rind's
model of x86_64: `(schedule = rdi, rounds = rsi, iv = rdx, data = rcx, n =
r8, scratch = r9)`, `aesSig`'s arguments, whose contract
`Rind.Spec.Cbc.aesDecryptInvContract` (`RindIsa/Spec/Cbc.lean`) states. It
decrypts the `n` blocks at `data` in place in CBC mode from the chaining value
at `iv`, which it replaces with the last ciphertext block, by FIPS 197's
equivalent inverse cipher (section 5.3.5) on the schedule rind's AES-NI
decryption keys (`low::x86_64::aes::HwDecKey`) hold, in its order: round key
`j` at `schedule + 16 j`. It leaves `scratch` alone.

It is pyca/verified-garbage's `vg_aes_cbc_decrypt_unwiped_vaes`
(`Impl/AesCbc/X86_64/VaesDecrypt.lean` at the revision `admin/import-vg`
pins), but for where it reads the round keys. VG's routine takes the forward
cipher's schedule at `rdi`, writes round keys 1 to `Nr − 1` through `aesimc`
to `scratch`, and reads the first round key at `r10 = rdi + 16 Nr`, round
key `j` (`Nr − 1` down to 1) at `scratch + 16 j`, and the last at `rdi`.
That is round key `Nr − j` of the equivalent inverse cipher's schedule, so
this reads the first at `rdi`, the middle ones at `r10 − 16 j`, and the last
at `r10`, with no `aesimc` and no `scratch`. The rest is VG's: sixteen blocks
at a time, two in each of `ymm0`–`ymm7`, each round key broadcast to both
lanes of `ymm8` (`vaesdec`); then, after `vzeroupper`, eight at a time and
one at a time on AES-NI, `xmm15` carrying the chaining value. Every branch
and address depends only on the pointers, `rounds`, and `n`.

`admin/prove lean` checks that `function prog plainRet` is the function's
bytes as rind's Linux release build emits it.
-/

namespace Rind.X86_64.AesCbcVaes

open VG VG.X86_64

/-- `[b + d]` -/
def at_ (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

/-- The block registers. -/
def regs8 : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7]

/-! ## The equivalent inverse cipher's round keys -/

/-- Round key 0, the first, at `rdi`. -/
def first : MemOp := at_ .rdi 0

/-- The middle round key VG's routine reads at `scratch + 16 j` (`1 ≤ j <
Nr`): round key `Nr − j`, at `r10 − 16 j`. -/
def middle (j : Nat) : MemOp := at_ .r10 (-(16 * j : Int))

/-- Round key `Nr`, the last, at `r10`. -/
def last : MemOp := at_ .r10 0

/-! ## Sixteen blocks on VAES -/

/-- A round key broadcast to both lanes of `ymm8`, then `op b, b, ymm8` for
each block register `b`. -/
def keyOp256 (regs : List XReg) (op : VBinOp) (a : MemOp) : List Instr :=
  .vg (.vbroadcasti128 .xmm8 a) :: regs.map fun b => .vg (.vop (.vbin op .l256 b b .xmm8))

/-- The inverse cipher, from the instructions that apply a round key: `pre`
the first, `dec` a middle one, `decLast` the last. It branches on `rounds`
around rounds 10 to 13. -/
def rounds (pre dec decLast : MemOp → List Instr) : Prog isa :=
  .seq (.block (pre first ++ [.vg (.alu .cmp .rsi (.imm 10))]))
    (.seq
      (.ite (.vg .e) (.block [])
        (.seq (.block [.vg (.alu .cmp .rsi (.imm 12))])
          (.seq (.ite (.vg .e) (.block []) (.block (dec (middle 13) ++ dec (middle 12))))
            (.block (dec (middle 11) ++ dec (middle 10))))))
      (.block ((List.range 9).flatMap (fun j => dec (middle (9 - j))) ++ decLast last)))

/-- The inverse cipher on both lanes of each block register. -/
def aesDec256 (regs : List XReg) : Prog isa :=
  rounds (keyOp256 regs .vpxor) (keyOp256 regs .vaesdec) (keyOp256 regs .vaesdeclast)

/-- XOR the chaining value into the block register `b`, the plaintext of
block `j`, reload the chaining value from the ciphertext block `j`, and
store the plaintext over it. -/
def finishVex (b : XReg) (j : Nat) : List Instr :=
  [.vg (.vop (.vbin .vpxor .l128 b b .xmm15)),
   .vg (.vmovdquLoad .l128 .xmm15 (at_ .rdx (16 * j))),
   .vg (.vmovdquStore .l128 (at_ .rdx (16 * j)) b)]

/-- Each block register's two blocks, the upper extracted to `xmm14`. -/
def finishData256 : List XReg → Nat → List Instr
  | [], _ => []
  | b :: bs, j => [.vg (.vop (.vextracti128 .xmm14 b 1))] ++
      finishVex b (2 * j) ++ finishVex .xmm14 (2 * j + 1) ++ finishData256 bs (j + 1)

/-- Load the data blocks `rdx + 32 (j + i)` and the next into the block
registers, two in each. -/
def loadData256 : List XReg → Nat → List Instr
  | [], _ => []
  | b :: bs, j => .vg (.vmovdquLoad .l256 b (at_ .rdx (32 * j))) :: loadData256 bs (j + 1)

def blocks16 : Prog isa :=
  .seq (.block (loadData256 regs8 0))
    (.seq (aesDec256 regs8)
      (.block (finishData256 regs8 0 ++
        [.vg (.alu .add .rdx (.imm 256)), .vg (.alu .sub .rcx (.imm 16)),
         .vg (.alu .cmp .rcx (.imm 16))])))

/-! ## Eight and one blocks on AES-NI -/

/-- A round key into `xmm8`, then `op b, xmm8` for each block register `b`. -/
def keyOp128 (regs : List XReg) (op : XBinOp) (a : MemOp) : List Instr :=
  .vg (.movdquLoad .xmm8 a) :: regs.map fun b => .vg (.xop (.bin op b .xmm8))

/-- The inverse cipher on each block register. -/
def aesDec128 (regs : List XReg) : Prog isa :=
  rounds (keyOp128 regs .pxor) (keyOp128 regs .aesdec) (keyOp128 regs .aesdeclast)

/-- As `finishVex`, in legacy SSE. -/
def finish (b : XReg) (j : Nat) : List Instr :=
  [.vg (.xop (.bin .pxor b .xmm15)), .vg (.movdquLoad .xmm15 (at_ .rdx (16 * j))),
   .vg (.movdquStore (at_ .rdx (16 * j)) b)]

def finishData128 : List XReg → Nat → List Instr
  | [], _ => []
  | b :: bs, j => finish b j ++ finishData128 bs (j + 1)

def loadData128 : List XReg → Nat → List Instr
  | [], _ => []
  | b :: bs, j => .vg (.movdquLoad b (at_ .rdx (16 * j))) :: loadData128 bs (j + 1)

def group (rs : List XReg) (advance : List Instr) : Prog isa :=
  .seq (.block (loadData128 rs 0)) (.seq (aesDec128 rs) (.block (finishData128 rs 0 ++ advance)))

def blocks8 : Prog isa := group regs8
  [.vg (.alu .add .rdx (.imm 128)), .vg (.alu .sub .rcx (.imm 8)), .vg (.alu .cmp .rcx (.imm 8))]

def blocks1 : Prog isa := group [.xmm0]
  [.vg (.alu .add .rdx (.imm 16)), .vg (.alu .sub .rcx (.imm 1))]

/-! ## The function -/

/-- Move `iv`, `data`, and `n` to `r11`, `rdx`, and `rcx`, load the chaining
value, point `r10` at the last round key, `rdi + 16 rsi`, and compare `n`
with 16. -/
def setup : List Instr :=
  [.vg (.mov .r11 (.reg .rdx)), .vg (.mov .rdx (.reg .rcx)), .vg (.mov .rcx (.reg .r8)),
   .vg (.movdquLoad .xmm15 (at_ .r11 0)),
   .vg (.mov .r10 (.reg .rsi)), .vg (.alu .add .r10 (.reg .r10)), .vg (.alu .add .r10 (.reg .r10)),
   .vg (.alu .add .r10 (.reg .r10)), .vg (.alu .add .r10 (.reg .r10)),
   .vg (.alu .add .r10 (.reg .rdi)), .vg (.alu .cmp .rcx (.imm 16))]

/-- The function, but for its `ret`. -/
def prog : Prog isa :=
  .seq (.block setup)
    (.seq (.ite (.vg .b) (.block []) (.loop blocks16 (.vg .ae)))
      (.seq (.block [.vg (.vop .vzeroupper), .vg (.alu .cmp .rcx (.imm 8))])
        (.seq (.ite (.vg .b) (.block []) (.loop blocks8 (.vg .ae)))
          (.seq (.block [.vg (.alu .test .rcx (.reg .rcx))])
            (.seq (.ite (.vg .e) (.block []) (.loop blocks1 (.vg .ne)))
              (.block [.vg (.movdquStore (at_ .r11 0) .xmm15)]))))))

end Rind.X86_64.AesCbcVaes
