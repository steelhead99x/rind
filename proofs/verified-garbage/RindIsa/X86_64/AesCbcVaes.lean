-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import RindIsa.Spec.Cbc
public import RindIsa.X86_64
public import VerifiedGarbage.Impl.AesCbc.X86_64.VaesDecrypt
public import VerifiedGarbage.TCB.X86_64.Target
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

/-- The System V arguments and memory in rind's extension of the x86_64 model. -/
def sysv : Abi Rind.X86_64.isa where
  ptrBits := VG.X86_64.abi.ptrBits
  args ws := (VG.X86_64.abi.args ws).map (· ∘ State.vg)
  argArea ws s := VG.X86_64.abi.argArea ws s.vg
  reserved n s := VG.X86_64.abi.reserved n s.vg
  wf ws n s := VG.X86_64.abi.wf ws n s.vg
  pub s t := VG.X86_64.abi.pub s.vg t.vg
  mem s := VG.X86_64.abi.mem s.vg
  rd s := VG.X86_64.abi.rd s.vg
  wr s := VG.X86_64.abi.wr s.vg
  ret s := VG.X86_64.abi.ret s.vg
  retExt := VG.X86_64.abi.retExt
  sym := VG.X86_64.abi.sym.map (· ∘ State.vg)
  alignsBufs := VG.X86_64.abi.alignsBufs
  mode s := VG.X86_64.abi.mode s.vg

/-- The function's contract in rind's model, with the transformed key schedule. -/
def contract : Contract Rind.X86_64.isa := Rind.Spec.Cbc.aesDecryptInvContract sysv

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

/-- The additional middle rounds for AES-192 and AES-256. -/
def extraRounds (dec : MemOp → List Instr) : Prog isa :=
  .ite (.vg .e) (.block [])
    (.seq (.block [.vg (.alu .cmp .rsi (.imm 12))])
      (.seq (.ite (.vg .e) (.block []) (.block (dec (middle 13) ++ dec (middle 12))))
        (.block (dec (middle 11) ++ dec (middle 10)))))

/-- The inverse cipher, from the instructions that apply a round key: `pre`
the first, `dec` a middle one, `decLast` the last. It branches on `rounds`
around rounds 10 to 13. -/
def rounds (pre dec decLast : MemOp → List Instr) : Prog isa :=
  .seq (.block (pre first ++ [.vg (.alu .cmp .rsi (.imm 10))]))
    (.seq (extraRounds dec)
      (.block ((List.range 9).flatMap (fun j => dec (middle (9 - j))) ++ decLast last)))

/-- The inverse cipher on both lanes of each block register. -/
def aesDec256 (regs : List XReg) : Prog isa :=
  rounds (keyOp256 regs .vpxor) (keyOp256 regs .vaesdec) (keyOp256 regs .vaesdeclast)

/-- XOR and store each block register's two blocks, with the upper extracted
to `xmm14`, keeping each ciphertext in `xmm15` for the next block. -/
def finishData256 (rs : List XReg) (j : Nat) : List Instr :=
  (VG.Impl.AesCbc.X86_64.VaesDecrypt.finishData rs j).map Instr.vg

/-- Load the data blocks `rdx + 32 (j + i)` and the next into the block
registers, two in each. -/
def loadData256 (rs : List XReg) (j : Nat) : List Instr :=
  (VG.Impl.Aes.X86_64.VaesBlocks.loadData rs j).map Instr.vg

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

/-- XOR and store the blocks in order, with each ciphertext kept in `xmm15`
for the next block. -/
def finishData128 (rs : List XReg) (j : Nat) : List Instr :=
  (VG.Impl.AesCbc.X86_64.Decrypt.finishData rs j).map Instr.vg

/-- Load each block into a legacy SSE register. -/
def loadData128 (rs : List XReg) (j : Nat) : List Instr :=
  (VG.Impl.Aes.X86_64.AesNi.loadData rs j).map Instr.vg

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
