module
public import Rind.X86_64.ChaCha20Poly1305Lanes
public import Rind.X86_64.Asm
public import RindIsa.X86_64.ChaCha20Poly1305
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open Rind.X86_64.ChaCha20Poly1305 (constsName k colSse diagSse colAvx2 diagAvx2)

set_option linter.unusedSimpArgs false

/-!
# ChaCha20's rounds in rind's copies of aws-lc's x86_64 ChaCha20-Poly1305

`admin/chacha20poly1305-x86/generate` names the halves of a double round
wherever the four programs run them on blocks one at a time: `colSse a b c d
t` and `diagSse a b c d t` on the rows of one block in the `xmm` registers
`a` to `d`, `t` the scratch, and `colAvx2` and `diagAvx2` on two blocks', one
in each 128-bit lane of the `ymm` registers. `colSse_eq` to `diagAvx2_eq` run
each once, for any five registers: each leaves its rows `colV` or `diagV` of
what they held (`Rind.X86_64.ChaCha20Poly1305Lanes`) and changes no other
register but its scratch, so a block of rounds runs by rewriting with them,
and `colV_rows` and `diagV_rows` turn the rows into RFC 8439's rounds.

The short paths' loops of rounds are proven here: ten double rounds on three
blocks with SSE4.1 (`upTo128Rounds_loop`), as seal's and open's first 128
bytes take them, and on four or six with AVX2 (`upTo192Rounds_loop`,
`upTo320Rounds_loop`), as their first 192 and 320 bytes do. Each leaves
`innerBlock^[10]` of every block's state in its rows (`rows_*_iter`), and
changes no other vector register but the scratch, no general-purpose
register but `r10`, and no memory (`xmm_upTo128RoundsOut_iter`,
`vec_*_iter`, `frame_iter`).
-/

namespace rind.x86_64.chacha20poly1305asm

/-! ## Vector registers through the state's updates -/

section
variable (g : VG.X86_64.State)
theorem xmm_setXmm (d : XReg) (val : BitVec 128) (r : XReg) :
    (g.setXmm d val).xmm r = if r = d then val else g.xmm r := rfl
theorem syms_setXmm (d : XReg) (val : BitVec 128) : (g.setXmm d val).syms = g.syms := rfl
theorem load128_setXmm (d : XReg) (val : BitVec 128) (a : Addr) :
    (g.setXmm d val).load128 a = g.load128 a := rfl
theorem xmm_setV (len : VLen) (d : XReg) (lo hi : BitVec 128) (r : XReg) :
    (g.setV len d lo hi).xmm r = if r = d then lo else g.xmm r := rfl
theorem ymmHi_setV256 (d : XReg) (lo hi : BitVec 128) (r : XReg) :
    (g.setV .l256 d lo hi).ymmHi r = if r = d then hi else g.ymmHi r := rfl
theorem zmmHi_setV (len : VLen) (d : XReg) (lo hi : BitVec 128) (r : XReg) :
    (g.setV len d lo hi).zmmHi r = if r = d then 0 else g.zmmHi r := rfl
theorem syms_setV (len : VLen) (d : XReg) (lo hi : BitVec 128) : (g.setV len d lo hi).syms = g.syms := rfl
theorem load256_setV (len : VLen) (d : XReg) (lo hi : BitVec 128) (a : Addr) :
    (g.setV len d lo hi).load256 a = g.load256 a := rfl
theorem lane_0 (r : XReg) : g.lane r 0 = g.xmm r := rfl
theorem lane_1 (r : XReg) : g.lane r 1 = g.ymmHi r := rfl
theorem movdqa_eval (a b : BitVec 128) : XBinOp.eval .movdqa a b = b := rfl
end

/-- A state with its vector registers cleared. -/
def novec (g : VG.X86_64.State) : VG.X86_64.State :=
  { g with xmm := fun _ => 0, ymmHi := fun _ => 0, zmmHi := fun _ => 0 }

/-- A state is another if they agree on their vector registers and on the rest. -/
theorem eq_of_vec {g₁ g₂ : VG.X86_64.State} (hx : g₁.xmm = g₂.xmm) (hy : g₁.ymmHi = g₂.ymmHi)
    (hz : g₁.zmmHi = g₂.zmmHi) (h : novec g₁ = novec g₂) : g₁ = g₂ :=
  calc g₁ = { novec g₁ with xmm := g₁.xmm, ymmHi := g₁.ymmHi, zmmHi := g₁.zmmHi } := rfl
    _ = { novec g₂ with xmm := g₂.xmm, ymmHi := g₂.ymmHi, zmmHi := g₂.zmmHi } := by rw [h, hx, hy, hz]
    _ = g₂ := rfl

section
variable (g : VG.X86_64.State)
theorem ymmHi_setXmm (d : XReg) (val : BitVec 128) : (g.setXmm d val).ymmHi = g.ymmHi := rfl
theorem zmmHi_setXmm (d : XReg) (val : BitVec 128) : (g.setXmm d val).zmmHi = g.zmmHi := rfl
theorem novec_setXmm (d : XReg) (val : BitVec 128) : novec (g.setXmm d val) = novec g := rfl
theorem novec_setV (len : VLen) (d : XReg) (lo hi : BitVec 128) : novec (g.setV len d lo hi) = novec g := rfl
end

/-! ## The `pshufb` masks -/

/-- The address `d` bytes into the static of constants, in a state whose
statics are at `syms`. -/
def kAt (syms : String → BitVec 64) (d : Int) : Addr := syms constsName + BitVec.ofInt 64 d

theorem ea_k (g : VG.X86_64.State) (d : Int) : (Rind.X86_64.Mem.sym (k d)).ea g = kAt g.syms d := rfl

/-- The static's two `pshufb` masks, aligned and readable, as the SSE4.1
rounds load them. -/
structure Masks (g : VG.X86_64.State) : Prop where
  al8 : (kAt g.syms 32).toNat % 16 = 0
  al16 : (kAt g.syms 64).toNat % 16 = 0
  ld8 : g.load128 (kAt g.syms 32) = some rot8
  ld16 : g.load128 (kAt g.syms 64) = some rot16

/-- Each mask twice, as the AVX2 rounds load it across a `ymm` register. -/
def rot16y : BitVec 256 := rot16 ++ rot16
/-- See `rot16y`. -/
def rot8y : BitVec 256 := rot8 ++ rot8
theorem rot16y_lo : rot16y.extractLsb' 0 128 = rot16 := by decide
theorem rot16y_hi : rot16y.extractLsb' 128 128 = rot16 := by decide
theorem rot8y_lo : rot8y.extractLsb' 0 128 = rot8 := by decide
theorem rot8y_hi : rot8y.extractLsb' 128 128 = rot8 := by decide

/-- The masks readable as the AVX2 rounds load them. -/
structure MasksY (g : VG.X86_64.State) : Prop where
  ld8 : g.load256 (kAt g.syms 32) = some rot8y
  ld16 : g.load256 (kAt g.syms 64) = some rot16y

/-- What a half round leaks: the addresses of its two mask loads. -/
def maskTrace (g : VG.X86_64.State) : List Leak := [.addr (kAt g.syms 64), .addr (kAt g.syms 32)]

/-! ## The halves of a double round -/

/-- What the halves leave in their scratch register, or in each lane of
it: the last rotation's left shift. -/
def qrT (A B C D : BitVec 128) : BitVec 128 :=
  let a := XBinOp.eval .paddd A B
  let d := rotV 16 (XBinOp.eval .pxor D a)
  let c := XBinOp.eval .paddd C d
  let b := rotV 12 (XBinOp.eval .pxor B c)
  let a := XBinOp.eval .paddd a b
  let d := rotV 8 (XBinOp.eval .pxor d a)
  let c := XBinOp.eval .paddd c d
  XShiftOp.eval .pslld (XBinOp.eval .pxor b c) 7

/-- The registers `f` holds once a half round, `h` its rows and `ht` its
scratch, has run on `a`, `b`, `c`, `d`, and `t`. -/
def halfX (h : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128)
    (ht : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128)
    (a b c d t : XReg) (f : XReg → BitVec 128) (r : XReg) : BitVec 128 :=
  let q := h (f a) (f b) (f c) (f d)
  if r = a then q.1 else if r = b then q.2.1 else if r = c then q.2.2.1 else if r = d then q.2.2.2
  else if r = t then ht (f a) (f b) (f c) (f d) else f r

/-- The state an SSE4.1 half round, `h` its rows, leaves. -/
def halfOut (h : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128)
    (g : VG.X86_64.State) (a b c d t : XReg) : VG.X86_64.State :=
  { g with xmm := halfX h qrT a b c d t g.xmm }

/-- The state an AVX2 half round leaves: `h` in each lane, and the five
registers' bits above 255 cleared. -/
def halfOutY (h : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128)
    (g : VG.X86_64.State) (a b c d t : XReg) : VG.X86_64.State :=
  { g with
    xmm := halfX h qrT a b c d t g.xmm
    ymmHi := halfX h qrT a b c d t g.ymmHi
    zmmHi := fun r => if r = a then 0 else if r = b then 0 else if r = c then 0 else if r = d then 0
      else if r = t then 0 else g.zmmHi r }

section
variable (h : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128)
  (g : VG.X86_64.State) (a b c d t : XReg)
@[simp] theorem xmm_halfOut : (halfOut h g a b c d t).xmm = halfX h qrT a b c d t g.xmm := rfl
@[simp] theorem ymmHi_halfOut : (halfOut h g a b c d t).ymmHi = g.ymmHi := rfl
@[simp] theorem zmmHi_halfOut : (halfOut h g a b c d t).zmmHi = g.zmmHi := rfl
@[simp] theorem novec_halfOut : novec (halfOut h g a b c d t) = novec g := rfl
@[simp] theorem gpr_halfOut : (halfOut h g a b c d t).gpr = g.gpr := rfl
@[simp] theorem mem_halfOut : (halfOut h g a b c d t).mem = g.mem := rfl
@[simp] theorem zf_halfOut : (halfOut h g a b c d t).zf = g.zf := rfl
@[simp] theorem masks_halfOut : Masks (halfOut h g a b c d t) ↔ Masks g :=
  ⟨fun m => ⟨m.1, m.2, m.3, m.4⟩, fun m => ⟨m.1, m.2, m.3, m.4⟩⟩
@[simp] theorem maskTrace_halfOut : maskTrace (halfOut h g a b c d t) = maskTrace g := rfl
@[simp] theorem xmm_halfOutY : (halfOutY h g a b c d t).xmm = halfX h qrT a b c d t g.xmm := rfl
@[simp] theorem ymmHi_halfOutY : (halfOutY h g a b c d t).ymmHi = halfX h qrT a b c d t g.ymmHi := rfl
@[simp] theorem novec_halfOutY : novec (halfOutY h g a b c d t) = novec g := rfl
@[simp] theorem gpr_halfOutY : (halfOutY h g a b c d t).gpr = g.gpr := rfl
@[simp] theorem mem_halfOutY : (halfOutY h g a b c d t).mem = g.mem := rfl
@[simp] theorem zf_halfOutY : (halfOutY h g a b c d t).zf = g.zf := rfl
@[simp] theorem masksY_halfOutY : MasksY (halfOutY h g a b c d t) ↔ MasksY g :=
  ⟨fun m => ⟨m.1, m.2⟩, fun m => ⟨m.1, m.2⟩⟩
@[simp] theorem maskTrace_halfOutY : maskTrace (halfOutY h g a b c d t) = maskTrace g := rfl
end

/-- Runs a block of vector instructions one at a time. -/
syntax "vec_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| vec_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 4000000 }) only [$xs,*, execAcc_cons, execAcc_nil,
      Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.exec, VG.X86_64.addrs, XOp.exec, VOp.exec, VBinOp.sse,
      Rind.X86_64.ChaCha20Poly1305.x, Rind.X86_64.ChaCha20Poly1305.v, ea_k, Option.map_some, xmm_setXmm,
      syms_setXmm, load128_setXmm, xmm_setV, ymmHi_setV256, syms_setV, load256_setV, lane_0, lane_1,
      rot16y_lo, rot16y_hi, rot8y_lo, rot8y_hi, movdqa_eval, pshufb16, pshufb8, rot12a, rot12b, rot7a, rot7b,
      maskTrace, eq_self_iff_true, ↓reduceIte, List.map_nil, List.map_cons, List.append_nil, List.nil_append,
      List.cons_append])

/-- Splits on which of five registers `r` is, and closes each case. -/
macro "reg_cases " r:ident a:term:max b:term:max c:term:max d:term:max t:term:max : tactic => `(tactic| (
  by_cases ha : $r = $a
  · subst ha
    simp_all only [halfOut, halfOutY, halfX, colV, diagV, qrV, qrT, xmm_setXmm, xmm_setV, ymmHi_setV256,
      zmmHi_setV, ne_eq, not_false_eq_true, ↓reduceIte, eq_self_iff_true]
  by_cases hb : $r = $b
  · subst hb
    simp_all only [halfOut, halfOutY, halfX, colV, diagV, qrV, qrT, xmm_setXmm, xmm_setV, ymmHi_setV256,
      zmmHi_setV, ne_eq, not_false_eq_true, ↓reduceIte, eq_self_iff_true]
  by_cases hc : $r = $c
  · subst hc
    simp_all only [halfOut, halfOutY, halfX, colV, diagV, qrV, qrT, xmm_setXmm, xmm_setV, ymmHi_setV256,
      zmmHi_setV, ne_eq, not_false_eq_true, ↓reduceIte, eq_self_iff_true]
  by_cases hd : $r = $d
  · subst hd
    simp_all only [halfOut, halfOutY, halfX, colV, diagV, qrV, qrT, xmm_setXmm, xmm_setV, ymmHi_setV256,
      zmmHi_setV, ne_eq, not_false_eq_true, ↓reduceIte, eq_self_iff_true]
  by_cases ht : $r = $t
  · subst ht
    simp_all only [halfOut, halfOutY, halfX, colV, diagV, qrV, qrT, xmm_setXmm, xmm_setV, ymmHi_setV256,
      zmmHi_setV, ne_eq, not_false_eq_true, ↓reduceIte, eq_self_iff_true]
  simp only [halfOut, halfOutY, halfX, xmm_setXmm, xmm_setV, ymmHi_setV256, zmmHi_setV, ha, hb, hc, hd, ht,
    ↓reduceIte]))

set_option maxHeartbeats 4000000 in
/-- `colSse` leaves `colV` of its rows. -/
theorem colSse_eq (s : S) (a b c d t : XReg) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hat : a ≠ t)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbt : b ≠ t) (hcd : c ≠ d) (hct : c ≠ t) (hdt : d ≠ t) (hm : Masks s.vg) :
    execBlock I (colSse a b c d t) s = some ({ s with vg := halfOut colV s.vg a b c d t }, maskTrace s.vg) := by
  obtain ⟨al8, al16, ld8, ld16⟩ := hm
  rw [execBlock_acc]
  vec_run [colSse, al8, al16, ld8, ld16, hab, hac, had, hat, hbc, hbd, hbt, hcd, hct, hdt, hab.symm, hac.symm,
    had.symm, hat.symm, hbc.symm, hbd.symm, hbt.symm, hcd.symm, hct.symm, hdt.symm]
  refine congrArg (fun g : VG.X86_64.State => (some (({ s with vg := g } : S), maskTrace s.vg) :
    Option (S × List Leak))) ?_
  apply eq_of_vec
  · funext r
    reg_cases r a b c d t
  · simp only [ymmHi_setXmm, ymmHi_halfOut]
  · simp only [zmmHi_setXmm, zmmHi_halfOut]
  · simp only [novec_setXmm, novec_halfOut]

set_option maxHeartbeats 4000000 in
/-- `diagSse` leaves `diagV` of its rows. -/
theorem diagSse_eq (s : S) (a b c d t : XReg) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hat : a ≠ t)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbt : b ≠ t) (hcd : c ≠ d) (hct : c ≠ t) (hdt : d ≠ t) (hm : Masks s.vg) :
    execBlock I (diagSse a b c d t) s = some ({ s with vg := halfOut diagV s.vg a b c d t }, maskTrace s.vg) := by
  obtain ⟨al8, al16, ld8, ld16⟩ := hm
  rw [execBlock_acc]
  vec_run [diagSse, al8, al16, ld8, ld16, hab, hac, had, hat, hbc, hbd, hbt, hcd, hct, hdt, hab.symm, hac.symm,
    had.symm, hat.symm, hbc.symm, hbd.symm, hbt.symm, hcd.symm, hct.symm, hdt.symm]
  refine congrArg (fun g : VG.X86_64.State => (some (({ s with vg := g } : S), maskTrace s.vg) :
    Option (S × List Leak))) ?_
  apply eq_of_vec
  · funext r
    reg_cases r a b c d t
  · simp only [ymmHi_setXmm, ymmHi_halfOut]
  · simp only [zmmHi_setXmm, zmmHi_halfOut]
  · simp only [novec_setXmm, novec_halfOut]

set_option maxHeartbeats 4000000 in
/-- `colAvx2` leaves `colV` of its rows in each lane. -/
theorem colAvx2_eq (s : S) (a b c d t : XReg) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hat : a ≠ t)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbt : b ≠ t) (hcd : c ≠ d) (hct : c ≠ t) (hdt : d ≠ t) (hm : MasksY s.vg) :
    execBlock I (colAvx2 a b c d t) s = some ({ s with vg := halfOutY colV s.vg a b c d t }, maskTrace s.vg) := by
  obtain ⟨ld8, ld16⟩ := hm
  rw [execBlock_acc]
  vec_run [colAvx2, ld8, ld16, hab, hac, had, hat, hbc, hbd, hbt, hcd, hct, hdt, hab.symm, hac.symm,
    had.symm, hat.symm, hbc.symm, hbd.symm, hbt.symm, hcd.symm, hct.symm, hdt.symm]
  refine congrArg (fun g : VG.X86_64.State => (some (({ s with vg := g } : S), maskTrace s.vg) :
    Option (S × List Leak))) ?_
  apply eq_of_vec
  · funext r
    reg_cases r a b c d t
  · funext r
    reg_cases r a b c d t
  · funext r
    reg_cases r a b c d t
  · simp only [novec_setV, novec_halfOutY]

set_option maxHeartbeats 4000000 in
/-- `diagAvx2` leaves `diagV` of its rows in each lane. -/
theorem diagAvx2_eq (s : S) (a b c d t : XReg) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hat : a ≠ t)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbt : b ≠ t) (hcd : c ≠ d) (hct : c ≠ t) (hdt : d ≠ t) (hm : MasksY s.vg) :
    execBlock I (diagAvx2 a b c d t) s = some ({ s with vg := halfOutY diagV s.vg a b c d t }, maskTrace s.vg) := by
  obtain ⟨ld8, ld16⟩ := hm
  rw [execBlock_acc]
  vec_run [diagAvx2, ld8, ld16, hab, hac, had, hat, hbc, hbd, hbt, hcd, hct, hdt, hab.symm, hac.symm,
    had.symm, hat.symm, hbc.symm, hbd.symm, hbt.symm, hcd.symm, hct.symm, hdt.symm]
  refine congrArg (fun g : VG.X86_64.State => (some (({ s with vg := g } : S), maskTrace s.vg) :
    Option (S × List Leak))) ?_
  apply eq_of_vec
  · funext r
    reg_cases r a b c d t
  · funext r
    reg_cases r a b c d t
  · funext r
    reg_cases r a b c d t
  · simp only [novec_setV, novec_halfOutY]

/-! ## The loop counter -/

/-- The state `dec d` leaves. -/
def decR (g : VG.X86_64.State) (d : Reg) : VG.X86_64.State :=
  ({ arithFlags g (g.gpr d - 1) false (subOverflow (g.gpr d) 1 (g.gpr d - 1)) with cf := g.cf }).setReg d
    (g.gpr d - 1)

theorem dec_eq (s : S) (d : Reg) : execBlock I [.dec d] s = some ({ s with vg := decR s.vg d }, []) := by
  rw [execBlock_acc]
  simp only [execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, List.map_nil, List.append_nil]
  rfl

section
variable (g : VG.X86_64.State) (d : Reg)
@[simp] theorem xmm_decR : (decR g d).xmm = g.xmm := rfl
@[simp] theorem ymmHi_decR : (decR g d).ymmHi = g.ymmHi := rfl
@[simp] theorem mem_decR : (decR g d).mem = g.mem := rfl
@[simp] theorem gpr_decR (r : Reg) : (decR g d).gpr r = if r = d then g.gpr d - 1 else g.gpr r := rfl
@[simp] theorem zf_decR : (decR g d).zf = some (g.gpr d - 1 == 0) := rfl
@[simp] theorem masks_decR : Masks (decR g d) ↔ Masks g :=
  ⟨fun m => ⟨m.1, m.2, m.3, m.4⟩, fun m => ⟨m.1, m.2, m.3, m.4⟩⟩
@[simp] theorem masksY_decR : MasksY (decR g d) ↔ MasksY g := ⟨fun m => ⟨m.1, m.2⟩, fun m => ⟨m.1, m.2⟩⟩
@[simp] theorem maskTrace_decR : maskTrace (decR g d) = maskTrace g := rfl
end

/-- A loop of rounds that counts `r10` down from 10, each iteration's block
leaving `f` of its state. -/
theorem rounds_loop {body : List Ins} {f : VG.X86_64.State → VG.X86_64.State} {tr : VG.X86_64.State → List Leak}
    {P : VG.X86_64.State → Prop}
    (hbody : ∀ s : S, P s.vg → execBlock I body s = some ({ s with vg := f s.vg }, tr s.vg))
    (hP : ∀ g, P g → P (f g)) (htr : ∀ g, tr (f g) = tr g)
    (hdec : ∀ g, (f g).gpr .r10 = g.gpr .r10 - 1 ∧ (f g).zf = some (g.gpr .r10 - 1 == 0))
    (s : S) (hs : P s.vg) (h10 : s.vg.gpr .r10 = 10) :
    Exec I (.loop (.block body) (.vg .ne)) s (loopTrace (fun _ => tr s.vg) 1 0 9) { s with vg := f^[10] s.vg } := by
  have hit : ∀ j, P (f^[j] s.vg) ∧ tr (f^[j] s.vg) = tr s.vg ∧
      (f^[j] s.vg).gpr .r10 = 10 - BitVec.ofNat 64 j := by
    intro j
    induction j with
    | zero => exact ⟨hs, rfl, by show s.vg.gpr .r10 = _; rw [h10]; decide⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hP _ ih.1, by rw [htr, ih.2.1], ?_⟩
      rw [(hdec _).1, ih.2.2]
      bv_omega
  obtain ⟨s', hx, hs'⟩ := loop_ok (body := .block body) (c := .vg .ne)
    (fun j s' => s' = { s with vg := f^[j] s.vg }) (fun j => j < 10) (fun j => decide (j < 9)) (fun _ => tr s.vg) 1
    (fun j s' hI hR => by
      subst hI
      have hb := hbody { s with vg := f^[j] s.vg } (hit j).1
      simp only [(hit j).2.1] at hb
      refine ⟨_, Exec.block hb, ?_, by rw [Function.iterate_succ_apply']⟩
      show Rind.X86_64.eval (.vg .ne) (f (f^[j] s.vg)) = _
      simp only [Rind.X86_64.eval, VG.X86_64.eval, (hdec (f^[j] s.vg)).2, (hit j).2.2, Option.map_some]
      congr 1
      have hj : j < 10 := hR
      interval_cases j <;> decide)
    9 0 s rfl (fun i hi => show 0 + 1 * i < 10 by omega)
    (fun i hi => show decide (0 + 1 * i < 9) = true by simp only [decide_eq_true_eq]; omega) (by decide)
  have hs'' : s' = { s with vg := f^[0 + 1 * (9 + 1)] s.vg } := hs'
  rw [hs''] at hx
  exact hx

/-! ## The short paths' rounds -/

/-- The state `SealSse.upTo128Rounds` leaves: a double round on each of three
blocks, then `r10` counted down. -/
def upTo128RoundsOut (g : VG.X86_64.State) : VG.X86_64.State :=
  decR (halfOut diagV (halfOut diagV (halfOut diagV (halfOut colV (halfOut colV (halfOut colV g
    .xmm0 .xmm4 .xmm8 .xmm12 .xmm3) .xmm1 .xmm5 .xmm9 .xmm13 .xmm3) .xmm2 .xmm6 .xmm10 .xmm14 .xmm3)
    .xmm0 .xmm4 .xmm8 .xmm12 .xmm3) .xmm1 .xmm5 .xmm9 .xmm13 .xmm3) .xmm2 .xmm6 .xmm10 .xmm14 .xmm3) .r10

/-- The state `SealAvx2.upTo192Rounds` leaves: a double round on each lane of
two, then `r10` counted down. -/
def upTo192RoundsOut (g : VG.X86_64.State) : VG.X86_64.State :=
  decR (halfOutY diagV (halfOutY diagV (halfOutY colV (halfOutY colV g
    .xmm0 .xmm4 .xmm8 .xmm12 .xmm3) .xmm1 .xmm5 .xmm9 .xmm13 .xmm3)
    .xmm0 .xmm4 .xmm8 .xmm12 .xmm3) .xmm1 .xmm5 .xmm9 .xmm13 .xmm3) .r10

/-- The state `SealAvx2.upTo320Rounds` leaves: a double round on each lane of
three, then `r10` counted down. -/
def upTo320RoundsOut (g : VG.X86_64.State) : VG.X86_64.State :=
  decR (halfOutY diagV (halfOutY diagV (halfOutY diagV (halfOutY colV (halfOutY colV (halfOutY colV g
    .xmm0 .xmm4 .xmm8 .xmm12 .xmm3) .xmm1 .xmm5 .xmm9 .xmm13 .xmm3) .xmm2 .xmm6 .xmm10 .xmm14 .xmm3)
    .xmm0 .xmm4 .xmm8 .xmm12 .xmm3) .xmm1 .xmm5 .xmm9 .xmm13 .xmm3) .xmm2 .xmm6 .xmm10 .xmm14 .xmm3) .r10

/-- What a double round on three blocks, or on three registers' lanes,
leaks. -/
def rounds3Trace (g : VG.X86_64.State) : List Leak :=
  maskTrace g ++ maskTrace g ++ maskTrace g ++ maskTrace g ++ maskTrace g ++ maskTrace g

/-- What a double round on two registers' lanes leaks. -/
def rounds2Trace (g : VG.X86_64.State) : List Leak := maskTrace g ++ maskTrace g ++ maskTrace g ++ maskTrace g

theorem upTo128Rounds_eq (s : S) (hm : Masks s.vg) :
    execBlock I Rind.X86_64.ChaCha20Poly1305.SealSse.upTo128Rounds s =
      some ({ s with vg := upTo128RoundsOut s.vg }, rounds3Trace s.vg) := by
  simp only [Rind.X86_64.ChaCha20Poly1305.SealSse.upTo128Rounds, execBlock_append, colSse_eq, diagSse_eq,
    ne_eq, reduceCtorEq, not_false_eq_true, masks_halfOut, hm, Option.bind_some, Option.map_some,
    maskTrace_halfOut]
  rw [dec_eq]
  simp only [Option.map_some, List.append_nil, upTo128RoundsOut, rounds3Trace]

theorem upTo192Rounds_eq (s : S) (hm : MasksY s.vg) :
    execBlock I Rind.X86_64.ChaCha20Poly1305.SealAvx2.upTo192Rounds s =
      some ({ s with vg := upTo192RoundsOut s.vg }, rounds2Trace s.vg) := by
  simp only [Rind.X86_64.ChaCha20Poly1305.SealAvx2.upTo192Rounds, execBlock_append, colAvx2_eq, diagAvx2_eq,
    ne_eq, reduceCtorEq, not_false_eq_true, masksY_halfOutY, hm, Option.bind_some, Option.map_some,
    maskTrace_halfOutY]
  rw [dec_eq]
  simp only [Option.map_some, List.append_nil, upTo192RoundsOut, rounds2Trace]

theorem upTo320Rounds_eq (s : S) (hm : MasksY s.vg) :
    execBlock I Rind.X86_64.ChaCha20Poly1305.SealAvx2.upTo320Rounds s =
      some ({ s with vg := upTo320RoundsOut s.vg }, rounds3Trace s.vg) := by
  simp only [Rind.X86_64.ChaCha20Poly1305.SealAvx2.upTo320Rounds, execBlock_append, colAvx2_eq, diagAvx2_eq,
    ne_eq, reduceCtorEq, not_false_eq_true, masksY_halfOutY, hm, Option.bind_some, Option.map_some,
    maskTrace_halfOutY]
  rw [dec_eq]
  simp only [Option.map_some, List.append_nil, upTo320RoundsOut, rounds3Trace]

/-- Ten double rounds on three blocks with SSE4.1, as seal's first 128 bytes
take them: `upTo128RoundsOut` ten times. -/
theorem upTo128Rounds_loop (s : S) (hm : Masks s.vg) (h10 : s.vg.gpr .r10 = 10) :
    Exec I (.loop (.block Rind.X86_64.ChaCha20Poly1305.SealSse.upTo128Rounds) (.vg .ne)) s
      (loopTrace (fun _ => rounds3Trace s.vg) 1 0 9) { s with vg := upTo128RoundsOut^[10] s.vg } :=
  rounds_loop (f := upTo128RoundsOut) (tr := rounds3Trace) (P := Masks) (fun s hs => upTo128Rounds_eq s hs)
    (fun g hg => by simp only [upTo128RoundsOut, masks_decR, masks_halfOut]; exact hg)
    (fun g => by simp only [rounds3Trace, upTo128RoundsOut, maskTrace_decR, maskTrace_halfOut])
    (fun g => ⟨by simp only [upTo128RoundsOut, gpr_decR, gpr_halfOut, ↓reduceIte],
      by simp only [upTo128RoundsOut, zf_decR, gpr_halfOut]⟩) s hm h10

/-- Ten double rounds on four blocks with AVX2, as seal's first 192 bytes
take them. -/
theorem upTo192Rounds_loop (s : S) (hm : MasksY s.vg) (h10 : s.vg.gpr .r10 = 10) :
    Exec I (.loop (.block Rind.X86_64.ChaCha20Poly1305.SealAvx2.upTo192Rounds) (.vg .ne)) s
      (loopTrace (fun _ => rounds2Trace s.vg) 1 0 9) { s with vg := upTo192RoundsOut^[10] s.vg } :=
  rounds_loop (f := upTo192RoundsOut) (tr := rounds2Trace) (P := MasksY) (fun s hs => upTo192Rounds_eq s hs)
    (fun g hg => by simp only [upTo192RoundsOut, masksY_decR, masksY_halfOutY]; exact hg)
    (fun g => by simp only [rounds2Trace, upTo192RoundsOut, maskTrace_decR, maskTrace_halfOutY])
    (fun g => ⟨by simp only [upTo192RoundsOut, gpr_decR, gpr_halfOutY, ↓reduceIte],
      by simp only [upTo192RoundsOut, zf_decR, gpr_halfOutY]⟩) s hm h10

/-- Ten double rounds on six blocks with AVX2, as seal's first 320 bytes
take them. -/
theorem upTo320Rounds_loop (s : S) (hm : MasksY s.vg) (h10 : s.vg.gpr .r10 = 10) :
    Exec I (.loop (.block Rind.X86_64.ChaCha20Poly1305.SealAvx2.upTo320Rounds) (.vg .ne)) s
      (loopTrace (fun _ => rounds3Trace s.vg) 1 0 9) { s with vg := upTo320RoundsOut^[10] s.vg } :=
  rounds_loop (f := upTo320RoundsOut) (tr := rounds3Trace) (P := MasksY) (fun s hs => upTo320Rounds_eq s hs)
    (fun g hg => by simp only [upTo320RoundsOut, masksY_decR, masksY_halfOutY]; exact hg)
    (fun g => by simp only [rounds3Trace, upTo320RoundsOut, maskTrace_decR, maskTrace_halfOutY])
    (fun g => ⟨by simp only [upTo320RoundsOut, gpr_decR, gpr_halfOutY, ↓reduceIte],
      by simp only [upTo320RoundsOut, zf_decR, gpr_halfOutY]⟩) s hm h10

/-- Open's first 128 bytes take the same rounds as seal's. -/
theorem open_upTo128Rounds : Rind.X86_64.ChaCha20Poly1305.OpenSse.upTo128Rounds =
    Rind.X86_64.ChaCha20Poly1305.SealSse.upTo128Rounds := rfl

/-- And its first 192 and 320 bytes with AVX2. -/
theorem open_upTo192Rounds : Rind.X86_64.ChaCha20Poly1305.OpenAvx2.upTo192Rounds =
    Rind.X86_64.ChaCha20Poly1305.SealAvx2.upTo192Rounds := rfl
theorem open_upTo320Rounds : Rind.X86_64.ChaCha20Poly1305.OpenAvx2.upTo320Rounds =
    Rind.X86_64.ChaCha20Poly1305.SealAvx2.upTo320Rounds := rfl

/-! ## The rows through the rounds -/

/-- `g` holds a block's state in rows, row `k` in `r<k>`. -/
def Rows (g : VG.X86_64.State) (r0 r1 r2 r3 : XReg) (x : List chacha20.Word) : Prop :=
  g.xmm r0 = row x 0 ∧ g.xmm r1 = row x 1 ∧ g.xmm r2 = row x 2 ∧ g.xmm r3 = row x 3

/-- `g` holds two blocks' states in rows, `x`'s in lane 0 and `y`'s in
lane 1. -/
def Rows2 (g : VG.X86_64.State) (r0 r1 r2 r3 : XReg) (x y : List chacha20.Word) : Prop :=
  Rows g r0 r1 r2 r3 x ∧ g.ymmHi r0 = row y 0 ∧ g.ymmHi r1 = row y 1 ∧ g.ymmHi r2 = row y 2 ∧ g.ymmHi r3 = row y 3

set_option maxHeartbeats 1000000 in
theorem rows_upTo128RoundsOut (g : VG.X86_64.State) (x y z : List chacha20.Word) (hx : x.length = 16)
    (hy : y.length = 16) (hz : z.length = 16) (h0 : Rows g .xmm0 .xmm4 .xmm8 .xmm12 x)
    (h1 : Rows g .xmm1 .xmm5 .xmm9 .xmm13 y) (h2 : Rows g .xmm2 .xmm6 .xmm10 .xmm14 z) :
    Rows (upTo128RoundsOut g) .xmm0 .xmm4 .xmm8 .xmm12 (chacha20.innerBlock x) ∧
      Rows (upTo128RoundsOut g) .xmm1 .xmm5 .xmm9 .xmm13 (chacha20.innerBlock y) ∧
      Rows (upTo128RoundsOut g) .xmm2 .xmm6 .xmm10 .xmm14 (chacha20.innerBlock z) := by
  obtain ⟨h00, h01, h02, h03⟩ := h0
  obtain ⟨h10, h11, h12, h13⟩ := h1
  obtain ⟨h20, h21, h22, h23⟩ := h2
  have hx' : (colRound x).length = 16 := by rw [colRound_length, hx]
  have hy' : (colRound y).length = 16 := by rw [colRound_length, hy]
  have hz' : (colRound z).length = 16 := by rw [colRound_length, hz]
  simp only [Rows, upTo128RoundsOut, xmm_decR, xmm_halfOut, halfX, reduceCtorEq, ↓reduceIte, h00, h01, h02, h03,
    h10, h11, h12, h13, h20, h21, h22, h23, colV_rows x hx, colV_rows y hy, colV_rows z hz, diagV_rows _ hx',
    diagV_rows _ hy', diagV_rows _ hz', innerBlock_eq, and_self]

set_option maxHeartbeats 1000000 in
theorem rows_upTo192RoundsOut (g : VG.X86_64.State) (x y z w : List chacha20.Word) (hx : x.length = 16)
    (hy : y.length = 16) (hz : z.length = 16) (hw : w.length = 16) (h0 : Rows2 g .xmm0 .xmm4 .xmm8 .xmm12 x y)
    (h1 : Rows2 g .xmm1 .xmm5 .xmm9 .xmm13 z w) :
    Rows2 (upTo192RoundsOut g) .xmm0 .xmm4 .xmm8 .xmm12 (chacha20.innerBlock x) (chacha20.innerBlock y) ∧
      Rows2 (upTo192RoundsOut g) .xmm1 .xmm5 .xmm9 .xmm13 (chacha20.innerBlock z) (chacha20.innerBlock w) := by
  obtain ⟨⟨h00, h01, h02, h03⟩, h04, h05, h06, h07⟩ := h0
  obtain ⟨⟨h10, h11, h12, h13⟩, h14, h15, h16, h17⟩ := h1
  have hx' : (colRound x).length = 16 := by rw [colRound_length, hx]
  have hy' : (colRound y).length = 16 := by rw [colRound_length, hy]
  have hz' : (colRound z).length = 16 := by rw [colRound_length, hz]
  have hw' : (colRound w).length = 16 := by rw [colRound_length, hw]
  simp only [Rows2, Rows, upTo192RoundsOut, xmm_decR, ymmHi_decR, xmm_halfOutY, ymmHi_halfOutY, halfX,
    reduceCtorEq, ↓reduceIte, h00, h01, h02, h03, h04, h05, h06, h07, h10, h11, h12, h13, h14, h15, h16, h17,
    colV_rows x hx, colV_rows y hy, colV_rows z hz, colV_rows w hw, diagV_rows _ hx', diagV_rows _ hy',
    diagV_rows _ hz', diagV_rows _ hw', innerBlock_eq, and_self]

set_option maxHeartbeats 1000000 in
theorem rows_upTo320RoundsOut (g : VG.X86_64.State) (x y z w u v : List chacha20.Word) (hx : x.length = 16)
    (hy : y.length = 16) (hz : z.length = 16) (hw : w.length = 16) (hu : u.length = 16) (hv : v.length = 16)
    (h0 : Rows2 g .xmm0 .xmm4 .xmm8 .xmm12 x y) (h1 : Rows2 g .xmm1 .xmm5 .xmm9 .xmm13 z w)
    (h2 : Rows2 g .xmm2 .xmm6 .xmm10 .xmm14 u v) :
    Rows2 (upTo320RoundsOut g) .xmm0 .xmm4 .xmm8 .xmm12 (chacha20.innerBlock x) (chacha20.innerBlock y) ∧
      Rows2 (upTo320RoundsOut g) .xmm1 .xmm5 .xmm9 .xmm13 (chacha20.innerBlock z) (chacha20.innerBlock w) ∧
      Rows2 (upTo320RoundsOut g) .xmm2 .xmm6 .xmm10 .xmm14 (chacha20.innerBlock u) (chacha20.innerBlock v) := by
  obtain ⟨⟨h00, h01, h02, h03⟩, h04, h05, h06, h07⟩ := h0
  obtain ⟨⟨h10, h11, h12, h13⟩, h14, h15, h16, h17⟩ := h1
  obtain ⟨⟨h20, h21, h22, h23⟩, h24, h25, h26, h27⟩ := h2
  have hx' : (colRound x).length = 16 := by rw [colRound_length, hx]
  have hy' : (colRound y).length = 16 := by rw [colRound_length, hy]
  have hz' : (colRound z).length = 16 := by rw [colRound_length, hz]
  have hw' : (colRound w).length = 16 := by rw [colRound_length, hw]
  have hu' : (colRound u).length = 16 := by rw [colRound_length, hu]
  have hv' : (colRound v).length = 16 := by rw [colRound_length, hv]
  simp only [Rows2, Rows, upTo320RoundsOut, xmm_decR, ymmHi_decR, xmm_halfOutY, ymmHi_halfOutY, halfX,
    reduceCtorEq, ↓reduceIte, h00, h01, h02, h03, h04, h05, h06, h07, h10, h11, h12, h13, h14, h15, h16, h17,
    h20, h21, h22, h23, h24, h25, h26, h27, colV_rows x hx, colV_rows y hy, colV_rows z hz, colV_rows w hw,
    colV_rows u hu, colV_rows v hv, diagV_rows _ hx', diagV_rows _ hy', diagV_rows _ hz', diagV_rows _ hw',
    diagV_rows _ hu', diagV_rows _ hv', innerBlock_eq, and_self]

/-- The rows after `j` double rounds with SSE4.1, as `upTo128Rounds_loop` leaves them for `j` 10. -/
theorem rows_upTo128RoundsOut_iter (g : VG.X86_64.State) (x y z : List chacha20.Word) (hx : x.length = 16)
    (hy : y.length = 16) (hz : z.length = 16) (h0 : Rows g .xmm0 .xmm4 .xmm8 .xmm12 x)
    (h1 : Rows g .xmm1 .xmm5 .xmm9 .xmm13 y) (h2 : Rows g .xmm2 .xmm6 .xmm10 .xmm14 z) (j : Nat) :
    Rows (upTo128RoundsOut^[j] g) .xmm0 .xmm4 .xmm8 .xmm12 (chacha20.innerBlock^[j] x) ∧
      Rows (upTo128RoundsOut^[j] g) .xmm1 .xmm5 .xmm9 .xmm13 (chacha20.innerBlock^[j] y) ∧
      Rows (upTo128RoundsOut^[j] g) .xmm2 .xmm6 .xmm10 .xmm14 (chacha20.innerBlock^[j] z) := by
  induction j with
  | zero => exact ⟨h0, h1, h2⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact rows_upTo128RoundsOut _ _ _ _ (by rw [iterate_length, hx]) (by rw [iterate_length, hy])
      (by rw [iterate_length, hz]) ih.1 ih.2.1 ih.2.2

/-- The rows after `j` double rounds on four blocks with AVX2. -/
theorem rows_upTo192RoundsOut_iter (g : VG.X86_64.State) (x y z w : List chacha20.Word) (hx : x.length = 16)
    (hy : y.length = 16) (hz : z.length = 16) (hw : w.length = 16) (h0 : Rows2 g .xmm0 .xmm4 .xmm8 .xmm12 x y)
    (h1 : Rows2 g .xmm1 .xmm5 .xmm9 .xmm13 z w) (j : Nat) :
    Rows2 (upTo192RoundsOut^[j] g) .xmm0 .xmm4 .xmm8 .xmm12 (chacha20.innerBlock^[j] x)
        (chacha20.innerBlock^[j] y) ∧
      Rows2 (upTo192RoundsOut^[j] g) .xmm1 .xmm5 .xmm9 .xmm13 (chacha20.innerBlock^[j] z)
        (chacha20.innerBlock^[j] w) := by
  induction j with
  | zero => exact ⟨h0, h1⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact rows_upTo192RoundsOut _ _ _ _ _ (by rw [iterate_length, hx]) (by rw [iterate_length, hy])
      (by rw [iterate_length, hz]) (by rw [iterate_length, hw]) ih.1 ih.2

/-- The rows after `j` double rounds on six blocks with AVX2. -/
theorem rows_upTo320RoundsOut_iter (g : VG.X86_64.State) (x y z w u v : List chacha20.Word)
    (hx : x.length = 16) (hy : y.length = 16) (hz : z.length = 16) (hw : w.length = 16) (hu : u.length = 16)
    (hv : v.length = 16) (h0 : Rows2 g .xmm0 .xmm4 .xmm8 .xmm12 x y) (h1 : Rows2 g .xmm1 .xmm5 .xmm9 .xmm13 z w)
    (h2 : Rows2 g .xmm2 .xmm6 .xmm10 .xmm14 u v) (j : Nat) :
    Rows2 (upTo320RoundsOut^[j] g) .xmm0 .xmm4 .xmm8 .xmm12 (chacha20.innerBlock^[j] x)
        (chacha20.innerBlock^[j] y) ∧
      Rows2 (upTo320RoundsOut^[j] g) .xmm1 .xmm5 .xmm9 .xmm13 (chacha20.innerBlock^[j] z)
        (chacha20.innerBlock^[j] w) ∧
      Rows2 (upTo320RoundsOut^[j] g) .xmm2 .xmm6 .xmm10 .xmm14 (chacha20.innerBlock^[j] u)
        (chacha20.innerBlock^[j] v) := by
  induction j with
  | zero => exact ⟨h0, h1, h2⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    exact rows_upTo320RoundsOut _ _ _ _ _ _ _ (by rw [iterate_length, hx]) (by rw [iterate_length, hy])
      (by rw [iterate_length, hz]) (by rw [iterate_length, hw]) (by rw [iterate_length, hu])
      (by rw [iterate_length, hv]) ih.1 ih.2.1 ih.2.2

/-! ## What the rounds leave alone -/

/-- What `f` leaves alone, `f` run `j` times does too. -/
theorem iter_eq_of {α β : Type} {f : α → α} (p : α → β) (h : ∀ g, p (f g) = p g) (j : Nat) (g : α) :
    p (f^[j] g) = p g := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', h, ih]

theorem novec_decR (g : VG.X86_64.State) (d : Reg) : novec (decR g d) = decR (novec g) d := rfl

/-- Beyond the vector registers, each of the short paths' rounds is `dec r10`. -/
theorem novec_upTo128RoundsOut (g : VG.X86_64.State) : novec (upTo128RoundsOut g) = decR (novec g) .r10 := by
  simp only [upTo128RoundsOut, novec_decR, novec_halfOut]
theorem novec_upTo192RoundsOut (g : VG.X86_64.State) : novec (upTo192RoundsOut g) = decR (novec g) .r10 := by
  simp only [upTo192RoundsOut, novec_decR, novec_halfOutY]
theorem novec_upTo320RoundsOut (g : VG.X86_64.State) : novec (upTo320RoundsOut g) = decR (novec g) .r10 := by
  simp only [upTo320RoundsOut, novec_decR, novec_halfOutY]

/-- The SSE4.1 rounds change no `xmm` register but the three blocks' rows and the scratch. -/
theorem xmm_upTo128RoundsOut (g : VG.X86_64.State) (r : XReg)
    (hr : r ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm8, .xmm9, .xmm10, .xmm12, .xmm13, .xmm14]) :
    (upTo128RoundsOut g).xmm r = g.xmm r := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h12, h13, h14⟩ := hr
  simp only [upTo128RoundsOut, xmm_decR, xmm_halfOut, halfX, h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h12, h13,
    h14, ↓reduceIte]

/-- The AVX2 rounds on four blocks change no `ymm` register but their rows and the scratch. -/
theorem vec_upTo192RoundsOut (g : VG.X86_64.State) (r : XReg)
    (hr : r ∉ [XReg.xmm0, .xmm1, .xmm3, .xmm4, .xmm5, .xmm8, .xmm9, .xmm12, .xmm13]) :
    (upTo192RoundsOut g).xmm r = g.xmm r ∧ (upTo192RoundsOut g).ymmHi r = g.ymmHi r := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
  obtain ⟨h0, h1, h3, h4, h5, h8, h9, h12, h13⟩ := hr
  simp only [upTo192RoundsOut, xmm_decR, ymmHi_decR, xmm_halfOutY, ymmHi_halfOutY, halfX, h0, h1, h3, h4, h5, h8,
    h9, h12, h13, ↓reduceIte, and_self]

/-- The AVX2 rounds on six blocks change no `ymm` register but their rows and the scratch. -/
theorem vec_upTo320RoundsOut (g : VG.X86_64.State) (r : XReg)
    (hr : r ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm8, .xmm9, .xmm10, .xmm12, .xmm13, .xmm14]) :
    (upTo320RoundsOut g).xmm r = g.xmm r ∧ (upTo320RoundsOut g).ymmHi r = g.ymmHi r := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hr
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h12, h13, h14⟩ := hr
  simp only [upTo320RoundsOut, xmm_decR, ymmHi_decR, xmm_halfOutY, ymmHi_halfOutY, halfX, h0, h1, h2, h3, h4, h5,
    h6, h8, h9, h10, h12, h13, h14, ↓reduceIte, and_self]

section
variable (g : VG.X86_64.State)
@[simp] theorem gpr_novec : (novec g).gpr = g.gpr := rfl
@[simp] theorem mem_novec : (novec g).mem = g.mem := rfl
@[simp] theorem syms_novec : (novec g).syms = g.syms := rfl
@[simp] theorem syms_decR (d : Reg) : (decR g d).syms = g.syms := rfl
end

/-- Rounds that are `dec r10` but for the vector registers, run `j` times,
change no general-purpose register but `r10`, and no memory or static. -/
theorem frame_iter {f : VG.X86_64.State → VG.X86_64.State} (hf : ∀ g, novec (f g) = decR (novec g) .r10)
    (j : Nat) (g : VG.X86_64.State) (r : Reg) (hr : r ≠ .r10) :
    (f^[j] g).gpr r = g.gpr r ∧ (f^[j] g).mem = g.mem ∧ (f^[j] g).syms = g.syms := by
  refine ⟨iter_eq_of (fun g => g.gpr r) (fun g => ?_) j g, iter_eq_of (·.mem) (fun g => ?_) j g,
    iter_eq_of (·.syms) (fun g => ?_) j g⟩
  · simpa only [gpr_novec, gpr_decR, hr, ↓reduceIte] using congrArg (fun x => x.gpr r) (hf g)
  · simpa only [mem_novec, mem_decR] using congrArg (·.mem) (hf g)
  · simpa only [syms_novec, syms_decR] using congrArg (·.syms) (hf g)

/-- The SSE4.1 rounds, run `j` times, change no `xmm` register but the three
blocks' rows and the scratch. -/
theorem xmm_upTo128RoundsOut_iter (j : Nat) (g : VG.X86_64.State) (r : XReg)
    (hr : r ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm8, .xmm9, .xmm10, .xmm12, .xmm13, .xmm14]) :
    (upTo128RoundsOut^[j] g).xmm r = g.xmm r :=
  iter_eq_of (fun g => g.xmm r) (fun g => xmm_upTo128RoundsOut g r hr) j g

/-- The AVX2 rounds on four blocks, run `j` times, change no `ymm` register
but their rows and the scratch. -/
theorem vec_upTo192RoundsOut_iter (j : Nat) (g : VG.X86_64.State) (r : XReg)
    (hr : r ∉ [XReg.xmm0, .xmm1, .xmm3, .xmm4, .xmm5, .xmm8, .xmm9, .xmm12, .xmm13]) :
    (upTo192RoundsOut^[j] g).xmm r = g.xmm r ∧ (upTo192RoundsOut^[j] g).ymmHi r = g.ymmHi r :=
  ⟨iter_eq_of (fun g => g.xmm r) (fun g => (vec_upTo192RoundsOut g r hr).1) j g,
    iter_eq_of (fun g => g.ymmHi r) (fun g => (vec_upTo192RoundsOut g r hr).2) j g⟩

/-- The AVX2 rounds on six blocks, run `j` times, change no `ymm` register
but their rows and the scratch. -/
theorem vec_upTo320RoundsOut_iter (j : Nat) (g : VG.X86_64.State) (r : XReg)
    (hr : r ∉ [XReg.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm8, .xmm9, .xmm10, .xmm12, .xmm13, .xmm14]) :
    (upTo320RoundsOut^[j] g).xmm r = g.xmm r ∧ (upTo320RoundsOut^[j] g).ymmHi r = g.ymmHi r :=
  ⟨iter_eq_of (fun g => g.xmm r) (fun g => (vec_upTo320RoundsOut g r hr).1) j g,
    iter_eq_of (fun g => g.ymmHi r) (fun g => (vec_upTo320RoundsOut g r hr).2) j g⟩

end rind.x86_64.chacha20poly1305asm
