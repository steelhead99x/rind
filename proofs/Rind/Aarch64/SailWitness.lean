module
public import Rind.Aarch64.AsmLayout
public import Rind.Aarch64.RindPlacement
@[expose] public section

/-! `SailRun` holds vacuously of a state that no loaded machine represents, so
a call rule over it needs one: an image of the code, and a machine in the state. -/

open VG ArmPilot ArmPilot.Routine rind.aarch64.asm

namespace rind.aarch64

/-- An image holding `ws` at address 0. -/
def imageOf (ws : List Nat) : Image where
  symbols _ := 0
  fetch p := ws[p.toNat / 4]?.map (BitVec.ofNat 32)
  veneerAt _ := none
  ip0 _ := 0
  ip1 _ := 0
  nzcv _ := 0

theorem imageOf_loaded {c : Object} {ws : List Nat} (code : c.emitted = some (ws, []))
    (fit : ws.length < 2 ^ 62) : LoadedCode (imageOf ws) c 0 where
  plain i w h := by
    simp only [site, code, Option.bind_eq_bind, Option.bind_some, List.find?_nil, Option.bind_eq_some_iff] at h
    obtain ⟨v, at', eq⟩ := h
    obtain rfl : v = w := congrArg Prod.fst (Option.some.inj eq)
    have hi := (List.getElem?_eq_some_iff.mp at').1
    have index : (wordPc 0 i).toNat / 4 = i := by
      rw [pc_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      change (0 + 4 * i % 2 ^ 64) % 2 ^ 64 / 4 = i
      omega
    change (ws[(wordPc 0 i).toNat / 4]?).map _ = _
    rw [index, at']; rfl
  address i d sym off h := by
    have h := h.1
    simp only [site, code, Option.bind_eq_bind, Option.bind_some, List.find?_nil, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, eq⟩ := h
    exact absurd (congrArg Prod.snd (Option.some.inj eq)) (by simp)

/-- A machine at address 0 in the state `s`. -/
def machineOf (s : S) : Machine where
  x i := if i = 29 then s.x29 else
    ((AArch64.preserved ++ AArch64.argRegs ++ [.x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] :
      List AArch64.Reg).find? (·.index == i)).elim 0 s.vg.gpr
  sp := s.vg.sp
  pc := 0
  nzcv := flags s.vg
  dit := s.vg.dit
  vl := .b128
  z i := (([.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15,
    .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31] :
      List AArch64.VReg).find? (·.index == i)).elim 0 fun r => (s.vg.v r).setWidth 2048
  mem := s.vg.mem

theorem machineOf_related (s : S) : RindRelated s (machineOf s) where
  gpr r := by cases r <;> rfl
  sp := rfl
  nzcv := rfl
  dit := rfl
  low r := by cases r <;> exact BitVec.setWidth_setWidth_of_le (s.vg.v _) (show 128 ≤ 2048 by decide)
  mem := rfl
  fp := rfl

end rind.aarch64
