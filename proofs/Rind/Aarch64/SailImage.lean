module
public import Rind.Aarch64.RindWords
public import Rind.Aarch64.VgImage

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- Fetch certificates for the normal and shared-entry layouts. An
unconditional edge may precede a block or close a non-fallthrough arm.
Instruction support is checked once per program (`supportedCode`). -/
inductive Layout (im : Image) : Prog isa → Addr → Addr → Prop
  | block {is p r} : Placed im is p r → Layout im (.block is) p r
  | seq {c d p q r} : Layout im c p q → Layout im d q r → Layout im (.seq c d) p r
  | branch {cond c d p q r} : Linked.Test im cond p q → Layout im c q r →
      Layout im d (p+4) r → Layout im (.ite cond c d) p r
  | loop {cond c p q} : Layout im c p q → Linked.Test im cond q p →
      Layout im (.loop c cond) p (q+4)
  | exitZero {reg c p q} : Linked.Test im (.vg (.zero .x reg)) p q →
      Layout im c (p+4) p →
      Layout im (.ite (.vg (.nonzero .x reg)) (.loop c (.vg (.nonzero .x reg))) (.block [])) p q
  | enterNe {c p q} : Linked.Test im (.flags .ne) p q → Layout im c q p →
      Layout im (.ite (.flags .eq) (.block []) (.loop c (.flags .ne))) p (p+4)
  | exitEq {c p q} : Linked.Test im (.flags .eq) p q → Layout im c (p+4) p →
      Layout im (.ite (.flags .eq) (.block []) (.loop c (.flags .ne))) p q
  | jump {c p q r} : Linked.Edge im p q → Layout im c q r → Layout im c p r
  | exit {c p q r} : Layout im c p q → Linked.Edge im q r → Layout im c p r
  | call {name c p q r off} : -2^25 ≤ off ∧ off < 2^25 →
      im.fetch p = (callWord off).map (BitVec.ofNat 32) →
      (im.veneerAt (p + BitVec.ofInt 64 (4 * off))).getD (p + BitVec.ofInt 64 (4 * off)) = q →
      Layout im c q r → im.fetch r = some (.ofNat 32 AArch64.retWord) →
      Layout im (.call name c) p (p+4)

variable {im : Image} {c : Prog isa} {p r : Addr}

theorem Layout.lifts (h : Layout im c p r) (ok : supportedCode c) : Lifts im c p r := by
  induction h with
  | block w => exact w.lifts (supported ok)
  | seq _ _ l r =>
    simp only [supportedCode, Bool.and_eq_true] at ok
    exact (l ok.1).seq (r ok.2)
  | branch test _ _ yes no =>
    simp only [supportedCode, Bool.and_eq_true] at ok
    obtain ⟨_, fetch, take⟩ := test.step
    exact .branch (.direct fetch take test.dest) (yes ok.1) (no ok.2)
  | loop _ test body =>
    obtain ⟨_, fetch, take⟩ := test.step
    exact (body ok).loop (.direct fetch take test.dest)
  | @exitZero reg c p q test _ body =>
    -- The entry and latch share one CBZ. Only the fall-through path
    -- executes the tail and jumps to the shared head.
    obtain ⟨_, fetch, take⟩ := test.step
    have route : Routes im (.vg (.nonzero .x reg)) p (p+4) q := by
      intro s a taken rel eval pc
      have zero : isa.eval (.vg (.zero .x reg)) s = some (!taken) := by
        change some (s.vg.read .x reg != 0) = some taken at eval
        change some (s.vg.read .x reg == 0) = some (!taken)
        rw [← Option.some.inj eval, bne, Bool.not_not]
      have step := Routes.direct fetch take test.dest s a _ rel zero pc
      cases taken <;> exact step
    simp only [supportedCode, Bool.and_eq_true] at ok
    exact .branch route ((body ok.1).loop route) ((Placed.nil _).lifts (supported ok.2))
  | @enterNe c p q test _ ih =>
    -- The first B.NE implements the inverted skip, then serves as the latch.
    simp only [supportedCode, Bool.and_eq_true] at ok
    obtain ⟨_, fetch, take⟩ := test.step
    have route : Routes im (.flags .eq) p (p+4) q := by
      intro s a taken rel eval pc
      have ne : isa.eval (.flags .ne) s = some (!taken) :=
        congrArg (fun b => some (!b)) (show s.vg.zf = taken from Option.some.inj eval)
      have step := Routes.direct fetch take test.dest s a _ rel ne pc
      cases taken <;> exact step
    exact .branch route ((Placed.nil _).lifts (supported ok.1))
      ((ih ok.2).loop (.direct fetch take test.dest))
  | @exitEq c p q test _ ih =>
    -- The entry and latch share one B.EQ, as for `exitZero`.
    simp only [supportedCode, Bool.and_eq_true] at ok
    obtain ⟨_, fetch, take⟩ := test.step
    have route : Routes im (.flags .ne) p (p+4) q := by
      intro s a taken rel eval pc
      have eq : isa.eval (.flags .eq) s = some (!taken) := by
        change some s.vg.zf = some (!taken)
        rw [← Option.some.inj (show some (!s.vg.zf) = some taken from eval), Bool.not_not]
      have step := Routes.direct fetch take test.dest s a _ rel eq pc
      cases taken <;> exact step
    exact .branch (.direct fetch take test.dest) ((Placed.nil _).lifts (supported ok.1))
      ((ih ok.2).loop route)
  | jump edge _ body =>
    obtain ⟨_, fetch, take⟩ := edge.step
    exact .jump fetch take (by rw [edge.dest]; exact body ok)
  | @exit c p q r _ edge body =>
    obtain ⟨_, fetch, take⟩ := edge.step
    obtain ⟨D, hd, go⟩ := body ok
    refine ⟨Chain D (Fixed [q]), hd.chain (uniqueFixed _), ?_⟩
    intro s a n rel v pc total
    obtain ⟨t,b,xs,l,z,e,path,rb,sym,pz,data,obs,log⟩ := go s a n rel v pc total
    refine ⟨_,_,_,_,_,e, .seq path (.word (pz ▸ fetch) (take z)),
      ⟨⟨rb.gpr, rb.sp, rb.nzcv, rb.dit, rb.low, rb.mem⟩, rb.fp⟩, sym,
      by simp [target,pz,edge.dest], data, ?_, log⟩
    rw [pz]
    simpa using (Chain.join (E := Fixed [q]) obs (u := []) (k := [q]) (y := []) ⟨rfl,rfl,rfl⟩)
  | call reach fetch dest _ ret b => exact .call _ _ reach fetch dest (b ok) ret

end ArmPilot.Routine
