module
public import Rind.Aarch64.VpaesModeFrame
@[expose] public section

/-! VPAES's CTR and CBC entry points. A fixed public layout gives a
single branch and address trace for all schedules, IVs and inputs. -/

open VG VG.AArch64 Rind.AArch64.Vpaes rind.aarch64.asm rind.vale

namespace rind.aarch64.vpaes

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {j : Job} {s u a b : S} {x y z : List Leak}

def Layout.stackTop (l : Layout) := l.sp + BitVec.ofNat 64 l.mode.depth

noncomputable def Layout.trace (l : Layout) : List Leak :=
  let push := pushTrace l.mode l.stackTop
  let pop := popTrace l.mode l.stackTop
  if l.mode = .ctr then push ++ ((.branch false :: l.workTrace) ++ pop)
  else .branch false :: .branch l.mode.inverse :: (push ++ (l.workTrace ++ (l.updateTrace ++ pop)))

theorem cbc_enc_path (f : execBlock I (pushCode .enc) s = some (a,x))
    (w : Exec I (workCode .enc) a y b)
    (g : execBlock I (updateIV .enc ++ popCode .enc) b = some (u,z)) :
    Exec I cbcEnc s (x ++ (y ++ z)) u := by
  cases w with | seq l r =>
  cases l with | block l =>
  cases r with | seq r t =>
  have e := Exec.seq (Exec.seq (Exec.block (execBlock_append_of f l)) r) (Exec.seq t (Exec.block g))
  simp only [List.append_assoc, ↓reduceIte] at e ⊢; exact e

theorem cbc_dec_path (f : execBlock I (pushCode .dec) s = some (a,x))
    (w : Exec I (workCode .dec) a y b)
    (g : execBlock I (updateIV .dec ++ popCode .dec) b = some (u,z)) :
    Exec I cbcDec s (x ++ (y ++ z)) u := by
  cases w with | seq l r =>
  cases l with | block l =>
  cases r with | seq r t =>
  cases t with | seq t p =>
  have e := Exec.seq (Exec.block (execBlock_append_of f l)) (Exec.seq r (Exec.seq t (Exec.seq p (Exec.block g))))
  simp only [List.append_assoc] at e ⊢; exact e

theorem nonempty (h : ModePre j) : I.eval (.vg (.zero .x .x2)) j.start = some false := by
  have b := h.bound
  have n := h.pos
  have nz : j.left 0 ≠ 0 := by unfold Layout.left Mode.scale; split <;> bv_omega
  change some (j.start.vg.read .x .x2 == 0) = _
  rw [read_x,h.len]; simp; exact nz

theorem ModePre.run (h : ModePre j) : ∃ u, Exec I (modeCode j.mode) j.start j.trace u ∧ ModePost j u := by
  have al : j.entry.vg.sp.toNat % 16 = 0 := by rw [j.entryFrame.1.sp]; exact h.stack
  have wr : InRegions j.entry.vg.wr (bottom j.mode j.entry) j.mode.depth := by
    rw [h.bottom_eq,j.entryFrame.1.wr]; exact h.writable
  have f := push_mode al wr
  rw [j.entryFrame.1.sp] at f
  obtain ⟨b,w,p⟩ := work_run h.args h.valid h.pos
  obtain ⟨u,g,q⟩ := wrap_up h p
  have top : j.stackTop = j.start.vg.sp := by rw [Layout.stackTop,← h.sp,bottom]; bv_omega
  change Exec I (workCode j.mode) (saved j.mode j.entry) j.workTrace b at w
  refine ⟨u,?_,q⟩
  simp only [Layout.trace,top]
  cases m : j.mode <;> rw [m] at f w g
  · have start : j.entry = j.start := by rw [Job.entry,m]; rfl
    rw [start] at f w
    rw [Layout.updateTrace,m] at g
    have test : I.eval (.vg (.zero .x .x2)) (saved .ctr j.start) = some false := nonempty h
    exact .seq (.block f) (.seq (.iteF test w) (.block g))
  · have cmp : Exec I (.block [.cmpImmW .x5 0]) j.start [] j.entry := by rw [Job.entry,m]; exact .block rfl
    have test : I.eval (.flags .eq) j.entry = some false := by
      have val := h.dir (by rw [m]; decide)
      rw [m] at val
      simp only [Job.entry,m,branchState,reduceCtorEq,↓reduceIte,val]; rfl
    exact .iteF (nonempty h) (.seq cmp (.iteF test (cbc_enc_path f w g)))
  · have cmp : Exec I (.block [.cmpImmW .x5 0]) j.start [] j.entry := by rw [Job.entry,m]; exact .block rfl
    have test : I.eval (.flags .eq) j.entry = some true := by
      have val := h.dir (by rw [m]; decide)
      rw [m] at val
      simp only [Job.entry,m,branchState,reduceCtorEq,↓reduceIte,val]; rfl
    exact .iteF (nonempty h) (.seq cmp (.iteT test (cbc_dec_path f w g)))

theorem mode_constant_time (l : Layout) :
    ConstantTime I (fun s => ∃ ks, ModePre ⟨l,ks,s⟩) (fun _ _ => True) (modeCode l.mode) := by
  rintro s u t t' a b ⟨_,p⟩ ⟨_,q⟩ _ e f
  obtain ⟨_,g,_⟩ := p.run
  obtain ⟨_,k,_⟩ := q.run
  exact (e.det g).1.trans (f.det k).1.symm


def emptyTrace (m : Mode) (sp : Addr) :=
  if m = .ctr then pushTrace .ctr sp ++ [.branch true] ++ popTrace .ctr sp else [.branch true]

/-- CBC returns before saving registers. CTR still saves and restores
its frame. Neither needs any of the pointer arguments to be valid. -/
theorem empty_run (m : Mode) (h : EmptyPre m s) :
    ∃ u, Exec I (modeCode m) s (emptyTrace m s.vg.sp) u ∧ abiPreserved s.vg u.vg ∧ u.x29 = s.x29 ∧
      ∀ x, (m = .ctr → ¬(x-bottom .ctr s).toNat < 80) → u.vg.mem x = s.vg.mem x := by
  have test : I.eval (.vg (.zero .x .x2)) s = some true := by
    change some (s.vg.read .x .x2 == 0) = _; rw [read_x,h.1]; rfl
  unfold modeCode emptyTrace
  split
  · next eq =>
    obtain ⟨al,wr⟩ := h.2 eq
    have e := push_mode (m := .ctr) al wr
    have f := saved_frame .ctr s
    have r : Rest (saved .ctr s) (saved .ctr s) (Mode.depth .ctr) := by
      refine ⟨rfl,?_,?_,fun _ _ => rfl⟩
      · rw [saved_sp]; change (s.vg.sp-80#64).toNat % 16 = 0; bv_omega
      · rw [saved_sp, f.2.2.2.1]; exact readable_of_write wr
    obtain ⟨u,g,mem,abi,fp⟩ := pop_mode r (fun i _ _ => congrFun f.1 i) (fun _ i _ => congrFun f.2.1 i)
    rw [List.append_assoc]
    have z : I.eval (.vg (.zero .x .x2)) (saved .ctr s) = some true := test
    exact ⟨u,.seq (.block e) (.seq (.iteT z (.block rfl)) (.block g)),abi,fp,
      fun x hx => (congrFun mem x).trans (saved_other _ _ _ (hx eq))⟩
  · exact ⟨s,.iteT test (.block rfl),⟨fun _ _ => rfl,rfl,fun _ _ => rfl⟩,rfl,fun _ _ => rfl⟩

theorem empty_constant_time (m : Mode) :
    ConstantTime I (EmptyPre m) (fun s u => s.vg.sp = u.vg.sp) (modeCode m) := by
  intro s u t r a b p q sp e f
  obtain ⟨_,g,_⟩ := empty_run m p
  obtain ⟨_,k,_⟩ := empty_run m q
  rw [(e.det g).1,(f.det k).1,sp]

end rind.aarch64.vpaes

/-- info: 'rind.aarch64.vpaes.ModePre.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.ModePre.run

/-- info: 'rind.aarch64.vpaes.mode_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.mode_constant_time

/-- info: 'rind.aarch64.vpaes.empty_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.empty_run

/-- info: 'rind.aarch64.vpaes.empty_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.vpaes.empty_constant_time
