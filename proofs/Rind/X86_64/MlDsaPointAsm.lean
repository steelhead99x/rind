module
public import Rind.X86_64.MlDsaPointStore
public import Rind.X86_64.MlDsaCt
@[expose] public section

open VG VG.X86_64 Rind.X86_64.MlDsa
open rind.x86_64.asm rind.spec.s2n.mldsa

namespace rind.x86_64.point

def invOff (n : Nat) := if n = 1 then 0 else 32
def qOff (n : Nat) := if n = 1 then 32 else 0

theorem init_run {s : S} {n : Nat} (h : Pre n s) :
    ∃ t u, Exec I (init (invOff n) (qOff n)) s t u ∧ Cursor s n 0 u ∧ u.vg.gpr .rax = 0 := by
  have access (o : Nat) (ho : o = 0 ∨ o = 32) : Readable s .rcx o := by
    refine ⟨aligned h.alignQ (by omega), ⟨table s n, ?_, contains _ (by split <;> omega)⟩⟩
    simp [h.rd]
  have data (o : Nat) (v : BitVec 32) (ho : o = 0 ∨ o = 32)
      (hv : ∀ k < 8, (qwords n)[o/4+k]? = some v) (i : Nat) (hi : i < 2) :
      Splat (half (vec s .rcx o) i) v := by
    have get (k : Nat) (hk : k < 8) :
        s.vg.mem.read (s.vg.gpr .rcx + BitVec.ofNat 64 (4*(o/4+k))) 4 = v := by
      have x := hv k hk
      rw [← h.data, words, List.getElem?_map, List.getElem?_range (by omega)] at x
      exact Option.some.inj x
    have eq (j : Nat) (hj : j < 4) : dword (half (vec s .rcx o) i) j = v := by
      unfold vec addr
      rw [read_word _ _ i j hi hj, addOff, show o + 4*(4*i+j) = 4*(o/4+(4*i+j)) by omega]
      exact get _ (by omega)
    exact ⟨eq 0 (by decide), eq 2 (by decide)⟩
  have inv := data (invOff n) 58728449 (by unfold invOff; split <;> simp)
    (by intro k hk; unfold qwords invOff; split <;> interval_cases k <;> rfl)
  have q := data (qOff n) 8380417 (by unfold qOff; split <;> simp)
    (by intro k hk; unfold qwords qOff; split <;> interval_cases k <;> rfl)
  have go : ∃ u, Runs [.endbr64, load .xmm0 .rcx (invOff n), load .xmm1 .rcx (qOff n),
        .vg (.alu32 .xor .rax (.reg .rax))] s u ∧ Cursor s n 0 u ∧ u.vg.gpr .rax = 0 := by
    refine stepInstr (u := s) rfl ?_
    refine stepInstr (fetch ?_) ?_
    · exact access _ (by unfold invOff; split <;> simp)
    refine stepInstr (fetch ?_) ?_
    · exact access (qOff n) (by unfold qOff; split <;> simp)
    apply run
    · rfl
    · refine ⟨⟨⟨?_, rfl, rfl, rfl⟩, ⟨fun _ _ => rfl, fun _ h => by omega⟩, ?_, ?_, ?_, rfl, ?_⟩, ?_⟩
      · intro r hr
        have hr' : r ≠ .rax := by simp at hr; exact hr.1
        change (if r = .rax then _ else s.vg.gpr r) = _
        rw [ite_eq_right hr']
      · exact (BitVec.add_zero _).symm
      · exact (BitVec.add_zero _).symm
      · exact (BitVec.add_zero _).symm
      · intro i hi
        interval_cases i <;> exact ⟨inv _ hi, q _ hi⟩
      · change (((s.vg.gpr .rax).setWidth 32 ^^^ (s.vg.gpr .rax).setWidth 32).setWidth 64) = _
        simp
  obtain ⟨u, ⟨_, e⟩, c⟩ := go
  exact ⟨_, u, .block e, c⟩

/-- Both loops end in three pointer advances, an increment and an unsigned compare. -/
def advance (acc : Bool) : List Ins :=
  if acc then
    [.vg (.alu .add .rsi (.imm 64)), .vg (.alu .add .rdx (.imm 64)), .vg (.alu .add .rdi (.imm 64)),
     .vg (.alu32 .add .rax (.imm 1)), .vg (.alu32 .cmp .rax (.imm 16))]
  else
    [.vg (.alu .add .rdi (.imm 96)), .vg (.alu .add .rsi (.imm 96)), .vg (.alu .add .rdx (.imm 96)),
     .vg (.alu32 .add .rax (.imm 1)), .vg (.alu32 .cmp .rax (.imm 10))]

def batch (acc : Bool) : Batch := if acc then .acc else .main
def width (acc : Bool) := 8*(batch acc).count
def limit (acc : Bool) : Nat := if acc then 16 else 10

theorem advance_run (acc : Bool) (s : S) (i : Nat) (hi : i < limit acc) (ctr : s.vg.gpr .rax = BitVec.ofNat 64 i) :
    ∃ u, Runs (advance acc) s u ∧ Preserved s u ∧ u.vg.mem = s.vg.mem ∧
      (∀ r ∈ [Reg.rdi, Reg.rsi, Reg.rdx], u.vg.gpr r = addr s r (4*width acc)) ∧
      u.vg.gpr .rax = BitVec.ofNat 64 (i+1) ∧ u.vg.cf = some (decide (i+1 < limit acc)) ∧
      u.vg.lane .xmm0 = s.vg.lane .xmm0 ∧ u.vg.lane .xmm1 = s.vg.lane .xmm1 := by
  cases acc <;> apply run
  all_goals try rfl
  all_goals
    refine ⟨⟨?_, rfl, rfl, rfl⟩, rfl, ?_, ?_, ?_, rfl, rfl⟩
    · intro r hr
      cases r <;> first | rfl | simp at hr
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    · change (((s.vg.gpr .rax).setWidth 32 + 1).setWidth 64) = _
      rw [ctr]
      simp [limit] at hi
      bv_omega
    · change some (decide (((((s.vg.gpr .rax).setWidth 32 + 1).setWidth 64).setWidth 32).toNat < _)) = _
      rw [ctr]
      simp [limit] at hi ⊢
      bv_omega

def body (acc : Bool) (n : Nat) := (batch acc).code n ++ advance acc

theorem loop_run {s : S} {n : Nat} (h : Pre n s) (acc : Bool) (hb : (batch acc).valid n)
    (m i : Nat) (left : i + m + 1 = limit acc) (u : S) (cur : Cursor s n (width acc*i) u)
    (ctr : u.vg.gpr .rax = BitVec.ofNat 64 i) :
    ∃ t v, Exec I (.loop (.block (body acc n)) (.vg .b)) u t v ∧
      Cursor s n (width acc * limit acc) v := by
  induction m generalizing i u with
  | zero =>
    obtain ⟨v, ⟨_, e⟩, c, _, f⟩ := step i (by omega) u cur ctr
    refine ⟨_, v, .loopExit (.block e) ?_, by rwa [← left, Nat.add_zero]⟩
    change v.vg.cf = _
    rw [f, decide_eq_false (by omega)]
  | succ m ih =>
    obtain ⟨v, ⟨_, e⟩, c, r, f⟩ := step i (by omega) u cur ctr
    obtain ⟨_, w, ew, cw⟩ := ih (i+1) (by omega) v c r
    refine ⟨_, w, .loopNext (.block e) ?_ ew, cw⟩
    change v.vg.cf = _
    rw [f, decide_eq_true (by omega)]
where
  step (i : Nat) (hi : i < limit acc) (u : S) (cur : Cursor s n (width acc*i) u)
      (ctr : u.vg.gpr .rax = BitVec.ofNat 64 i) :
      ∃ v, Runs (body acc n) u v ∧ Cursor s n (width acc*(i+1)) v ∧
        v.vg.gpr .rax = BitVec.ofNat 64 (i+1) ∧ v.vg.cf = some (decide (i+1 < limit acc)) := by
    have bound : width acc*i + 8*(batch acc).count ≤ 256 := by
      cases acc <;> simp [limit, width, batch, Batch.count] at hi ⊢ <;> omega
    obtain ⟨w, e, f, d, g, q⟩ := batch_run h cur _ hb bound
    obtain ⟨v, ev, fv, mv, ptr, rv, cf, iq, qq⟩ := advance_run acc w i hi (by rw [g, ctr])
    have next (r : Reg) (hr : r ∈ [Reg.rdi, Reg.rsi, Reg.rdx]) (a : u.vg.gpr r = addr s r (4*(width acc*i))) :
        v.vg.gpr r = addr s r (4*(width acc*(i+1))) := by
      rw [ptr r hr]
      unfold addr at *
      rw [g, a, addOff, Nat.mul_add, Nat.mul_one, Nat.mul_add]
    refine ⟨v, e.append ev, ⟨(cur.frame.trans f).trans fv, ?_, next _ (by simp) cur.c,
      next _ (by simp) cur.a, next _ (by simp) cur.b, ?_, ?_⟩, rv, cf⟩
    · rw [mv, Nat.mul_add, Nat.mul_one]; exact d
    · cases acc <;> simp [width, batch, Batch.count] <;> omega
    · unfold Constants; rw [iq, qq]; exact q


def Pub (s t : S) : Prop := s.vg.gpr .rdi = t.vg.gpr .rdi ∧ s.vg.gpr .rsi = t.vg.gpr .rsi ∧
  s.vg.gpr .rdx = t.vg.gpr .rdx ∧ s.vg.gpr .rcx = t.vg.gpr .rcx

theorem trace {n : Nat} {prog : Prog I}
    (ct : ConstantTime I (fun _ => True) MlDsaCt.PointwisePublic prog) :
    ConstantTime I (Pre n) Pub prog := by
  intro s t _ _ _ _ _ _ pub
  apply ct _ _ _ _ _ _ trivial trivial
  obtain ⟨a, b, c, d⟩ := pub
  apply taint.Agree.of_agreeV _ rfl
  refine ⟨?_, by simp, by simp, by simp⟩
  intro r hr
  cases r <;> first | assumption | contradiction

/-- An entry with coincident zero inputs and the table in the first 64 bytes. -/
def initial (n : Nat) : S where
  vg := {
    gpr := fun r => if r = .rdi then 4096 else if r = .rcx then 0 else 8192
    cf := none, zf := none, of := none, sf := none
    mem := fun a => if a.toNat < 64 then
      ((qwords n)[a.toNat / 4]!).extractLsb' (8 * (a.toNat % 4)) 8 else 0
    rd := [⟨8192, 1024*n⟩, ⟨8192, 1024*n⟩, ⟨0, if n = 1 then 64 else 2496⟩]
    wr := [⟨4096, 1024⟩] }
  lo := 0

theorem witness (n : Nat) (hn : n ≤ 7) : ∃ s, Pre n s := by
  have sep : (src (initial n) .rsi n).Disjoint (out (initial n)) := by
    intro x hx hy
    change (x - 8192).toNat + 1 ≤ 1024*n at hx
    change (x - 4096).toNat + 1 ≤ 1024 at hy
    bv_omega
  have zero (k : Nat) (hk : k < 256*n) : input (initial n) .rsi k = 0 := by
    change ((initial n).vg.mem.read (8192 + BitVec.ofNat 64 (4*k)) 4).toInt = 0
    have e : (initial n).vg.mem.read (8192 + BitVec.ofNat 64 (4*k)) 4 = 0 := by
      apply Mem.read_eq_of_bytes
      intro i hi
      simp only [initial]
      split
      · bv_omega
      · interval_cases i <;> rfl
    rw [e]; rfl
  refine ⟨initial n, rfl, rfl, sep, sep, ?_, by change 4096 % 32 = 0; decide,
    by change 8192 % 32 = 0; decide, by change 8192 % 32 = 0; decide,
    by change 0 % 32 = 0; decide, ?_, ?_, ?_⟩
  · intro x hx hy
    change (x - 0).toNat + 1 ≤ if n = 1 then 64 else 2496 at hx
    have : (if n = 1 then 64 else 2496) ≤ 2496 := by split <;> decide
    change (x - 4096).toNat + 1 ≤ 1024 at hy
    bv_omega
  · change words (fun a => if a.toNat < 64 then
      ((qwords n)[a.toNat / 4]!).extractLsb' (8 * (a.toNat % 4)) 8 else 0) 0 = qwords n
    unfold qwords; split <;> decide +kernel
  · intro k hk
    rw [zero k hk, abs_zero]; split <;> decide
  · intro k hk
    change |input (initial n) .rsi k| ≤ _
    rw [zero k hk, abs_zero]; decide

theorem finish (s : S) : ∃ u, Runs [v .vzeroupper] s u ∧ Preserved s u ∧ u.vg.mem = s.vg.mem := by
  apply run
  · rfl
  exact ⟨⟨fun _ _ => rfl, rfl, rfl, rfl⟩, rfl⟩

theorem acc_correct_asm (n : Nat) (hn : 2 ≤ n) (hn' : n ≤ 7)
    (ct : ConstantTime I (fun _ => True) MlDsaCt.PointwisePublic (pointwiseAcc n)) :
    (∀ s, Pre n s → ∃ t u, Exec I (pointwiseAcc n) s t u ∧ Post n s u) ∧
      ConstantTime I (Pre n) Pub (pointwiseAcc n) ∧ ∃ s, Pre n s := by
  refine ⟨?_, trace ct, witness n hn'⟩
  intro s h
  obtain ⟨_, u, e, c, r⟩ := init_run h
  simp only [invOff, qOff, ite_eq_right (show n ≠ 1 by omega)] at e
  obtain ⟨_, v, ev, cv⟩ := loop_run h true ⟨hn, hn'⟩ 15 0 rfl u (by simpa using c) r
  obtain ⟨w, ⟨_, ew⟩, fw, mw⟩ := finish v
  have eq : body true n = accBody n := by
    change (((accumulate (n-1) ++ _) ++ _) ++ _) = (accumulate (n-1) ++ _ ++ _)
    simp only [List.append_assoc]
    rfl
  rw [eq] at ev
  exact ⟨_, w, .seq e (.seq ev (.block ew)), cv.frame.trans fw, by rw [mw]; exact cv.done⟩

theorem mldsa_pointwise_correct :
    (∀ s, Pre 1 s → ∃ t u, Exec I Rind.X86_64.MlDsa.pointwise s t u ∧ Post 1 s u) ∧
      ConstantTime I (Pre 1) Pub Rind.X86_64.MlDsa.pointwise ∧ ∃ s, Pre 1 s := by
  refine ⟨?_, trace MlDsaCt.pointwise_ct, witness 1 (by decide)⟩
  intro s h
  obtain ⟨_, u, e, c, r⟩ := init_run h
  obtain ⟨_, w, ew, cw⟩ := loop_run h false rfl 9 0 rfl u (by simpa using c) r
  obtain ⟨y, ey, fy, dy, _⟩ := batch_run h cw .tail rfl (by decide)
  obtain ⟨z, ez, fz, mz⟩ := finish y
  obtain ⟨_, endRun⟩ := ey.append ez
  exact ⟨_, z, .seq e (.seq ew (.block endRun)), (cw.frame.trans fy).trans fz, by rw [mz]; exact dy⟩

theorem mldsa_pointwise_acc_l4_correct :
    (∀ s, Pre 4 s → ∃ t u, Exec I (pointwiseAcc 4) s t u ∧ Post 4 s u) ∧
      ConstantTime I (Pre 4) Pub (pointwiseAcc 4) ∧ ∃ s, Pre 4 s :=
  acc_correct_asm 4 (by decide) (by decide) MlDsaCt.pointwise_acc_l4_ct

theorem mldsa_pointwise_acc_l5_correct :
    (∀ s, Pre 5 s → ∃ t u, Exec I (pointwiseAcc 5) s t u ∧ Post 5 s u) ∧
      ConstantTime I (Pre 5) Pub (pointwiseAcc 5) ∧ ∃ s, Pre 5 s :=
  acc_correct_asm 5 (by decide) (by decide) MlDsaCt.pointwise_acc_l5_ct

theorem mldsa_pointwise_acc_l7_correct :
    (∀ s, Pre 7 s → ∃ t u, Exec I (pointwiseAcc 7) s t u ∧ Post 7 s u) ∧
      ConstantTime I (Pre 7) Pub (pointwiseAcc 7) ∧ ∃ s, Pre 7 s :=
  acc_correct_asm 7 (by decide) (by decide) MlDsaCt.pointwise_acc_l7_ct

end rind.x86_64.point
