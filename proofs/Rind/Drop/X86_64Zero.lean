module
public import Rind.Drop.X86_64
public import Rind.X86_64.Kraken.Places
public import RindIsa.X86_64.Zero
import VerifiedGarbage.Proof.Framework.Inline
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# The release wipes on Kraken

`zero_bytes_sse2` and `zero_bytes_avx2` meet the contract `Wipes`, from
`Rind.X86_64.Zero.correct` and Kraken's own semantics of the instructions that
theorem is about. So `Loaded` assumes neither.
-/

namespace Rind.Drop.X86_64
open VG Rind.X86_64 Rind.X86_64.Ground

/-- Where a wipe stands in a program. It names no symbol and leaves the stack alone. -/
abbrev Stands (p : Program) [Kraken.WellFormedLayout p] := Places { addr := fun _ => 0 } p

variable {p : Program} [Kraken.WellFormedLayout p]

theorem stands_path {c : VG.Prog isa} {start stop : Int64} (at' : Stands p c start stop) (free : c.calls = [])
    (still : c.all (fun i => !isa.writesSp i) = true) {base : DataMem} {s t : State} {l : List Leak}
    (e : Exec isa c s l t) : ∃ m, Path base p start s m stop t := by
  have plain : Linkage.Holds { addr := fun _ => 0 } base s := by
    constructor <;> intro _ <;> (try intro h) <;> contradiction
  obtain ⟨_, e, _⟩ := Exec.retrace (f := addrs) (f' := leaks) (fun _ h s => (leaks_quiet h s).symm) e
  obtain ⟨m, run⟩ := at'.follow free (.inl still) e
  exact ⟨m, at'.path plain run⟩

/-! ## The code -/

/-- The proven Kraken form of an instruction. -/
def ast (i : Rind.X86_64.Instr) : Directive :=
  match translate i with
  | some j => .instr j.val
  | none => .label "no Kraken form"

/-- `Rind.Zero.Phase.prog`, as `rind-asm` lays it out. -/
def phaseCode (n : Nat) (store : VG.X86_64.Instr) (again done : String) : Program :=
  let imm := VG.X86_64.Src.imm (BitVec.ofNat 32 n)
  [ast (.vg (.alu .cmp .rsi imm)), .instr (.regular .W64 .W64 (.jcc .c done)), .label again,
   ast (.vg store), ast (.vg (.alu .add .rdi imm)), ast (.vg (.alu .sub .rsi imm)),
   ast (.vg (.alu .cmp .rsi imm)), .instr (.regular .W64 .W64 (.jcc .nc again)), .label done]

def leafName (avx : Bool) : String := if avx then avx2 else sse2

/-- A release wipe's Kraken program: its label, `Rind.X86_64.Zero.prog avx` and `ret`. -/
def leaf (avx : Bool) : Program :=
  let at' := place (leafName avx)
  .label (leafName avx) ::
  ast (if avx then .vg (.vop (.vbin .vpxor .l256 .xmm0 .xmm0 .xmm0)) else .vg (.xop (.bin .pxor .xmm0 .xmm0))) ::
  ast (.vg (.alu32 .xor .rax (.reg .rax))) ::
  (phaseCode (if avx then 32 else 16) (if avx then .vmovdquStore .l256 {base := .rdi} .xmm0
    else .movdquStore {base := .rdi} .xmm0) (at' 0) (at' 1) ++
  phaseCode 8 (.store {base := .rdi} .rax) (at' 2) (at' 3) ++
  phaseCode 1 (.store8 {base := .rdi} .rax) (at' 4) (at' 5) ++
  (if avx then [ast (.vg (.vop .vzeroupper))] else []) ++ [.instr (.regular .W64 .W64 .ret)])

private theorem addr_label {l : String} {k : Nat} (h : p[k]? = some (.label l)) : addr p (k + 1) = addr p k := by
  have hc : p.toExecutable.program[k]? = some {directive := .label l, size := 0} := by
    simp [Kraken.Layout.apply_getElem?, h, Kraken.Layout.size]
  rw [addr, p.toExecutable.addrOf_succ hc]
  simp

private theorem test_at {c : Rind.X86_64.Cond} {code : CondCode} {l : String} {k : Nat} {yes no : Int64}
    (h : p[k]? = some (.instr (.regular .W64 .W64 (.jcc code l)))) (hc : cc c = some code) (to : At p l yes)
    (next : no = addr p (k + 1)) : Ground.Test p c false (addr p k) yes no := by
  intro base s bit e
  letI := p.toExecutable.labels
  subst next
  rw [Bool.xor_false]
  exact .one h (.branch hc to e)

/-- A run of instructions that `translate` covers. -/
private theorem block_at {items : List Rind.X86_64.Instr} {k : Nat}
    (covered : items.all (fun i => (translate i).isSome) = true)
    (h : ∀ (i : Nat) d, (items.map ast)[i]? = some d → p[k + i]? = some d) :
    Ground.Block { addr := fun _ => 0 } p (addr p k) items (addr p (k + items.length)) := by
  induction items generalizing k with
  | nil => intro _ _ _ _ _ _ r; cases r; exact .nil
  | cons i items ih =>
    intro _ _ _ _ _ holds r
    simp only [List.all_cons, Bool.and_eq_true] at covered
    obtain ⟨j, tr⟩ := Option.isSome_iff_exists.mp covered.1
    have here : p[k]? = some (.instr j.val) := h 0 _ (by simp [ast, tr])
    have rest : Ground.Block { addr := fun _ => 0 } p (addr p (k + 1)) items (addr p (k + 1 + items.length)) :=
      ih covered.2 fun i d hd => by
        rw [show k + 1 + i = k + (i + 1) by omega]
        exact h (i + 1) d (by simpa using hd)
    rw [show k + 1 + items.length = k + (i :: items).length by simp only [List.length_cons]; omega] at rest
    cases r with
    | cons e kept tail =>
      letI := p.toExecutable.labels
      exact .seq (.one here ((Placed.plain tr).edge holds e kept)) (rest (holds.exec e) tail)

private def phase_at {n : Nat} {store : VG.X86_64.Instr} {again done : String} {k : Nat}
    (covered : [(.vg (.alu .cmp .rsi (.imm (BitVec.ofNat 32 n))) : Rind.X86_64.Instr), .vg store,
      .vg (.alu .add .rdi (.imm (BitVec.ofNat 32 n))), .vg (.alu .sub .rsi (.imm (BitVec.ofNat 32 n)))].all
      (fun i => (translate i).isSome) = true)
    (h : ∀ (i : Nat) d, (phaseCode n store again done)[i]? = some d → p[k + i]? = some d) :
    Stands p (Zero.phase n store).prog (addr p k) (addr p (k + 9)) :=
  have loop := addr_label (h 2 _ rfl)
  have fin := addr_label (h 8 _ rfl)
  have cmp (j : Nat) (hj : p[j]? = some (ast (.vg (.alu .cmp .rsi (.imm (BitVec.ofNat 32 n)))))) :
      Ground.Block { addr := fun _ => 0 } p (addr p j) [.vg (.alu .cmp .rsi (.imm (BitVec.ofNat 32 n)))] (addr p (j + 1)) :=
    block_at (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at covered ⊢; exact covered.1)
      fun i d hd => by
        cases i with
        | zero => simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hd; exact hd ▸ hj
        | succ i => simp at hd
  have step : Ground.Block { addr := fun _ => 0 } p (addr p (k + 3)) [.vg store,
      .vg (.alu .add .rdi (.imm (BitVec.ofNat 32 n))), .vg (.alu .sub .rsi (.imm (BitVec.ofNat 32 n)))]
      (addr p (k + 6)) :=
    block_at (k := k + 3) (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at covered ⊢; exact covered.2)
      fun i d hd => by
        match i with
        | 0 => simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hd; exact hd ▸ h 3 _ rfl
        | 1 => simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hd
               exact hd ▸ h 4 _ rfl
        | 2 => simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hd
               exact hd ▸ h 5 _ rfl
        | i + 3 => simp at hd
  .seq (.block (cmp k (h 0 _ rfl))) <|
    .ite false (test_at (h 1 _ rfl) rfl (label_at (h 8 _ rfl)) loop)
      (.block fun _ r => by cases r; exact .nil) <|
      .loop (fun _ _ => .nil) false (.seq (.block step) (.block (cmp (k + 6) (h 6 _ rfl))))
        (test_at (h 7 _ rfl) rfl (label_at (h 2 _ rfl)) fin)

/-! ## The contract -/

private def Kept (r : VG.X86_64.Reg) : Bool :=
  match r with
  | .rbx | .rbp | .rsp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

private def kept (s : State) : VG.X86_64.Reg → BitVec 64 := fun r => if Kept r then s.vg.gpr r else 0

/-- The instructions of the wipes, none of which writes a register the ABI keeps. -/
private def leaves : VG.X86_64.Instr → Bool
  | .alu .cmp _ (.imm _) | .movdquStore .. | .vmovdquStore .l256 .. | .store .. | .store8 ..
  | .xop (.bin .pxor ..) | .vop (.vbin .vpxor ..) | .vop .vzeroupper => true
  | .alu .add d (.imm _) | .alu .sub d (.imm _) | .alu32 .xor d (.reg _) => !Kept d
  | _ => false

private theorem set_kept {s : VG.X86_64.State} {d r : VG.X86_64.Reg} {v : BitVec 64} (h : (!Kept d) = true)
    (hr : Kept r = true) : (s.setReg d v).gpr r = s.gpr r :=
  ite_eq_right (by rintro rfl; rw [hr] at h; cases h)

private theorem leaves_kept {i : VG.X86_64.Instr} (ok : leaves i = true) {s t : VG.X86_64.State}
    (h : VG.X86_64.exec i s = some t) {r : VG.X86_64.Reg} (hr : Kept r = true) : t.gpr r = s.gpr r := by
  unfold leaves at ok
  split at ok <;> (try contradiction) <;>
    simp only [VG.X86_64.exec, VG.X86_64.execAlu, VG.X86_64.readSrc, VG.X86_64.State.store128,
      VG.X86_64.State.store256, VG.X86_64.State.store64, VG.X86_64.State.store8, Option.bind_some] at h
  all_goals first
    | (cases h; exact set_kept ok hr)
    | (cases h; rfl)
    | (split at h <;> cases h; rfl)
    | skip

private theorem zero_kept {avx : Bool} {s t : State} {l} (e : Exec isa (Zero.prog avx) s l t) : kept t = kept s := by
  refine e.keep kept (ok := fun i => ∃ j, i = Rind.X86_64.Instr.vg j ∧ leaves j = true) ?_ (fun _ h => by cases h) ?_
    (.inl (by cases avx <;> rfl))
  · rintro _ s t ⟨j, rfl, ok⟩ h
    simp only [exec, Option.map_eq_some_iff] at h
    obtain ⟨g, h, rfl⟩ := h
    funext r
    simp only [kept]
    split
    · next hr => exact leaves_kept ok h hr
    · rfl
  · intro i hi
    have all : (instrs (Zero.prog avx)).all (fun | Rind.X86_64.Instr.vg j => leaves j | _ => false) = true := by cases avx <;> rfl
    have := List.all_eq_true.mp all i hi
    split at this
    · next j => exact ⟨j, rfl, this⟩
    · cases this

/-- A machine's registers and memory as RindIsa sees them, with only the
range at `rdi` writable. -/
private def stateOf (k : MachineData) (m : VG.Mem) : State where
  vg := {
    gpr := fun r => gpr k (reg r)
    cf := some k.status.cf, zf := some k.status.zf, sf := some k.status.sf, of := some k.status.of
    xmm := fun r => (k.zmms.get512 (vec r)).extractLsb' 0 128
    ymmHi := fun r => (k.zmms.get512 (vec r)).extractLsb' 128 128
    zmmHi := fun r => (k.zmms.get512 (vec r)).extractLsb' 256 256
    ymmH := fun r => (k.zmms.get512 (high r)).extractLsb' 0 256
    zmmHiH := fun r => (k.zmms.get512 (high r)).extractLsb' 256 256
    mem := m, rd := [], wr := [⟨gpr k .rdi, (gpr k .rsi).toNat⟩] }
  lo := 0

private theorem halves (v : BitVec 512) : v = v.extractLsb' 256 256 ++ v.extractLsb' 0 256 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp [*]
  · simp [show i - 256 < 256 by omega, show 256 + (i - 256) = i by omega]

private theorem quarters (v : BitVec 512) :
    v = v.extractLsb' 256 256 ++ (v.extractLsb' 128 128 ++ v.extractLsb' 0 128) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · split
    · simp [*]
    · simp [show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
  · simp [show i - 256 < 256 by omega, show 256 + (i - 256) = i by omega]

private theorem stateOf_matches {k : MachineData} {m : VG.Mem} (bytes : Bytes m k.dmem)
    (value : Backed k.dmem (gpr k .rdi) (gpr k .rsi).toNat) : Matches (stateOf k m).vg k where
  gpr _ := rfl
  zmm r := quarters _
  upper r := halves _
  cf _ h := Option.some.inj h
  of _ h := Option.some.inj h
  zf _ h := Option.some.inj h
  sf _ h := Option.some.inj h
  bytes := bytes
  regions := by
    rintro x n ⟨r, hr, c⟩
    simp only [stateOf, List.nil_append, List.mem_singleton] at hr
    subst hr
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · exact ⟨Nat.le_of_lt x.isLt, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · have := value.part (i := (x - gpr k .rdi).toNat) c pos
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [Kraken.WellFormedLayout p] in
private theorem within {code before part after : Program} {k : Nat} (eq : code = before ++ (part ++ after))
    (h : ∀ (i : Nat) d, code[i]? = some d → p[k + i]? = some d) (i : Nat) (d : Directive) (hd : part[i]? = some d) :
    p[k + before.length + i]? = some d := by
  rw [Nat.add_assoc]
  refine h _ d ?_
  have lt := (List.getElem?_eq_some_iff.mp hd).1
  rwa [eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left lt]

/-- `Zero.prog avx` is `leaf avx` between its label and its `ret`. -/
private def leaf_at {avx : Bool} {k : Nat} (h : ∀ (i : Nat) d, (leaf avx)[i]? = some d → p[k + i]? = some d) :
    Stands p (Zero.prog avx) (addr p (k + 1)) (addr p (k + if avx then 31 else 30)) := by
  cases avx with
  | false =>
    refine .seq (m := addr p (k + 3)) (.block ?_) <| .seq (m := addr p (k + 12)) ?_ <|
      .seq (m := addr p (k + 21)) ?_ <| .seq (m := addr p (k + 30)) ?_ <| .block fun _ r => by cases r; exact .nil
    · refine block_at (k := k + 1) ?_ ?_
      · rfl
      · exact within (before := (leaf false).take 1) (after := (leaf false).drop 3) rfl h
    · exact phase_at (k := k + 3) rfl (within (before := (leaf false).take 3) (after := (leaf false).drop 12) rfl h)
    · exact phase_at (k := k + 12) rfl (within (before := (leaf false).take 12) (after := (leaf false).drop 21) rfl h)
    · exact phase_at (k := k + 21) rfl (within (before := (leaf false).take 21) (after := (leaf false).drop 30) rfl h)
  | true =>
    refine .seq (m := addr p (k + 3)) (.block ?_) <| .seq (m := addr p (k + 12)) ?_ <|
      .seq (m := addr p (k + 21)) ?_ <| .seq (m := addr p (k + 30)) ?_ <| .block ?_
    · refine block_at (k := k + 1) ?_ ?_
      · rfl
      · exact within (before := (leaf true).take 1) (after := (leaf true).drop 3) rfl h
    · exact phase_at (k := k + 3) rfl (within (before := (leaf true).take 3) (after := (leaf true).drop 12) rfl h)
    · exact phase_at (k := k + 12) rfl (within (before := (leaf true).take 12) (after := (leaf true).drop 21) rfl h)
    · exact phase_at (k := k + 21) rfl (within (before := (leaf true).take 21) (after := (leaf true).drop 30) rfl h)
    · refine block_at (k := k + 30) ?_ ?_
      · rfl
      · exact within (before := (leaf true).take 30) (after := (leaf true).drop 31) rfl h

/-- A program that holds the release wipe `leaf avx` meets its contract. -/
theorem leaf_wipes {avx : Bool} (held : ∃ k : Nat, ∀ (i : Nat) d, (leaf avx)[i]? = some d → p[k + i]? = some d) :
    ∃ pc, At p (leafName avx) pc ∧ Wipes p pc := by
  obtain ⟨k, held⟩ := held
  refine ⟨_, label_at (held 0 _ rfl), fun s ra m called value apart => ?_⟩
  have rel := stateOf_matches called.bytes value
  obtain ⟨t, l, run, mem, _⟩ := Zero.correct avx (stateOf s m) rfl
  obtain ⟨_, path⟩ := stands_path (leaf_at held) (by cases avx <;> rfl) (by cases avx <;> rfl) (base := s.dmem) run
  have same := zero_kept run
  have reg' (r : VG.X86_64.Reg) (hr : Kept r = true) : t.vg.gpr r = gpr s (reg r) := by
    have : t.vg.gpr r = (stateOf s m).vg.gpr r := by simpa only [kept, hr, ↓reduceIte] using congrFun same r
    exact this
  refine eventually_trans _ _ _ _ (path.functional (fun _ h => h) rel) ?_
  rintro ⟨z, _⟩ ⟨rfl, df, ext, rz⟩
  have g (r : VG.X86_64.Reg) (hr : Kept r = true) : gpr z (reg r) = gpr s (reg r) := (rz.gpr r).trans (reg' r hr)
  have sp : gpr z .rsp = gpr s .rsp := g .rsp rfl
  have mem : t.vg.mem = Rind.Zero.wipe m (gpr s .rdi) (gpr s .rsi).toNat := mem
  have bytes : Bytes (Rind.Zero.wipe m (gpr s .rdi) (gpr s .rsi).toNat) z.dmem := mem ▸ rz.bytes
  refine run_ret (held (if avx then 31 else 30) _ (by cases avx <;> rfl)) bytes (sp ▸ called.top.mono ext) (pc := ra) ?_ ?_
  · rw [sp, ← called.ra]
    refine Mem.readW_congr fun i hi => ?_
    simp only [Rind.Zero.wipe, apart i hi, ↓reduceIte]
  · refine ⟨⟨rfl, ?_, fun r hr => ?_, df⟩, ext, bytes⟩
    · simp only [gpr, gpr_set, ↓reduceIte]
      rw [show z.regs.get64 .rsp = _ from sp]
    · simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact g .rbx rfl
      · exact g .rbp rfl
      · exact g .r12 rfl
      · exact g .r13 rfl
      · exact g .r14 rfl
      · exact g .r15 rfl

end Rind.Drop.X86_64
