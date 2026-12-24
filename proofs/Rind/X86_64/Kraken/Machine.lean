module
public import Rind.X86_64.Kraken.Link

/-!
# A machine and a site for an entry state

Every premise of a bound routine can be met at once. `machine_exists` builds
the Kraken machine a model state describes, and `Site.beside` links a text
and the functions it calls one after another, from the one symbol they name.
-/

@[expose] public section
namespace Rind.X86_64.Ground

/-- The memory that maps just the addresses `as`. -/
def image (m : VG.Mem) : List VG.Addr → DataMem
  | [] => ∅
  | a :: as => (image m as).insert a (.ofBitVec (m a))

theorem image_mem {m : VG.Mem} {as : List VG.Addr} {a : VG.Addr} (h : a ∈ as) : a ∈ image m as := by
  induction h with
  | head => exact Std.ExtHashMap.mem_insert_self
  | tail _ _ ih => exact Std.ExtHashMap.mem_insert.mpr (.inr ih)

theorem image_bytes (m : VG.Mem) (as : List VG.Addr) : Bytes m (image m as) := by
  induction as with
  | nil => intro a b h; simp [image] at h
  | cons a as ih =>
    intro x b h
    rw [image, Std.ExtHashMap.getElem?_insert] at h
    split at h
    · rename_i same
      cases h
      rw [eq_of_beq same]
    · exact ih x b h

/-- The registers of `s`, and its flags with the ones it leaves unknown clear. -/
def machine (s : Cpu) (d : DataMem) : MachineData where
  regs :=
    { rax := .ofBitVec (s.gpr .rax), rbx := .ofBitVec (s.gpr .rbx), rcx := .ofBitVec (s.gpr .rcx)
      rdx := .ofBitVec (s.gpr .rdx), rsi := .ofBitVec (s.gpr .rsi), rdi := .ofBitVec (s.gpr .rdi)
      rsp := .ofBitVec (s.gpr .rsp), rbp := .ofBitVec (s.gpr .rbp), r8 := .ofBitVec (s.gpr .r8)
      r9 := .ofBitVec (s.gpr .r9), r10 := .ofBitVec (s.gpr .r10), r11 := .ofBitVec (s.gpr .r11)
      r12 := .ofBitVec (s.gpr .r12), r13 := .ofBitVec (s.gpr .r13), r14 := .ofBitVec (s.gpr .r14)
      r15 := .ofBitVec (s.gpr .r15) }
  zmms :=
    let low r := s.zmm r
    let high r := s.zmmHiH r ++ s.ymmH r
    { zmm0 := low .xmm0, zmm1 := low .xmm1, zmm2 := low .xmm2, zmm3 := low .xmm3
      zmm4 := low .xmm4, zmm5 := low .xmm5, zmm6 := low .xmm6, zmm7 := low .xmm7
      zmm8 := low .xmm8, zmm9 := low .xmm9, zmm10 := low .xmm10, zmm11 := low .xmm11
      zmm12 := low .xmm12, zmm13 := low .xmm13, zmm14 := low .xmm14, zmm15 := low .xmm15
      zmm16 := high .xmm16, zmm17 := high .xmm17, zmm18 := high .xmm18, zmm19 := high .xmm19
      zmm20 := high .xmm20, zmm21 := high .xmm21, zmm22 := high .xmm22, zmm23 := high .xmm23
      zmm24 := high .xmm24, zmm25 := high .xmm25, zmm26 := high .xmm26, zmm27 := high .xmm27
      zmm28 := high .xmm28, zmm29 := high .xmm29, zmm30 := high .xmm30, zmm31 := high .xmm31 }
  status := ⟨s.cf.getD false, false, false, s.zf.getD false, s.sf.getD false, s.of.getD false⟩
  dmem := d

theorem machine_related (s : Cpu) (d : DataMem) : Related s (machine s d) where
  gpr r := by cases r <;> rfl
  zmm r := by cases r <;> rfl
  upper r := by cases r <;> rfl
  cf b h := by simp [machine, h]
  of b h := by simp [machine, h]
  zf b h := by simp [machine, h]
  sf b h := by simp [machine, h]

/-- Any state whose regions do not wrap describes some machine. -/
theorem machine_exists (s : State) (fits : ∀ r ∈ s.vg.rd ++ reach s, r.base.toNat + r.len ≤ 2 ^ 64) :
    ∃ k : MachineData, Matches s.vg k ∧ Mapped k.dmem s := by
  let as := (s.vg.rd ++ reach s).flatMap fun r => (List.range r.len).map fun i => r.base + BitVec.ofNat 64 i
  have mapped : Mapped (image s.vg.mem as) s := by
    refine ⟨fun r hr x hx => image_mem (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr
      ⟨(x - r.base).toNat, List.mem_range.mpr hx, ?_⟩⟩), fits⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact ⟨machine s.vg (image s.vg.mem as),
    { machine_related s.vg _ with bytes := image_bytes _ _, regions := mapped.regions }, mapped⟩

/-- Whether a text names no symbol but `name`, no further than a gigabyte
into it, and reads no static. -/
def Text.names (T : Text) (name : String) : Bool := T.all fun
  | .instr i _ => match symbol i, i with
    | some m, _ => m.name == name && decide (m.disp.natAbs < 2 ^ 30)
    | none, .rip .. => false
    | none, _ => true
  | _ => true

theorem Text.offset_le (T : Text) (n : Nat) : T.offset n ≤ T.offset T.length := by
  unfold Text.offset
  rw [List.take_length]
  conv => rhs; rw [← List.take_append_drop n T, List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

theorem beside {a : VG.Addr} {disp : Int} {off : Nat} (hd : disp.natAbs < 2 ^ 30) (ho : off < 2 ^ 30) :
    (a + BitVec.ofInt 64 disp - (Int64.ofBitVec a + Int64.ofNat off).toBitVec).toInt = disp - off := by
  rw [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofNat',
    show a + BitVec.ofInt 64 disp - (a + BitVec.ofNat 64 off) = BitVec.ofInt 64 (disp - off) by
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast]
      bv_omega,
    BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem symbol_alignment {i : Instr} {m : SymOp} (h : symbol i = some m) : alignment i = 1 := by
  unfold alignment
  split
  · exact nomatch (show none = some m from h)
  · exact nomatch (show none = some m from h)
  · rfl

def Text.labels (T : Text) : List String := T.filterMap fun
  | .label n => some n
  | _ => none

/-- The bytes a text and its return take, one after another. -/
def Text.span (T : Text) : Nat := T.offset T.length + 1

/-- The directives of texts laid one after another from `start`, each before
its return, and the bytes each takes. -/
def laid (L : Linkage) : Int64 → List Text → List (Directive × Nat)
  | _, [] => []
  | start, T :: Ts => (T.mapIdx fun n p => (p.directive L T start n, p.size)) ++
      (.instr (.regular .W64 .W64 .ret), 1) :: laid L (start + .ofNat T.span) Ts

/-- Where the text `i` of them starts, from the first. -/
def before (Ts : List Text) (i : Nat) : Nat := ((Ts.take i).map Text.span).sum

/-- A directive takes the bytes Kraken gives it. -/
def Fits (d : Directive × Nat) : Prop := match d.1 with
  | .instr _ => 0 < d.2
  | .label _ => d.2 = 0
  | .byteArray a => a.size = d.2
  | .word n _ => n = d.2

theorem directive_fits (L : Linkage) (T : Text) (start : Int64) (n : Nat) (p : Piece) :
    Fits (p.directive L T start n, p.size) := by
  have datum (size : Nat) : (Array.replicate (max 1 size) (0xCC : UInt8)).size = max 1 size :=
    Array.size_replicate
  have some_ (size : Nat) : 0 < max 1 size := by omega
  cases p <;> simp only [Piece.directive]
  case instr i size => cases form (T.disp L start n i) i <;> first | exact datum size | exact some_ size
  case jcc c to size => cases cc c <;> first | exact datum size | exact some_ size
  case label => rfl
  all_goals exact some_ _

theorem laid_fits (L : Linkage) (Ts : List Text) (start : Int64) : ∀ d ∈ laid L start Ts, Fits d := by
  induction Ts generalizing start with
  | nil => exact fun _ h => nomatch h
  | cons T Ts ih =>
    intro d h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨n, _, rfl⟩ := List.mem_mapIdx.mp h; exact directive_fits ..
    · rcases List.mem_cons.mp h with rfl | h
      · exact Nat.one_pos
      · exact ih _ d h

theorem laid_labels (L : Linkage) (Ts : List Text) (start : Int64) :
    Kraken.Program.labels ((laid L start Ts).map Prod.fst) = Ts.flatMap Text.labels := by
  have one (T' T : Text) (start : Int64) (n : Nat) :
      Kraken.Program.labels ((T'.mapIdx fun i p => (p.directive L T start (i + n), p.size)).map Prod.fst) =
        Text.labels T' := by
    induction T' generalizing n with
    | nil => rfl
    | cons p T' ih =>
      have ih := ih (n + 1)
      simp only [Kraken.Program.labels, Text.labels, List.mapIdx_cons, List.map_cons, List.filterMap_cons,
        Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 n] at ih ⊢
      rw [ih]
      cases p <;> simp only [Piece.directive]
      case instr i _ => cases form (T.disp L start n i) i <;> rfl
      case jcc c _ _ => cases cc c <;> rfl
  induction Ts generalizing start with
  | nil => rfl
  | cons T Ts ih =>
    rw [List.flatMap_cons, ← ih (start + .ofNat T.span), ← one T T start 0]
    simp only [laid, List.map_append, List.map_cons, Kraken.Program.labels, List.filterMap_append,
      List.filterMap_cons, Nat.add_zero]

theorem laid_size (L : Linkage) (Ts : List Text) (start : Int64) :
    ((laid L start Ts).map Prod.snd).sum = (Ts.map Text.span).sum := by
  induction Ts generalizing start with
  | nil => rfl
  | cons T Ts ih =>
    have own : ((T.mapIdx fun n p => (p.directive L T start n, p.size)).map Prod.snd) = T.map Piece.size := by
      apply List.ext_getElem? ; intro i
      simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]; rfl
    simp only [laid, List.map_append, List.sum_append, own, List.map_cons, List.sum_cons, ih, Text.span,
      Text.offset, List.take_length]
    omega

/-- The directives before the text `i` of them. -/
def index (Ts : List Text) (i : Nat) : Nat := ((Ts.take i).map (·.length + 1)).sum

/-- Texts laid one after another are each where `before` says. -/
theorem laid_sits {L : Linkage} {prog : Program} [Kraken.WellFormedLayout prog] :
    ∀ (Ts : List Text) (k : Nat) {start : Int64} (_ : (span prog k).lower = start)
      (_ : ∀ n d, (laid L start Ts)[n]? = some d → prog[k + n]? = some d.1 ∧ Kraken.Layout.size (p := prog) (k + n) = d.2)
      (_ : ∀ i T, Ts[i]? = some T → Linkable L T (start + .ofNat (before Ts i))),
      ∀ i T, Ts[i]? = some T → Whole L T prog (k + index Ts i) ∧
        (span prog (k + index Ts i)).lower = start + .ofNat (before Ts i)
  | [], _, _, _, _, _, _, _, h => nomatch h
  | T :: Ts, k, start, at_, here, linkable, i, T', h => by
    have zero : start + Int64.ofNat (before (T :: Ts) 0) = start := by simp [before]
    have own {n} {p : Piece} (h : T[n]? = some p) : (laid L start (T :: Ts))[n]? = some (p.directive L T start n, p.size) := by
      have lt := (List.getElem?_eq_some_iff.mp h).1
      rw [laid, List.getElem?_append_left (by simpa using lt), List.getElem?_mapIdx, h]; rfl
    have ret : (laid L start (T :: Ts))[T.length]? = some (.instr (.regular .W64 .W64 .ret), 1) := by
      rw [laid, List.getElem?_append_right (by simp)]; simp
    have S : Sits L T prog k := {
      here := fun h => at_.symm ▸ (here _ _ (own h)).1
      size := fun h => (here _ _ (own h)).2
      linkable := by rw [at_, ← zero]; exact linkable 0 T rfl }
    cases i with
    | zero => cases h; exact ⟨⟨S, (here _ _ ret).1⟩, by rw [zero]; exact at_⟩
    | succ i =>
      have next : (span prog (k + (T.length + 1))).lower = start + .ofNat T.span := by
        have step : prog.toExecutable.program[k + T.length]? =
            some ⟨.instr (.regular .W64 .W64 .ret), Kraken.Layout.size (p := prog) (k + T.length)⟩ := by
          simp only [Kraken.Layout.apply, List.getElem?_mapIdx, (here _ _ ret).1, Option.map_some]
        have end_ := S.lower (Nat.le_refl _)
        simp only [span] at end_ at_ ⊢
        rw [← Nat.add_assoc, Kraken.Executable.addrOf_succ _ step, end_, (here _ _ ret).2]
        simp only [Sits.pc, Text.pc, span, at_, Text.span]
        rw [Int64.ofNat_add, Int64.add_assoc]
      have moved (j) : start + Int64.ofNat (before (T :: Ts) (j + 1)) = start + .ofNat T.span + .ofNat (before Ts j) := by
        rw [Int64.add_assoc, ← Int64.ofNat_add]; simp [before]
      rw [moved, show k + index (T :: Ts) (i + 1) = k + (T.length + 1) + index Ts i by simp [index, Nat.add_assoc]]
      refine laid_sits Ts (k + (T.length + 1)) next (fun n d h => ?_) (fun i T h => moved i ▸ linkable (i + 1) T h) i T' h
      have := here (T.length + 1 + n) d (by
        rw [laid, List.getElem?_append_right (by simp; omega)]
        simp only [List.length_mapIdx, show T.length + 1 + n - T.length = n + 1 by omega, List.getElem?_cons_succ]
        exact h)
      rwa [← Nat.add_assoc] at this

theorem before_le {Ts : List Text} {i : Nat} {T : Text} (h : Ts[i]? = some T) :
    before Ts i + T.span ≤ (Ts.map Text.span).sum := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have split : (Ts.map Text.span).sum = before Ts i + ((Ts.drop i).map Text.span).sum := by
    rw [before, ← List.sum_append, ← List.map_append, List.take_append_drop]
  rw [split, List.drop_eq_getElem_cons lt, List.map_cons, List.sum_cons]
  omega

/-- A text that `names` one symbol links anywhere within a gigabyte of it. -/
theorem Text.names_linkable {T : Text} {name : String} (ok : T.names name = true) {L : Linkage} {o : Nat}
    (small : o + T.span ≤ 2 ^ 30) : Linkable L T (.ofBitVec (L.addr name) + .ofNat o) where
  near {n i size} here a ha := by
    have fits := List.all_eq_true.mp ok _ (List.mem_of_getElem? here)
    have off := T.offset_le (n + 1)
    simp only at fits
    unfold target at ha
    split at ha <;> rename_i sym
    · rw [sym] at fits
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fits
      cases ha
      rw [fits.1, Text.pc, Int64.add_assoc, ← Int64.ofNat_add]
      unfold Text.span at small
      have far := Ground.beside (a := L.addr name) fits.2 (off := o + T.offset (n + 1)) (by omega)
      omega
    · rw [sym] at fits; cases fits
    · cases ha
  aligned {i size} here a ha := by
    have fits := List.all_eq_true.mp ok _ here
    simp only at fits
    cases sym : symbol i with
    | some m => rw [symbol_alignment sym, Nat.mod_one]
    | none =>
      rw [sym] at fits
      unfold target at ha
      rw [sym] at ha
      split at ha <;> first | cases fits | cases ha
      rename_i h; cases h

/-- Whether a text and the functions it calls link one after another beside
the one symbol they name: they take less than a gigabyte, read no static and
share no label, and no two names are the same. -/
def Text.links (T : Text) (N : Needs) (lib : Library) : Bool :=
  let Ts := T :: lib.map Prod.snd
  decide ((Ts.map Text.span).sum < 2 ^ 30) && Ts.all (·.names (N.symbols.headD "")) &&
    decide (Ts.flatMap Text.labels).Nodup && decide (lib.map Prod.fst).Nodup &&
    lib.all fun f => !("" :: N.symbols).contains f.1

/-- The program that holds just those texts, from `start`. -/
def lay (L : Linkage) (start : Int64) (Ts : List Text) : Program := (laid L start Ts).map Prod.fst

section Lay
variable {L : Linkage} {start : Int64} {Ts : List Text}

@[implicit_reducible]
def lay.sizes (L : Linkage) (start : Int64) (Ts : List Text) : Kraken.Layout (lay L start Ts) :=
  { start, instrSize := fun n => max 1 (((laid L start Ts)[n]?.map Prod.snd).getD 1), instrSize_pos := fun _ => by omega }

theorem lay.here {n : Nat} {d : Directive × Nat} (h : (laid L start Ts)[n]? = some d) :
    (lay L start Ts)[n]? = some d.1 ∧
      (letI := lay.sizes L start Ts; Kraken.Layout.size (p := lay L start Ts) n = d.2) := by
  letI := lay.sizes L start Ts
  have at_ : (lay L start Ts)[n]? = some d.1 := by simp only [lay, List.getElem?_map, h, Option.map_some]
  have fits := laid_fits L Ts start d (List.mem_of_getElem? h)
  refine ⟨at_, ?_⟩
  obtain ⟨j, size⟩ := d
  simp only [Kraken.Layout.size, at_]
  cases j with
  | instr => change max 1 (((laid L start Ts)[n]?.map Prod.snd).getD 1) = size; rw [h]; exact Nat.max_eq_right fits
  | label => exact Eq.symm fits
  | byteArray | word => exact fits

@[implicit_reducible]
def lay.layout (L : Linkage) (start : Int64) {Ts : List Text} (small : (Ts.map Text.span).sum < 2 ^ 64)
    (labels : (Ts.flatMap Text.labels).Nodup) : Kraken.WellFormedLayout (lay L start Ts) :=
  { lay.sizes L start Ts with
    no_overflow := by
      letI := lay.sizes L start Ts
      have all : ((lay L start Ts).mapIdx fun i _ => Kraken.Layout.size (p := lay L start Ts) i) =
          (laid L start Ts).map Prod.snd := by
        apply List.ext_getElem?; intro i
        simp only [List.getElem?_mapIdx, List.getElem?_map]
        cases h : (laid L start Ts)[i]? with
        | none => simp [lay, h]
        | some d => simp only [(lay.here h).1, Option.map_some, (lay.here h).2]
      change ((lay L start Ts).mapIdx fun i _ => Kraken.Layout.size (p := lay L start Ts) i).sum < 2 ^ 64
      rw [all, laid_size]
      exact small
    unique_labels := by rw [lay, laid_labels]; exact labels }

/-- Each text sits where `before` says. -/
theorem lay_sits (small : (Ts.map Text.span).sum < 2 ^ 64) (labels : (Ts.flatMap Text.labels).Nodup)
    (linkable : ∀ i T, Ts[i]? = some T → Linkable L T (start + .ofNat (before Ts i))) :
    letI := lay.layout L start small labels
    ∀ i T, Ts[i]? = some T → Whole L T (lay L start Ts) (index Ts i) ∧
      (span (lay L start Ts) (index Ts i)).lower = start + .ofNat (before Ts i) := by
  letI := lay.layout L start small labels
  have := laid_sits (L := L) (prog := lay L start Ts) Ts 0 (start := start) (Kraken.Executable.addrOf_zero _)
    (fun n d h => by rw [Nat.zero_add]; exact lay.here h) linkable
  simpa only [Nat.zero_add] using this

end Lay

/-- A linker may put such a routine right where its symbol starts, its return
next and its functions after that. -/
theorem Site.beside {T : Text} {N : Needs} {lib : Library} (syms : String → VG.Addr) (ok : T.links N lib = true) :
    ∃ S : Site N lib T, S.Returns ∧ ∀ n ∈ N.symbols, S.addr n = syms n := by
  let name := N.symbols.headD ""
  let Ts := T :: lib.map Prod.snd
  simp only [Text.links, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at ok
  obtain ⟨⟨⟨⟨small, named⟩, labels⟩, names⟩, free⟩ := ok
  let addr (n : String) : VG.Addr := match lib.findIdx? (·.1 == n) with
    | some i => syms name + .ofNat 64 (before Ts (i + 1))
    | none => syms n
  have kept {n} (h : n ∈ "" :: N.symbols) : addr n = syms n := by
    have none : lib.findIdx? (·.1 == n) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro f hf
      simp only [beq_eq_false_iff_ne]
      rintro rfl
      exact free f hf h
    simp only [addr, none]
  have own : addr name = syms name := kept (by
    simp only [name]; cases N.symbols <;> simp)
  let L : Linkage := { N with addr }
  let start : Int64 := .ofBitVec (syms name)
  have fits : (Ts.map Text.span).sum < 2 ^ 64 := Nat.lt_trans small (by decide)
  have sits := lay_sits (L := L) (start := start) fits labels fun i T h => by
    have link := Text.names_linkable (named T (List.mem_of_getElem? h)) (L := L) (o := before Ts i)
      (Nat.le_trans (before_le h) (Nat.le_of_lt small))
    rwa [show L.addr (N.symbols.headD "") = syms name from own] at link
  letI := lay.layout L start fits labels
  refine ⟨⟨lay L start Ts, lay.layout L start fits labels, addr, _, (sits 0 T rfl).1.toSits, fun f hf => ?_⟩,
    (sits 0 T rfl).1, fun n hn => kept (.tail _ hn)⟩
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hf
  obtain ⟨S, at_⟩ := sits (i + 1) lib[i].2 (by simp [Ts, List.getElem?_eq_getElem lt])
  refine ⟨_, S, ?_⟩
  have found : lib.findIdx? (·.1 == lib[i].1) = some i := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨lt, by simp, fun j hj => ?_⟩
    have := (List.pairwise_iff_getElem.mp names) j i (by simp; omega) (by simpa using lt) hj
    simpa using this
  rw [at_]
  simp only [addr, found, start, Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofNat']

/-- A state a routine starts from that some machine is in. -/
structure Starts (Pre : State → Prop) (s : State) : Prop where
  pre : Pre s
  fits : ∀ r ∈ s.vg.rd ++ reach s, r.base.toNat + r.len ≤ 2 ^ 64

/-- info: 'Rind.X86_64.Ground.machine_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms machine_exists

end Rind.X86_64.Ground
