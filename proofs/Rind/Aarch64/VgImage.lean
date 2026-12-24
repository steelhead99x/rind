module
public import Rind.Aarch64.VgDispatch
public import Rind.Aarch64.VgWords
public import Rind.Aarch64.SailRun

@[expose] public section
namespace ArmPilot.Routine.Linked
open VG VG.AArch64

/-- Link facts only. Table words stay attached to the source instruction. -/
inductive Words (im : Image) (tables : Tables) : List Instr → Addr → Addr → Prop
  | nil (p : Addr) : Words im tables [] p p
  | word {i is p r} : covered i → Legal i → At im p i → Words im tables is (p+4) r →
      Words im tables (i :: is) p r
  | scalar {sz t n off name ws is p r} : Legal (.ldrTbl sz t n off name ws) → tables name ws →
      At im p (.ldrTbl sz t n off name ws) → Words im tables is (p+4) r →
      Words im tables (.ldrTbl sz t n off name ws :: is) p r
  | quad {t n off name ws is p r} : Legal (.ldrqTbl t n off name ws) → tables name ws →
      At im p (.ldrqTbl t n off name ws) → Words im tables is (p+4) r →
      Words im tables (.ldrqTbl t n off name ws :: is) p r
  | address {d name is p r w w'} : AddressWords d p (im.symbols name) w w' →
      im.fetch p = some w → im.fetch (p + 4) = some w' →
      Words im tables is (p+8) r → Words im tables (.adrSym d name :: is) p r
  | align {k n is p q r pcs} : Legal (.align k) → Padding im p n q pcs →
      Words im tables is q r → Words im tables (.align k :: is) p r

theorem Words.block {im tables is p r} (h : Words im tables is p r) : Block im tables is p r := by
  induction h with
  | nil => exact .nil _
  | word hc hl atPC _ ih => exact .cons (.ordinary atPC hc hl) ih
  | scalar hl present atPC _ ih => exact .cons (.table atPC present (scalar_table _ _ _ _ _ _ hl)) ih
  | quad hl present atPC _ ih => exact .cons (.table atPC present (quad_table _ _ _ _ _ hl)) ih
  | address words hi lo _ ih => exact .cons (.symbol _ _ words hi lo) ih
  | align hl pad _ ih => exact .cons (.align hl pad) ih

/-- An edge can lead into a shared block or leave an out-of-line arm. -/
structure Edge (im : Image) (p q : Addr) where
  off : Int
  reach : -2^25 ≤ off ∧ off < 2^25
  fetch : im.fetch p = (Rind.AArch64.jumpWord off).map (BitVec.ofNat 32)
  dest : p + BitVec.ofInt 64 (4 * off) = q

structure Test (im : Image) (cond : Rind.AArch64.Cond) (p q : Addr) where
  off : Int
  reach : -2^18 ≤ off ∧ off < 2^18
  fetch : im.fetch p = (Rind.AArch64.branchWord cond off).map (BitVec.ofNat 32)
  dest : p + BitVec.ofInt 64 (4 * off) = q

theorem Edge.step {im p q} (h : Edge im p q) :
    ∃ w, im.fetch p = some w ∧ JumpAt h.off w := by
  obtain ⟨w, enc, step⟩ := jump h.off h.reach
  exact ⟨w, by rw [h.fetch, enc, Option.map_some, BitVec.ofNat_toNat, BitVec.setWidth_eq], step⟩

theorem Test.step {im cond p q} (h : Test im cond p q) :
    ∃ w, im.fetch p = some w ∧ BranchAt cond h.off w := by
  obtain ⟨w, enc, step⟩ := branch cond h.off h.reach
  exact ⟨w, by rw [h.fetch, enc, Option.map_some, BitVec.ofNat_toNat, BitVec.setWidth_eq], step⟩

/-- A certificate indexes each fetch by the actual source program, including
the bodies attached to its call nodes. It contains no execution hypothesis. -/
inductive Placed (im : Image) (tables : Tables) : Prog isa → Addr → Addr → Prop
  | block {is p r} : Words im tables is p r → Placed im tables (.block is) p r
  | seq {c d p q r} : Placed im tables c p q → Placed im tables d q r → Placed im tables (.seq c d) p r
  | branch {cond c d p q r} : Test im (.vg cond) p q → Placed im tables c q r →
      Placed im tables d (p+4) r → Placed im tables (.ite cond c d) p r
  | loop {cond c p q} : Placed im tables c p q → Test im (.vg cond) q p →
      Placed im tables (.loop c cond) p (q+4)
  | jump {c p q r} : Edge im p q → Placed im tables c q r → Placed im tables c p r
  | exit {c p q r} : Placed im tables c p q → Edge im q r → Placed im tables c p r
  | call {name c p r off} : -2^25 ≤ off ∧ off < 2^25 →
      im.fetch p = (callWord off).map (BitVec.ofNat 32) →
      p + BitVec.ofInt 64 (4 * off) = im.symbols name →
      Placed im tables c (im.symbols name) r → im.fetch r = some (.ofNat 32 retWord) →
      Placed im tables (.call name c) p (p+4)
  | save {a b c p q} : At im p (.push a) → Placed im tables c (p+4) q → At im q (.pop b) →
      Placed im tables (.frame (.push a) c (.pop b)) p (q+4)
  | alloc {n c p q} : n < 4096 → At im p (.alloc n) → Placed im tables c (p+4) q → At im q (.free n) →
      Placed im tables (.frame (.alloc n) c (.free n)) p (q+4)
  | last {reg name c p r} : At im p (.blr reg) → Placed im tables c (im.symbols name) r →
      im.fetch r = some (.ofNat 32 retWord) →
      Placed im tables (.icall (.blr reg) name c (.block [])) p (p+4)
  | dispatch {reg name c d p r} : At im p (.blr reg) → Placed im tables c (im.symbols name) r →
      im.fetch r = some (.ofNat 32 retWord) → Placed im tables d p (p+4) →
      Placed im tables (.icall (.blr reg) name c d) p (p+4)

private def paddingMap {im jm p n q pcs} (fetchEq : ∀ p, im.fetch p = jm.fetch p)
    (h : Padding im p n q pcs) : Padding jm p n q pcs :=
  match h with
  | .nil p => .nil p
  | .cons fetch rest =>
    .cons (by rw [← fetchEq]; exact fetch) (paddingMap fetchEq rest)

theorem Padding.direct {im p n q pcs} (h : Padding im p n q pcs) :
    Padding im.direct p n q pcs :=
  paddingMap (im := im) (jm := im.direct) (fun _ => rfl) h

private def wordsMap {im jm tables is p r} (symbols : im.symbols = jm.symbols)
    (fetchEq : ∀ p, im.fetch p = jm.fetch p) (h : Words im tables is p r) :
    Words jm tables is p r :=
  match h with
  | .nil p => .nil p
  | .word hc hl atPC rest =>
    let ⟨w, enc, fetch⟩ := atPC
    .word hc hl ⟨w, enc, by rw [← fetchEq]; exact fetch⟩
      (wordsMap symbols fetchEq rest)
  | .scalar hl present atPC rest =>
    let ⟨w, enc, fetch⟩ := atPC
    .scalar hl present ⟨w, enc, by rw [← fetchEq]; exact fetch⟩
      (wordsMap symbols fetchEq rest)
  | .quad hl present atPC rest =>
    let ⟨w, enc, fetch⟩ := atPC
    .quad hl present ⟨w, enc, by rw [← fetchEq]; exact fetch⟩
      (wordsMap symbols fetchEq rest)
  | .address words hi lo rest =>
    .address (by simpa [symbols] using words)
      (by rw [← fetchEq]; exact hi) (by rw [← fetchEq]; exact lo)
      (wordsMap symbols fetchEq rest)
  | .align hl pad rest =>
    .align hl (paddingMap fetchEq pad) (wordsMap symbols fetchEq rest)

theorem Words.direct {im tables is p r} (h : Words im tables is p r) :
    Words im.direct tables is p r :=
  wordsMap (im := im) (jm := im.direct) rfl (fun _ => rfl) h

private theorem At.direct {im p i} (h : At im p i) : At im.direct p i := by
  obtain ⟨w, enc, fetch⟩ := h
  exact ⟨w, enc, by simpa [Image.direct] using fetch⟩

theorem Placed.liftsDirect {im tables c p r} (h : Placed im tables c p r) :
    Lifts im.direct tables c p r := by
  induction h with
  | block w => exact (w.direct).block.lifts
  | seq _ _ l r => exact l.seq r
  | branch test _ _ yes no =>
    obtain ⟨_, fetch, take⟩ := test.step
    exact .branch (by simpa [Image.direct] using fetch) take (by rw [test.dest]; exact yes) no
  | loop _ test body =>
    obtain ⟨_, fetch, take⟩ := test.step
    exact body.loop (by simpa [Image.direct] using fetch) take test.dest
  | jump edge _ body =>
    obtain ⟨_, fetch, take⟩ := edge.step
    exact .jump (by simpa [Image.direct] using fetch) take (by rw [edge.dest]; exact body)
  | @exit c p q r _ edge body =>
    obtain ⟨_, fetch, take⟩ := edge.step
    obtain ⟨D, hd, go⟩ := body
    refine ⟨Chain D (Fixed [q]), hd.chain (uniqueFixed _), ?_⟩
    intro s a n rel v pc total
    obtain ⟨t,b,xs,l,z,e,path,rb,pz,data,obs,log⟩ := go s a n rel v pc total
    refine ⟨_,_,_,_,_,e, .seq path (.word (pz ▸ (by simpa [Image.direct] using fetch)) (take z)),
      ⟨rb.gpr, rb.sp, rb.nzcv, rb.dit, rb.low, rb.mem⟩, by simp [target,pz,edge.dest], data, ?_, ⟨log.trace, log.x18, log.x29⟩⟩
    rw [pz]
    simpa using (Chain.join (E := Fixed [q]) obs (u := []) (k := [q]) (y := []) ⟨rfl,rfl,rfl⟩)
  | call reach fetch dest _ ret b =>
    exact .call _ _ reach (by simpa [Image.direct] using fetch) (by simp [Image.direct, dest]) b ret
  | save first _ last b =>
    exact .frame first.direct (push_refines _) b last.direct (pop_refines _)
  | alloc hn first _ last b =>
    exact .frame first.direct (alloc_refines _ hn) b last.direct (free_refines _ hn)
  | last first _ ret b =>
    exact .icall _ _ first.direct b ret (.inl rfl)
  | dispatch first _ ret _ b rest =>
    exact .icall _ _ first.direct b ret (.inr rest)

theorem Lifts.ofDirect {im tables c p r} (h : Lifts im.direct tables c p r) :
    Lifts im tables c p r := by
  obtain ⟨D, hd, go⟩ := h
  refine ⟨D, hd, ?_⟩
  intro s a n rel valid pc total
  have valid' : Valid im.direct tables s c.aarch64Depth :=
    ⟨valid.symbols, valid.aligned, valid.bound, valid.immutable⟩
  obtain ⟨t, b, xs, pcs, z, run, path, rb, pz, data, obs, log⟩ :=
    go s a n rel valid' pc total
  exact ⟨t, b, xs, pcs, z, run, (Image.Runs.sail (SailExec.run path)), rb, pz, data, obs, log⟩

theorem Placed.lifts {im tables c p r} (h : Placed im tables c p r) : Lifts im tables c p r :=
  h.liftsDirect.ofDirect

-- Two dispatch alternatives share one BLR. The second returns to the
-- pop, which restores the incoming link even though BLR overwrote x30.
private def sample : Image where
  symbols name := if name = "first" then 16 else 20
  fetch pc := match pc.toNat with
    | 0 => some 0xf81f0ffe
    | 4 => some 0xd63f0000
    | 8 => some 0xf84107fe
    | 16 | 20 => some 0xd65f03c0
    | _ => none
  veneerAt _ := none
  ip0 a := a.x 16
  ip1 a := a.x 17
  nzcv a := a.nzcv

private def callSample : Image where
  symbols name := if name = "first" then 16 else 0
  fetch pc := match pc.toNat with
    | 0 => some 0x94000004
    | 16 => some 0xd65f03c0
    | _ => none
  veneerAt _ := some 99
  ip0 a := a.x 16
  ip1 a := a.x 17
  nzcv a := a.nzcv

example : Lifts callSample.direct (fun _ _ => False) (.call "first" (.block [])) 0 4 := by
  apply Placed.liftsDirect
  exact .call (name := "first") (off := 4) (by omega) rfl (by rfl) (.block (.nil _)) rfl

example : Lifts sample (fun _ _ => False) (.frame (.push .x30)
    (.icall (.blr .x0) "first" (.block [])
      (.icall (.blr .x0) "second" (.block []) (.block []))) (.pop .x30)) 0 12 := by
  have blr : At sample 4 (.blr .x0) := ⟨0xd63f0000, by decide +kernel, rfl⟩
  apply Placed.lifts
  exact .save ⟨0xf81f0ffe, by decide +kernel, rfl⟩
    (.dispatch blr (.block (.nil _)) rfl (.last blr (.block (.nil _)) rfl))
    ⟨0xf84107fe, by decide +kernel, rfl⟩

end ArmPilot.Routine.Linked
