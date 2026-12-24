module
public import Rind.X86_64.Kraken.Grounded
public import Rind.X86_64.VpaesCtr
public import Rind.X86_64.VpaesCbc
public import Rind.X86_64.VpaesDecrypt
public import Rind.X86_64.VpaesMangle
public import Rind.X86_64.VpaesWitness

/-!
# The vpaes routines, in the linked text

The leaves keep a private register convention. The four cipher entries call
them, so their text is run beside each callee's, at the address the linker
gave its name.
-/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.vale (aesEncrypt aesDecrypt Quad32)
open Vpaes
open VG (InRegions)

/-! ## Contracts with parameters

A spec such as `Vpaes.encrypt_spec` takes its entry state from a structure
that also names the key and the caller's stack. -/

section Params
variable {α : Type} (start : α → State) (P : α → Prop) (Q : α → State → Prop)

/-- Some parameters describe the entry state `s`. -/
def Covered (s : State) : Prop := ∃ a, start a = s ∧ P a

/-- `t` is what the spec promises, whichever parameters describe `s`. -/
def Ensured (s t : State) : Prop := ∀ a, start a = s → P a → Q a t

variable {start P Q}

theorem Covered.blind (re : α → (Nat → BitVec 64) → α) (same : ∀ a U, start (re a U) = fed (start a) U)
    (pre : ∀ a U, P a → P (re a U))
    (post : ∀ a U t, P a → Q (re a U) t → Q a (fed t (start a).vg.unknowns)) :
    Blind (Covered start P) (Ensured start P Q) where
  pre U := fun ⟨a, e, h⟩ => ⟨re a U, e ▸ same a U, pre a U h⟩
  post U h a e p := e ▸ post a U _ p (h (re a U) (e ▸ same a U) (pre a U p))

/-- A run is determined by its entry state, so one run serves all the
parameters. -/
theorem Covered.source {code : VG.Prog isa} (spec : ∀ a, P a → VG.WP isa code (start a) (Q a)) (s : State)
    (h : Covered start P s) : ∃ l t, VG.Exec isa code s l t ∧ Ensured start P Q s t := by
  obtain ⟨a, rfl, p⟩ := h
  obtain ⟨l, t, e, -⟩ := spec a p
  refine ⟨l, t, e, fun b eq q => ?_⟩
  obtain ⟨l', t', e', post⟩ := spec b q
  rw [eq] at e'
  exact (e.det e').2 ▸ post

end Params

namespace Vpaes

/-- What each routine asks of the linker. -/
def needs : Needs := { symbols := [constsName], stack := true }

/-! ## The leaves -/

/-- The key schedule's registers, from the tables at `vpaes_consts`. -/
def Preheated (s t : State) : Prop := t = { s with vg :=
  (s.vg.setReg .r10 (s.vg.syms constsName + 32) |>.setXmm .xmm10 (row 0)
    |>.setXmm .xmm11 (row 1) |>.setXmm .xmm9 (row 2)
    |>.setXmm .xmm13 (row 5) |>.setXmm .xmm12 (row 6)
    |>.setXmm .xmm15 (row 7) |>.setXmm .xmm14 (row 8)) }

/-- A table of two rows, at R11. -/
structure Pair where
  start : State
  lo : BitVec 128
  hi : BitVec 128

structure Pair.Ready (p : Pair) : Prop where
  mask : p.start.vg.xmm .xmm9 = row 2
  lo : Ssse3.ReadRow p.start (p.start.vg.gpr .r11) p.lo
  hi : Ssse3.ReadRow p.start (p.start.vg.gpr .r11 + 16) p.hi

def Pair.Applied (p : Pair) (t : State) : Prop :=
  let v := p.start.vg.xmm .xmm0
  let l := lookup p.lo v
  let h := lookup p.hi (v >>> 4)
  t = { p.start with vg := (p.start.vg.setXmm .xmm0 (h ^^^ l) |>.setXmm .xmm1 ((v >>> 4) &&& row 2)
    |>.setXmm .xmm2 l) }

/-- A round key to store, in a direction and at a ShiftRows index. -/
structure Mangle where
  start : State
  dec : Bool
  index : Nat

def Mangle.dst (m : Mangle) : VG.Addr := advance (m.start.vg.gpr .rdx) m.dec

structure Mangle.Ready (m : Mangle) : Prop where
  small : m.index < 4
  constants : Constants m.start
  mask : m.start.vg.xmm .xmm9 = row 2
  shift : m.start.vg.gpr .r8 = shiftIndex m.index
  table : m.start.vg.gpr .r10 = m.start.vg.syms constsName + 304
  dir : m.start.vg.gpr .rcx = if m.dec then 1 else 0
  write : InRegions m.start.vg.wr m.dst 16

def Mangle.Done (m : Mangle) (t : State) : Prop :=
  Stored m.start t m.dst m.index (middle m.dec (m.start.vg.xmm .xmm0))

/-- One block in XMM0, and a schedule at RDX. -/
def Core.Encrypted (c : Core) (t : State) : Prop :=
  coreFrame t = coreFrame c.start ∧ t.vg.xmm .xmm0 = aesEncrypt c.alg c.key (c.start.vg.xmm .xmm0)

/-- The blocks in XMM0 and XMM6. -/
def Core.Encrypted2x (c : Core) (t : State) : Prop :=
  coreFrame t true = coreFrame c.start true ∧
    t.vg.xmm .xmm0 = aesEncrypt c.alg c.key (c.start.vg.xmm .xmm0) ∧
    t.vg.xmm .xmm6 = aesEncrypt c.alg c.key (c.start.vg.xmm .xmm6)

def Core.Decrypted (c : Core) (t : State) : Prop :=
  coreFrame t = coreFrame c.start ∧ t.vg.xmm .xmm0 = aesDecrypt c.alg c.key (c.start.vg.xmm .xmm0)

/-! ## The entries -/

/-- A call of `vpaes_encrypt` or `vpaes_decrypt`, on the block at RDI. A
System V callee claims nothing of its caller's stack. -/
structure Single where
  cipher : Cipher
  block : Quad32

structure Single.Ready (dec : Bool) (b : Single) : Prop where
  valid : b.cipher.Block dec b.block
  bare : b.cipher.stack.size = 0

def Single.Done (dec : Bool) (b : Single) (t : State) : Prop :=
  b.cipher.Output (if dec then aesDecrypt b.cipher.alg b.cipher.key b.block
    else aesEncrypt b.cipher.alg b.cipher.key b.block) t

structure CtrReady (b : Mode) : Prop where
  valid : b.Valid false
  bare : b.stack.size = 0
  len : b.start.vg.gpr .rdx = BitVec.ofNat 64 b.n

/-- A CBC call in the direction R9 gives. -/
structure Chain where
  mode : Mode
  dec : Bool

structure Chain.Ready (c : Chain) : Prop where
  valid : c.mode.CbcCall c.dec
  bare : c.mode.stack.size = 0

def Chain.Done (c : Chain) (t : State) : Prop := c.mode.CbcOutput c.dec t

end Vpaes

set_option maxRecDepth 100000
open Vpaes

private theorem preheats (s : State) (h : Constants s) : VG.WP isa preheat s (Preheated s) := preheat_spec s h

private theorem heated {s t : State} (U) (h : Preheated (fed s U) t) : Preheated s (fed t s.vg.unknowns) := by
  subst h
  have reg (g : VG.X86_64.State) r v : (feed g U).setReg r v = feed (g.setReg r v) U := rfl
  have xmm (g : VG.X86_64.State) r v : (feed g U).setXmm r v = feed (g.setXmm r v) U := rfl
  change State.mk (feed _ s.vg.unknowns) _ _ = State.mk _ _ _
  simp only [fed, reg, xmm]
  rfl

theorem vpaes_preheat : Grounded needs preheat Constants Preheated :=
  grounded (by decide +kernel) rfl ⟨fun _ h => h, heated⟩ (start := Witness.zero)
    ⟨(Witness.tables _ _ _ _).constants, by decide +kernel⟩ (leaf rfl) preheats

private theorem transforms (p : Pair) (h : p.Ready) : VG.WP isa scheduleTransform p.start p.Applied :=
  transform_spec p.start p.lo p.hi h.mask h.lo h.hi

/-- Kept apart from the values, which the kernel would otherwise unfold when
it replays this proof. -/
private theorem stored (s : State) (U a b c) :
    fed { fed s U with vg := ((fed s U).vg.setXmm .xmm0 a |>.setXmm .xmm1 b |>.setXmm .xmm2 c) } s.vg.unknowns =
      { s with vg := (s.vg.setXmm .xmm0 a |>.setXmm .xmm1 b |>.setXmm .xmm2 c) } := rfl

theorem vpaes_schedule_transform :
    Grounded needs scheduleTransform (Covered Pair.start Pair.Ready) (Ensured Pair.start Pair.Ready Pair.Applied) :=
  grounded (by decide +kernel) rfl
    (Covered.blind (fun p U => { p with start := fed p.start U }) (fun _ _ => rfl) (fun _ _ h => { h with })
      fun _ _ _ _ h => (congrArg (fed · _) h).trans (stored ..))
    (start := Witness.zero)
    ⟨⟨⟨_, row 0, row 1⟩, rfl, rfl, (Witness.tables _ _ _ _).constants 0 (by decide),
      (Witness.tables _ _ _ _).constants 1 (by decide)⟩, by decide +kernel⟩ (leaf rfl)
    (Covered.source transforms)

theorem vpaes_schedule_mangle :
    Grounded needs scheduleMangle (Covered Mangle.start Mangle.Ready)
      (Ensured Mangle.start Mangle.Ready Mangle.Done) :=
  grounded (by decide +kernel) rfl
    (Covered.blind (fun m U => { m with start := fed m.start U }) (fun _ _ => rfl) (fun _ _ h => { h with })
      fun _ _ _ _ ⟨a, b, r, h⟩ => ⟨a, b, r, congrArg (fed · _) h⟩)
    (start := Witness.start (fun _ => 0) (fun | .rdx => 4096 | .r10 => 304 | _ => 0))
    ⟨⟨⟨_, false, 0⟩, rfl, by decide, (Witness.tables _ _ _ _).constants, rfl, rfl, rfl, rfl,
      by exact (show InRegions Witness.stack.writes (4096 + 16) 16 by decide)⟩, by decide +kernel⟩ (leaf rfl)
    (Covered.source fun m h => mangle_spec m.start m.dec m.index h.small h.constants h.mask h.shift h.table h.dir
      h.write)

private theorem scheduled {c : Core} {keys} (h : c.Schedule keys) (U) :
    Core.Schedule { c with start := fed c.start U } keys := { h with }

theorem vpaes_encrypt_core :
    Grounded needs encryptCore (Covered Core.start fun c => c.Ready (encKey c.alg c.key))
      (Ensured Core.start (fun c => c.Ready (encKey c.alg c.key)) Core.Encrypted) :=
  grounded (by decide +kernel) rfl
    (Covered.blind (fun c U => { c with start := fed c.start U }) (fun _ _ => rfl)
      (fun _ _ h => { h with toSchedule := scheduled h.toSchedule _, hot := { h.hot with } })
      fun _ _ _ _ h => ⟨congrArg (fed · _) h.1, h.2⟩)
    (start := (Witness.core false).start)
    ⟨⟨_, rfl, Witness.ready false⟩, by decide +kernel⟩ (leaf rfl) (Covered.source encrypt_core_spec)

theorem vpaes_encrypt_core_2x :
    Grounded needs encryptCore2x (Covered Core.start Core.PairReady)
      (Ensured Core.start Core.PairReady Core.Encrypted2x) :=
  grounded (by decide +kernel) rfl
    (Covered.blind (fun c U => { c with start := fed c.start U }) (fun _ _ => rfl)
      (fun _ _ h => { h with toSchedule := scheduled h.toSchedule _ })
      fun _ _ _ _ h => ⟨congrArg (fed · _) h.1, h.2⟩)
    (start := (Witness.core false).start)
    ⟨⟨_, rfl, (Witness.live false).schedule, rfl, rfl⟩, by decide +kernel⟩ (leaf rfl)
    (Covered.source encrypt_core_2x_spec)

/-- The last ShiftRows mask's address must not wrap to zero. -/
def DecryptReady (c : Core) : Prop := c.Ready (decKey c.alg c.key) ∧ c.finalPtr ≠ 0

theorem vpaes_decrypt_core :
    Grounded needs decryptCore (Covered Core.start DecryptReady) (Ensured Core.start DecryptReady Core.Decrypted) :=
  grounded (by decide +kernel) rfl
    (Covered.blind (fun c U => { c with start := fed c.start U }) (fun _ _ => rfl)
      (fun _ _ h => ⟨{ h.1 with toSchedule := scheduled h.1.toSchedule _, hot := { h.1.hot with } }, h.2⟩)
      fun _ _ _ _ h => ⟨congrArg (fed · _) h.1, h.2⟩)
    (start := (Witness.core true).start)
    ⟨⟨_, rfl, Witness.ready true, (Witness.live true).finalPtr⟩, by decide +kernel⟩ (leaf rfl)
    (Covered.source fun c h => decrypt_core_spec c h.1 h.2)

private theorem lent {c : Cipher} {dec} (h : c.Valid dec) (U) :
    Cipher.Valid { c with start := fed c.start U } dec := { h with stack := { h.stack with } }

private theorem left {c : Cipher} {v t} (U) (h : Cipher.Output { c with start := fed c.start U } v t) :
    c.Output v (fed t c.start.vg.unknowns) := { h with stack := { h.stack with } }

private def Single.fed (b : Single) (U : Nat → BitVec 64) : Single :=
  { b with cipher := { b.cipher with start := Ground.fed b.cipher.start U } }

/-- The witnesses' stack is far above what they may write. -/
private theorem room {s : State} (h : s.lo = 65536) (w : s.vg.wr = Witness.stack.writes) : Clear s := by
  rw [Clear, h, w]
  decide

theorem vpaes_encrypt :
    Grounded needs encrypt (Covered (·.cipher.start) (Single.Ready false))
      (Ensured (·.cipher.start) (Single.Ready false) (Single.Done false)) :=
  grounded (by decide +kernel) rfl
    (Covered.blind Single.fed (fun _ _ => rfl)
      (fun _ _ h => ⟨{ h.valid with toValid := lent h.valid.toValid _ }, h.bare⟩) fun _ _ _ _ => left _)
    (start := (Witness.cipher false).start)
    ⟨⟨⟨_, _⟩, rfl, Witness.block false, rfl⟩, by decide +kernel⟩ (fun _ => room rfl rfl)
    (Covered.source fun _ h => encrypt_spec h.valid)

theorem vpaes_decrypt :
    Grounded needs decrypt (Covered (·.cipher.start) (Single.Ready true))
      (Ensured (·.cipher.start) (Single.Ready true) (Single.Done true)) :=
  grounded (by decide +kernel) rfl
    (Covered.blind Single.fed (fun _ _ => rfl)
      (fun _ _ h => ⟨{ h.valid with toValid := lent h.valid.toValid _ }, h.bare⟩) fun _ _ _ _ => left _)
    (start := (Witness.cipher true).start)
    ⟨⟨⟨_, _⟩, rfl, Witness.block true, rfl⟩, by decide +kernel⟩ (fun _ => room rfl rfl)
    (Covered.source fun _ h => decrypt_spec h.valid)

private def turned (b : Mode) (U : Nat → BitVec 64) : Mode := { b with start := fed b.start U }

private theorem lentAll {b : Mode} {dec} (h : b.Valid dec) (U) : (turned b U).Valid dec :=
  { h with toValid := lent h.toValid _ }

private theorem leftAll {b : Mode} {out t} (U) (h : (turned b U).Output out t) :
    b.Output out (fed t b.start.vg.unknowns) := { h with stack := { h.stack with } }

theorem vpaes_ctr32_encrypt_blocks :
    Grounded needs ctr32EncryptBlocks (Covered (·.start) CtrReady)
      (Ensured (·.start) CtrReady fun b => b.Output b.ctr) :=
  grounded (by decide +kernel) rfl
    (Covered.blind turned (fun _ _ => rfl) (fun _ _ h => { h with valid := lentAll h.valid _ })
      fun _ _ _ _ => leftAll _)
    (start := (Witness.mode 1).start)
    ⟨⟨_, rfl, Witness.modeValid 1, rfl, rfl⟩, by decide +kernel⟩ (fun _ => room rfl rfl)
    (Covered.source fun _ h => ctr_spec h.valid h.len)

private theorem chain_turned (b : Mode) (U dec i) : (turned b U).chain dec i = b.chain dec i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Mode.chain, ih]; rfl

private theorem leftChain {c : Chain} {t} (U) (h : (turned c.mode U).CbcOutput c.dec t) :
    c.Done (fed t c.mode.start.vg.unknowns) := by
  have same : (turned c.mode U).cbc c.dec = c.mode.cbc c.dec := by
    funext i
    simp only [Mode.cbc, chain_turned]
    rfl
  exact ⟨leftAll U (same ▸ h.1), h.2.trans (chain_turned ..)⟩

theorem vpaes_cbc_encrypt :
    Grounded needs cbcEncrypt (Covered (·.mode.start) Chain.Ready)
      (Ensured (·.mode.start) Chain.Ready Chain.Done) :=
  grounded (by decide +kernel) rfl
    (Covered.blind (fun c U => { c with mode := turned c.mode U }) (fun _ _ => rfl)
      (fun _ _ h => ⟨{ h.valid with mode := lentAll h.valid.mode _ }, h.bare⟩)
      fun _ _ _ _ => leftChain _)
    (start := (Witness.mode 16).start)
    ⟨⟨⟨_, _⟩, rfl, Witness.cbcCall, rfl⟩, by decide +kernel⟩ (fun _ => room rfl rfl)
    (Covered.source fun _ h => cbc_spec h.valid)

/-! The specs' XOR identities over the vpaes tables are `bv_decide`
certificates, which `admin/check-bv-lrat` rechecks. Nothing here adds one. -/

/--
info: 'Rind.X86_64.Ground.vpaes_ctr32_encrypt_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.VpaesBasis.0.Rind.X86_64.Vpaes.linear_pair._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesCipher.0.Rind.X86_64.Vpaes.forward_column._native.bv_decide.ax_1_12,
 _private.Rind.X86_64.VpaesCipher.0.Rind.X86_64.Vpaes.forward_column._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesCipher.0.Rind.X86_64.Vpaes.forward_last._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesCtr.0.Rind.X86_64.Vpaes.inc_counter._native.bv_decide.ax_1_6,
 _private.Rind.X86_64.VpaesCtr.0.Rind.X86_64.Vpaes.shuffle._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.high_nibbles._native.bv_decide.ax_1_17]
-/
#guard_msgs in
#print axioms vpaes_ctr32_encrypt_blocks

/--
info: 'Rind.X86_64.Ground.vpaes_cbc_encrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.VpaesBasis.0.Rind.X86_64.Vpaes.linear_pair._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesCipher.0.Rind.X86_64.Vpaes.forward_column._native.bv_decide.ax_1_12,
 _private.Rind.X86_64.VpaesCipher.0.Rind.X86_64.Vpaes.forward_column._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesCipher.0.Rind.X86_64.Vpaes.forward_last._native.bv_decide.ax_1_5,
 _private.Rind.X86_64.VpaesHelpers.0.Rind.X86_64.Vpaes.high_nibbles._native.bv_decide.ax_1_17]
-/
#guard_msgs in
#print axioms vpaes_cbc_encrypt

end Rind.X86_64.Ground
