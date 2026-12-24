module
public import Rind.X86_64.Kraken.Address
import all Kraken.Mem

@[expose] public section
namespace Rind.X86_64.Ground

/-- All mapped bytes agree, including currently unclaimed stack space.
A separate premise establishes which bytes have to be mapped. -/
def Bytes (m : VG.Mem) (d : DataMem) : Prop :=
  ∀ a b, d[a]? = some b → b.toBitVec = m a

/-- The mapped region may include extra bytes. A single machine access must
not cross address zero, where Kraken splits its access effect in two. -/
structure Backed (d : DataMem) (a : VG.Addr) (n : Nat) : Prop where
  bound : a.toNat + n ≤ UInt64.size
  mapped : ∀ i < n, a + BitVec.ofNat 64 i ∈ d

theorem Bytes.load {m : VG.Mem} {d : DataMem} (h : Bytes m d)
    {a n} (b : Backed d a n) :
    d.loadInt a n = some (Int.ofNat (m.read a n).toNat) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have ha : a ∈ d := by simpa using b.mapped 0 (by omega)
    have head := h a _ (Std.ExtHashMap.getElem?_eq_some_getElem ha)
    have shift (i : Nat) : a + BitVec.ofNat 64 i.succ = a + 1 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, BitVec.add_comm 1, show i.succ = i + 1 from rfl, BitVec.ofNat_add]
      rfl
    have tail : Backed d (a + 1) n := by
      refine ⟨?_, fun i hi => (shift i) ▸ b.mapped (i+1) (by omega)⟩
      have := b.bound
      simp only [BitVec.toNat_add, show (1 : VG.Addr).toNat = 1 from rfl]
      have := Nat.mod_le (a.toNat + 1) (2^64)
      omega
    have rest := ih tail
    unfold Mem.loadInt Mem.loadBytes at rest ⊢
    obtain ⟨bs, hb, eq⟩ := Option.map_eq_some_iff.mp rest
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      shift, List.mapM_cons, id_eq, hb]
    rw [VG.Mem.read, BitVec.toNat_append_eq_mul_add]
    simp [Std.ExtHashMap.get?_eq_getElem?, ha, Int.ofBytes_cons, eq,
      ← head]

private theorem byte (v n i : Nat) (hi : i < n) :
    (Int.toBytes n v)[i]? = some ((v / 2^(8*i)).toUInt8) := by
  induction i generalizing v n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp [Int.toBytes, Int.take]
      apply UInt8.toNat_inj.mp
      simp
      omega
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Int.toBytes, List.getElem?_cons_succ, ← show ((v / 256 : Nat) : Int) = ↑v / 256 from Int.natCast_ediv v 256, ih _ n (by omega),
        Nat.div_div_eq_div_mul, Nat.mul_succ, Nat.pow_add, Nat.mul_comm _ (2^8)]

theorem Bytes.store {m : VG.Mem} {d : DataMem} (h : Bytes m d)
    (a : VG.Addr) {n : Nat} (hn : n ≤ 2^64) (v : BitVec (8*n)) :
    Bytes (m.write a n v) (d.storeInt a n v.toInt) := by
  intro x b hx
  rw [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
    get?_At _ _ _ (by simpa [Int.toBytes_length] using hn)] at hx
  unfold VG.Mem.write
  split
  · rename_i hi
    rw [← Int.toBytes_emod, Int.take, BitVec.toInt_emod_two_pow, byte _ _ _ hi,
      Option.some_or, Option.some.injEq] at hx
    subst b
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftRight_eq_div_pow]
  · rename_i hi
    rw [List.getElem?_eq_none (by rw [Int.toBytes_length]; omega), Option.none_or] at hx
    exact h x b hx

def Regions (s : Cpu) (d : DataMem) : Prop :=
  ∀ a n, VG.InRegions (s.rd ++ s.wr) a n → Backed d a n

structure Matches (s : Cpu) (k : MachineData) : Prop extends Related s k where
  bytes : Bytes s.mem k.dmem
  regions : Regions s k.dmem

def Extends (d d' : DataMem) : Prop := ∀ x, x ∈ d → x ∈ d'

theorem Extends.store (d : DataMem) (a : VG.Addr) (n : Nat) (v : Int) :
    Extends d (d.storeInt a n v) := by
  intro x hx
  rw [Mem.storeInt, Mem.storeBytes, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
  exact .inl hx

theorem Regions.mono {s : Cpu} {d d' : DataMem} (h : Regions s d)
    (e : Extends d d') : Regions s d' := by
  intro x l hx
  have b := h x l hx
  exact ⟨b.bound, fun i hi => e _ (b.mapped i hi)⟩

/-- An access to a permitted part of writable memory is also readable. -/
theorem Regions.write {s : Cpu} {d : DataMem} (h : Regions s d)
    {a n} (w : VG.InRegions s.wr a n) : Backed d a n := by
  obtain ⟨r, hr, c⟩ := w
  exact h a n ⟨r, List.mem_append_right _ hr, c⟩

def run [Kraken.Labels] (i : _root_.Instr) (k : MachineData) (p : Std.Rco Int64) : Effects :=
  i.interp k p (fun a => .done ⟨a, p.upper⟩) (fun pc a => .done ⟨a, pc⟩)

/-- The accesses an instruction makes at the addresses `as`, in order, before
it ends in `post`. It may choose undefined flags between them. Reads and
writes are Kraken's own effects, each starting at its address. -/
inductive Accesses (post : MachineState → Prop) : List VG.Addr → Effects → Prop
  | done {out} (ok : post out) : Accesses post [] (.done out)
  | flag {as} {cont : Bool → Effects} (ok : ∀ b, Accesses post as (cont b)) :
      Accesses post as (.undefined cont)
  | read {a as span cont} (start : span.lower = a.toFin.castSucc) (rest : Accesses post as (cont ())) :
      Accesses post (a :: as) (.require_read_access span cont)
  | write {a as span cont} (start : span.lower = a.toFin.castSucc) (rest : Accesses post as (cont ())) :
      Accesses post (a :: as) (.require_write_access span cont)

theorem Accesses.functional {post as e} (h : Accesses post as e) : e.All post := by
  induction h with
  | done ok => exact ok
  | flag _ ih | read _ _ ih | write _ _ ih => exact ih

/-- An instruction fetch, then its data accesses. -/
def Transfers (p : Std.Rco Int64) (e : Effects) (as : List VG.Addr) (post : MachineState → Prop) :
    Prop := ∃ tail, e = .require_exec_access p (fun _ => tail) ∧ Accesses post as tail

/-- One data access before termination. -/
abbrev Transfer (p : Std.Rco Int64) (e : Effects) (a : VG.Addr) (post : MachineState → Prop) : Prop :=
  Transfers p e [a] post

theorem Transfers.functional {p e as post} (h : Transfers p e as post) : e.All post := by
  obtain ⟨_, rfl, h⟩ := h
  exact h.functional

theorem Accesses.step {a : VG.Addr} {n : UInt64} {as} {tail : Effects}
    {post : MachineState → Prop} {access : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    (kind : access = .require_read_access ∨ access = .require_write_access)
    (bound : a.toNat + n.toNat ≤ UInt64.size) (rest : Accesses post as tail) :
    Accesses post (a :: as) (Kraken.require_access access a n (fun _ => tail)) := by
  unfold Kraken.require_access
  dsimp only
  erw [dite_eq_left bound]
  rcases kind with rfl | rfl
  · exact .read rfl rest
  · exact .write rfl rest

theorem transferWith {a : VG.Addr} {p : Std.Rco Int64} {n : UInt64} {tail : Effects}
    {post : MachineState → Prop} {access : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    (kind : access = .require_read_access ∨ access = .require_write_access)
    (bound : a.toNat + n.toNat ≤ UInt64.size) (ok : Accesses post [] tail) :
    Transfer p (.require_exec_access p (fun _ => Kraken.require_access access a n
      (fun _ => tail))) a post := ⟨_, rfl, .step kind bound ok⟩

theorem transfer {a : VG.Addr} {p : Std.Rco Int64} {n : UInt64} {out : MachineState}
    {post : MachineState → Prop} {access : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    (kind : access = .require_read_access ∨ access = .require_write_access)
    (bound : a.toNat + n.toNat ≤ UInt64.size) (ok : post out) :
    Transfer p (.require_exec_access p (fun _ => Kraken.require_access access a n
      (fun _ => .done out))) a post := transferWith kind bound (.done ok)

def Access (i : VG.X86_64.Instr) (j : _root_.Instr) : Prop :=
  ∀ ⦃s t k⦄, Matches s k → VG.X86_64.exec i s = some t →
    ∀ [Kraken.Labels] (p : Std.Rco Int64), ∃ a, VG.X86_64.addrs i s = [a] ∧
      Transfer p (run j k p) a (fun out =>
        out.pc = p.upper ∧ out.data.df = k.df ∧ Extends k.dmem out.data.dmem ∧ Matches t out.data)

end Rind.X86_64.Ground
