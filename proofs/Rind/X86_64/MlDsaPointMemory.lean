module
public import Rind.X86_64.MlDsaPointLayout
public import Rind.X86_64.MlDsaPointBlocks
@[expose] public section

open VG VG.X86_64 Rind.X86_64.MlDsa
open rind.x86_64.asm rind.spec.s2n.mldsa

namespace rind.x86_64.point

def qwords (n : Nat) : List (BitVec 32) :=
  if n = 1 then List.replicate 8 58728449 ++ List.replicate 8 8380417
  else List.replicate 8 8380417 ++ List.replicate 8 58728449

def Bounded (n : Nat) (bound : Int) (x : Nat → Int) := ∀ k < 256*n, |x k| ≤ bound

structure Pre (n : Nat) (s : S) : Prop where
  rd : s.vg.rd = [src s .rsi n, src s .rdx n, table s n]
  wr : s.vg.wr = [out s]
  sepA : (src s .rsi n).Disjoint (out s)
  sepB : (src s .rdx n).Disjoint (out s)
  sepQ : (table s n).Disjoint (out s)
  alignC : (s.vg.gpr .rdi).toNat % 32 = 0
  alignA : (s.vg.gpr .rsi).toNat % 32 = 0
  alignB : (s.vg.gpr .rdx).toNat % 32 = 0
  alignQ : (s.vg.gpr .rcx).toNat % 32 = 0
  data : words s.vg.mem (s.vg.gpr .rcx) = qwords n
  a : Bounded n (if n = 1 then 75423752 else 8380416) (input s .rsi)
  b : Bounded n 75423752 (input s .rdx)

def ResultAt (n : Nat) (a b c : Nat → Int) (i : Nat) : Prop :=
  c i ≡ accSum a b i n * montInv [ZMOD 8380417] ∧ |c i| ≤ 8380416

structure Done (s : S) (n p : Nat) (m : Mem) : Prop where
  mem : ∀ x, ¬ (out s).Contains x 1 → m x = s.vg.mem x
  result : ∀ j < p, ResultAt n (input s .rsi) (input s .rdx) (coeff m (s.vg.gpr .rdi)) j

structure Post (n : Nat) (s u : S) : Prop where
  frame : Preserved s u
  done : Done s n 256 u.vg.mem

/-- The cursor counts coefficients, independent of the batch width. -/
structure Cursor (s : S) (n p : Nat) (u : S) : Prop where
  frame : Preserved s u
  done : Done s n p u.vg.mem
  c : u.vg.gpr .rdi = addr s .rdi (4*p)
  a : u.vg.gpr .rsi = addr s .rsi (4*p)
  b : u.vg.gpr .rdx = addr s .rdx (4*p)
  aligned : p % 8 = 0
  constants : Constants u

theorem Cursor.keeps {s u v : S} {n p : Nat} (a : Cursor s n p u) (b : Keeps u v) : Cursor s n p v :=
  ⟨a.frame.trans b.frame, b.mem.symm ▸ a.done, by rw [b.regs, a.c], by rw [b.regs, a.a],
    by rw [b.regs, a.b], a.aligned, by unfold Constants; rw [b.inv, b.q]; exact a.constants⟩

theorem addOff (a : Addr) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i+j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem aligned {a : Addr} {o : Nat} (ha : a.toNat % 32 = 0) (ho : o % 32 = 0) :
    (a + BitVec.ofNat 64 o).toNat % 32 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem contains (a : Addr) {o n : Nat} (h : o + 32 ≤ n) :
    Region.Contains ⟨a, n⟩ (a + BitVec.ofNat 64 o) 32 :=
  rind.asm.contains_of (off := o) (by rw [add_sub_left, BitVec.toNat_ofNat]; exact Nat.mod_le _ _) h

theorem read_word (m : Mem) (a : Addr) (i j : Nat) (hi : i < 2) (hj : j < 4) :
    dword (half (m.read a 32) i) j = m.read (a + BitVec.ofNat 64 (4*(4*i+j))) 4 := by
  symm
  apply Mem.read_eq_of_bytes
  intro k hk
  rw [addOff, ← Mem.extractLsb'_read m a (n := 32) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  simp only [dword, half, BitVec.getLsbD_extractLsb', decide_eq_true hl, Bool.true_and,
    decide_eq_true (show 8*k+l < 32 by omega), decide_eq_true (show 32*j+(8*k+l) < 128 by omega)]
  congr 1
  omega

theorem read_row {s u : S} {n p : Nat} (h : Pre n s) (c : Cursor s n p u)
    {l k : Nat} (hl : l < n) (hk : p + 8*k + 8 ≤ 256)
    (r : Reg) (hr : r = .rsi ∨ r = .rdx) :
    Readable u r (1024*l + 32*k) ∧ ∀ i < 2, ∀ j < 4,
      (dword (source u r (1024*l) k i) j).toInt = input s r (p + 8*k + 4*i + j + 256*l) := by
  have ptr : u.vg.gpr r = addr s r (4*p) := by rcases hr with rfl | rfl; exact c.a; exact c.b
  have eq : addr u r (1024*l + 32*k) = addr s r (4*p + (1024*l + 32*k)) := by
    simp only [addr, ptr, addOff]
  have mem : (src s r n).Contains (addr u r (1024*l + 32*k)) 32 := by
    rw [eq]; apply contains; omega
  have align : (s.vg.gpr r).toNat % 32 = 0 := by rcases hr with rfl | rfl; exact h.alignA; exact h.alignB
  have sep : (src s r n).Disjoint (out s) := by rcases hr with rfl | rfl; exact h.sepA; exact h.sepB
  refine ⟨⟨by rw [eq]; exact aligned align (by have := c.aligned; omega), ⟨_, ?_, mem⟩⟩, ?_⟩
  · rw [c.frame.rd, h.rd]; rcases hr with rfl | rfl <;> simp
  · intro i hi j hj
    unfold source vec input coeff
    rw [rind.asm.read_in mem (fun x hx => c.done.mem x (sep x hx)), read_word _ _ i j hi hj, eq]
    unfold addr
    rw [addOff, show 4*p + (1024*l + 32*k) + 4*(4*i+j) = 4*(p + 8*k + 4*i + j + 256*l) by omega]

/-- The first row initializes the four accumulators. Each further row
adds its signed products to the previous sums before any reduction. -/
theorem rows_run {s u : S} {n p : Nat} (h : Pre n s) (c : Cursor s n p u)
    (hp : p + 16 ≤ 256) (l : Nat) (hl : l < n) :
    ∃ v, Runs (accumulate l) u v ∧ Keeps u v ∧ ∀ k < 2, ∀ i < 2, ∀ j < 4,
      lane v k i j = BitVec.ofInt 64 (accSum (input s .rsi) (input s .rdx) (p + 8*k + 4*i + j) (l+1)) := by
  induction l with
  | zero =>
    have a := fun k (hk : k < 2) => read_row h c hl (k := k) (by omega) .rsi (.inl rfl)
    have b := fun k (hk : k < 2) => read_row h c hl (k := k) (by omega) .rdx (.inr rfl)
    obtain ⟨v, e, f, z⟩ := first_run u (fun k hk => ⟨(a k hk).1, (b k hk).1⟩)
    refine ⟨v, by simpa [accumulate] using e, f, ?_⟩
    intro k hk i hi j hj
    rw [z k hk i hi j hj]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.signExtend, (a k hk).2 i hi j hj,
      (b k hk).2 i hi j hj, accSum, zero_add, BitVec.ofInt_mul, Nat.mul_zero, Nat.add_zero]
  | succ l ih =>
    obtain ⟨v, e, f, prev⟩ := ih (by omega)
    have a := fun k (hk : k < 2) => read_row h (c.keeps f) hl (k := k) (by omega) .rsi (.inl rfl)
    have b := fun k (hk : k < 2) => read_row h (c.keeps f) hl (k := k) (by omega) .rdx (.inr rfl)
    obtain ⟨w, ew, fw, z⟩ := next_run v l (fun k hk => ⟨(a k hk).1, (b k hk).1⟩)
    refine ⟨w, ?_, f.trans fw, ?_⟩
    · simpa only [accumulate, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc] using e.append ew
    intro k hk i hi j hj
    rw [z k hk i hi j hj]
    simp only [↓reduceIte, BitVec.signExtend, (a k hk).2 i hi j hj, (b k hk).2 i hi j hj,
      prev k hk i hi j hj]
    rw [BitVec.add_comm, ← BitVec.ofInt_mul, ← BitVec.ofInt_add]
    rfl

def Batch.products (b : Batch) (n : Nat) : List Ins :=
  match b with
  | .acc => accumulate (n-1)
  | .main => plainProducts false
  | .tail => plainProducts true

def Batch.valid (b : Batch) (n : Nat) : Prop := match b with
  | .acc => 2 ≤ n ∧ n ≤ 7
  | _ => n = 1

theorem products_run {s u : S} {n p : Nat} (h : Pre n s) (c : Cursor s n p u)
    (b : Batch) (hb : b.valid n) (hp : p + 8*b.count ≤ 256) :
    ∃ v, Runs (b.products n) u v ∧ Keeps u v ∧ ∀ k < b.count, ∀ i < 2, ∀ j < 4,
      lane v k i j = BitVec.ofInt 64 (accSum (input s .rsi) (input s .rdx) (p + 8*k + 4*i + j) n) := by
  cases b with
  | acc =>
    change 2 ≤ n ∧ n ≤ 7 at hb
    have r := rows_run h c hp (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at r
    exact r
  | main => exact plain false h c hb hp
  | tail => exact plain true h c hb hp
where
  plain (tail : Bool) (h : Pre n s) (c : Cursor s n p u) (hn : n = 1)
      (hp : p + 8*(if tail then 2 else 3) ≤ 256) :
      ∃ v, Runs (plainProducts tail) u v ∧ Keeps u v ∧ ∀ k < (if tail then 2 else 3), ∀ i < 2, ∀ j < 4,
        lane v k i j = BitVec.ofInt 64 (accSum (input s .rsi) (input s .rdx) (p + 8*k + 4*i + j) n) := by
    subst n
    have a := fun k (hk : p + 8*k + 8 ≤ 256) => read_row h c (l := 0) (k := k) (by decide) hk .rsi (.inl rfl)
    have d := fun k (hk : p + 8*k + 8 ≤ 256) => read_row h c (l := 0) (k := k) (by decide) hk .rdx (.inr rfl)
    obtain ⟨v, e, f, z⟩ := plain_run u tail (fun k hk => ⟨(a k (by omega)).1, (d k (by omega)).1⟩)
    refine ⟨v, e, f, ?_⟩
    intro k hk i hi j hj
    rw [z k hk i hi j hj]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.signExtend, (a k (by omega)).2 i hi j hj,
      (d k (by omega)).2 i hi j hj, accSum, zero_add, BitVec.ofInt_mul, Nat.mul_zero, Nat.add_zero]

end rind.x86_64.point
