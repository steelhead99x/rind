module

public import VerifiedGarbage.Proof.Fe48.X86_64.Fld
public import VerifiedGarbage.Impl.Fe48.X86_64.Pts
public import VerifiedGarbage.Proof.Weierstrass.X86_64.WinJacOddWin
public import VerifiedGarbage.Proof.Weierstrass.CoZTable
public import VerifiedGarbage.Proof.Mont.X86_64.Csub
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombSelect
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Weierstrass.JacMadd
import VerifiedGarbage.Proof.Weierstrass.JacCoZ
import VerifiedGarbage.Impl.Weierstrass.Layout.Point
import VerifiedGarbage.Proof.Weierstrass.WinJacMath
import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Weierstrass.X86_64.Unch
import VerifiedGarbage.Proof.Mont.X86_64.MulPX
import VerifiedGarbage.Proof.Framework.PowLit
import VerifiedGarbage.Proof.Bignum.PackedRead
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.X86_64.VecKeep
import VerifiedGarbage.Proof.Framework.X86_64.ZVecKeep

/-!
# Points in vectors of four field elements, on x86-64 with AVX512_IFMA or AVX2

What a program of squares, products and the blocks between them
(`Impl/Fe48/X86_64/Pts.lean`) computes, for any field's blocks that are right
(`Prods`) and any number of limbs: `Run`, which the kernel evaluates, checks a
whole program, and `run_ok` is what it does to the field elements. Then what the
doubling, the addition and the table's co-Z additions are, as points.
-/

@[expose] public section

namespace VG.Proof.Fe48.X86_64

open VG VG.X86_64
open VG.Proof.P256.X86_64.Ifma
open VG.Impl.Fe48.X86_64

/-! ## Programs of blocks -/

/-- A block: four squares, four products, or additions that leave the elements `o`. -/
inductive Blk where
  | sqr
  | mul
  | lin (o : List Out) (is : List Instr)

section
variable (sq ml : List Instr)

def Blk.code : Blk → List Instr
  | .sqr => sq
  | .mul => ml
  | .lin _ is => is

/-- Blocks one after the other. -/
def seqC : List Blk → Prog isa
  | [] => .block []
  | [b] => .block (b.code sq ml)
  | b :: l => .seq (.block (b.code sq ml)) (seqC l)

end

/-- The elements known after a block. -/
def Blk.ents (n : Nat) (K : List Ent) : Blk → List Ent
  | .sqr => one4 ++ K.drop 4
  | .mul => one4 ++ K.drop 8
  | .lin o _ => outK K o (nn n)

def seqK (n : Nat) (K : List Ent) : List Blk → List Ent
  | [] => K
  | b :: l => seqK n (b.ents n K) l

/-- The checks of the blocks. -/
def Blk.Ok (P : Par) (n yb : Nat) (zs : List (Nat × Nat)) (K : List Ent) : Blk → Prop
  | .sqr => Args P.al n yb zs 4 K
  | .mul => Args P.al n yb zs 8 K
  | .lin o is => linChk P n K o is = some ()

noncomputable instance (P : Par) (n yb : Nat) (zs : List (Nat × Nat)) (K : List Ent) : (b : Blk) → Decidable (b.Ok P n yb zs K)
  | .sqr => inferInstanceAs (Decidable (Args P.al n yb zs 4 K))
  | .mul => inferInstanceAs (Decidable (Args P.al n yb zs 8 K))
  | .lin o is => inferInstanceAs (Decidable (linChk P n K o is = some ()))

def SeqOk (P : Par) (n yb : Nat) (zs : List (Nat × Nat)) (K : List Ent) : List Blk → Prop
  | [] => True
  | b :: l => b.Ok P n yb zs K ∧ SeqOk P n yb zs (b.ents n K) l

noncomputable instance SeqOk.dec (P : Par) (n yb : Nat) (zs : List (Nat × Nat)) : (K : List Ent) → (l : List Blk) → Decidable (SeqOk P n yb zs K l)
  | _, [] => inferInstanceAs (Decidable True)
  | K, b :: l => @instDecidableAnd _ _ _ (SeqOk.dec P n yb zs (b.ents n K) l)

/-- The same places, with larger bounds. -/
def LeK (K K' : List Ent) : Prop := K'.length ≤ K.length ∧ ∀ i < K'.length, (K.getD i .zero).b = (K'.getD i .zero).b ∧
  (K.getD i .zero).k = (K'.getD i .zero).k ∧ (K.getD i .zero).u ≤ (K'.getD i .zero).u

instance (K K' : List Ent) : Decidable (LeK K K') := inferInstanceAs (Decidable (_ ∧ _))

/-- From the elements `K` the blocks can run, and give the elements `K'`. -/
structure Run (P : Par) (n yb : Nat) (zs : List (Nat × Nat)) (K : List Ent) (l : List Blk) (K' : List Ent) : Prop where
  ok : SeqOk P n yb zs K l
  le : LeK (seqK n K l) K'

noncomputable instance (P : Par) (n yb : Nat) (zs : List (Nat × Nat)) (K : List Ent) (l : List Blk) (K' : List Ent) : Decidable (Run P n yb zs K l K') :=
  decidable_of_iff (SeqOk P n yb zs K l ∧ LeK (seqK n K l) K') ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

section
variable {m : Nat} [NeZero m]

/-- The elements after four squares, and after four products. -/
def sq4 (x : Nat → Fin m) (i : Nat) : Fin m := if i < 4 then x i * x i else x (i - 4 + 4)
def ml4 (x : Nat → Fin m) (i : Nat) : Fin m := if i < 4 then x i * x (4 + i) else x (i - 4 + 8)

def Blk.val (x : Nat → Fin m) : Blk → Nat → Fin m
  | .sqr => sq4 x
  | .mul => ml4 x
  | .lin o _ => outX x o

def seqX (x : Nat → Fin m) : List Blk → Nat → Fin m
  | [] => x
  | b :: l => seqX (b.val x) l

theorem bd_le {d u u' D : Nat} (h : u ≤ u') {v : Int} (hv : -((u - d) * D : Nat) ≤ v ∧ v ≤ (u * D : Nat)) : -((u' - d) * D : Nat) ≤ v ∧ v ≤ (u' * D : Nat) := by
  have := Nat.mul_le_mul_right D h
  have := Nat.mul_le_mul_right D (Nat.sub_le_sub_right h d)
  omega

/-- Larger bounds, and equal elements. -/
theorem holds_le {m : Nat} [NeZero m] {al n : Nat} {s : State} {K K' : List Ent} {x y : Nat → Fin m} (h : Holds al n s K x)
    (hK : K'.length ≤ K.length ∧ ∀ i < K'.length, (K.getD i .zero).b = (K'.getD i .zero).b ∧ (K.getD i .zero).k = (K'.getD i .zero).k ∧
      (K.getD i .zero).u ≤ (K'.getD i .zero).u) (hx : ∀ i < K'.length, x i = y i) : Holds al n s K' y := by
  intro i hi
  have h' := h i (Nat.lt_of_lt_of_le hi hK.1)
  obtain ⟨e1, e2, e3⟩ := hK.2 i hi
  rw [hx i hi] at h'
  generalize K.getD i .zero = a at *
  generalize K'.getD i .zero = b at *
  obtain ⟨b1, k1, u1⟩ := a
  obtain ⟨b2, k2, u2⟩ := b
  obtain rfl : b1 = b2 := e1
  obtain rfl : k1 = k2 := e2
  exact ⟨fun j hj => bd_le (D := un n) e3 (h'.bd j hj), h'.val⟩


variable {P : Par} {n yb : Nat} {zs : List (Nat × Nat)} {sq ml : List Instr}

theorem blk_ok (h : Prods P m n yb zs sq ml) (hal : P.al < 32) {s₀ : State} (hc : Ctx P s₀) {K : List Ent} {x : Nat → Fin m}
    (hH : Holds P.al n s₀ K x) {b : Blk} (hb : b.Ok P n yb zs K) :
    WP isa (.block (b.code sq ml)) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holds P.al n s (b.ents n K) (b.val x) :=
  match b, hb with
  | .sqr, hb => WP.mono (h.sqr_ok hc hb hH) fun _ ⟨v, H⟩ => ⟨v, hc.vs h.cst v, H⟩
  | .mul, hb => WP.mono (h.mul_ok hc hb hH) fun _ ⟨v, H⟩ => ⟨v, hc.vs h.cst v, H⟩
  | .lin _ _, hb => WP.mono (lin_ok hal hc hH hb) fun _ ⟨⟨_, r⟩, H⟩ => ⟨r.vs hc.small, hc.vs h.cst (r.vs hc.small), H⟩

theorem seq_ok (h : Prods P m n yb zs sq ml) (hal : P.al < 32) : ∀ (l : List Blk) {s₀ : State}, Ctx P s₀ → ∀ {K : List Ent} {x : Nat → Fin m},
    Holds P.al n s₀ K x → SeqOk P n yb zs K l →
    WP isa (seqC sq ml l) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holds P.al n s (seqK n K l) (seqX x l)
  | [], _, hc, _, _, hH, _ => WP.block_nil ⟨Vs.refl _ _, hc, hH⟩
  | [_], _, hc, _, _, hH, hl => blk_ok h hal hc hH hl.1
  | _ :: b :: l, _, hc, _, _, hH, hl => WP.seq (WP.mono (blk_ok h hal hc hH hl.1) fun _ ⟨v, c, H⟩ =>
      WP.mono (seq_ok h hal (b :: l) c H hl.2) fun _ ⟨v', c', H'⟩ => ⟨v.trans v', c', H'⟩)

/-- Two lists of elements. -/
theorem Holds.app {al : Nat} {s : State} {K K' : List Ent} {x : Nat → Fin m} (h : Holds al n s (K ++ K') x) :
    Holds al n s K x ∧ Holds al n s K' fun i => x (K.length + i) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h' := h i (by rw [List.length_append]; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD] at h'
  · have h' := h (K.length + i) (by rw [List.length_append]; omega)
    rwa [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), ← List.getD_eq_getElem?_getD, Nat.add_sub_cancel_left] at h'

theorem Holds.mk {al : Nat} {s : State} {K K' : List Ent} {x y : Nat → Fin m} (h : Holds al n s K x) (h' : Holds al n s K' y) :
    Holds al n s (K ++ K') fun i => if i < K.length then x i else y (i - K.length) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases e : i < K.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left e, ← List.getD_eq_getElem?_getD]
    simp only [e, ite_true]; exact h i e
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
    simp only [e, ite_false]; exact h' _ (by omega)

theorem Holds.congr {al : Nat} {s : State} {K : List Ent} {x y : Nat → Fin m} (h : Holds al n s K x) (e : ∀ i < K.length, x i = y i) :
    Holds al n s K y := fun i hi => e i hi ▸ h i hi

/-- What blocks do to the field elements. -/
theorem run_ok (h : Prods P m n yb zs sq ml) (hal : P.al < 32) {l : List Blk} {K K' : List Ent} (r : Run P n yb zs K l K') {s₀ : State}
    (hc : Ctx P s₀) {x y : Nat → Fin m} (hH : Holds P.al n s₀ K x) (hy : ∀ i < K'.length, seqX x l i = y i) :
    WP isa (seqC sq ml l) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holds P.al n s K' y :=
  WP.mono (seq_ok h hal l hc hH r.ok) fun _ ⟨v, c, H⟩ => ⟨v, c, holds_le H r.le hy⟩

end

/-! ## The blocks between the products

The slots are from `q` on: `q` is the place (`Ent.b`) of slot `SE`, and `y` that of products' second factors. -/

section
variable (n q : Nat) (y : Nat := n)

def loadO : List Out := [
  ⟨0, 0, [⟨0, 1, false⟩, ⟨3, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨5, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨q + n, 0, [⟨0, 1, false⟩]⟩,
  ⟨q + n, 2, [⟨1, 1, false⟩]⟩, ⟨q + n, 3, [⟨2, 1, false⟩]⟩, ⟨q + 2 * n, 1, [⟨3, 1, false⟩]⟩, ⟨q + 2 * n, 2, [⟨4, 1, false⟩]⟩,
  ⟨q + 2 * n, 3, [⟨5, 1, false⟩]⟩, ⟨q + 3 * n, 3, [⟨6, 1, false⟩]⟩]
def dbl1O : List Out := [
  ⟨0, 0, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨5, 1, true⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩, ⟨6, 1, true⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩,
  ⟨q + n, 2, [⟨2, 1, false⟩]⟩, ⟨q + 2 * n, 0, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨5, 1, true⟩]⟩, ⟨q + 2 * n, 2, [⟨8, 1, false⟩]⟩,
  ⟨q + 2 * n, 3, [⟨9, 1, false⟩]⟩, ⟨q + 3 * n, 3, [⟨10, 1, false⟩]⟩]
def dbl2O : List Out := [
  ⟨0, 0, [⟨1, 6, false⟩, ⟨3, 6, true⟩, ⟨8, 6, true⟩, ⟨4, 4, true⟩, ⟨6, 1, false⟩]⟩,
  ⟨0, 1, [⟨1, 6, false⟩, ⟨3, 6, true⟩, ⟨8, 6, true⟩, ⟨4, 4, true⟩, ⟨7, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩,
  ⟨0, 3, [⟨1, 4, false⟩, ⟨3, 4, true⟩, ⟨8, 4, true⟩, ⟨4, 4, true⟩]⟩, ⟨q + n, 2, [⟨0, 1, false⟩]⟩,
  ⟨q + n, 3, [⟨1, 4, false⟩, ⟨3, 4, true⟩, ⟨8, 4, true⟩, ⟨4, 4, true⟩]⟩, ⟨q + 2 * n, 0, [⟨5, 1, false⟩]⟩, ⟨q + 3 * n, 3, [⟨3, 8, false⟩]⟩]
def dbl3O : List Out := [
  ⟨0, 0, [⟨1, 1, false⟩, ⟨0, 1, true⟩, ⟨7, 1, true⟩, ⟨6, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩, ⟨0, 1, true⟩, ⟨7, 1, true⟩]⟩,
  ⟨0, 2, [⟨3, 3, false⟩, ⟨2, 3, true⟩]⟩, ⟨0, 3, [⟨1, 1, false⟩, ⟨0, 1, true⟩, ⟨7, 1, true⟩]⟩, ⟨q + n, 0, [⟨6, 1, false⟩]⟩,
  ⟨q + n, 2, [⟨4, 1, false⟩]⟩, ⟨q + n, 3, [⟨5, 1, false⟩]⟩, ⟨q + 2 * n, 1, [⟨1, 1, false⟩, ⟨0, 1, true⟩, ⟨7, 1, true⟩]⟩,
  ⟨q + 2 * n, 2, [⟨2, 3, false⟩, ⟨3, 3, true⟩]⟩, ⟨q + 2 * n, 3, [⟨3, 3, false⟩, ⟨2, 3, true⟩]⟩, ⟨q + 3 * n, 3, [⟨3, 1, false⟩]⟩]
def add1O : List Out := [
  ⟨0, 0, [⟨1, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨1, 1, false⟩]⟩, ⟨0, 3, [⟨1, 1, false⟩]⟩, ⟨y, 0, [⟨7, 1, false⟩]⟩,
  ⟨y, 1, [⟨8, 1, false⟩]⟩, ⟨y, 2, [⟨9, 1, false⟩]⟩, ⟨y, 3, [⟨10, 1, false⟩]⟩, ⟨q + n, 0, [⟨0, 1, false⟩]⟩, ⟨q + n, 3, [⟨2, 1, false⟩]⟩,
  ⟨q + 2 * n, 1, [⟨3, 1, false⟩]⟩]
def add2O : List Out := [
  ⟨0, 0, [⟨0, 2, false⟩, ⟨5, 2, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨0, 2, false⟩, ⟨5, 2, false⟩]⟩, ⟨0, 3, [⟨0, 2, false⟩, ⟨5, 2, false⟩]⟩,
  ⟨y, 0, [⟨0, 2, false⟩, ⟨5, 2, false⟩]⟩, ⟨y, 1, [⟨4, 1, false⟩]⟩, ⟨y, 2, [⟨4, 1, false⟩]⟩, ⟨y, 3, [⟨0, 2, false⟩, ⟨5, 2, false⟩]⟩,
  ⟨q + n, 3, [⟨5, 1, false⟩]⟩, ⟨q + 2 * n, 1, [⟨6, 1, false⟩]⟩, ⟨q + 3 * n, 0, [⟨0, 1, false⟩, ⟨5, 1, false⟩]⟩]
def add3O : List Out := [
  ⟨0, 0, [⟨6, 1, false⟩]⟩, ⟨0, 1, [⟨1, 2, false⟩, ⟨5, 1, true⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨4, 1, false⟩]⟩, ⟨y, 0, [⟨0, 1, false⟩]⟩,
  ⟨y, 1, [⟨1, 2, false⟩, ⟨5, 1, true⟩]⟩, ⟨y, 2, [⟨2, 1, false⟩]⟩, ⟨y, 3, [⟨3, 1, false⟩]⟩, ⟨q + 2 * n, 1, [⟨5, 1, false⟩]⟩,
  ⟨q + 3 * n, 1, [⟨1, 2, false⟩, ⟨5, 1, true⟩]⟩, ⟨q + 3 * n, 2, [⟨2, 1, false⟩]⟩]
def add4O : List Out := [
  ⟨0, 0, [⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨3, 3, true⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩,
  ⟨0, 3, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨3, 2, true⟩]⟩, ⟨y, 0, [⟨0, 1, false⟩]⟩, ⟨y, 1, [⟨5, 1, false⟩]⟩, ⟨y, 2, [⟨2, 1, false⟩]⟩,
  ⟨y, 3, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨3, 2, true⟩]⟩, ⟨q + n, 2, [⟨2, 1, false⟩]⟩, ⟨q + n, 3, [⟨0, 1, false⟩, ⟨1, 1, true⟩, ⟨3, 2, true⟩]⟩,
  ⟨q + 3 * n, 2, [⟨6, 1, false⟩]⟩]
def add5O : List Out := [
  ⟨0, 0, [⟨1, 2, false⟩, ⟨0, 2, true⟩, ⟨6, 1, false⟩]⟩, ⟨0, 1, [⟨1, 2, false⟩, ⟨0, 2, true⟩]⟩, ⟨0, 2, [⟨3, 3, false⟩, ⟨2, 3, true⟩]⟩,
  ⟨0, 3, [⟨1, 2, false⟩, ⟨0, 2, true⟩]⟩, ⟨q + n, 0, [⟨6, 1, false⟩]⟩, ⟨q + n, 2, [⟨4, 1, false⟩]⟩, ⟨q + n, 3, [⟨5, 1, false⟩]⟩,
  ⟨q + 2 * n, 1, [⟨1, 2, false⟩, ⟨0, 2, true⟩]⟩, ⟨q + 2 * n, 2, [⟨2, 3, false⟩, ⟨3, 3, true⟩]⟩, ⟨q + 2 * n, 3, [⟨3, 3, false⟩, ⟨2, 3, true⟩]⟩,
  ⟨q + 3 * n, 3, [⟨3, 1, false⟩]⟩]
def tdbl1O : List Out := [
  ⟨0, 0, [⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨0, 3, false⟩, ⟨7, 3, true⟩]⟩, ⟨0, 3, [⟨1, 1, false⟩]⟩,
  ⟨y, 0, [⟨1, 1, false⟩]⟩, ⟨y, 1, [⟨1, 1, false⟩]⟩, ⟨y, 2, [⟨0, 3, false⟩, ⟨7, 3, true⟩]⟩, ⟨y, 3, [⟨1, 1, false⟩]⟩,
  ⟨q + 3 * n, 0, [⟨0, 3, false⟩, ⟨7, 3, true⟩]⟩, ⟨q, 1, [⟨5, 1, false⟩]⟩]
def tdbl2O : List Out := [
  ⟨0, 0, [⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩,
  ⟨0, 3, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨y, 0, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨y, 1, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩,
  ⟨y, 2, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨y, 3, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨q + n, 0, [⟨1, 8, false⟩]⟩,
  ⟨q + n, 1, [⟨2, 1, false⟩, ⟨0, 8, true⟩]⟩, ⟨q + n, 2, [⟨2, 1, false⟩, ⟨0, 12, true⟩]⟩, ⟨q, 1, [⟨5, 1, false⟩]⟩]
def tdbl3O : List Out := [
  ⟨0, 0, [⟨0, 1, true⟩, ⟨4, 2, true⟩]⟩, ⟨0, 1, [⟨5, 1, false⟩]⟩, ⟨0, 2, [⟨6, 1, false⟩]⟩, ⟨0, 3, [⟨7, 2, false⟩]⟩,
  ⟨y, 0, [⟨0, 1, true⟩, ⟨4, 2, true⟩]⟩, ⟨y, 1, [⟨1, 1, false⟩]⟩, ⟨y, 2, [⟨1, 1, false⟩]⟩, ⟨y, 3, [⟨6, 1, false⟩]⟩,
  ⟨q + n, 0, [⟨0, 1, true⟩, ⟨4, 2, true⟩]⟩, ⟨q + n, 1, [⟨5, 1, false⟩]⟩, ⟨q + n, 2, [⟨6, 1, false⟩]⟩, ⟨q + n, 3, [⟨7, 2, false⟩]⟩,
  ⟨q + 2 * n, 0, [⟨0, 1, true⟩, ⟨4, 1, true⟩]⟩]
def tadd1O : List Out := [
  ⟨0, 0, [⟨8, 1, false⟩]⟩, ⟨0, 1, [⟨4, 1, false⟩]⟩, ⟨0, 2, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩]⟩, ⟨0, 3, [⟨4, 1, false⟩]⟩,
  ⟨y, 0, [⟨2, 1, false⟩]⟩, ⟨y, 1, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩]⟩, ⟨y, 2, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩]⟩,
  ⟨y, 3, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩]⟩, ⟨q + n, 1, [⟨1, 1, false⟩]⟩, ⟨q + n, 2, [⟨1, 3, false⟩, ⟨0, 1, true⟩, ⟨2, 1, true⟩]⟩,
  ⟨q + n, 3, [⟨3, 1, false⟩]⟩, ⟨q + 3 * n, 0, [⟨0, 1, false⟩, ⟨1, 2, true⟩, ⟨2, 1, false⟩]⟩, ⟨q + 3 * n, 2, [⟨6, 1, false⟩]⟩, ⟨q + 3 * n, 3, [⟨7, 1, false⟩]⟩]
def tadd2O : List Out := [
  ⟨0, 0, [⟨0, 2, false⟩, ⟨1, 1, true⟩]⟩, ⟨0, 1, [⟨4, 1, false⟩]⟩, ⟨0, 2, [⟨5, 1, false⟩]⟩, ⟨0, 3, [⟨6, 1, false⟩]⟩,
  ⟨y, 0, [⟨0, 2, false⟩, ⟨1, 1, true⟩]⟩, ⟨y, 1, [⟨2, 1, false⟩]⟩, ⟨y, 2, [⟨2, 1, false⟩]⟩, ⟨y, 3, [⟨5, 1, false⟩]⟩,
  ⟨q + n, 0, [⟨0, 2, false⟩, ⟨1, 1, true⟩]⟩, ⟨q + n, 1, [⟨4, 1, false⟩]⟩, ⟨q + n, 2, [⟨5, 1, false⟩]⟩, ⟨q + n, 3, [⟨6, 1, false⟩]⟩,
  ⟨q + 2 * n, 0, [⟨0, 1, false⟩]⟩, ⟨q + 3 * n, 0, [⟨7, 1, false⟩]⟩, ⟨q + 3 * n, 1, [⟨1, 1, false⟩, ⟨0, 1, true⟩]⟩, ⟨q + 3 * n, 2, [⟨8, 1, false⟩]⟩,
  ⟨q + 3 * n, 3, [⟨9, 1, false⟩]⟩]
def tzO : List Out := [
  ⟨0, 0, [⟨3, 1, false⟩]⟩, ⟨0, 1, [⟨3, 1, false⟩]⟩, ⟨0, 2, [⟨3, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩]
def tback1O : List Out := [
  ⟨0, 0, [⟨0, 1, false⟩]⟩, ⟨0, 1, [⟨0, 1, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, [⟨0, 1, false⟩]⟩, ⟨y, 0, [⟨0, 1, false⟩]⟩,
  ⟨y, 1, [⟨2, 1, false⟩]⟩, ⟨y, 2, [⟨3, 1, false⟩]⟩, ⟨y, 3, [⟨4, 1, false⟩]⟩, ⟨q + 3 * n, 0, [⟨1, 1, false⟩]⟩, ⟨q + 3 * n, 1, [⟨2, 1, false⟩]⟩,
  ⟨q + 3 * n, 2, [⟨3, 1, false⟩]⟩, ⟨q + 3 * n, 3, [⟨4, 1, false⟩]⟩]
def tback2O : List Out := [
  ⟨0, 0, [⟨4, 1, false⟩]⟩, ⟨0, 1, [⟨1, 1, false⟩]⟩, ⟨0, 2, [⟨2, 1, false⟩]⟩, ⟨0, 3, [⟨3, 1, false⟩]⟩, ⟨y, 0, [⟨0, 1, false⟩]⟩,
  ⟨y, 1, [⟨0, 1, false⟩]⟩, ⟨y, 2, [⟨0, 1, false⟩]⟩, ⟨y, 3, [⟨0, 1, false⟩]⟩, ⟨q, 0, [⟨2, 1, false⟩]⟩]
def set1O : List Out := [
  ⟨q + n, 0, [⟨7, 1, false⟩]⟩, ⟨q + n, 2, [⟨7, 1, false⟩]⟩, ⟨q + n, 3, [⟨4, 1, true⟩]⟩, ⟨q + 2 * n, 1, [⟨5, 2, false⟩]⟩,
  ⟨q + 2 * n, 2, [⟨7, 3, false⟩, ⟨0, 3, true⟩]⟩, ⟨q + 2 * n, 3, [⟨0, 3, false⟩, ⟨7, 3, true⟩]⟩, ⟨q + 3 * n, 3, [⟨0, 1, false⟩]⟩]
def out1O : List Out := [⟨0, 0, [⟨2, 2, true⟩]⟩, ⟨0, 1, [⟨3, 2, false⟩]⟩, ⟨0, 2, [⟨0, 1, false⟩]⟩, ⟨0, 3, [⟨0, 1, false⟩]⟩]

/-- The units of a doubled point's `-X`. -/
def xu (n : Nat) : Nat := bif Nat.beq n 9 then 13 else 16

/-- Elements: the accumulator in the registers as a doubling takes it, and in its slots; its slots between additions; a
step of the table's, which is the factors of the first products, slot `SA` and lane 0 of `SB`; a sum in slot `ST`; and an
entry in its slot. -/
def accK : List Ent := [⟨0, 0, 13⟩, ⟨0, 1, 10⟩, ⟨0, 2, 6⟩, ⟨0, 3, 10⟩, ⟨q + n, 0, 3⟩, ⟨q + n, 2, 1⟩, ⟨q + n, 3, xu n⟩, ⟨q + 2 * n, 1, 10⟩, ⟨q + 2 * n, 2, 6⟩,
  ⟨q + 2 * n, 3, 6⟩, ⟨q + 3 * n, 3, 1⟩]
def accS : List Ent := [⟨q + n, 0, 3⟩, ⟨q + n, 2, 1⟩, ⟨q + n, 3, xu n⟩, ⟨q + 2 * n, 1, 10⟩, ⟨q + 2 * n, 2, 6⟩, ⟨q + 2 * n, 3, 6⟩, ⟨q + 3 * n, 3, 1⟩]
def stK : List Ent := [⟨0, 0, 18⟩, ⟨0, 1, 9⟩, ⟨0, 2, 13⟩, ⟨0, 3, 2⟩, ⟨y, 0, 18⟩, ⟨y, 1, 1⟩, ⟨y, 2, 1⟩, ⟨y, 3, 13⟩,
  ⟨q + n, 0, 18⟩, ⟨q + n, 1, 9⟩, ⟨q + n, 2, 13⟩, ⟨q + n, 3, 2⟩, ⟨q + 2 * n, 0, 10⟩]
def sumK : List Ent := [⟨q + 3 * n, 0, 13⟩, ⟨q + 3 * n, 1, 13⟩, ⟨q + 3 * n, 2, 13⟩, ⟨q + 3 * n, 3, 13⟩]
def xyK : List Ent := [⟨q, 0, 1⟩, ⟨q, 1, 1⟩, ⟨q, 2, 1⟩, ⟨q, 3, 1⟩]

/-- An entry whose `y` may be negated, and the accumulator in its slots and one. -/
def ntK : List Ent := [⟨q, 0, 1⟩, ⟨q, 1, 1 + nn n⟩, ⟨q, 2, 1⟩, ⟨q, 3, 1⟩]
def entK : List Ent := accS n q ++ ntK n q

end

/-! ## What they compute -/

section
variable {m : Nat} [NeZero m]

/-- The elements of the accumulator of the point `(X, Y, Z)`. -/
def accX (X Y Z : Fin m) (i : Nat) : Fin m :=
  match i with
  | 0 => 2 * Y + Z
  | 1 | 3 | 7 => 2 * Y
  | 2 | 9 => 3 * (X * X - Z * Z * (Z * Z))
  | 4 => Z
  | 5 => Z * Z
  | 6 => -X
  | 8 => -(3 * (X * X - Z * Z * (Z * Z)))
  | _ => X * X

theorem fin1 : Fin.ofNat m 1 = 1 := rfl
theorem fin2 : Fin.ofNat m 2 = 2 := rfl
theorem fin3 : Fin.ofNat m 3 = 3 := rfl
theorem fin4 : Fin.ofNat m 4 = 4 := rfl
theorem fin6 : Fin.ofNat m 6 = 6 := rfl
theorem fin8 : Fin.ofNat m 8 = 8 := rfl

theorem lt11 {i : Nat} (h : i < 11) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega

/-- The doubling. -/
theorem dblX (n q : Nat) (X Y Z X' Y' Z' : Fin m) (h1 : X' = 6 * (X * X - Z * Z * (Z * Z)) * (6 * (X * X - Z * Z * (Z * Z))) - 32 * X * Y * Y)
    (h2 : Y' = 6 * (X * X - Z * Z * (Z * Z)) * (16 * X * Y * Y - X') - 64 * Y * Y * Y * Y) (h3 : Z' = 4 * Y * Z) :
    ∀ i < 11, outX (sq4 (outX (sq4 (outX (sq4 (accX X Y Z)) (dbl1O n q))) (dbl2O n q))) (dbl3O n q) i = accX X' Y' Z' i := by
  intro i hi
  have e : 6 * (X * X - Z * Z * (Z * Z)) = 2 * (3 * (X * X - Z * Z * (Z * Z))) := by grind -lia
  rw [e] at h1 h2
  clear e
  have e1 : 0 - Z * Z - 2 * Y * (2 * Y) + (2 * Y + Z) * (2 * Y + Z) = Z' := by subst h3; grind -lia
  unfold accX
  generalize 3 * (X * X - Z * Z * (Z * Z)) = N at *
  obtain ⟨a, ha⟩ : ∃ a, a = 48 * X * Y * Y - 4 * (N * N) := ⟨_, rfl⟩
  have e2 : -N - 4 * (N * N) - 6 * (X * X) - 6 * (2 * Y * (2 * Y) * (2 * Y * (2 * Y))) + 6 * ((0 - -X + 2 * Y * (2 * Y)) * (0 - -X + 2 * Y * (2 * Y))) = a - N := by
    subst ha; grind -lia
  have e3 : N - 4 * (N * N) - 6 * (X * X) - 6 * (2 * Y * (2 * Y) * (2 * Y * (2 * Y))) + 6 * ((0 - -X + 2 * Y * (2 * Y)) * (0 - -X + 2 * Y * (2 * Y))) = a + N := by
    subst ha; grind -lia
  have e4 : 0 - 4 * (N * N) - 4 * (X * X) - 4 * (2 * Y * (2 * Y) * (2 * Y * (2 * Y))) + 4 * ((0 - -X + 2 * Y * (2 * Y)) * (0 - -X + 2 * Y * (2 * Y))) = -X' := by
    subst h1; grind -lia
  have e5 : 0 - 8 * (2 * Y * (2 * Y) * (2 * Y * (2 * Y))) - (a - N) * (a - N) + (a + N) * (a + N) = 2 * Y' := by subst h1 h2 ha; grind -lia
  have e6 : Z' - 8 * (2 * Y * (2 * Y) * (2 * Y * (2 * Y))) - (a - N) * (a - N) + (a + N) * (a + N) = 2 * Y' + Z' := by
    rw [← e5]; grind -lia
  clear h1 h2 h3 ha
  rcases lt11 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [outX, dbl3O, dbl2O, dbl1O, evF, sq4, List.getD_cons_zero, List.getD_cons_succ, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin3, fin4, fin6, fin8, Fin.zero_add, Fin.one_mul, e1, e2, e3, e4, e5, e6]
  all_goals clear e1 e2 e3 e4 e5 e6
  all_goals grind -lia

/-- The addition of `(x, y)`: the elements of an entry after the accumulator's. -/
def addX (X Y Z x y : Fin m) (i : Nat) : Fin m :=
  match i with
  | 0 => Z
  | 1 => Z * Z
  | 2 => -X
  | 3 => 2 * Y
  | 4 => -(3 * (X * X - Z * Z * (Z * Z)))
  | 5 => 3 * (X * X - Z * Z * (Z * Z))
  | 6 => X * X
  | 7 => x
  | 8 => y
  | _ => 0

theorem addX_ok (n q yb : Nat) (X Y Z x y X' Y' Z' h r : Fin m) (hh : h = x * (Z * Z) - X) (hr : r = 2 * (y * Z * (Z * Z)) - 2 * Y)
    (h1 : X' = r * r - 4 * h * h * h - 8 * X * h * h) (h2 : Y' = r * (4 * X * h * h - X') - 8 * Y * h * h * h) (h3 : Z' = 2 * Z * h) :
    ∀ i < 11, outX (ml4 (outX (ml4 (outX (ml4 (outX (ml4 (outX (addX X Y Z x y) (add1O n q yb))) (add2O n q yb))) (add3O n q yb))) (add4O n q yb))) (add5O n q) i = accX X' Y' Z' i := by
  intro i hi
  have e2 : -X + Z * Z * x = h := by subst hh; grind -lia
  have e3 : 2 * -X + 2 * (Z * Z * x) = 2 * h := by subst hh; grind -lia
  have e4 : 0 - 2 * Y + 2 * (Z * Z * y * Z) = r := by subst hr; grind -lia
  have e5 : 0 - 2 * (-X * (2 * h * (2 * h))) - r * r + h * (2 * h * (2 * h)) = -X' := by subst h1; grind -lia
  have e6 : 0 - 2 * (2 * Y * (h * (2 * h * (2 * h)))) + 2 * ((0 - 3 * (-X * (2 * h * (2 * h))) - r * r + h * (2 * h * (2 * h))) * r) = 2 * Y' := by
    subst h1 h2; grind -lia
  have e7 : 2 * h * Z = Z' := by subst h3; grind -lia
  have e8 : Z' - 2 * (2 * Y * (h * (2 * h * (2 * h)))) + 2 * ((0 - 3 * (-X * (2 * h * (2 * h))) - r * r + h * (2 * h * (2 * h))) * r) = 2 * Y' + Z' := by
    rw [← e6]; grind -lia
  clear hh hr h1 h2 h3
  rcases lt11 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [outX, add1O, add2O, add3O, add4O, add5O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, accX, addX, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, Fin.zero_add, Fin.one_mul, e2, e3, e4, e5, e6, e7, e8]
  all_goals clear e2 e3 e4 e5 e6 e7 e8
  all_goals grind -lia

end

/-- Two points with one `Z`: `(X, Y, Z)` and `(X - u, Y - v, Z)`. -/
structure CoZ (m : Nat) where
  X : Fin m
  Y : Fin m
  u : Fin m
  v : Fin m
  Z : Fin m

section
variable {m : Nat} [NeZero m]

/-- The first point, and the sum, with the sum's `Z`. -/
def CoZ.next (t : CoZ m) : CoZ m :=
  let W := t.X * (t.u * t.u)
  let A := t.Y * (t.u * (t.u * t.u))
  let X := t.v * t.v - 2 * W + t.u * (t.u * t.u)
  let Y := t.v * (W - X) - A
  ⟨W, A, W - X, A - Y, t.Z * t.u⟩

/-- The double of `(x, y)`, and `(x, y)`. -/
def CoZ.dbl (x y : Fin m) : CoZ m :=
  let M := 3 * (x * x - 1)
  let S := x * (y * y)
  let u := M * M - 12 * S
  ⟨M * M - 8 * S, 0 - M * u - 8 * (y * y * (y * y)), u, 0 - M * u - 16 * (y * y * (y * y)), 2 * y⟩

/-- The elements of a step. -/
def stX (t : CoZ m) (i : Nat) : Fin m :=
  match i with
  | 0 | 4 | 8 => t.v
  | 1 | 9 => t.X
  | 2 | 7 | 10 => t.u
  | 3 | 11 => t.Z
  | 5 | 6 => t.u * t.u
  | _ => t.Y

/-- The elements of a sum. -/
def sumX (t : CoZ m) (i : Nat) : Fin m :=
  match i with
  | 0 => t.next.X - t.next.u
  | 1 => t.next.Y - t.next.v
  | 2 => t.u
  | _ => t.Z

theorem fin12 : Fin.ofNat m 12 = 12 := rfl
theorem fin16 : Fin.ofNat m 16 = 16 := rfl

theorem addT (n q y : Nat) (t : CoZ m) : ∀ i < 17, outX (ml4 (outX (ml4 (stX t)) (tadd1O n q y))) (tadd2O n q y) i = if i < 13 then stX t.next i else sumX t (i - 13) := by
  intro i hi
  have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  obtain ⟨X, Y, u, v, Z⟩ := t
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [outX, tadd2O, tadd1O, evF, ml4, List.getD_cons_zero, List.getD_cons_succ, stX, sumX, CoZ.next, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3]
    grind -lia

/-- `(x, y, 0, 1)`. -/
def xyX (x y : Fin m) (i : Nat) : Fin m :=
  match i with
  | 0 => x
  | 1 => y
  | 2 => 0
  | _ => 1

theorem dblT (n q yb : Nat) (x y : Fin m) : ∀ i < 13, outX (ml4 (outX (ml4 (outX (sq4 fun i => xyX x y (if i < 4 then i else i - 4)) (tdbl1O n q yb))) (tdbl2O n q yb))) (tdbl3O n q yb) i =
    stX (CoZ.dbl x y) i := by
  intro i hi
  have key : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases key with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [outX, tdbl1O, tdbl2O, tdbl3O, evF, ml4, sq4, List.getD_cons_zero, List.getD_cons_succ, stX, xyX, CoZ.dbl, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3, fin8, fin12]
    grind -lia

end


/-! ## Programs -/

section
variable (n q base : Nat) (a : Vec := .ifma)

/-- A doubling, an addition, the table's double and its additions, a sum in affine coordinates, and the first entry as the
accumulator. -/
def dblB : List Blk := [.sqr, .lin (dbl1O n q) (dbl1 n base), .sqr, .lin (dbl2O n q) (dbl2 n base), .sqr, .lin (dbl3O n q) (dbl3 n base a)]
def addB : List Blk := [.lin (add1O n q (a.yp n)) (add1 n base a), .mul, .lin (add2O n q (a.yp n)) (add2 n base a), .mul, .lin (add3O n q (a.yp n)) (add3 n base a), .mul,
  .lin (add4O n q (a.yp n)) (add4 n base a), .mul, .lin (add5O n q) (add5 n base a)]
def tdblB : List Blk := [.sqr, .lin (tdbl1O n q (a.yp n)) (tdbl1 n base a), .mul, .lin (tdbl2O n q (a.yp n)) (tdbl2 n base a), .mul, .lin (tdbl3O n q (a.yp n)) (tdbl3 n base a)]
def taddB : List Blk := [.mul, .lin (tadd1O n q (a.yp n)) (tadd1 n base a), .mul, .lin (tadd2O n q (a.yp n)) (tadd2 n base a)]
def taffB : List Blk := [.lin (tback1O n q (a.yp n)) (tback1 n base a), .mul, .lin (tback2O n q (a.yp n)) (tback2 n base a), .mul]
def setB : List Blk := [.sqr, .lin (set1O n q) (set1 n base a)]

/-- The checks of these programs, for slots from `base` (`q = 32 + base / 32`), of which all but the last two do not write
slot `SE`. -/
structure PtOk (P P0 : Par) (m n : Nat) [NeZero m] (zs : List (Nat × Nat)) (q base : Nat) (sq ml : List Instr) (a : Vec := .ifma) : Prop where
  fld : Prods P m n (a.yp n) zs sq ml
  fld0 : Prods P0 m n (a.yp n) zs sq ml
  hal : P.al < 32 ∧ P0.al = P.al
  dbl : Run P n (a.yp n) zs (accK n q) (dblB n q base a) (accK n q)
  add : Run P n (a.yp n) zs (entK n q) (addB n q base a) (accK n q)
  load : Run P n (a.yp n) zs (accS n q) [.lin (loadO n q) (load n base)] (accK n q)
  tdbl : Run P n (a.yp n) zs (one4 ++ xyK q) (tdblB n q base a) (stK n q (a.yp n))
  tadd : Run P n (a.yp n) zs (stK n q (a.yp n)) (taddB n q base a) (stK n q (a.yp n) ++ sumK n q)
  set : Run P n (a.yp n) zs (ntK n 0 ++ ntK n q) (setB n q base a) (accS n q)
  aff : Run P0 n (a.yp n) zs (⟨q, 0, 1⟩ :: sumK n q) (taffB n q base a) (one4 ++ [⟨q, 0, 1⟩])

end

section
variable {m : Nat} [NeZero m] (n q y base : Nat)

theorem one_term (x : Nat → Fin m) (i : Nat) : evF x [⟨i, 1, false⟩] = x i := by
  simp only [evF, Bool.cond_false, fin1, Fin.one_mul, Fin.zero_add]

theorem loadX (X Y Z : Fin m) : ∀ i < 11, outX (fun i => accX X Y Z (i + 4)) (loadO n q) i = accX X Y Z i := by
  intro i hi
  rcases lt11 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [outX, loadO, evF, Bool.cond_false, fin1, Fin.one_mul, Fin.zero_add, List.getD_cons_zero, List.getD_cons_succ] <;> rfl

theorem setX (x y : Fin m) : ∀ i < 7, outX (sq4 fun i => xyX x y (if i < 4 then i else i - 4)) (set1O n q) i = accX x y 1 (i + 4) := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [sq4, outX, set1O, evF, List.getD_cons_zero, List.getD_cons_succ, accX, xyX, Bool.cond_true, Bool.cond_false, Nat.reduceLT,
      ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd, fin1, fin2, fin3] <;> grind -lia

theorem affX (w : Fin m) (x : Nat → Fin m) : ∀ i < 5, ml4 (outX (ml4 (outX (fun i => if i = 0 then w else x (i - 1)) (tback1O n q y))) (tback2O n q y)) i =
    if i = 0 then x 0 * (w * w) else if i = 1 then w * x 1 * (w * w) else if i = 2 then w * x 2 * (w * w) else if i = 3 then w * x 3 * (w * w) else w * x 2 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp only [ml4, outX, tback1O, tback2O, one_term, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceLT, ite_true, ite_false, Nat.reduceSub, Nat.reduceAdd] <;> rfl

end

section
variable {P P0 : Par} {m n q base : Nat} {zs : List (Nat × Nat)} [NeZero m] {sq ml : List Instr} {a : Vec} (h : PtOk P P0 m n zs q base sq ml a)
include h

theorem PtOk.dbl_ok {s₀ : State} (hc : Ctx P s₀) {X Y Z : Fin m} (hH : Holds P.al n s₀ (accK n q) (accX X Y Z)) {X' Y' Z' : Fin m}
    (h1 : X' = 6 * (X * X - Z * Z * (Z * Z)) * (6 * (X * X - Z * Z * (Z * Z))) - 32 * X * Y * Y)
    (h2 : Y' = 6 * (X * X - Z * Z * (Z * Z)) * (16 * X * Y * Y - X') - 64 * Y * Y * Y * Y) (h3 : Z' = 4 * Y * Z) :
    WP isa (seqC sq ml (dblB n q base a)) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holds P.al n s (accK n q) (accX X' Y' Z') :=
  run_ok h.fld h.hal.1 h.dbl hc hH (dblX n q X Y Z X' Y' Z' h1 h2 h3)

theorem PtOk.add_ok {s₀ : State} (hc : Ctx P s₀) {X Y Z x y : Fin m} (hH : Holds P.al n s₀ (entK n q) (addX X Y Z x y)) {X' Y' Z' d r : Fin m}
    (hh : d = x * (Z * Z) - X) (hr : r = 2 * (y * Z * (Z * Z)) - 2 * Y)
    (h1 : X' = r * r - 4 * d * d * d - 8 * X * d * d) (h2 : Y' = r * (4 * X * d * d - X') - 8 * Y * d * d * d) (h3 : Z' = 2 * Z * d) :
    WP isa (seqC sq ml (addB n q base a)) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holds P.al n s (accK n q) (accX X' Y' Z') :=
  run_ok h.fld h.hal.1 h.add hc hH (addX_ok n q (a.yp n) X Y Z x y X' Y' Z' d r hh hr h1 h2 h3)

theorem PtOk.load_ok {s₀ : State} (hc : Ctx P s₀) {X Y Z : Fin m} (hH : Holds P.al n s₀ (accS n q) fun i => accX X Y Z (i + 4)) :
    WP isa (.block (Impl.Fe48.X86_64.load n base)) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holds P.al n s (accK n q) (accX X Y Z) :=
  run_ok h.fld h.hal.1 h.load hc hH (loadX n q X Y Z)

/-- The first entry as the accumulator. -/
theorem PtOk.set_ok {s₀ : State} (hc : Ctx P s₀) {x y : Fin m} (hH : Holds P.al n s₀ (ntK n 0 ++ ntK n q) fun i => xyX x y (if i < 4 then i else i - 4)) :
    WP isa (seqC sq ml (setB n q base a)) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holds P.al n s (accS n q) fun i => accX x y 1 (i + 4) :=
  run_ok h.fld h.hal.1 h.set hc hH (setX n q x y)

/-- A sum `[X, Y, u, _]` in affine coordinates, and the inverse of the `Z` before its, from that `w` of its own. -/
theorem PtOk.aff_ok {s₀ : State} (hc : Ctx P0 s₀) {w : Fin m} {x : Nat → Fin m} (hw : Hd P.al n s₀ ⟨q, 0, 1⟩ w) (hS : Holds P.al n s₀ (sumK n q) x) :
    WP isa (seqC sq ml (taffB n q base a)) s₀ fun s => Vs P0 s₀ s ∧ Ctx P0 s ∧ Hd P.al n s ⟨q, 0, 1⟩ (w * x 2) ∧
      ∃ r, Holds P.al n s one4 r ∧ r 0 = x 0 * (w * w) ∧ r 1 = w * x 1 * (w * w) := by
  have hal := h.hal.2
  have hH : Holds P0.al n s₀ (⟨q, 0, 1⟩ :: sumK n q) fun i => if i = 0 then w else x (i - 1) := fun i hi => by
    rw [hal]
    cases i with
    | zero => exact hw
    | succ i => exact hS i (Nat.lt_of_succ_lt_succ hi)
  refine WP.mono (run_ok h.fld0 (hal ▸ h.hal.1) h.aff hc hH (affX n q (a.yp n) w x)) fun s ⟨v, c, H⟩ => ?_
  rw [hal] at H
  obtain ⟨h1, h2⟩ := H.app
  exact ⟨v, c, h2 0 Nat.zero_lt_one, _, h1, rfl, rfl⟩

theorem PtOk.tdbl_ok {s₀ : State} (hc : Ctx P s₀) {x y : Fin m}
    (hH : Holds P.al n s₀ (one4 ++ xyK q) fun i => xyX x y (if i < 4 then i else i - 4)) :
    WP isa (seqC sq ml (tdblB n q base a)) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holds P.al n s (stK n q (a.yp n)) (stX (CoZ.dbl x y)) :=
  run_ok h.fld h.hal.1 h.tdbl hc hH (dblT n q (a.yp n) x y)

theorem PtOk.tadd_ok {s₀ : State} (hc : Ctx P s₀) {t : CoZ m} (hH : Holds P.al n s₀ (stK n q (a.yp n)) (stX t)) :
    WP isa (seqC sq ml (taddB n q base a)) s₀ fun s => Vs P s₀ s ∧ Ctx P s ∧ Holds P.al n s (stK n q (a.yp n)) (stX t.next) ∧
      Holds P.al n s (sumK n q) (sumX t) := by
  refine WP.mono (run_ok h.fld h.hal.1 h.tadd hc hH (addT n q (a.yp n) t)) fun s ⟨v, c, H⟩ => ?_
  obtain ⟨h1, h2⟩ := H.app
  refine ⟨v, c, h1.congr fun i hi => ite_eq_left (show i < 13 from hi), h2.congr fun i _ => ?_⟩
  show (if 13 + i < 13 then stX t.next (13 + i) else sumX t (13 + i - 13)) = _
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

end

/-! ## The points -/

section
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64

variable {C : Curve}

/-- The points before step `k`. -/
def cz {m : Nat} [NeZero m] (x y : Fin m) : Nat → CoZ m
  | 0 => CoZ.dbl x y
  | k + 1 => (cz x y k).next

/-- `2 P` and `[2 k + 1]P`, with one `Z`. -/
structure CzOk (P : Point C) (k : Nat) (t : CoZ C.p) : Prop where
  two : InvJ C t.X t.Y t.Z (mul 2 P)
  odd : InvJ C (t.X - t.u) (t.Y - t.v) t.Z (mul (2 * k + 1) P)
  z : t.Z ≠ 0

variable (hC : Law C) (hO : PrimeOrder C) (ha : AM3 C) (hn : 34 ≤ C.n) {P : Point C} (hP : onCurve C P = true) (hP0 : P ≠ .infinity)
include hC hO ha hn hP hP0

omit hn hO hP0 in
theorem czDbl_jac {x y : Fe C} (hj : InvJ C x y 1 P) :
    InvJ C (CoZ.dbl x y).X (CoZ.dbl x y).Y (CoZ.dbl x y).Z (Spec.Weierstrass.add P P) := by
  refine InvJ.dbl' hC ha hP hj ?_
  simp only [CoZ.dbl, dblJF, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind -lia

theorem czDbl_ok {x y : Fe C} (hj : InvJ C x y 1 P) : CzOk P 0 (CoZ.dbl x y) := by
  have j2 := czDbl_jac hC ha hP hj
  rw [show Spec.Weierstrass.add P P = mul 2 P by
    rw [show Spec.Weierstrass.add P P = Spec.Weierstrass.add (mul 1 P) (mul 1 P) by rw [mul_one_pt], hC.add_mul_mul hP]] at j2
  have hz : (CoZ.dbl x y).Z ≠ 0 := fun hh =>
    CoZTable.two_ne_zero_pt hO hP hP0 (by omega) ((j2.z_zero_iff hC).mp hh)
  refine ⟨j2, ?_, hz⟩
  rw [show 2 * 0 + 1 = 1 from rfl, mul_one_pt]
  refine hj.rescale hC hz hC.one_ne_zero ?_ ?_ ?_ <;> simp only [CoZ.dbl] <;> grind -lia

theorem czNext_ok {t : CoZ C.p} {k : Nat} (hk : k ≤ 14) (h : CzOk P k t) : CzOk P (k + 1) t.next ∧ t.u ≠ 0 := by
  obtain ⟨h1, h2, hz⟩ := h
  have hx := zadduO_x hC hO hP hP0 hn (m := k + 1) (by omega) (by omega) h1 (by rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; exact h2) hz
  obtain ⟨js, jd⟩ := InvJ.zaddu hC ha (hC.onCurve_mul hP 2) (hC.onCurve_mul hP _) h1 h2 hz hx
  rw [hC.add_mul_mul hP] at js
  have e : zadduF t.X t.Y (t.X - t.u) (t.Y - t.v) t.Z =
      ((t.next.X - t.next.u, t.next.Y - t.next.v, t.next.Z), (t.next.X, t.next.Y)) := by
    simp only [zadduF, CoZ.next, Prod.mk.injEq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> grind -lia
  rw [e] at js jd
  have js' : InvJ C (t.next.X - t.next.u) (t.next.Y - t.next.v) t.next.Z (mul (2 * (k + 1) + 1) P) := by
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega]; exact js
  refine ⟨⟨jd, js', fun hh => Window5.mul_ne_infinity hO hP hP0 (m := 2 * (k + 1) + 1) (by omega) (by omega) ((js'.z_zero_iff hC).mp hh)⟩, fun hu => hx ?_⟩
  rw [hu]; grind -lia

theorem cz_ok {x y : Fe C} (hj : InvJ C x y 1 P) : ∀ k ≤ 15, CzOk P k (cz x y k)
  | 0, _ => czDbl_ok hC hO ha hn hP hP0 hj
  | k + 1, h => (czNext_ok hC hO ha hn hP hP0 (by omega) (cz_ok hj k (by omega))).1

end



/-! ## Points -/

section
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
variable {C : Curve}

/-- A doubling. -/
theorem dbl_pt (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {X Y Z X' Y' Z' : Fe C} {Q : Point C} (hQ : onCurve C Q = true)
    (h : InvJ C X Y Z Q)
    (h1 : X' = 6 * (X * X - Z * Z * (Z * Z)) * (6 * (X * X - Z * Z * (Z * Z))) - 32 * X * Y * Y)
    (h2' : Y' = 6 * (X * X - Z * Z * (Z * Z)) * (16 * X * Y * Y - X') - 64 * Y * Y * Y * Y) (h3 : Z' = 4 * Y * Z) :
    InvJ C X' Y' Z' (Spec.Weierstrass.add Q Q) := by
  refine (h.dbl hC ha hQ).rescale hC h2 hC.one_ne_zero ?_ ?_ ?_
  all_goals simp only [dblJF]; subst h1 h2' h3; grind -lia

/-- An addition of a point in affine coordinates, neither exceptional. -/
theorem add_pt (hC : Law C) (ha : AM3 C) (h2 : (2 : Fe C) ≠ 0) {A W : Point C} (hA : onCurve C A = true) (hW : onCurve C W = true)
    (n0 : A ≠ .infinity) (n1 : A ≠ W) {X Y Z x y X' Y' Z' h r : Fe C} (jA : InvJ C X Y Z A) (hE : InvJ C x y 1 W)
    (hh : h = x * (Z * Z) - X) (hr : r = 2 * (y * Z * (Z * Z)) - 2 * Y)
    (h1 : X' = r * r - 4 * h * h * h - 8 * X * h * h) (h2' : Y' = r * (4 * X * h * h - X') - 8 * Y * h * h * h) (h3 : Z' = 2 * Z * h) :
    InvJ C X' Y' Z' (Spec.Weierstrass.add A W) := by
  refine (jA.maddE hC ha hA hW n0 n1 hE).rescale hC h2 hC.one_ne_zero ?_ ?_ ?_
  all_goals simp only [maddJF]; subst h1 h2' h3 hh hr; grind -lia

end

/-! ## Slots and memory -/

section
open VG.Proof.Mont VG.Proof.Mont.X86_64 VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64
open VG.Impl.Rsa.X86_64.CrtIfma (at_)

/-- A slot's limb, as a word of the working space. -/
theorem pl_slot {s : State} {base : Addr} (h : s.gpr .rdi = base) {q : Nat} (hq : 32 ≤ q) (k : Nat) :
    pl 0 s q k = (word s.mem base (32 * (q - 32) + 8 * k)).toInt := by
  unfold pl leafP
  rw [show Nat.blt q 32 = false from Bool.eq_false_iff.mpr fun hb => by have := Nat.blt_eq.mp hb; omega]
  show (s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (0 + 32 * (q - 32) + 8 * k)) 64).toInt = _
  rw [h, Nat.zero_add]

/-- An element in a slot, after a change elsewhere. -/
theorem hd_unch {m : Nat} [NeZero m] {s t : State} {base : Addr} {n : Nat} {W : List (Nat × Nat)} (hs : s.gpr .rdi = base) (ht : t.gpr .rdi = base)
    (hU : Unch base W s.mem t.mem) {a : Ent} (ha : 32 ≤ a.b ∧ a.b + n ≤ 2 ^ 20 ∧ a.k < 4) {x : Fin m}
    (hW : ∀ w ∈ W, ∀ j < n, 32 * (a.b + j - 32) + 8 * a.k + 8 ≤ w.1 ∨ w.1 + w.2 ≤ 32 * (a.b + j - 32) + 8 * a.k)
    (h : Hd 0 n s a x) : Hd 0 n t a x := by
  have e : ∀ j < n, pl 0 t (a.b + j) a.k = pl 0 s (a.b + j) a.k := fun j hj => by
    rw [pl_slot hs (by omega), pl_slot ht (by omega), hU.word (fun w hw => hW w hw j hj) (by omega)]
  refine ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, ?_⟩
  rw [← h.val]
  exact congrArg _ (sumL_congr fun j hj => e j (List.mem_range.1 hj))

/-- After a copy through `ymm r`. -/
structure Cp (s t : State) (r : Nat := 22) : Prop where
  keep : KeepRegs [] s t
  v : ∀ i < r, ∀ k, (envOf t).v i k = (envOf s).v i k

theorem Cp.refl (s : State) (r : Nat) : Cp s s r := ⟨⟨fun _ _ => rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩
theorem Cp.trans {s t u : State} {r : Nat} (h : Cp s t r) (h' : Cp t u r) : Cp s u r :=
  ⟨h.keep.trans h'.keep, fun r hr k => (h'.v r hr k).trans (h.v r hr k)⟩

theorem vr_ne {A : Vec} {r : Nat} (hr : r < A.cp) : VG.Impl.Rsa.X86_64.CrtIfma.vreg r ≠ v A.cp := by
  intro h
  have := congrArg VG.Proof.Bignum.X86_64.Ifma.vi h
  revert this; revert r; cases A <;> decide

theorem ldm_eq (A : Vec) (m : MemOp) (s : State) : exec (A.ldm A.cp m) s = (s.load256 (s.ea m)).map fun x => s.setVy (v A.cp) x := by
  cases A <;> rfl

theorem stm_eq (A : Vec) (m : MemOp) (s : State) : exec (A.stm m A.cp) s = s.store256 (s.ea m) (s.vy (v A.cp)) := by
  cases A <;> rfl

theorem vy_setVy (s : State) (d : VReg) (x : BitVec 256) : (s.setVy d x).vy d = x := by
  refine VG.Proof.X25519.X86_64.Ifma.eq_of_qword256 fun k _ => ?_
  have := VG.Proof.Bignum.X86_64.Ifma.qv_setVy s d d x k
  rwa [ite_eq_left rfl] at this

section
variable {base : Addr} {size : Nat} {A : Vec}

/-- 32 bytes. -/
theorem vc1_ok {s : State} (hs : Scr s base size) {a b : Nat} (ha : a + 32 ≤ size) (hb : b + 32 ≤ size) {ms md : MemOp}
    (es : s.ea ms = base + BitVec.ofNat 64 a) (ed : ∀ t : State, t.gpr = s.gpr → t.ea md = base + BitVec.ofNat 64 b) :
    WP isa (.block [A.ldm A.cp ms, A.stm md A.cp]) s fun t => Cp s t A.cp ∧ Unch base [(b, 32)] s.mem t.mem ∧
      ∀ k < 4, word t.mem base (b + 8 * k) = word s.mem base (a + 8 * k) := by
  have hn := hs.nowrap
  have r1 : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 a) 32 := ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base base ha (by omega)⟩
  have r2 : InRegions s.wr (base + BitVec.ofNat 64 b) 32 := ⟨_, hs.wr, Offset.contains_base base hb (by omega)⟩
  refine WP.block_cons_iff.2 ⟨s.setVy (v A.cp) (s.mem.readW (base + BitVec.ofNat 64 a) 256), by simp only [ldm_eq, State.load256, es, r1, ite_true, Option.map_some], ?_⟩
  generalize hx : s.mem.readW (base + BitVec.ofNat 64 a) 256 = x
  have g : (s.setVy (v A.cp) x).gpr = s.gpr := by unfold v; cases A <;> rfl
  have m : (s.setVy (v A.cp) x).mem = s.mem := VG.Proof.P256.X86_64.Ifma.mem_setVy ..
  refine WP.block_cons_iff.2 ⟨{ s.setVy (v A.cp) x with mem := s.mem.writeW (base + BitVec.ofNat 64 b) x }, ?_, WP.block_nil ⟨⟨⟨fun r _ => congrFun g r, by unfold v; cases A <;> rfl, by unfold v; cases A <;> rfl⟩, fun r hr k => ?_⟩, fun y hy => ?_, fun k hk => ?_⟩⟩
  · have w' : InRegions (s.setVy (v A.cp) x).wr (base + BitVec.ofNat 64 b) 32 := by unfold v; cases A <;> exact r2
    simp only [stm_eq, ed _ g, State.store256, w', ite_true, m, vy_setVy]
  · show (VG.Proof.Bignum.X86_64.Ifma.qv (s.setVy (v A.cp) x) (v r) k).toInt = (VG.Proof.Bignum.X86_64.Ifma.qv s (v r) k).toInt
    rw [VG.Proof.Bignum.X86_64.Ifma.qv_setVy, ite_eq_right (vr_ne hr)]
  · have h1 := hy (b, 32) (List.mem_singleton.2 rfl)
    refine writeW_byte_off _ _ _ _ ?_
    simp only [Offset.sub_add_eq, Offset.toNat_sub_ofNat, Nat.reduceDiv]
    have := (y - base).isLt
    simp only [VG.Proof.Mont.ofs] at h1
    omega
  · have r1 := readW_writeW_inside s.mem (base + BitVec.ofNat 64 b) x (k := 8 * k) (n := 8) (by omega) (by decide)
    have r2 := readW_extract s.mem (base + BitVec.ofNat 64 a) (w := 256) (k := 8 * k) (n := 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at r1 r2
    exact r1.trans (by rw [← hx]; exact r2)

/-- The `N` rows of a slot. -/
theorem vc_ok {s : State} (hs : Scr s base size) {a b N : Nat} (ha : a + 32 * N ≤ size) (hb : b + 32 * N ≤ size) (hab : a + 32 * N ≤ b ∨ b + 32 * N ≤ a)
    (f : Nat → MemOp × MemOp) (hf : ∀ i < N, ∀ t : State, t.gpr = s.gpr → t.ea (f i).1 = base + BitVec.ofNat 64 (a + 32 * i) ∧
      t.ea (f i).2 = base + BitVec.ofNat 64 (b + 32 * i)) :
    ∀ n ≤ N, WP isa (.block ((List.range n).flatMap fun i => [A.ldm A.cp (f i).1, A.stm (f i).2 A.cp])) s fun t => Cp s t A.cp ∧
      Unch base [(b, 32 * N)] s.mem t.mem ∧ ∀ i < n, ∀ k < 4, word t.mem base (b + 32 * i + 8 * k) = word s.mem base (a + 32 * i + 8 * k)
  | 0, _ => WP.block_nil ⟨Cp.refl s _, Unch.refl _ _ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, hn => by
    have hw := hs.nowrap
    rw [List.range_succ, List.flatMap_append, WP.block_append_iff]
    refine WP.mono (vc_ok hs ha hb hab f hf n (by omega)) fun t ⟨ct, Ut, et⟩ => ?_
    have gt : t.gpr = s.gpr := funext fun r => ct.keep.gpr r (by simp)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine WP.mono (vc1_ok (hs.of_keepRegs ct.keep (by simp)) (a := a + 32 * n) (b := b + 32 * n) (by omega) (by omega) (hf n (by omega) t gt).1
      fun u hu => (hf n (by omega) u (hu.trans gt)).2) fun u ⟨cu, Uu, eu⟩ => ⟨ct.trans cu, (Ut.trans Uu).cover (by simp; omega), fun i hi k hk => ?_⟩
    by_cases h : i = n
    · subst h
      rw [eu k hk, Ut.word (by simp; omega) (by omega)]
    · rw [Uu.word (by simp; omega) (by omega), et i (by omega) k hk]

end

/-- An element in the memory: its limbs 32 bytes apart. -/
structure MEnt {m : Nat} [NeZero m] (n : Nat) (base : Addr) (M : Mem) (o u : Nat) (x : Fin m) : Prop where
  bd : ∀ j < n, -((u - nn n) * un n : Nat) ≤ (word M base (o + 32 * j)).toInt ∧ (word M base (o + 32 * j)).toInt ≤ (u * un n : Nat)
  val : ofI m (numL (fun j => (word M base (o + 32 * j)).toInt) n) = x

theorem MEnt.congr {m n : Nat} [NeZero m] {base : Addr} {M M' : Mem} {o o' u : Nat} {x : Fin m} (h : MEnt n base M o u x)
    (e : ∀ j < n, word M' base (o' + 32 * j) = word M base (o + 32 * j)) : MEnt n base M' o' u x :=
  ⟨fun j hj => by rw [e j hj]; exact h.bd j hj, by
    rw [← h.val]; exact congrArg _ (sumL_congr fun j hj => by rw [e j (List.mem_range.1 hj)])⟩

/-- As an element of a slot. -/
theorem ment_hd {s : State} {base : Addr} (hdi : s.gpr .rdi = base) {m n b k u : Nat} [NeZero m] (hb : 32 ≤ b) {x : Fin m} :
    Hd 0 n s ⟨b, k, u⟩ x ↔ MEnt n base s.mem (32 * (b - 32) + 8 * k) u x := by
  have e (j : Nat) : pl 0 s (b + j) k = (word s.mem base (32 * (b - 32) + 8 * k + 32 * j)).toInt := by
    rw [pl_slot hdi (by omega), show 32 * (b + j - 32) + 8 * k = 32 * (b - 32) + 8 * k + 32 * j by omega]
  exact ⟨fun h => ⟨fun j hj => by rw [← e]; exact h.bd j hj, by simp only [← e]; exact h.val⟩,
    fun h => ⟨fun j hj => by dsimp only; rw [e]; exact h.bd j hj, by simp only [e]; exact h.val⟩⟩

end

/-! ## Scalar code, and the registers' elements in words -/

section
open Spec.Weierstrass VG.Proof.Weierstrass VG.Proof.Weierstrass.X86_64 VG.Proof.Mont VG.Proof.Mont.X86_64

theorem shl_or {x y : Nat} {k : Nat} (hx : x < 2 ^ k) : x ||| y * 2 ^ k = x + y * 2 ^ k := by
  rw [Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

/-- The registers that scalar code keeps. -/
theorem wpk {c : Prog isa} {s : State} {Q : State → Prop} (rs : List Reg) (h : WP isa c s Q)
    (hc : VG.Proof.MlKem.X86_64.writesOnly rs c = true) : WP isa c s fun s' => Q s' ∧ KeepRegs rs s s' :=
  WP.mono (VG.Proof.MlKem.X86_64.WP.keep rs h hc) fun _ ⟨q, k⟩ => ⟨q, ⟨k.1, k.2.1, k.2.2⟩⟩

/-- Scalar code keeps the vector registers. -/
theorem vk {c : Prog isa} (hc : scalCode c = true) {s : State} {Q : State → Prop} (h : WP isa c s Q) :
    WP isa c s fun t => Q t ∧ ∀ r k, (envOf t).v r k = (envOf s).v r k :=
  WP.mono (WP.hvecKeep hc (WP.vecKeep hc h)) fun t ⟨⟨q, x, y⟩, yh⟩ => ⟨q, fun r k => by
    have e : t.vy (VG.Impl.Rsa.X86_64.CrtIfma.vreg r) = s.vy (VG.Impl.Rsa.X86_64.CrtIfma.vreg r) := by
      cases VG.Impl.Rsa.X86_64.CrtIfma.vreg r with
      | lo x' => simp only [State.vy, State.ymm, x, y]
      | hi x' => simp only [State.vy, yh]
    simp only [envOf, VG.Proof.Bignum.X86_64.Ifma.qv, e]⟩

/-- Elements, in states with the same vectors. -/
theorem holds_vk {m n : Nat} [NeZero m] {s t : State} (hv : ∀ r k, (envOf t).v r k = (envOf s).v r k) (hm : t.mem = s.mem) (hd : t.gpr .rdi = s.gpr .rdi)
    {K : List Ent} {x : Nat → Fin m} (h : Holds 0 n s K x) : Holds 0 n t K x := by
  have e (q k : Nat) : pl 0 t q k = pl 0 s q k := by
    by_cases hq : q < 32
    · rw [pl_reg 0 t hq, pl_reg 0 s hq, hv]
    · rw [pl_slot rfl (by omega), pl_slot rfl (by omega), hm, hd]
  intro i hi
  have h' := h i hi
  exact ⟨fun j hj => by rw [e]; exact h'.bd j hj, by simp only [e]; exact h'.val⟩

theorem lt4 {Q : Nat → Prop} (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) : ∀ i < 4, Q i := fun i hi => by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> with_reducible assumption

/-- The doublings' counter. -/
theorem dec11_ok (s : State) {i : Nat} (hi : 1 ≤ i) (hi' : i ≤ 5) (hb : s.gpr .r11 = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .sub .r11 (.imm 1)]) s fun t =>
      (t.gpr .r11 = BitVec.ofNat 64 (i - 1) ∧ t.zf = some (decide (i - 1 = 0)) ∧ t.mem = s.mem) ∧ KeepRegs [.r11] s t := by
  refine wpk _ ?_ rfl
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl <;>
    (xrun [hb])

/-- A product by plain one: out of Montgomery's form. -/
theorem toM_out {m R v : Nat} [NeZero m] {a : Fin m} (hR : UnitMod m R) (h : toM m R v = a * toM m R 1) : Fin.ofNat m v = a := by
  have hu := mul_rinv hR
  have h1 : Fin.ofNat m 1 = 1 := rfl
  unfold toM at h
  rw [h1] at h
  grind

/-- A product by `2 R²`: twice the number, into Montgomery's form. -/
theorem toM_in {m R v : Nat} [NeZero m] (hR : UnitMod m R) : toM m R v * toM m R (2 * (R * R) % m) = 2 * Fin.ofNat m v := by
  have hu := mul_rinv hR
  unfold toM
  rw [ofNat_mod, ofNat_mul', ofNat_mul', show Fin.ofNat m 2 = (2 : Fin m) from rfl]
  grind

theorem vz_ok (s : State) : WP isa (.block [.vop .vzeroupper]) s fun t => t.mem = s.mem ∧ KeepRegs [] s t := by
  rw [WP.block_cons_iff]
  exact ⟨_, rfl, WP.block_nil ⟨rfl, fun _ _ => rfl, rfl, rfl⟩⟩

theorem holds_nil {m : Nat} [NeZero m] {n : Nat} (s : State) (x : Nat → Fin m) : Holds 0 n s [] x := fun i hi => absurd hi (Nat.not_lt_zero i)

/-- The same point. -/
theorem InvJ2 {C : Curve} (hC : Law C) (h2 : (2 : Fe C) ≠ 0) {X Y Z : Fe C} {Q : Point C} (h : InvJ C X Y Z Q) : InvJ C (4 * X) (8 * Y) (2 * Z) Q := by
  have h8 : (8 : Fe C) ≠ 0 := by
    have := hC.mul_ne_zero (hC.mul_ne_zero h2 h2) h2
    rwa [show (2 : Fe C) * 2 * 2 = 8 by grind] at this
  rcases h with ⟨rfl, hZ⟩ | h
  · exact Or.inl ⟨rfl, by rw [hZ]; grind⟩
  · refine Or.inr ?_
    cases Q with
    | infinity => exact ⟨by have := h.1; grind, hC.mul_ne_zero h8 h.2.1, by have := h.2.2; grind⟩
    | affine x y =>
      obtain ⟨hz, hx, hy⟩ := h
      refine ⟨?_, by grind, by grind⟩
      have := hC.mul_ne_zero h8 hz
      rwa [show 2 * Z * (2 * Z) * (2 * Z) = 8 * (Z * Z * Z) by grind]

/-- The counter of the sums. -/
theorem cnt_ok (s : State) {i n : Nat} (hi : i < n) (hn : n ≤ 15) (hb : s.gpr .rbx = BitVec.ofNat 64 i) :
    WP isa (.block [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm (BitVec.ofNat 32 n))]) s fun t =>
      ((t.gpr .rbx = BitVec.ofNat 64 (i + 1) ∧ t.zf = some (decide (n - (i + 1) = 0))) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e := VG.Proof.Mont.X86_64.se_imm (c := n) (by omega)
  have e1 : BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]; rfl
  have e2 : (BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 n == 0#64) = decide (n - (i + 1) = 0) := by
    have : ∀ n < 16, ∀ i < n, (BitVec.ofNat 64 (i + 1) - BitVec.ofNat 64 n == 0#64) = decide (n - (i + 1) = 0) := by decide
    exact this n (by omega) i hi
  xrun [e, hb]
  exact ⟨e1, by rw [e1]; exact e2⟩

theorem drbx_ok (s : State) {j : Nat} (h1 : 1 ≤ j) (hb : s.gpr .rbx = BitVec.ofNat 64 j) :
    WP isa (.block [.alu .sub .rbx (.imm 1)]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 (j - 1) ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  have e : BitVec.ofNat 64 j - 1 = BitVec.ofNat 64 (j - 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [BitVec.ofNat_add, Nat.add_sub_cancel]; exact BitVec.add_sub_cancel ..
  xrun [hb]
  exact e

theorem xrbx_ok (s : State) : WP isa (.block [.alu32 .xor .rbx (.reg .rbx)]) s fun t => (t.gpr .rbx = BitVec.ofNat 64 0 ∧ t.mem = s.mem) ∧ KeepRegs [.rbx] s t := by
  refine wpk _ ?_ rfl
  xrun []

abbrev mS : Nat := 2 ^ 60
instance : NeZero mS := ⟨by decide⟩

theorem ofI_inj {x y : Int} (h : ofI mS x = ofI mS y) (hx : -(3 * 2 ^ 57) ≤ x ∧ x ≤ 3 * 2 ^ 57) (hy : -(3 * 2 ^ 57) ≤ y ∧ y ≤ 3 * 2 ^ 57) : x = y := by
  have h1 : ofI mS (x + 3 * 2 ^ 57) = ofI mS (y + 3 * 2 ^ 57) := by rw [ofI_add, ofI_add, h]
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x + 3 * 2 ^ 57 by omega)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y + 3 * 2 ^ 57 by omega)
  rw [ha, hb, ofI_natCast, ofI_natCast] at h1
  have h2 := congrArg Fin.val h1
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by unfold mS; omega), Nat.mod_eq_of_lt (by unfold mS; omega)] at h2
  omega

theorem getD_range {α : Type} (f : Nat → α) (d : α) {n i : Nat} (hi : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem toNat_toInt (x : BitVec 64) (h : 0 ≤ x.toInt) : (x.toNat : Int) = x.toInt := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split at h <;> omega

/-- Each limb of the registers as an element of its own, and where they go. -/
def saveK (n : Nat) : List Ent := (List.range (4 * n)).map fun a => ⟨a / 4, a % 4, 3⟩
def saveO (n q : Nat) : List Out := (List.range (4 * n)).map fun a => ⟨q + a / 4, a % 4, [⟨a, 1, false⟩]⟩

/-- The word of limb `i` of lane `l` of the elements at `q`. -/
def laneW (base : Addr) (m : Mem) (q l i : Nat) : BitVec 64 := word m base (32 * (q - 32) + 32 * i + 8 * l)

theorem save_ok {P : Par} (hP : P.al = 0) {n q : Nat} (hn : n ≤ 32) (hq : 32 ≤ q) {is : List Instr} (hS : linChk P 1 (saveK n) (saveO n q) is = some ())
    {s : State} {base : Addr} (hc : Ctx P s) (hdi : s.gpr .rdi = base) (hb : ∀ k < 4, ∀ j < n, 0 ≤ (envOf s).v j k ∧ (envOf s).v j k ≤ un n) :
    WP isa (.block is) s fun t => Vs P s t ∧ ∀ l < 4, ∀ i < n, ((laneW base t.mem q l i).toNat : Int) = (envOf s).v i l := by
  have one (f : Nat → Int) : numL f 1 = f 0 := by show f 0 + 2 ^ 48 * 0 = _; omega
  have H : Holds P.al 1 s (saveK n) fun a => ofI mS ((envOf s).v (a / 4) (a % 4)) := fun i hi => by
    have hi : i < 4 * n := by simpa [saveK] using hi
    rw [saveK, getD_range _ _ hi, hP]
    have e := pl_reg 0 s (p := i / 4) (by omega) (i % 4)
    have := hb (i % 4) (by omega) (i / 4) (by omega)
    have := un_le n
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain rfl : j = 0 := by omega
      show _ ≤ pl 0 s (i / 4 + 0) (i % 4) ∧ pl 0 s (i / 4 + 0) (i % 4) ≤ _
      rw [Nat.add_zero, e, show un 1 = 3 * 2 ^ 55 from rfl]; dsimp only; omega
    · rw [one]
      show ofI mS (pl 0 s (i / 4 + 0) (i % 4)) = _
      rw [Nat.add_zero, e]
  refine WP.mono (lin_ok (by rw [hP]; decide) hc H hS) fun t ⟨⟨_, r⟩, h⟩ => ?_
  have v := r.vs hc.small
  rw [hP] at h
  refine ⟨v, fun l hl i hi => ?_⟩
  have h' := h (4 * i + l) (by simp [outK, saveO]; omega)
  have ek : ∀ a < 4 * n, (outK (saveK n) (saveO n q)).getD a .zero = ⟨q + a / 4, a % 4, 3⟩ := fun a ha => by
    rw [outK, saveO, List.map_map, getD_range _ _ ha]
    show (⟨q + a / 4, a % 4, evU 0 (saveK n) [⟨a, 1, false⟩]⟩ : Ent) = _
    simp only [evU, evL, evH, saveK, getD_range (fun a => (⟨a / 4, a % 4, 3⟩ : Ent)) .zero ha]
    rfl
  rw [show nn 1 = 0 from rfl, ek _ (by omega)] at h'
  simp only [show (4 * i + l) / 4 = i by omega, show (4 * i + l) % 4 = l by omega] at h'
  have hb' := h'.bd 0 (by decide)
  have hv := h'.val
  rw [one] at hv
  dsimp only at hb' hv
  rw [show un 1 = 3 * 2 ^ 55 from rfl, show nn 1 = 0 from rfl] at hb'
  rw [Nat.add_zero, pl_slot (s := t) (base := base) (by rw [v.gpr]; exact hdi) (by omega), show 32 * (q + i - 32) + 8 * l = 32 * (q - 32) + 32 * i + 8 * l by omega] at hb' hv
  have hbb := hb l hl i hi
  have hx : outX (fun a => ofI mS ((envOf s).v (a / 4) (a % 4))) (saveO n q) (4 * i + l) = ofI mS ((envOf s).v i l) := by
    rw [outX, saveO, getD_range _ _ (by omega)]
    refine (one_term _ _).trans ?_
    rw [show (4 * i + l) / 4 = i by omega, show (4 * i + l) % 4 = l by omega]
  have := un_le n
  have := ofI_inj (x := (laneW base t.mem q l i).toInt) (hv.trans hx) (by unfold laneW; omega) (by omega)
  rw [← this]
  exact toNat_toInt _ (by omega)

/-- The registers' elements, carried, in the slot at `q`. -/
theorem lanes_ok {m : Nat} [NeZero m] {P : Par} (hP : P.al = 0) {n q yb H : Nat} {zs ys : List (Nat × Nat)} (hn : n ≤ 32) (hq : 32 ≤ q) (hlo : SubZ P.zs ys) (hys : ∀ z ∈ ys, z.1 + z.2 < 2 ^ 62) (hH : H ≤ un n) {car save : List Instr}
    (hC : check { P with zs := ys } m (bd n (-ul n) (-2 ^ 63)) (bd n (ul n) (2 ^ 63 - 1)) (linR (m - 1) (wds n) (rg 0 n)) (wds n) (rg 0 n) ivO (ivO + H) car = some ())
    (hS : linChk P 1 (saveK n) (saveO n q) save = some ()) (h4 : 4 ≤ P.cst.length) {s : State} {base : Addr} (hc : Ctx P s) (hdi : s.gpr .rdi = base)
    {x : Nat → Fin m} {K : List Ent} (hA : Args 0 n yb zs 4 K) (h : Holds 0 n s K x) :
    WP isa (.block (car ++ save)) s fun t => Vs P s t ∧
      ∀ l < 4, (∀ i < n, (laneW base t.mem q l i).toNat ≤ H) ∧ ofI m (numL (fun i => ((laneW base t.mem q l i).toNat : Int)) n) = x l := by
  obtain ⟨wa, xa⟩ := args_reg (N := 1) (by omega) rfl (.inl rfl) hA h
  rw [Nat.one_mul] at wa
  rw [WP.block_append_iff]
  refine WP.mono (carry_ok (hc.zs hlo hys) wa (by omega) (by decide) (by have := un_le n; omega) hC) fun b ⟨vb, hb⟩ => ?_
  have vb := vb.mono hlo
  have hb' : ∀ k < 4, ∀ j < n, 0 ≤ (envOf b).v j k ∧ (envOf b).v j k ≤ H := fun k hk j hj => by
    have := (hb k hk).2 j hj
    rw [Nat.zero_add] at this
    omega
  refine WP.mono (save_ok (base := base) hP hn hq hS (hc.vs h4 vb) (by rw [vb.gpr]; exact hdi) fun k hk j hj => by have := hb' k hk j hj; omega) fun t ⟨vt, ht⟩ =>
    ⟨vb.trans vt, fun l hl => ⟨fun i hi => by have := ht l hl i hi; have := hb' l hl i hi; omega, ?_⟩⟩
  have e := (hb l hl).1
  have e' := xa l hl
  rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, Nat.mul_zero] at e'
  rw [← e', ← e]
  refine congrArg _ (sumL_congr fun i hi => ?_)
  rw [Nat.zero_add]
  exact ht l hl i (List.mem_range.1 hi)

end

open VG.Proof.Mont.X86_64 in
theorem in_wr {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d n : Nat} (hd : d + n ≤ size) (hn : 0 < n) : InRegions s.wr (base + BitVec.ofNat 64 d) n :=
  ⟨_, hs.wr, Offset.contains_base base hd (by have := hs.nowrap; omega)⟩

open VG.Proof.Mont.X86_64 in
theorem in_rd {s : State} {base : Addr} {size : Nat} (hs : Scr s base size) {d n : Nat} (hd : d + n ≤ size) (hn : 0 < n) : InRegions (s.rd ++ s.wr) (base + BitVec.ofNat 64 d) n :=
  let ⟨r, h, c⟩ := in_wr hs hd hn; ⟨r, List.mem_append_right _ h, c⟩

open VG.Proof.Mont VG.Proof.Mont.X86_64 in
/-- A word from any byte of a number. -/
theorem uword {m : Mem} {base : Addr} {d b n : Nat} (hb : b + 8 ≤ 8 * n) :
    (Mont.word m base (d + b)).toNat = wordsVal m base d n / 2 ^ (8 * b) % 2 ^ 64 := by
  rw [VG.Proof.Bignum.wordsVal_read]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 64
  · rw [decide_eq_true hi, Bool.true_and, ← BitVec.getLsbD, ← BitVec.getLsbD, getLsbD_read m (off base d) (n := 8 * n) (by omega)]
    show (Mont.word m base (d + b)).getLsbD i = _
    unfold Mont.word Mem.readW
    rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, getLsbD_read m _ (n := 64 / 8) (by omega), show (i + 8 * b) / 8 = b + i / 8 by omega,
      show (i + 8 * b) % 8 = i % 8 by omega]
    unfold off
    rw [Offset.add_add, Offset.add_add, Nat.add_assoc]
  · rw [decide_eq_false hi, Bool.false_and]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))

end VG.Proof.Fe48.X86_64
