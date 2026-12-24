module

import VerifiedGarbage.Proof.Ed25519.X86_64.WindowStep
public import VerifiedGarbage.Proof.Ed25519.X86_64.CombConstants
public import VerifiedGarbage.Proof.Ed25519.X86_64.CombSelect
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Ed25519.X86_64.PointMulBatch
import VerifiedGarbage.Proof.Ed25519.X86_64.PointMulCounter
import VerifiedGarbage.Proof.Ed25519.X86_64.CachedPoint
import VerifiedGarbage.Proof.Ed25519.X86_64.Points
import VerifiedGarbage.Proof.Ed25519.X86_64.FieldMemory
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Ed25519.X86_64.Point64.Lit
import VerifiedGarbage.Proof.Framework.RegionsSub
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Merged from `Proof.Ed25519.X86_64.CombDigit`. -/

@[expose] public section

section
/-!
# The comb's digits

Step `c` reads chunk `2c + 1` (`c < 26`) or `2(c - 26)` of the scalar, five of
its bits, expanded one per byte at byte 768 of the scratch (`combIdx`), by
Horner's rule, from table `c` or `c - 26` (`combTblIdx`); chunk 51 is bit 255
alone.
-/

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64
open VG.Proof.X25519.X86_64 (off ofs Keeps clob Outside)

/-- The chunk step `c` reads. -/
def combIdx (c : Nat) : Nat := if c < 26 then 2 * c + 1 else 2 * (c - 26)

/-- The table step `c` reads. -/
def combTblIdx (c : Nat) : Nat := if c < 26 then c else c - 26

theorem combTblIdx_lt {c : Nat} (hc : c < 52) : combTblIdx c < 26 := by
  unfold combTblIdx; split <;> omega_arith

theorem combIndex_ok (s : State) {c : Nat} (hc : c < 52) (hb : s.gpr .rbx = BitVec.ofNat 64 c) :
    WP isa combIndex s fun t => t.gpr .rcx = BitVec.ofNat 64 (5 * combIdx c) ∧
      t.gpr .r9 = BitVec.ofNat 64 (combTblIdx c) ∧ Keeps [.rcx, .r9] s t := by
  rw [combIndex]
  obtain h10 : BitVec.ofNat 64 c + BitVec.ofNat 64 c + (BitVec.ofNat 64 c + BitVec.ofNat 64 c) +
      (BitVec.ofNat 64 c + BitVec.ofNat 64 c + (BitVec.ofNat 64 c + BitVec.ofNat 64 c)) +
      (BitVec.ofNat 64 c + BitVec.ofNat 64 c) = BitVec.ofNat 64 (10 * c) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega_arith
  obtain hcf : decide ((BitVec.ofNat 64 c).toNat < ((26 : BitVec 32).signExtend 64).toNat) =
      decide (c < 26) := by
    rw [show (26 : BitVec 32).signExtend 64 = BitVec.ofNat 64 26 from rfl, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    congr 1; apply propext; omega_arith
  refine WP.seq (WP.mono (show WP isa (.block [.mov .rcx (.reg .rbx), .alu .add .rcx (.reg .rcx),
      .mov .r9 (.reg .rcx), .alu .add .rcx (.reg .rcx), .alu .add .rcx (.reg .rcx),
      .alu .add .rcx (.reg .r9), .mov .r9 (.reg .rbx), .alu .cmp .rbx (.imm 26)]) s
      (fun t => t.gpr .rcx = BitVec.ofNat 64 (10 * c) ∧ t.gpr .r9 = BitVec.ofNat 64 c ∧
        t.cf = some (decide (c < 26)) ∧ Keeps [.rcx, .r9] s t) by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
      RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.cf_arithFlags, hb, h10, hcf, ite_true,
      ite_false, reduceCtorEq, Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
    refine ⟨trivial, trivial, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false])
    fun a ⟨ac, a9, af, ka⟩ => ?_)
  refine WP.ite (decide (c < 26)) (by simp only [eval, af]) (fun h => ?_) (fun h => ?_)
  · have hc26 : c < 26 := of_decide_eq_true h
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
      RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, ac, ite_true, ite_false, reduceCtorEq,
      Option.bind_some, Option.some.injEq, exists_eq_left']
    refine ⟨?_, ?_, fun r hr => ?_, ka.2.1, ka.2.2.1, ka.2.2.2⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [combIdx, hc26, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
        show (5 : BitVec 32).signExtend 64 = BitVec.ofNat 64 5 from rfl]
      omega_arith
    · simp only [combTblIdx, hc26, ↓reduceIte]; exact a9
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, ite_false]
      exact ka.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hr)
  · have hc26 : ¬ c < 26 := of_decide_eq_false h
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
      RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, ac, a9, ite_true, ite_false, reduceCtorEq,
      Option.bind_some, Option.some.injEq, exists_eq_left']
    refine ⟨?_, ?_, fun r hr => ?_, ka.2.1, ka.2.2.1, ka.2.2.2⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [combIdx, hc26, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat,
        show (260 : BitVec 32).signExtend 64 = BitVec.ofNat 64 260 from rfl]
      omega_arith
    · apply BitVec.eq_of_toNat_eq
      simp only [combTblIdx, hc26, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat,
        show (26 : BitVec 32).signExtend 64 = BitVec.ofNat 64 26 from rfl]
      omega_arith
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]
      exact ka.1 r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hr)

/-- The five low bits of `x`. -/
theorem bits5 (x : Nat) :
    x % 32 = ((((x / 16) % 2 * 2 + (x / 8) % 2) * 2 + (x / 4) % 2) * 2 + (x / 2) % 2) * 2 + x % 2 := by
  rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.mod_pow_succ,
    Nat.mod_pow_succ, Nat.mod_pow_succ]
  simp only [Nat.pow_zero, Nat.mod_one, Nat.div_one, Nat.reducePow]
  generalize x / 16 % 2 = a; generalize x / 8 % 2 = b; generalize x / 4 % 2 = c
  generalize x / 2 % 2 = d; generalize x % 2 = e
  omega_arith

theorem digit_bits (S i : Nat) :
    (S / 32 ^ i) % 32 = (((((S / 2 ^ (5 * i + 4)) % 2 * 2 + (S / 2 ^ (5 * i + 3)) % 2) * 2 +
      (S / 2 ^ (5 * i + 2)) % 2) * 2 + (S / 2 ^ (5 * i + 1)) % 2) * 2 + (S / 2 ^ (5 * i)) % 2) := by
  obtain h32 : 32 ^ i = 2 ^ (5 * i) := by rw [pow_mul]; norm_num
  obtain e : ∀ t, S / 2 ^ (5 * i + t) = S / 32 ^ i / 2 ^ t := fun t => by
    rw [h32, Nat.div_div_eq_div_mul, ← pow_add]
  rw [e 4, e 3, e 2, e 1, ← Nat.add_zero (5 * i), e 0]
  simp only [pow_zero, Nat.div_one, Nat.reducePow]
  exact bits5 _

theorem combBit_ea {s : State} {base : Addr} (hs : Scratch s base) {i : Nat}
    (hrcx : s.gpr .rcx = BitVec.ofNat 64 (5 * i)) (t : Nat) :
    s.ea { base := .rdi, index := some .rcx, disp := 768 + (t : Int) } =
      off base (768 + (5 * i + t)) := by
  simp only [State.ea, hs.rdi, hrcx, BitVec.mul_one]
  rw [show (768 : Int) + (t : Int) = ((768 + t : Nat) : Int) by omega_arith, BitVec.ofInt_natCast,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  exact congrArg (off base) (by omega_arith)

theorem loadBit_ok {s : State} {base : Addr} (hs : Scratch s base) {S i : Nat}
    (hrcx : s.gpr .rcx = BitVec.ofNat 64 (5 * i))
    (hb : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2))
    (dst : Reg) (t : Nat) (ht : 5 * i + t < 256) :
    WP isa (.block [combBit dst t]) s fun u =>
      u.gpr dst = BitVec.ofNat 64 ((S / 2 ^ (5 * i + t)) % 2) ∧ Keeps [dst] s u := by
  obtain hr : InRegions (s.rd ++ s.wr) (off base (768 + (5 * i + t))) 1 :=
    ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  obtain bit : (s.mem (off base (768 + (5 * i + t)))).setWidth 64 =
      BitVec.ofNat 64 ((S / 2 ^ (5 * i + t)) % 2) := by
    rw [hb _ ht]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega_arith
  apply WP.of_runBlock
  simp only [combBit, runBlock_cons, runStep_some, runBlock_nil, exec, State.load8,
    combBit_ea hs hrcx, hr, bit, ite_true, Option.map_some, Option.some.injEq, exists_eq_left',
    RegUpd.gpr_setReg_self]
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

theorem addRax_ok (s : State) (r : Reg) :
    WP isa (.block [.alu .add .rax (.reg r)]) s fun u =>
      u.gpr .rax = s.gpr .rax + s.gpr r ∧ Keeps [.rax] s u := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu, Option.bind_some,
    Option.some.injEq, exists_eq_left', RegUpd.gpr_setReg_self]
  refine ⟨trivial, fun q hq => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hq, ite_false]

theorem combDigit_ok {s : State} {base : Addr} (hs : Scratch s base) {S i : Nat} (hi : i < 51)
    (hrcx : s.gpr .rcx = BitVec.ofNat 64 (5 * i))
    (hb : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2)) :
    WP isa (.block combDigit) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 ((S / 32 ^ i) % 32) ∧ Keeps [.rax, .rdx] s t := by
  rw [show combDigit = [combBit .rax 4] ++ ([.alu .add .rax (.reg .rax)] ++ ([combBit .rdx 3] ++
      ([.alu .add .rax (.reg .rdx)] ++ ([.alu .add .rax (.reg .rax)] ++ ([combBit .rdx 2] ++
      ([.alu .add .rax (.reg .rdx)] ++ ([.alu .add .rax (.reg .rax)] ++ ([combBit .rdx 1] ++
      ([.alu .add .rax (.reg .rdx)] ++ ([.alu .add .rax (.reg .rax)] ++ ([combBit .rdx 0] ++
      [.alu .add .rax (.reg .rdx)]))))))))))) from rfl]
  obtain keep : ∀ {x y : State} {rs : List Reg}, Keeps rs x y → (∀ r ∈ rs, r = .rax ∨ r = .rdx) →
      Keeps [.rax, .rdx] x y := fun k h => ⟨fun r hr => k.1 r (fun hm => by
        rcases h r hm with rfl | rfl <;> simp at hr), k.2⟩
  obtain tr : ∀ {x y z : State}, Keeps [.rax, .rdx] x y → Keeps [.rax, .rdx] y z →
      Keeps [.rax, .rdx] x z := fun a b => ⟨fun r hr => (b.1 r hr).trans (a.1 r hr),
        b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩
  obtain st : ∀ {x : State}, Keeps [.rax, .rdx] s x → Scratch x base ∧
      x.gpr .rcx = BitVec.ofNat 64 (5 * i) ∧
      ∀ q < 256, x.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2) := fun k =>
    ⟨⟨(k.1 _ (by decide)).trans hs.rdi, k.2.2.2 ▸ hs.wr, hs.nowrap⟩,
      (k.1 _ (by decide)).trans hrcx, fun q hq => by rw [k.2.1]; exact hb q hq⟩
  rw [WP.block_append_iff]
  refine WP.mono (loadBit_ok hs hrcx hb .rax 4 (by omega_arith)) fun a ⟨a4, ka⟩ => ?_
  obtain ka' := keep ka (by simp)
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok a .rax) fun a' ⟨a'v, ka₂⟩ => ?_
  obtain ka'' := tr ka' (keep ka₂ (by simp))
  obtain ⟨hsa, hca, hba⟩ := st ka''
  rw [WP.block_append_iff]
  refine WP.mono (loadBit_ok hsa hca hba .rdx 3 (by omega_arith)) fun b ⟨b3, kb⟩ => ?_
  obtain kb' := tr ka'' (keep kb (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok b .rdx) fun b' ⟨b'v, kb₂⟩ => ?_
  obtain kb'' := tr kb' (keep kb₂ (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok b' .rax) fun c ⟨cv, kc⟩ => ?_
  obtain kc' := tr kb'' (keep kc (by simp))
  obtain ⟨hsc, hcc, hbc⟩ := st kc'
  rw [WP.block_append_iff]
  refine WP.mono (loadBit_ok hsc hcc hbc .rdx 2 (by omega_arith)) fun d ⟨d2, kd⟩ => ?_
  obtain kd' := tr kc' (keep kd (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok d .rdx) fun e ⟨ev, ke⟩ => ?_
  obtain ke' := tr kd' (keep ke (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok e .rax) fun f ⟨fv, kf⟩ => ?_
  obtain kf' := tr ke' (keep kf (by simp))
  obtain ⟨hsf, hcf, hbf⟩ := st kf'
  rw [WP.block_append_iff]
  refine WP.mono (loadBit_ok hsf hcf hbf .rdx 1 (by omega_arith)) fun g ⟨g1, kg⟩ => ?_
  obtain kg' := tr kf' (keep kg (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok g .rdx) fun h ⟨hv, kh⟩ => ?_
  obtain kh' := tr kg' (keep kh (by simp))
  rw [WP.block_append_iff]
  refine WP.mono (addRax_ok h .rax) fun u ⟨uv, ku⟩ => ?_
  obtain ku' := tr kh' (keep ku (by simp))
  obtain ⟨hsu, hcu, hbu⟩ := st ku'
  rw [WP.block_append_iff]
  refine WP.mono (loadBit_ok hsu hcu hbu .rdx 0 (by omega_arith)) fun w ⟨w0, kw⟩ => ?_
  obtain kw' := tr ku' (keep kw (by simp))
  refine WP.mono (addRax_ok w .rdx) fun t ⟨tv, kt⟩ => ⟨?_, tr kw' (keep kt (by simp))⟩
  rw [tv, w0, kw.1 _ (by decide), uv, hv, g1, kg.1 _ (by decide), fv, ev, d2, kd.1 _ (by decide), cv,
    b'v, b3, kb.1 _ (by decide), a'v, a4, digit_bits S i, Nat.add_zero]
  obtain l0 := Nat.mod_lt (S / 2 ^ (5 * i)) (show 2 > 0 by decide)
  obtain l1 := Nat.mod_lt (S / 2 ^ (5 * i + 1)) (show 2 > 0 by decide)
  obtain l2 := Nat.mod_lt (S / 2 ^ (5 * i + 2)) (show 2 > 0 by decide)
  obtain l3 := Nat.mod_lt (S / 2 ^ (5 * i + 3)) (show 2 > 0 by decide)
  obtain l4 := Nat.mod_lt (S / 2 ^ (5 * i + 4)) (show 2 > 0 by decide)
  generalize S / 2 ^ (5 * i) % 2 = b0 at *
  generalize S / 2 ^ (5 * i + 1) % 2 = b1 at *
  generalize S / 2 ^ (5 * i + 2) % 2 = b2 at *
  generalize S / 2 ^ (5 * i + 3) % 2 = b3 at *
  generalize S / 2 ^ (5 * i + 4) % 2 = b4 at *
  simp only [← BitVec.ofNat_add]
  exact congrArg (BitVec.ofNat 64) (by omega_using [l0, l1, l2, l3, l4])

theorem rbxCmp_ok (s : State) (c k : Nat) (hc : c < 64) (hk : k < 64)
    (hb : s.gpr .rbx = BitVec.ofNat 64 c) :
    WP isa (.block [.alu .cmp .rbx (.imm (BitVec.ofNat 32 k))]) s fun t =>
      t.zf = some (decide (c = k)) ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr := by
  obtain he : (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by
    have : ∀ k < 64, (BitVec.ofNat 32 k).signExtend 64 = BitVec.ofNat 64 k := by decide
    exact this k hk
  obtain hz : (BitVec.ofNat 64 c - BitVec.ofNat 64 k == 0) = decide (c = k) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    bv_omega_using [hc, hk]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
    RegUpd.zf_arithFlags, hb, he, hz, Option.bind_some, Option.some.injEq, exists_eq_left']
  exact ⟨trivial, rfl, rfl, rfl, rfl⟩

/-- The top chunk, bit 255 alone, is chunk 51 of a scalar below `2^256`. -/
theorem top_chunk {S : Nat} (hS : S < 2 ^ 256) : (S / 2 ^ (5 * 51 + 0)) % 2 = (S / 32 ^ 51) % 32 := by
  rw [show (32 : Nat) ^ 51 = 2 ^ (5 * 51 + 0) by norm_num]
  have : S / 2 ^ (5 * 51 + 0) < 2 :=
    Nat.div_lt_of_lt_mul (by rw [show 2 ^ (5 * 51 + 0) * 2 = 2 ^ 256 by norm_num]; exact hS)
  omega_arith

theorem combChunk_ok {s : State} {base : Addr} (hs : Scratch s base) {S c : Nat} (hc : c < 52)
    (hS : S < 2 ^ 256) (hb : s.gpr .rbx = BitVec.ofNat 64 c)
    (hrcx : s.gpr .rcx = BitVec.ofNat 64 (5 * combIdx c))
    (hbits : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2)) :
    WP isa combChunk s fun t =>
      t.gpr .rax = BitVec.ofNat 64 ((S / 32 ^ combIdx c) % 32) ∧ Keeps [.rax, .rdx] s t := by
  rw [combChunk]
  refine WP.seq (WP.mono (rbxCmp_ok s c 25 (by omega_arith) (by decide) hb) fun a ⟨az, ag, am, ar, aw⟩ => ?_)
  obtain hsa : Scratch a base := ⟨by rw [ag]; exact hs.rdi, aw ▸ hs.wr, hs.nowrap⟩
  obtain ka : Keeps [.rax, .rdx] s a := ⟨fun r _ => by rw [ag], am, ar, aw⟩
  obtain hca : a.gpr .rcx = BitVec.ofNat 64 (5 * combIdx c) := by rw [ag]; exact hrcx
  obtain hba : ∀ q < 256, a.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2) := by
    rw [am]; exact hbits
  refine WP.ite (decide (c = 25)) (by simp only [eval, az]) (fun h => ?_) (fun h => ?_)
  · have h25 : c = 25 := of_decide_eq_true h
    obtain hi : combIdx c = 51 := by subst h25; rfl
    rw [hi] at hca ⊢
    refine WP.mono (loadBit_ok hsa hca hba .rax 0 (by decide)) fun t ⟨tv, kt⟩ =>
      ⟨by rw [tv, top_chunk hS], ⟨fun r hr => (kt.1 r (by simp at hr ⊢; exact hr.1)).trans (ka.1 r hr),
        kt.2.1.trans ka.2.1, kt.2.2.1.trans ka.2.2.1, kt.2.2.2.trans ka.2.2.2⟩⟩
  · have h25 : c ≠ 25 := of_decide_eq_false h
    obtain hi : combIdx c < 51 := by unfold combIdx; split <;> omega_arith
    refine WP.mono (combDigit_ok hsa hi hca hba) fun t ⟨tv, kt⟩ => ⟨tv, ?_⟩
    exact ⟨fun r hr => (kt.1 r hr).trans (ka.1 r hr), kt.2.1.trans ka.2.1, kt.2.2.1.trans ka.2.2.1,
      kt.2.2.2.trans ka.2.2.2⟩

end VG.Proof.Ed25519.X86_64
end

/-! Merged from `Proof.Ed25519.X86_64.CombSign`. -/
section
/-!
# The comb's signed digits

`combSign` turns the chunk `n` into the digit `n - 16`'s magnitude, in `rax`,
and the mask of its sign, at byte `combSignMask`; `combNeg` negates the
selected cached point in slots 4–7 under that mask.
-/

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64
open VG.Proof.X25519.X86_64 (off ofs Keeps clob Outside)

/-- The magnitude of the digit `n - 16`. -/
def mag (n : Nat) : Nat := if n < 16 then 16 - n else n - 16

/-- The mask of the digit `n - 16`'s sign: all ones if it is negative. -/
def signMask (n : Nat) : BitVec 64 := if n < 16 then BitVec.allOnes 64 else 0

private theorem sign_fact : ∀ n < 32,
    ((BitVec.ofNat 64 n - (16 : BitVec 32).signExtend 64 ^^^
        0#64 - (BitVec.ofBool (decide ((BitVec.ofNat 64 n).toNat <
          ((16 : BitVec 32).signExtend 64).toNat))).setWidth 64) -
      (0#64 - (BitVec.ofBool (decide ((BitVec.ofNat 64 n).toNat <
        ((16 : BitVec 32).signExtend 64).toNat))).setWidth 64) = BitVec.ofNat 64 (mag n)) ∧
    0#64 - (BitVec.ofBool (decide ((BitVec.ofNat 64 n).toNat <
      ((16 : BitVec 32).signExtend 64).toNat))).setWidth 64 = signMask n := by
  decide +kernel

theorem combSign_ok {s : State} {base : Addr} (hs : Scratch s base) {n : Nat} (hn : n < 32)
    (hax : s.gpr .rax = BitVec.ofNat 64 n) :
    WP isa (.block combSign) s fun t =>
      t.gpr .rax = BitVec.ofNat 64 (mag n) ∧ t.mem.readW (off base combSignMask) 64 = signMask n ∧
      (∀ r, r ≠ .rax → r ≠ .rdx → t.gpr r = s.gpr r) ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      Outside base combSignMask 8 s.mem t.mem := by
  obtain hw : InRegions s.wr (off base combSignMask) 8 :=
    ⟨_, hs.wr, Offset.contains_base _ (by simp only [combSignMask]; omega_arith) (by simp only [combSignMask]; omega_arith)⟩
  apply WP.of_runBlock
  simp only [combSign, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
    State.store64, Proof.X25519.X86_64.ea_sc, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags,
    RegUpd.cf_setReg, RegUpd.cf_arithFlags, RegUpd.wr_setReg, RegUpd.wr_arithFlags,
    RegUpd.mem_setReg, RegUpd.mem_arithFlags, hs.rdi, hax, hw, ite_true, ite_false, reduceCtorEq,
    BitVec.sub_self, Option.bind_some, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨(sign_fact n hn).1, ?_, fun r h1 h2 => ?_, rfl, trivial, ?_⟩
  · rw [Mem.readW_writeW_self64]; exact (sign_fact n hn).2
  · simp only [h1, h2, ite_false]
  · exact VG.Proof.X25519.X86_64.writeW_outside _ _ _ (by simp only [combSignMask]; omega_arith)

/-! ## The negation -/

/-- The cached point `c` negated: `[Y + X, Y - X, -2dT, 2Z]` for `[Y - X, Y + X, 2dT, 2Z]`. -/
def negCached (c : Spec.Ed25519.Point) : Spec.Ed25519.Point := ⟨c.Y, c.X, 0 - c.Z, c.T⟩

theorem negCached_cache (q : Spec.Ed25519.Point) : negCached (cache q) = cache (negPoint q) := by
  simp only [negCached, cache, negPoint, Spec.Ed25519.Point.mk.injEq]
  refine ⟨toZ_inj.1 ?_, toZ_inj.1 ?_, toZ_inj.1 ?_, trivial⟩ <;>
    simp only [toZ_add, toZ_sub, toZ_mul, toZ_zero] <;> ring

variable {fld : Arith} [EdArith fld]

theorem loadSignMask_ok {s : State} {base : Addr} (hs : Scratch s base) {m : BitVec 64}
    (hm : s.mem.readW (off base combSignMask) 64 = m) :
    WP isa (.block [.mov .rcx (.mem (Impl.X25519.X86_64.sc combSignMask))]) s fun t =>
      t.gpr .rcx = m ∧ Keeps [.rcx] s t := by
  obtain hr : InRegions (s.rd ++ s.wr) (off base combSignMask) 8 :=
    ⟨_, List.mem_append_right _ hs.wr,
      Offset.contains_base _ (by simp only [combSignMask]; omega_arith) (by simp only [combSignMask]; omega_arith)⟩
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, State.load64,
    Proof.X25519.X86_64.ea_sc, RegUpd.gpr_setReg, hs.rdi, hr, hm, ite_true, Option.map_some,
    Option.some.injEq, exists_eq_left']
  refine ⟨trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, hr, ite_false]

theorem signMask_eq (n : Nat) : signMask n = Proof.X25519.X86_64.mask (decide (n < 16)) := by
  by_cases h : n < 16 <;> simp [signMask, Proof.X25519.X86_64.mask, h]

end VG.Proof.Ed25519.X86_64
end

/-!
# The comb's loop

After step `c`, the accumulator represents `[v]B` for the partial sum `v =
combVal S c`: `G` and the odd digits `d_{2j+1} 1024^j` for `j < c` while `c ≤
26`, then 32 times all of those, `G` again, and the even digits `d_{2j}
1024^j` for `j < c - 26`, with the digits `d_i = n_i - 16`. At `c = 52` that is
the scalar (`comb_sum`), since `G = 16 Σ_{j < 26} 1024^j`.
-/

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64 VG.Proof.Ed25519 Edwards
open VG.Proof.X25519.X86_64 (off ofs Keeps clob Outside)

variable {fld : Arith} [EdArith fld]

/-- Digit `i` of `S` in radix 32. -/
def nib (S i : Nat) : Nat := (S / 32 ^ i) % 32

/-- `Σ_{j < c} n_{2j+1} 1024^j`. -/
def oddSum (S : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => oddSum S c + nib S (2 * c + 1) * 1024 ^ c

/-- `Σ_{j < c} n_{2j} 1024^j`. -/
def evenSum (S : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => evenSum S c + nib S (2 * c) * 1024 ^ c

theorem comb_partial (S : Nat) : ∀ n, 32 * oddSum S n + evenSum S n = S % 1024 ^ n
  | 0 => by simp [oddSum, evenSum, Nat.mod_one]
  | n + 1 => by
    obtain ih := comb_partial S n
    obtain h32 : 1024 ^ n = 32 ^ (2 * n) := by rw [pow_mul]; norm_num
    obtain hd : S / 32 ^ (2 * n + 1) = S / 32 ^ (2 * n) / 32 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    obtain hm : S % 1024 ^ (n + 1) = S % 1024 ^ n + 1024 ^ n * (S / 1024 ^ n % 1024) := by
      rw [pow_succ, Nat.mod_mul]
    simp only [oddSum, evenSum, nib]
    rw [hm, ← ih, hd, h32]
    generalize S / 32 ^ (2 * n) = x
    generalize 32 ^ (2 * n) = y
    have : x % 1024 = x % 32 + 32 * (x / 32 % 32) := by omega_arith
    rw [this]; ring

/-- `Σ_{j < c} 1024^j`. -/
def geom : Nat → Nat
  | 0 => 0
  | c + 1 => geom c + 1024 ^ c

theorem combGVal_eq : combGVal = 16 * geom 26 := by decide

/-- The comb's digit `i`: `n_i - 16`, from `-16` to `15`. -/
def sdig (S i : Nat) : ℤ := (nib S i : ℤ) - 16

/-- `Σ_{j < c} d_{2j+1} 1024^j`. -/
def oddSumZ (S : Nat) : Nat → ℤ
  | 0 => 0
  | c + 1 => oddSumZ S c + sdig S (2 * c + 1) * 1024 ^ c

/-- `Σ_{j < c} d_{2j} 1024^j`. -/
def evenSumZ (S : Nat) : Nat → ℤ
  | 0 => 0
  | c + 1 => evenSumZ S c + sdig S (2 * c) * 1024 ^ c

theorem oddSumZ_eq (S : Nat) : ∀ c, oddSumZ S c = oddSum S c - 16 * geom c
  | 0 => rfl
  | c + 1 => by
    simp only [oddSumZ, oddSum, geom, oddSumZ_eq S c, sdig]
    push_cast; ring

theorem evenSumZ_eq (S : Nat) : ∀ c, evenSumZ S c = evenSum S c - 16 * geom c
  | 0 => rfl
  | c + 1 => by
    simp only [evenSumZ, evenSum, geom, evenSumZ_eq S c, sdig]
    push_cast; ring

/-- The accumulator's multiple of `B` after `c` steps. -/
def combVal (S c : Nat) : ℤ :=
  if c ≤ 26 then combGVal + oddSumZ S c else 32 * (combGVal + oddSumZ S 26) + combGVal + evenSumZ S (c - 26)

theorem comb_sum {S : Nat} (hS : S < 2 ^ 256) : combVal S 52 = S := by
  simp only [combVal, show ¬ 52 ≤ 26 by decide, ↓reduceIte, show 52 - 26 = 26 from rfl, oddSumZ_eq,
    evenSumZ_eq, combGVal_eq]
  obtain h := comb_partial S 26
  rw [Nat.mod_eq_of_lt (by have : (2 : Nat) ^ 256 < 1024 ^ 26 := by norm_num
                           omega_arith)] at h
  obtain h' : (32 * oddSum S 26 + evenSum S 26 : ℤ) = S := by exact_mod_cast h
  push_cast
  linear_combination h'

/-- Bit 255 of `S`, which the comb's start holds (`combStart`). -/
def topBit (S : Nat) : Bool := decide ((S / 2 ^ 255) % 2 = 1)

/-- The top chunk is the top bit. -/
theorem nib_51 {S : Nat} (hS : S < 2 ^ 256) : (nib S 51 : ℤ) = if topBit S then 1 else 0 := by
  obtain h : S / 32 ^ 51 = S / 2 ^ 255 := by norm_num
  obtain hlt : S / 2 ^ 255 < 2 := by omega_arith
  obtain hmod : S / 2 ^ 255 % 32 = S / 2 ^ 255 := Nat.mod_eq_of_lt (by omega_arith)
  by_cases hb : S / 2 ^ 255 % 2 = 1
  · simp only [nib, topBit, h, hmod, hb, decide_true, ↓reduceIte]
    rw [show S / 2 ^ 255 = 1 by omega_arith]; rfl
  · simp only [nib, topBit, h, hmod, hb, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show S / 2 ^ 255 = 0 by omega_arith]; rfl

/-- The accumulator's multiple of `B` after `c` steps, from the start for the top chunk
(`combStart`), for which five doublings make up for the digits' offset (`combStart_32`); step
25, the top chunk's, adds nothing. -/
def combValS (S c : Nat) : ℤ :=
  if c ≤ 26 then combStartVal (topBit S) + oddSumZ S (min c 25)
  else 32 * (combStartVal (topBit S) + oddSumZ S 25) + evenSumZ S (c - 26)

theorem combValS_sum {S : Nat} (hS : S < 2 ^ 256) : combValS S 52 • baseAff = (S : ℤ) • baseAff := by
  obtain hW : ∀ b : Bool, combStartW b + 512 * 1024 ^ 25 = 33 * combGVal + 32 * (if b then 1 else 0) * 1024 ^ 25 := by
    decide +kernel
  obtain hW' : ((combStartW (topBit S) : Nat) : ℤ) + 512 * 1024 ^ 25 =
      33 * combGVal + 32 * (if topBit S then 1 else 0) * 1024 ^ 25 := by
    have := congrArg (fun n : Nat => (n : ℤ)) (hW (topBit S))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    rw [this]; split <;> simp
  obtain e : combValS S 52 = (S : ℤ) + ((32 * combStartVal (topBit S) : Nat) : ℤ) -
      ((combStartW (topBit S) : Nat) : ℤ) := by
    obtain h := comb_sum hS
    obtain h51 := nib_51 hS
    have ho : oddSumZ S 26 = oddSumZ S 25 + sdig S 51 * 1024 ^ 25 := rfl
    simp only [combVal, combValS, show ¬ 52 ≤ 26 by decide, ↓reduceIte, show 52 - 26 = 26 from rfl,
      ho, sdig] at h ⊢
    push_cast
    linear_combination h + hW' - 32 * 1024 ^ 25 * h51
  rw [e, sub_smul, add_smul]
  simp only [natCast_zsmul]
  rw [combStart_32, add_sub_cancel_right]

/-- Step 25, the top chunk's, keeps the value. -/
theorem combValS_25 (S : Nat) : combValS S 25 = combValS S 26 := by
  simp only [combValS, show (25 : Nat) ≤ 26 by decide, le_refl, ↓reduceIte, show min 25 25 = 25 from rfl,
    show min 26 25 = 25 from rfl]

theorem combIdx_nibS (S c : Nat) (hc : c < 52) (h25 : c ≠ 25) :
    sdig S (combIdx c) * 1024 ^ (combTblIdx c) +
      (if c = 26 then 32 * combValS S c else combValS S c) = combValS S (c + 1) := by
  unfold combIdx combTblIdx combValS
  by_cases h : c < 25
  · simp only [show c < 26 by omega_arith, ↓reduceIte, show c ≠ 26 by omega_arith, show c ≤ 26 by omega_arith,
      show c + 1 ≤ 26 by omega_arith, show min c 25 = c by omega_arith, show min (c + 1) 25 = c + 1 by omega_arith,
      oddSumZ]
    ring
  · have hs : c + 1 - 26 = (c - 26) + 1 := by omega_arith
    by_cases h26 : c = 26
    · subst h26
      simp only [show ¬ 26 < 26 by decide, ↓reduceIte, le_refl, show ¬ 27 ≤ 26 by decide,
        show 27 - 26 = 0 + 1 from rfl, evenSumZ, show 26 - 26 = 0 from rfl, show min 26 25 = 25 from rfl]
      ring
    · simp only [show ¬ c < 26 by omega_arith, h26, ↓reduceIte, show ¬ c ≤ 26 by omega_arith,
        show ¬ c + 1 ≤ 26 by omega_arith, hs, evenSumZ]
      ring

/-! ## Counters -/

theorem rbxNext52_ok (s : State) (n : Nat) (hn : n < 52) (hc : s.gpr .rbx = BitVec.ofNat 64 n) :
    WP isa (.block [.alu .add .rbx (.imm 1), .alu .cmp .rbx (.imm 52)]) s fun t =>
      t.gpr .rbx = BitVec.ofNat 64 (n + 1) ∧ t.zf = some (decide (n + 1 = 52)) ∧
      Keeps [.rbx] s t := by
  obtain ha : BitVec.ofNat 64 n + (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 (n + 1) := by
    rw [show (1 : BitVec 32).signExtend 64 = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add]
  obtain hz : (BitVec.ofNat 64 (n + 1) - (52 : BitVec 32).signExtend 64 == 0) =
      decide (n + 1 = 52) := by
    rw [show (52 : BitVec 32).signExtend 64 = BitVec.ofNat 64 52 from rfl]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    bv_omega_using [hn]
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, execAlu,
    RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, RegUpd.zf_arithFlags,
    hc, ha, hz, ite_true, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr, ite_false]

/-! ## A step -/

/-- The loop's invariant, after `c` steps. -/
structure CombInv (s₀ : State) (base T : Addr) (S c : Nat) (s : State) : Prop where
  bound : c ≤ 52
  scratch : Scratch s base
  counter : s.gpr .rbx = BitVec.ofNat 64 c
  d : env s.mem base 16 = Spec.Ed25519.d
  bits : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2)
  value : Rep (point (env s.mem base) 0 1 2 3) (combValS S c • baseAff)
  keep : PowersKeep base 56 7368 s₀ s
  tbl : CombTbl s T

theorem bits_far {base : Addr} {q : Nat} (hq : q < 256) :
    ofs base (off base (768 + q)) = 768 + q := Proof.X25519.X86_64.ofs_off' base (by omega_arith)

/-- The affine addition's body (`vg_ed25519_r64_add_affine_ext`'s): the point in slots 0–3 plus `q`,
whose affine cached form is in slots 4–6. -/
theorem affBody_ok {s : State} {base : Addr} (hs : Scratch s base) (q : Spec.Ed25519.Point)
    (hq : (⟨env s.mem base 4, env s.mem base 5, env s.mem base 6, 2⟩ : Spec.Ed25519.Point) = cache q) :
    WP isa (Point64.bodies fld).aff s fun t => Keep base s t ∧ point (env t.mem base) 0 1 2 3 =
        Spec.Ed25519.pointAdd (point (env s.mem base) 0 1 2 3) q ∧
      (∀ i : Slot, 16 ≤ i.val → env t.mem base i = env s.mem base i) :=
  WP.mono (Point64.fn_keep hs pointAddAffineOps Point64.addAffineFn_keeps (by decide)) fun t ⟨kt, vt⟩ => by
    rw [vt]
    exact ⟨kt, pointAddAffine_eval _ q hq, pointAddAffine_high _⟩

theorem zsmul_32' (v : ℤ) (P : EPoint dZ) : (32 : Nat) • (v • P) = (32 * v) • P := by
  rw [mul_smul, ← natCast_zsmul]; rfl

/-- A doubling, the body of `vg_ed25519_r64_double_ext`: `[2]` of the point in slots 0–3. -/
theorem dblBody_ok {s : State} {base : Addr} {a : EPoint dZ} (hs : Scratch s base)
    (ha : Rep (point (env s.mem base) 0 1 2 3) a) :
    WP isa ((Point64.bodies fld).dbl true) s fun t => Rep (point (env t.mem base) 0 1 2 3) ((2 : Nat) • a) ∧
      (∀ i : Slot, 16 ≤ i.val → env t.mem base i = env s.mem base i) ∧ DoubleKeep base s t := by
  refine WP.mono (PtOk.dbl (pt := Point64.bodies fld) hs true)
    fun t ⟨kt, vt⟩ => ⟨?_, fun i hi => by rw [vt]; exact point_ops_high _ (by decide) _ i hi,
      ⟨fun r _ hc => kt.gpr r hc, kt.rd, kt.wr, kt.mem⟩⟩
  rw [vt, two_nsmul]
  exact (dblOps_rep _ true ha.proj).2 rfl

/-- Five doublings: `[32]` of the point in slots 0–3. -/
theorem combDouble_ok {s : State} {base : Addr} {a : EPoint dZ} (hs : Scratch s base)
    (ha : Rep (point (env s.mem base) 0 1 2 3) a) :
    WP isa (combDouble (Point64.bodies fld)) s fun t => Rep (point (env t.mem base) 0 1 2 3) ((32 : Nat) • a) ∧
      (∀ i : Slot, 16 ≤ i.val → env t.mem base i = env s.mem base i) ∧ DoubleKeep base s t := by
  rw [combDouble]
  refine WP.seq (WP.mono (dblBody_ok (fld := fld) hs ha) fun b₁ ⟨r₁, h₁, k₁⟩ => ?_)
  refine WP.seq (WP.mono (dblBody_ok (fld := fld) (k₁.scratch hs) r₁) fun b₂ ⟨r₂, h₂, k₂⟩ => ?_)
  obtain k₂' := k₁.trans k₂
  refine WP.seq (WP.mono (dblBody_ok (fld := fld) (k₂'.scratch hs) r₂) fun b₃ ⟨r₃, h₃, k₃⟩ => ?_)
  obtain k₃' := k₂'.trans k₃
  refine WP.seq (WP.mono (dblBody_ok (fld := fld) (k₃'.scratch hs) r₃) fun b₄ ⟨r₄, h₄, k₄⟩ => ?_)
  obtain k₄' := k₃'.trans k₄
  refine WP.mono (dblBody_ok (fld := fld) (k₄'.scratch hs) r₄) fun t ⟨r₅, h₅, k₅⟩ =>
    ⟨?_, fun i hi => (h₅ i hi).trans ((h₄ i hi).trans ((h₃ i hi).trans ((h₂ i hi).trans (h₁ i hi)))),
      k₄'.trans k₅⟩
  simp only [smul_smul] at r₅
  exact r₅

/-- `r8` = the magnitude in `rax`, and `rdx` = the table index in `r9`. -/
theorem combMagIdx_ok (s : State) {m j : Nat} (ha : s.gpr .rax = BitVec.ofNat 64 m)
    (h9 : s.gpr .r9 = BitVec.ofNat 64 j) :
    WP isa (.block [.mov .r8 (.reg .rax), .mov .rdx (.reg .r9)]) s fun t =>
      t.gpr .r8 = BitVec.ofNat 64 m ∧ t.gpr .rdx = BitVec.ofNat 64 j ∧ Keeps [.r8, .rdx] s t := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, RegUpd.gpr_setReg, ha, h9,
    ite_true, ite_false, reduceCtorEq, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, trivial, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, hr.1, hr.2, ite_false]

/-- `rcx` = the mask of bit 255 of the scalar. -/
theorem combTopMask_ok {s : State} {base : Addr} (hs : Scratch s base) {S : Nat}
    (hb : ∀ q < 256, s.mem (off base (768 + q)) = BitVec.ofNat 8 ((S / 2 ^ q) % 2)) :
    WP isa (.block combTopMask) s fun t =>
      t.gpr .rcx = VG.Proof.X25519.X86_64.mask (topBit S) ∧ Keeps [.rax, .rcx] s t := by
  obtain hr : InRegions (s.rd ++ s.wr) (off base 1023) 1 :=
    ⟨_, List.mem_append_right _ hs.wr, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩
  obtain hbit : s.mem (off base 1023) = BitVec.ofNat 8 ((S / 2 ^ 255) % 2) := hb 255 (by decide)
  obtain hv : (BitVec.ofNat 32 0).setWidth 64 - (s.mem (off base 1023)).setWidth 64 =
      VG.Proof.X25519.X86_64.mask (topBit S) := by
    rw [hbit]
    simp only [VG.Proof.X25519.X86_64.mask, topBit]
    rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ 255) with h | h <;> simp only [h] <;> decide
  apply WP.of_runBlock
  simp only [combTopMask, runBlock_cons, runStep_some, runBlock_nil, exec, State.load8,
    VG.Proof.X25519.X86_64.ea_sc, hs.rdi, hr, ite_true, Option.map_some, readSrc, RegUpd.execAlu32_xor_self,
    State.setReg32, execAlu, RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, reduceCtorEq, ite_false,
    Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨hv, fun r hr => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [RegUpd.gpr_setReg, RegUpd.gpr_arithFlags, hr.1, hr.2, ite_false]

end VG.Proof.Ed25519.X86_64
