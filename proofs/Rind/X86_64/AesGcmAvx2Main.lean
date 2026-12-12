module
public import Rind.X86_64.AesGcmAvx2Passes
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open Rind.X86_64.AesGcmAvx2

/-!
# The AVX2 kernels' bulk phase

After the entry block both kernels cipher and hash every whole 128-byte
batch of the buffer in place: the encrypting kernel through its first
batch, the main loop, and a last GHASH batch over the ciphertext it wrote;
the decrypting kernel through the main loop alone. `Bulk` is what that
leaves for the tail.
-/

namespace rind.x86_64.aesgcmavx2asm

/-- What the bulk phase needs of the entry block's result `s`: the buffer's
`len` bytes at `buf`, the key schedule at `base` with its outer round keys
broadcast, the counter pair from `icb`, the cleared upper accumulator lane,
and the GHASH table at `r9`. The inner round keys and the table lie outside
the buffer. -/
structure Entry (s : S) (buf : Addr) (len : Nat) (base : Addr) (alg : Algorithm) (kw : List (BitVec 32))
    (icb h : Quad32) : Prop where
  len_lt : len < 2 ^ 64
  rdi : s.vg.gpr .rdi = buf
  rsi : s.vg.gpr .rsi = buf
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 len
  rcx : s.vg.gpr .rcx = base
  r10 : s.vg.gpr .r10 = BitVec.ofNat 64 (4 * nk alg)
  r11 : s.vg.gpr .r11 = roundAddr base (nr alg)
  keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16
  keyOff : ∀ k, 1 ≤ k → k < nr alg →
    ∃ o, roundAddr base k = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 16 ≤ 2 ^ 64
  keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!
  keyFirst : ∀ i < 2, s.vg.lane .xmm9 i = (keyToRoundKeys alg kw)[0]!
  keyLast : ∀ i < 2, s.vg.lane .xmm10 i = (keyToRoundKeys alg kw)[nr alg]!
  mask : ∀ i < 2, s.vg.lane .xmm0 i = counterMask
  ctr : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb i
  acc₁ : s.vg.lane .xmm1 1 = 0
  region : InRegions s.vg.wr buf len
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r9) 192
  tableOff : ∃ o, s.vg.gpr .r9 = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 192 ≤ 2 ^ 64
  halves : ∀ i < 2, ∀ k < 4,
    let p := pairLane s.vg .r9 (bulkOffset k) i
    (if k < 2 then
      if k = 0 then lo (pairLane s.vg .r9 128 i) else hi (pairLane s.vg .r9 128 i)
    else
      if k = 2 then lo (pairLane s.vg .r9 160 i) else hi (pairLane s.vg .r9 160 i)) = hi p ^^^ lo p
  powers : ∀ j < 8, s.vg.mem.readW (s.vg.gpr .r9 + BitVec.ofNat 64 (16 * j)) 128 = pw h (8 - j)
  below : I.eval .be s = some (decide (len ≤ 127))

theorem ea_r9 (g : G) (k : Nat) : g.ea (m .r9 (bulkOffset k)) = g.gpr .r9 + BitVec.ofNat 64 (32 * k) := by
  rw [show bulkOffset k = 32 * (k : Int) from rfl, ea_pair g .r9 (g.gpr .r9) 0 k (BitVec.add_zero _).symm,
    Nat.zero_add]

theorem Entry.tableAt {s : S} {buf : Addr} {len : Nat} {base : Addr} {alg : Algorithm} {kw : List (BitVec 32)}
    {icb h : Quad32} (E : Entry s buf len base alg kw icb h) (k : Nat) (hk : k < 6) :
    InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 (bulkOffset k))) 32 := by
  rw [ea_r9]
  exact inRegions_sub E.table (by omega)

/-- What the bulk phase keeps of the entry state `s₀`: the registers other
than the buffer pointers, the remaining length, and the round pointer; the
regions; and the mask and outer round keys. -/
structure Kept (s₀ s : S) : Prop where
  gpr : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rax → s.vg.gpr r = s₀.vg.gpr r
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = s₀.vg.wr
  mxcsr : s.vg.mxcsr = s₀.vg.mxcsr
  lo : s.lo = s₀.lo
  lanes : ∀ r ∈ [XReg.xmm0, .xmm9, .xmm10], ∀ i, s.vg.lane r i = s₀.vg.lane r i

theorem Kept.trans {s₀ s₁ s : S} (a : Kept s₀ s₁) (b : Kept s₁ s) : Kept s₀ s :=
  ⟨fun r h₁ h₂ h₃ h₄ => (b.gpr r h₁ h₂ h₃ h₄).trans (a.gpr r h₁ h₂ h₃ h₄), b.rd.trans a.rd, b.wr.trans a.wr,
    b.mxcsr.trans a.mxcsr, b.lo.trans a.lo, fun r hr i => (b.lanes r hr i).trans (a.lanes r hr i)⟩

/-- The state after the first `t` batches, from the entry state `s₀`: they
hold their GCTR output, GHASH has absorbed them all from the accumulator
`s₀` held, and the next counter pair is ready. -/
structure Bulk (ENC : Bool) (s₀ : S) (buf : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (icb h : Quad32) (t : Nat) (s : S) : Prop extends Kept s₀ s where
  rdi : s.vg.gpr .rdi = buf + BitVec.ofNat 64 (128 * t)
  rsi : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (128 * t)
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 (len - 128 * t)
  ctr : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb (8 * t + i)
  acc : toPoly (s.vg.lane .xmm1 0) = ghashPoly (toPoly h) (toPoly (s₀.vg.lane .xmm1 0))
    ((List.range (8 * t)).map fun n => toPoly (hashBlock ENC alg kw icb s₀.vg.mem buf n))
  acc₁ : s.vg.lane .xmm1 1 = 0
  mem : s.vg.mem = writeBatches s₀.vg.mem buf (outPair alg kw icb s₀.vg.mem buf) t

section
variable {ENC : Bool} {s₀ s₁ s : S} {mem₀ : Mem} {buf base : Addr} {len : Nat} {alg : Algorithm}
  {kw : List (BitVec 32)} {icb h c₀ : Quad32} {t : Nat}

theorem Pass.kept (hs : Pass ENC s₁ mem₀ buf len alg kw icb h c₀ t s) : Kept s₁ s :=
  ⟨fun r h₁ h₂ h₃ _ => hs.gpr r h₁ h₂ h₃, hs.rd, hs.wr, hs.mxcsr, hs.lo, fun r hr i => hs.lanes r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto) i⟩

/-- No batch yet: the entry state itself. -/
theorem Entry.bulk (E : Entry s buf len base alg kw icb h) : Bulk ENC s buf len alg kw icb h 0 s where
  gpr _ _ _ _ _ := rfl
  rd := rfl
  wr := rfl
  mxcsr := rfl
  lo := rfl
  lanes _ _ _ := rfl
  rdi := by rw [E.rdi]; exact (BitVec.add_zero buf).symm
  rsi := by rw [E.rsi]; exact (BitVec.add_zero buf).symm
  rdx := by rw [E.rdx, Nat.mul_zero, Nat.sub_zero]
  ctr i hi := by rw [E.ctr i hi, Nat.mul_zero, Nat.zero_add]
  acc := by rw [Nat.mul_zero, List.range_zero, List.map_nil, ghashPoly_nil]
  acc₁ := E.acc₁
  mem := rfl

/-- The main loop's context at any state that keeps the entry's frame and
loaded the Karatsuba halves of the powers. -/
theorem Entry.ctx (E : Entry s₀ buf len base alg kw icb h) (F : Kept s₀ s₁)
    (h78 : ∀ i < 2, s₁.vg.lane .xmm7 i = pairLane s₀.vg .r9 128 i ∧ s₁.vg.lane .xmm8 i = pairLane s₀.vg .r9 160 i) :
    LoopCtx s₁ s₀.vg.mem buf len base alg kw h := by
  have g (r : Reg) (h₁ : r ≠ .rdi) (h₂ : r ≠ .rsi) (h₃ : r ≠ .rdx) (h₄ : r ≠ .rax) := F.gpr r h₁ h₂ h₃ h₄
  have e9 (d : Int) : s₁.vg.ea (m .r9 d) = s₀.vg.ea (m .r9 d) := by
    change s₁.vg.gpr .r9 + _ = s₀.vg.gpr .r9 + _
    rw [g .r9 (by decide) (by decide) (by decide) (by decide)]
  have l (r : XReg) (hr : r ∈ [XReg.xmm0, .xmm9, .xmm10]) (i : Nat) := F.lanes r hr i
  refine ⟨E.len_lt, ?_, ?_, ?_, E.keyOff, E.keyAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g .r10 (by decide) (by decide) (by decide) (by decide)]; exact E.r10
  · rw [g .r11 (by decide) (by decide) (by decide) (by decide)]; exact E.r11
  · intro k h₁ h₂; rw [F.rd, F.wr]; exact E.keyRegion k h₁ h₂
  · intro i hi; rw [l .xmm9 (by decide)]; exact E.keyFirst i hi
  · intro i hi; rw [l .xmm10 (by decide)]; exact E.keyLast i hi
  · intro i hi; rw [l .xmm0 (by decide)]; exact E.mask i hi
  · rw [F.wr]; exact E.region
  · intro k hk; rw [F.rd, F.wr, e9]; exact E.tableAt k (by omega)
  · intro k hk
    obtain ⟨o, ho, hl, hb⟩ := E.tableOff
    refine ⟨o + 32 * k, ?_, by omega, by omega⟩
    rw [e9, ea_r9, ho, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  · intro i hi k hk
    have hp := E.halves i hi k hk
    simp only [(h78 i hi).1, (h78 i hi).2, e9]
    exact hp
  · intro i hi k hk
    rw [e9, readW256_lane _ _ _ hi, ea_r9, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
      show 32 * k + 16 * i = 16 * (2 * k + i) by ring]
    exact E.powers _ (by omega)

/-- The decrypting kernel's passes leave the bulk phase's result. -/
theorem Pass.bulk (hs : Pass false s₁ s₀.vg.mem buf len alg kw icb h (s₀.vg.lane .xmm1 0) t s)
    (F : Kept s₀ s₁) : Bulk false s₀ buf len alg kw icb h t s :=
  { toKept := F.trans hs.kept
    rdi := hs.rdi
    rsi := by simpa [lag] using hs.rsi
    rdx := hs.rdx
    ctr := hs.ctr
    acc := by simpa [lag] using hs.acc
    acc₁ := hs.acc₁
    mem := hs.mem }

/-- The encrypting kernel's last GHASH batch absorbs the ciphertext its last
pass wrote. -/
theorem last_batch (C : LoopCtx s₁ s₀.vg.mem buf len base alg kw h)
    (hs : Pass true s₁ s₀.vg.mem buf len alg kw icb h (s₀.vg.lane .xmm1 0) t s) (F : Kept s₀ s₁)
    (ht : 1 ≤ t) (hroom : 128 * t ≤ len) :
    ∃ out tr, execBlock I EncUpdate.ghashLastCiphertext4x s = some (out, tr) ∧
      Bulk true s₀ buf len alg kw icb h t out := by
  have hlag : lag true ≤ t := by simpa [lag] using ht
  have hroom' : 128 * (t - lag true + 1) ≤ len := by simp only [lag, ite_true]; omega
  have tab := hs.table C hroom
  have l (r : XReg) (hr : r ∈ [XReg.xmm0, .xmm7, .xmm8, .xmm9, .xmm10]) (i : Nat) := hs.lanes r hr i
  obtain ⟨out, tr, run, mem, rd, wr, mx, lo, rsi, gpr, kept, acc₁, acc⟩ :=
    hash_last_bulk_ghash s h (s.vg.lane .xmm1 0)
      (fun n => hashBlock true alg kw icb s₀.vg.mem buf (8 * (t - 1) + n))
      (by exact hs.readable C hlag hroom')
      (fun i hi => by rw [l .xmm0 (by decide)]; exact C.mask i hi)
      (fun i hi k hk => by
        simp only [bulkPower, tab k hk i, l .xmm7 (by decide) i, l .xmm8 (by decide) i]
        exact C.halves i hi k hk)
      rfl hs.acc₁ (by
        intro i hi k hk
        have e := hs.hashed C hlag hroom' i hi k hk
        simp only [lag, ite_true] at e
        exact e)
      (fun i hi k hk => by simp only [bulkPower, tab k hk i]; exact C.powers i hi k hk)
  have F' : Kept s₁ out :=
    ⟨fun r h₁ h₂ h₃ _ => by rw [gpr r h₂, hs.gpr r h₁ h₂ h₃], rd.trans hs.rd, wr.trans hs.wr,
      mx.trans hs.mxcsr, lo.trans hs.lo, fun r hr i => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [kept r (by rcases hr with rfl | rfl | rfl <;> decide) i]
        exact hs.lanes r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto) i⟩
  refine ⟨out, tr, run,
    { toKept := F.trans F'
      rdi := by rw [gpr .rdi (by decide), hs.rdi]
      rsi := ?_
      rdx := by rw [gpr .rdx (by decide), hs.rdx]
      ctr := fun i hi => by rw [kept .xmm11 (by decide) i]; exact hs.ctr i hi
      acc := ?_
      acc₁ := acc₁
      mem := mem.trans hs.mem }⟩
  · rw [rsi, hs.rsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    simp only [lag, ite_true]
    rw [show 128 * (t - 1) + 128 = 128 * t by omega]
  · rw [acc, hs.acc, ← ghashPoly_append, show 8 * t = 8 * (t - lag true) + 8 by simp only [lag, ite_true]; omega,
      List.range_add, List.map_append, List.map_map]
    simp only [lag, ite_true]
    rfl

end

/-! ## Both kernels' bulk phase -/

/-- The encrypting kernel's bulk phase. -/
def encBulk : Prog I :=
  .ite .be (.block [])
    (seqs [.block EncUpdate.begin_1, .loop (.block EncUpdate.vaesencLoopFirst4Vecs) (.vg .ne),
      .block EncUpdate.vaesencLoopFirst4Vecs_1, .ite .be (.block []) (.loop (loopBody true) .a),
      .block EncUpdate.ghashLastCiphertext4x])

/-- The decrypting kernel's bulk phase. -/
def decBulk : Prog I :=
  .ite .be (.block []) (seqs [.block DecUpdate.begin_1, .loop (loopBody false) .a])

/-- Either kernel's bulk phase ciphers and hashes every whole batch. -/
theorem bulk (ENC : Bool) (s : S) (buf base : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (icb h : Quad32) (E : Entry s buf len base alg kw icb h) :
    ∃ out tr, Exec I (if ENC then encBulk else decBulk) s tr out ∧
      Bulk ENC s buf len alg kw icb h (len / 128) out := by
  have hlen := E.len_lt
  by_cases hshort : len ≤ 127
  · have hb : I.eval .be s = some true := by rw [E.below]; simpa using hshort
    refine ⟨s, [.branch true], ?_, by rw [show len / 128 = 0 by omega]; exact E.bulk⟩
    cases ENC <;> exact Exec.iteT hb (Exec.block rfl)
  have hb : I.eval .be s = some false := by rw [E.below]; simpa using hshort
  have r9 (k : Nat) (hk : k = 4 ∨ k = 5) :
      InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 (bulkOffset k))) 32 := E.tableAt k (by omega)
  cases ENC with
  | true =>
    obtain ⟨a, b, s₁, t₁, t₂, t₃, x₁, x₂, x₃, P, _, g₁, rd₁, wr₁, mx₁, lo₁, l₁, h78, cond⟩ :=
      first_batch s buf base len alg kw icb h E.rdi E.rsi E.rdx (by omega) hlen E.rcx E.r11 E.keyRegion E.keyAt
        E.keyFirst E.keyLast E.mask E.ctr E.acc₁ E.region (r9 4 (by omega)) (r9 5 (by omega))
    have F : Kept s s₁ := ⟨fun r h₁ _ h₃ h₄ => g₁ r h₁ h₃ h₄, rd₁, wr₁, mx₁, lo₁, l₁⟩
    have C := E.ctx F h78
    obtain ⟨s₂, t₄, x₄, P₂⟩ : ∃ s₂ t₄, Exec I (.ite .be (.block []) (.loop (loopBody true) .a)) s₁ t₄ s₂ ∧
        Pass true s₁ s.vg.mem buf len alg kw icb h (s.vg.lane .xmm1 0) (len / 128) s₂ := by
      by_cases hone : len < 256
      · exact ⟨s₁, _, Exec.iteT (by rw [cond]; simpa using hone) (Exec.block rfl),
          by rw [show len / 128 = 1 by omega]; exact P⟩
      · obtain ⟨s₂, t₄, x₄, P₂⟩ := passes true s₁ s.vg.mem buf base len alg kw icb h _ C 1 s₁ P
          (by simp [lag]) (by omega)
        exact ⟨s₂, _, Exec.iteF (by rw [cond]; simpa using hone) x₄, P₂⟩
    obtain ⟨out, t₅, x₅, B⟩ := last_batch C P₂ F (by omega) (Nat.mul_div_le len 128)
    exact ⟨out, _, Exec.iteF hb (Exec.seq x₁ (Exec.seq x₂ (Exec.seq x₃ (Exec.seq x₄ (Exec.block x₅))))), B⟩
  | false =>
    obtain ⟨a, t₁, x₁, k₁, m₁, f₁, l₁⟩ := load_halves s (r9 4 (by omega)) (r9 5 (by omega))
    have F : Kept s a := ⟨fun r _ _ _ _ => congrFun k₁.gpr r, k₁.rd, k₁.wr, k₁.mxcsr, k₁.lo,
      fun r hr i => f₁ r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> decide) i⟩
    have C := E.ctx F l₁
    have P : Pass false a s.vg.mem buf len alg kw icb h (s.vg.lane .xmm1 0) 0 a :=
      { rdi := by rw [congrFun k₁.gpr, E.rdi]; exact (BitVec.add_zero buf).symm
        rsi := by rw [congrFun k₁.gpr, E.rsi]; exact (BitVec.add_zero buf).symm
        rdx := by rw [congrFun k₁.gpr, E.rdx]; rfl
        gpr := fun _ _ _ _ => rfl
        rd := rfl
        wr := rfl
        mxcsr := rfl
        lo := rfl
        lanes := fun _ _ _ => rfl
        ctr := fun i hi => by rw [f₁ .xmm11 (by decide), E.ctr i hi, Nat.mul_zero, Nat.zero_add]
        acc := by
          rw [f₁ .xmm1 (by decide)]
          simp only [lag, Bool.false_eq_true, ite_false, Nat.sub_zero, Nat.mul_zero, List.range_zero,
            List.map_nil, ghashPoly_nil]
        acc₁ := by rw [f₁ .xmm1 (by decide)]; exact E.acc₁
        mem := m₁ }
    obtain ⟨out, t₂, x₂, P₂⟩ := passes false a s.vg.mem buf base len alg kw icb h _ C 0 a P
      (by simp [lag]) (by omega)
    exact ⟨out, _, Exec.iteF hb (Exec.seq (Exec.block x₁) x₂), P₂.bulk F⟩

end rind.x86_64.aesgcmavx2asm

/-- info: 'rind.x86_64.aesgcmavx2asm.bulk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.bulk
