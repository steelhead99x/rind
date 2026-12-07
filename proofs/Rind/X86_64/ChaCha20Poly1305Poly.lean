module
public import Rind.X86_64.PolyHashAdProof
public import RindIsa.X86_64.ChaCha20Poly1305
@[expose] public section

open VG VG.X86_64 Rind.X86_64.ChaCha20Poly1305 rind.x86_64.asm rind.x86_64.polyhashad rind.spec.poly1305
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# Poly1305's block step in rind's copies of aws-lc's x86_64 ChaCha20-Poly1305

The four programs of `RindIsa/X86_64/ChaCha20Poly1305.lean` keep the
Poly1305 accumulator in `(r10, r11, r12)` and `r` on the frame at `rbp`, and
hash a 16-byte block by adding it with the bit above it, as
`PolyHashAd.addAt o` from memory at `o` or as `PolyHashAd.addTail` from
`(r13, r14)`, the last, partial block, then multiplying and reducing:
`PolyHashAd.mul`, aws-lc's `poly_mul`, which the SSE4.1 halves and some of
the AVX2 halves' tails run, or `polyMulx`, aws-lc's `poly_mul_mulx`, which
the AVX2 halves run elsewhere. `admin/chacha20poly1305-x86/generate` names
each part wherever it is one run of instructions, which leaves unnamed the
multiplies spread among ChaCha20's rounds.

`mulxOut` is what `polyMulx` leaves, and `limbs_mulxOut` shows it is
`reduce` (`Rind.Poly1305Limbs`) of the accumulator times `r`, exactly, as
`limbs_mulOut` shows of `PolyHashAd.mul`, for an accumulator below
`7 · 2^128` and halves of `r` below `2^60`, as clamping leaves them: the two
differ only in how they multiply, and reduce by the same instructions
(`limbs_reduceT`). `Multiplies` is that contract on rind's model, which
`mul_multiplies` and `polyMulx_multiplies` prove of each, so `hash_ok`, a
block from memory hashed, and `hashTail_ok`, the partial one, hold for
either multiply: from an accumulator below `5 · 2^128` that is `a` modulo
`p`, one below `5 · 2^128` again that is RFC 8439's next, `(a + m + 2^128) ·
r` modulo `p` for `m` the block as a number (`reduce_block`). `PolyHashAd`'s
`addAt_ok` and `addTail_ok` run the adds.
-/

namespace rind.x86_64.chacha20poly1305asm

/-! ## `polyMulx` as numbers -/

/-- The product's four limbs `(t0, t1, t2, t3)` as `polyMulx` leaves them in
`(r13, r14, r15, r9)`: `r0 · h` in three words, then `r1 · h` added a word
up. -/
def mulxT (h0 h1 h2 r0 r1 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let t1a := mulHi r0 h0 + mulLo r0 h1
  let t2a := adcV (r0 * h2) (mulHi r0 h1) (carry (mulHi r0 h0) (mulLo r0 h1))
  let c3 := carry t1a (mulLo r1 h0)
  let t2b := adcV t2a (mulLo r1 h1) c3
  let f := mulHi r1 h1 + (BitVec.ofBool (carry3 t2a (mulLo r1 h1) c3)).setWidth 64
  (mulLo r0 h0, t1a + mulLo r1 h0, t2b + mulHi r1 h0, adcV f (r1 * h2) (carry t2b (mulHi r1 h0)))

/-- What `polyMulx` leaves in `(r10, r11, r12)`. -/
def mulxOut (h0 h1 h2 r0 r1 : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  reduceT (mulxT h0 h1 h2 r0 r1)

/-- The arithmetic of `mulxT_toNat` over `Nat` variables, each a word's value. -/
theorem mulx_nat {P00 P01 P10 P11 Q0 Q1 lo00 hi00 lo01 hi01 lo10 hi10 lo11 hi11 t1a c1 t2a t1 c3 t2b c4 f t2 c5
      t3 : Nat}
    (hA : hi00 * 2 ^ 64 + lo00 = P00) (hB : hi01 * 2 ^ 64 + lo01 = P01) (hD : hi10 * 2 ^ 64 + lo10 = P10)
    (hF : hi11 * 2 ^ 64 + lo11 = P11) (bF : hi11 < 2 ^ 60) (bG : Q1 ≤ 6 * (2 ^ 60 - 1))
    (s1 : t1a + 2 ^ 64 * c1 = hi00 + lo01) (s2 : t2a = Q0 + hi01 + c1) (s3 : t1 + 2 ^ 64 * c3 = t1a + lo10)
    (s4 : t2b + 2 ^ 64 * c4 = t2a + lo11 + c3) (k4 : c4 ≤ 1) (s5 : f = hi11 + c4)
    (s6 : t2 + 2 ^ 64 * c5 = t2b + hi10) (k6 : c5 ≤ 1) (s7 : t3 = f + Q1 + c5) :
    lo00 + 2 ^ 64 * t1 + 2 ^ 128 * t2 + 2 ^ 192 * t3 =
      P00 + 2 ^ 64 * (P01 + P10) + 2 ^ 128 * (Q0 + P11) + 2 ^ 192 * Q1 ∧ t3 < 2 ^ 63 := by
  subst hA hB hD hF s2 s5 s7
  constructor <;> omega

/-- The four limbs are the product exactly. -/
theorem mulxT_toNat (h0 h1 h2 r0 r1 : BitVec 64) (hh2 : h2.toNat < 7) (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60) :
    (mulxT h0 h1 h2 r0 r1).1.toNat + 2 ^ 64 * (mulxT h0 h1 h2 r0 r1).2.1.toNat +
        2 ^ 128 * (mulxT h0 h1 h2 r0 r1).2.2.1.toNat + 2 ^ 192 * (mulxT h0 h1 h2 r0 r1).2.2.2.toNat =
      limbs h0 h1 h2 * (r0.toNat + 2 ^ 64 * r1.toNat) ∧ (mulxT h0 h1 h2 r0 r1).2.2.2.toNat < 2 ^ 63 := by
  have e1 : limbs h0 h1 h2 * (r0.toNat + 2 ^ 64 * r1.toNat) =
      r0.toNat * h0.toNat + 2 ^ 64 * (r0.toNat * h1.toNat + r1.toNat * h0.toNat) +
        2 ^ 128 * (r0.toNat * h2.toNat + r1.toNat * h1.toNat) + 2 ^ 192 * (r1.toNat * h2.toNat) := by
    unfold limbs; ring
  rw [e1]
  obtain ⟨eC, bC⟩ := mul_small r0 h2 hr0 hh2
  obtain ⟨eG, bG⟩ := mul_small r1 h2 hr1 hh2
  rw [← eC, ← eG] at *
  have bB := mulHi_lt r0 h1 hr0; have bF := mulHi_lt r1 h1 hr1
  simp only [mulxT]
  -- `r0 · h` in three limbs.
  have s1 := add_carry (mulHi r0 h0) (mulLo r0 h1)
  have k1 := carry_le (mulHi r0 h0) (mulLo r0 h1)
  have s2 := adcV_exact (r0 * h2) (mulHi r0 h1) (carry (mulHi r0 h0) (mulLo r0 h1)) (by omega)
  generalize mulHi r0 h0 + mulLo r0 h1 = t1a at s1 ⊢
  generalize adcV (r0 * h2) (mulHi r0 h1) (carry (mulHi r0 h0) (mulLo r0 h1)) = t2a at s2 ⊢
  generalize carry (mulHi r0 h0) (mulLo r0 h1) = c1 at s1 k1 s2
  -- `r1 · h0` and `r1 · h1` a word up.
  have s3 := add_carry t1a (mulLo r1 h0)
  have s4 := adc_carry t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0))
  have k4 := Bool.toNat_le (carry3 t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0)))
  have s5 := addBit_exact (mulHi r1 h1) (carry3 t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0))) (by omega)
  generalize mulHi r1 h1 + (BitVec.ofBool (carry3 t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0)))).setWidth 64 = f
    at s5 ⊢
  generalize carry3 t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0)) = c4 at s4 k4 s5
  generalize adcV t2a (mulLo r1 h1) (carry t1a (mulLo r1 h0)) = t2b at s4 ⊢
  generalize carry t1a (mulLo r1 h0) = c3 at s3 s4
  have s6 := add_carry t2b (mulHi r1 h0)
  have k6 := carry_le t2b (mulHi r1 h0)
  have s7 := adcV_exact f (r1 * h2) (carry t2b (mulHi r1 h0)) (by omega)
  generalize adcV f (r1 * h2) (carry t2b (mulHi r1 h0)) = t3 at s7 ⊢
  generalize carry t2b (mulHi r1 h0) = c5 at s6 k6 s7
  exact mulx_nat (mul_toNat r0 h0) (mul_toNat r0 h1) (mul_toNat r1 h0) (mul_toNat r1 h1) bF bG
    s1 s2 s3 s4 k4 s5 s6 k6 s7

/-- `polyMulx` leaves `reduce` of the accumulator times `r`, exactly. -/
theorem limbs_mulxOut (h0 h1 h2 r0 r1 : BitVec 64) (hh2 : h2.toNat < 7) (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60) :
    let o := mulxOut h0 h1 h2 r0 r1
    limbs o.1 o.2.1 o.2.2 = reduce (limbs h0 h1 h2 * (r0.toNat + 2 ^ 64 * r1.toNat)) := by
  obtain ⟨ht, h3⟩ := mulxT_toNat h0 h1 h2 r0 r1 hh2 hr0 hr1
  rw [← ht]
  exact limbs_reduceT _ h3

/-! ## The parts on rind's model -/

theorem execMulx_reg (g : VG.X86_64.State) (hi lo r : Reg) :
    execMulx hi lo (.reg r) g =
      some ((g.setReg lo (mulLo (g.gpr .rdx) (g.gpr r))).setReg hi (mulHi (g.gpr .rdx) (g.gpr r))) := rfl

/-- `polyMulx`'s trace: `r`'s two words. -/
def mulxTrace (kp : Addr) : List Leak := [.addr kp, .addr (kp + 8#64)]

set_option maxHeartbeats 8000000 in
/-- `polyMulx` leaves `mulxOut` of the accumulator and `r` in `(r10, r11, r12)`. -/
theorem polyMulx_ok (s : S) (kp r0 r1 : BitVec 64) (k : Key s kp r0 r1) :
    let o := mulxOut (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) r0 r1
    ∃ s', execBlock I polyMulx s = some (s', mulxTrace kp) ∧
      s'.vg.gpr .r10 = o.1 ∧ s'.vg.gpr .r11 = o.2.1 ∧ s'.vg.gpr .r12 = o.2.2 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.rax, .rdx, .r9, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hrbp, hk0, hk1, hm0, hm1⟩ := k
  intro o
  apply ex_of_eq
  · rw [execBlock_acc]
    pha_run [polyMulx, Rind.X86_64.ChaCha20Poly1305.m, hrbp, hm0, hm1, execMulx_reg]
    rfl
  · rfl
  · pha_out

/-! ## A block hashed -/

/-- The registers hashing a block changes. -/
abbrev hashClobbers : List Reg := [.rax, .rdx, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

/-- `mulB` multiplies the accumulator `(r10, r11, r12)` by `r`, at `kp`,
which `rbp` points to, leaving `reduce` of the product, with the trace
`tr kp`: what `PolyHashAd.mul` and `polyMulx` share (`mul_multiplies`,
`polyMulx_multiplies`), so that each block hash is proven once for both. -/
def Multiplies (mulB : List Ins) (tr : Addr → List Leak) : Prop :=
  ∀ (s : S) (kp r0 r1 : BitVec 64), Key s kp r0 r1 → r0.toNat < 2 ^ 60 → r1.toNat < 2 ^ 60 →
    (s.vg.gpr .r12).toNat < 7 →
    ∃ s', execBlock I mulB s = some (s', tr kp) ∧
      limbs (s'.vg.gpr .r10) (s'.vg.gpr .r11) (s'.vg.gpr .r12) =
        reduce (limbs (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) * (r0.toNat + 2 ^ 64 * r1.toNat)) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' hashClobbers

theorem mul_multiplies : Multiplies Rind.X86_64.PolyHashAd.mul mulTrace := by
  intro s kp r0 r1 k hr0 hr1 h2
  obtain ⟨s', x, e10, e11, e12, hm, f⟩ := mul_ok s kp r0 r1 k
  refine ⟨s', x, ?_, hm, f⟩
  rw [e10, e11, e12]
  exact limbs_mulOut _ _ _ r0 r1 h2 hr0 hr1

theorem polyMulx_multiplies : Multiplies polyMulx mulxTrace := by
  intro s kp r0 r1 k hr0 hr1 h2
  obtain ⟨s', x, e10, e11, e12, hm, f⟩ := polyMulx_ok s kp r0 r1 k
  refine ⟨s', x, ?_, hm, f⟩
  rw [e10, e11, e12]
  exact limbs_mulxOut _ _ _ r0 r1 h2 hr0 hr1

/-- The accumulator `(r10, r11, r12)` of `s`: below `5 · 2^128`, and `a`
modulo `p`. -/
structure Acc (s : S) (a : Nat) : Prop where
  lt : limbs (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) < 5 * 2 ^ 128
  mod : limbs (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) % p = a % p

/-- A multiply after the add of a block `w0 + 2^64 · w1`, with the bit above
it, to the accumulator `a` of `s` leaves RFC 8439's next accumulator: the
step both adds share. -/
theorem addMul_ok {mulB : List Ins} {tr : Addr → List Leak} (M : Multiplies mulB tr) (s s₁ : S)
    (w0 w1 : BitVec 64) (a : Nat) (acc : Acc s a)
    (e10 : s₁.vg.gpr .r10 = (addT (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) w0 w1).1)
    (e11 : s₁.vg.gpr .r11 = (addT (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) w0 w1).2.1)
    (e12 : s₁.vg.gpr .r12 = (addT (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) w0 w1).2.2)
    (kp r0 r1 : BitVec 64) (k : Key s₁ kp r0 r1) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60) :
    ∃ s', execBlock I mulB s₁ = some (s', tr kp) ∧
      Acc s' ((a + (w0.toNat + 2 ^ 64 * w1.toNat) + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat)) ∧
      s'.vg.mem = s₁.vg.mem ∧ Frame s₁ s' hashClobbers := by
  obtain ⟨e1, b1⟩ := limbs_addT _ _ _ w0 w1 acc.lt
  rw [← e10, ← e11, ← e12] at e1
  rw [← e12] at b1
  obtain ⟨s', x, e2, hm, f⟩ := M s₁ kp r0 r1 k hr0 hr1 b1
  have := w0.isLt; have := w1.isLt
  have e3 : limbs (s₁.vg.gpr .r10) (s₁.vg.gpr .r11) (s₁.vg.gpr .r12) =
      limbs (s.vg.gpr .r10) (s.vg.gpr .r11) (s.vg.gpr .r12) + (w0.toNat + 2 ^ 64 * w1.toNat) + 2 ^ 128 := by
    rw [e1]; omega
  rw [e3] at e2
  obtain ⟨lt, md⟩ := reduce_block _ _ (w0.toNat + 2 ^ 64 * w1.toNat) (r0.toNat + 2 ^ 64 * r1.toNat) acc.lt
    (by omega) (by omega) acc.mod
  exact ⟨s', x, ⟨e2 ▸ lt, e2 ▸ md⟩, hm, f⟩

/-- A block hashed: RFC 8439's step of the accumulator by the 16 bytes at
`o`, with `r` at `kp`, by either multiply. -/
theorem hash_ok {mulB : List Ins} {tr : Addr → List Leak} (M : Multiplies mulB tr) (s : S) (o : MemOp)
    (hb : o.base ≠ .r10) (hi : o.index ≠ some .r10)
    (h0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea o) 8) (h1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea o + 8#64) 8)
    (kp r0 r1 : BitVec 64) (k : Key s kp r0 r1) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (a : Nat) (acc : Acc s a) :
    ∃ s', execBlock I (Rind.X86_64.PolyHashAd.addAt o ++ mulB) s =
        some (s', [.addr (s.vg.ea o), .addr (s.vg.ea o + 8#64)] ++ tr kp) ∧
      Acc s' ((a + leNum (bytesAt s.vg.mem (s.vg.ea o) 16) + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat)) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' hashClobbers := by
  obtain ⟨s₁, x₁, a10, a11, a12, m₁, f₁⟩ := addAt_ok s o hb hi h0 h1
  obtain ⟨s₂, x₂, acc', m₂, f₂⟩ :=
    addMul_ok M s s₁ _ _ a acc a10 a11 a12 kp r0 r1 (k.frame f₁ (by decide) m₁) hr0 hr1
  rw [block16_val] at acc'
  exact ⟨s₂, execBlock_append_of x₁ x₂, acc', m₂.trans m₁, (f₁.mono (by decide)).trans f₂⟩

/-- The last, partial block, zero-padded in `(r13, r14)`, hashed as
`hash_ok` hashes a block in memory. -/
theorem hashTail_ok {mulB : List Ins} {tr : Addr → List Leak} (M : Multiplies mulB tr) (s : S)
    (kp r0 r1 : BitVec 64) (k : Key s kp r0 r1) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (a : Nat) (acc : Acc s a) :
    ∃ s', execBlock I (Rind.X86_64.PolyHashAd.addTail ++ mulB) s = some (s', tr kp) ∧
      Acc s' ((a + ((s.vg.gpr .r13).toNat + 2 ^ 64 * (s.vg.gpr .r14).toNat) + 2 ^ 128) *
        (r0.toNat + 2 ^ 64 * r1.toNat)) ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' hashClobbers := by
  obtain ⟨s₁, x₁, a10, a11, a12, m₁, f₁⟩ := addTail_ok s
  obtain ⟨s₂, x₂, acc', m₂, f₂⟩ :=
    addMul_ok M s s₁ _ _ a acc a10 a11 a12 kp r0 r1 (k.frame f₁ (by decide) m₁) hr0 hr1
  refine ⟨s₂, ?_, acc', m₂.trans m₁, (f₁.mono (by decide)).trans f₂⟩
  rw [← List.nil_append (tr kp)]
  exact execBlock_append_of x₁ x₂

end rind.x86_64.chacha20poly1305asm

/-- info: 'rind.x86_64.chacha20poly1305asm.mul_multiplies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.mul_multiplies

/-- info: 'rind.x86_64.chacha20poly1305asm.polyMulx_multiplies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.polyMulx_multiplies

/-- info: 'rind.x86_64.chacha20poly1305asm.hash_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.hash_ok

/-- info: 'rind.x86_64.chacha20poly1305asm.hashTail_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.hashTail_ok
