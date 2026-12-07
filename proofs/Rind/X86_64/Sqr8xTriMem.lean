module
public import Rind.X86_64.Sqr8xTriAsm
public import Rind.X86_64.Sqrx8xShift
public import Rind.X86_64.Sqrx8xRedLoop
@[expose] public section

/-! # bn_sqr8x_internal's triangle: offsets and `t`'s value under stores

`rcx` and `rbp` hold byte offsets from `a`'s end, `off`; the lemmas here turn the sums the block lemmas take into
addresses of words, and the stores they leave into `t`'s value, `val (tw M fp) N`, its words below `N`. -/

open VG VG.X86_64 Rind.X86_64.Mul4x rind.x86_64.asm rind.x86_64.acct rind.x86_64.mul4x rind.x86_64.sqrx8x

namespace rind.x86_64.sqr8x

/-- `8(x - k)`, word `x`'s byte offset from the end of `k` words, as `rcx` and `rbp` hold it. -/
def off (k x : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - 8 * k + 8 * x)

/-- Stepping an offset by `c` words. -/
theorem off_add (k x c : Nat) : off k x + BitVec.ofNat 64 c * 8#64 = off k (x + c) := by
  simp only [off]; bv_omega

/-- `a`'s end is offset 0. -/
theorem off_self (k : Nat) (hk : k < 2 ^ 29) : off k k = 0 := by
  simp only [off]; bv_omega

/-- The zero test of `cmp` on an offset: whether it is `a`'s end. -/
theorem off_zf (k x : Nat) (hx : x ≤ k) (hk : k < 2 ^ 29) : (off k x - 0 == 0) = decide (x = k) := by
  by_cases h : x = k
  · subst h; rw [off_self x hk, decide_eq_true rfl]; decide
  · have : off k x - 0 ≠ 0 := by simp only [off]; bv_omega
    simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    exact this

/-- The zero test of `add` on an offset. -/
theorem off_zf' (k x : Nat) (hx : x ≤ k) (hk : k < 2 ^ 29) : (off k x == 0) = decide (x = k) := by
  have := off_zf k x hx hk
  rwa [show off k x - 0 = off k x from BitVec.sub_zero _] at this

/-- Word `x` of `p`, as `p`'s end plus `x`'s offset. -/
theorem wa_off0 (p : Addr) (k x : Nat) (hk : k < 2 ^ 29) : wa p k + off k x * 1#64 = wa p x := by
  simp only [wa, off]; bv_omega

/-- Word `z` of `p`, as its word `y + k` plus `x`'s offset, `y + x = z`. -/
theorem wa_off (p : Addr) (y k x z : Nat) (hk : k < 2 ^ 29) (h : y + x = z) :
    wa p (y + k) + off k x * 1#64 = wa p z := by
  subst h; simp only [wa, off]; bv_omega

/-- `wa_off`, the offset stepped by `c` words. -/
theorem wa_off_c (p : Addr) (y k x c z : Nat) (hk : k < 2 ^ 29) (h : y + x + c = z) :
    wa p (y + k) + (off k x + BitVec.ofNat 64 c * 8#64) * 1#64 = wa p z := by
  subst h; simp only [wa, off]; bv_omega

/-! ## `t` under stores -/

/-- The frame's words, bounded as `Arr` bounds them. -/
abbrev FB (fp : Addr) (k : Nat) : Prop := fp.toNat + 8 * (2 * k + 9) ≤ 2 ^ 64

/-- A store to another word leaves `t`'s word `τ`. -/
theorem tw_wr_ne (M : Mem) (fp : Addr) (k q τ : Nat) (v : BitVec 64) (hf : FB fp k) (hq : q < 2 * k + 9)
    (hτ : τ + 7 < 2 * k + 9) (h : q ≠ τ + 7) : tw (M.writeW (wa fp q) v) fp τ = tw M fp τ :=
  readW_writeW_wa _ _ _ _ _ _ (by omega) (by omega) (by omega)

/-- A store to `t`'s word `τ` is read back. -/
theorem tw_wr_eq (M : Mem) (fp : Addr) (q τ : Nat) (v : BitVec 64) (h : q = τ + 7) :
    tw (M.writeW (wa fp q) v) fp τ = v := by
  subst h; exact readW_writeW_self _ _ _

/-- A store at or above word `N` of `t` leaves its words below `N`. -/
theorem val_wr_low (M : Mem) (fp : Addr) (k N q : Nat) (v : BitVec 64) (hf : FB fp k) (hq : q < 2 * k + 9)
    (hN : N + 7 ≤ q) : val (tw (M.writeW (wa fp q) v) fp) N = val (tw M fp) N :=
  gsum_congr fun m hm => by rw [tw_wr_ne M fp k q m v hf hq (by omega) (by omega)]

/-- A store at word `N` of `t` adds its value there. -/
theorem val_wr_top (M : Mem) (fp : Addr) (k N q : Nat) (v : BitVec 64) (hf : FB fp k) (hq : q < 2 * k + 9)
    (hN : q = N + 7) : val (tw (M.writeW (wa fp q) v) fp) (N + 1) = val (tw M fp) N + v.toNat * 2 ^ (64 * N) := by
  show gsum _ N + _ = _
  beta_reduce
  rw [show gsum (fun i => (tw (M.writeW (wa fp q) v) fp i).toNat) N = val (tw M fp) N from
    val_wr_low M fp k N q v hf hq (by omega), tw_wr_eq M fp q N v hN]

/-- One word of a value. -/
theorem val_one (f : Nat → BitVec 64) (N : Nat) : val f (N + 1) = val f N + (f N).toNat * 2 ^ (64 * N) := rfl

/-- Two words of `t`'s value. -/
theorem val_two (f : Nat → BitVec 64) (N : Nat) :
    val f (N + 2) = val f N + ((f N).toNat + (f (N + 1)).toNat * 2 ^ 64) * 2 ^ (64 * N) := by
  show gsum _ N + _ + _ = _
  rw [show 64 * (N + 1) = 64 * N + 64 by ring, Nat.pow_add]; ring

/-- Three words of `t`'s value. -/
theorem val_three (f : Nat → BitVec 64) (N : Nat) :
    val f (N + 3) = val f N + ((f N).toNat + (f (N + 1)).toNat * 2 ^ 64 + (f (N + 2)).toNat * 2 ^ 128) *
      2 ^ (64 * N) := by
  show gsum _ N + _ + _ + _ = _
  rw [show 64 * (N + 1) = 64 * N + 64 by ring, show 64 * (N + 2) = 64 * N + 128 by ring, Nat.pow_add,
    Nat.pow_add]; ring

/-- Four words of `t`'s value. -/
theorem val_four (f : Nat → BitVec 64) (N : Nat) :
    val f (N + 4) = val f N + ((f N).toNat + (f (N + 1)).toNat * 2 ^ 64 + (f (N + 2)).toNat * 2 ^ 128 +
      (f (N + 3)).toNat * 2 ^ 192) * 2 ^ (64 * N) := by
  show gsum _ N + _ + _ + _ + _ = _
  rw [show 64 * (N + 1) = 64 * N + 64 by ring, show 64 * (N + 2) = 64 * N + 128 by ring,
    show 64 * (N + 3) = 64 * N + 192 by ring, Nat.pow_add, Nat.pow_add, Nat.pow_add]; ring

/-- Two stores into `t`, at words `P` and `P + 1`. -/
theorem val_wr2 (M : Mem) (fp : Addr) (k P q : Nat) (w0 w1 : BitVec 64) (hf : FB fp k) (hq : q = P + 7)
    (hP : P + 8 < 2 * k + 9) :
    val (tw ((M.writeW (wa fp q) w0).writeW (wa fp (q + 1)) w1) fp) (P + 2) =
      val (tw M fp) P + (w0.toNat + w1.toNat * 2 ^ 64) * 2 ^ (64 * P) := by
  rw [show P + 2 = P + 1 + 1 from rfl, val_wr_top _ fp k (P + 1) _ w1 hf (by omega) (by omega),
    val_wr_top _ fp k P _ w0 hf (by omega) hq, show 64 * (P + 1) = 64 * P + 64 by ring, Nat.pow_add]
  ring

/-- Three stores into `t`, at words `P` to `P + 2`. -/
theorem val_wr3 (M : Mem) (fp : Addr) (k P q : Nat) (w0 w1 w2 : BitVec 64) (hf : FB fp k) (hq : q = P + 7)
    (hP : P + 9 < 2 * k + 9) :
    val (tw (((M.writeW (wa fp q) w0).writeW (wa fp (q + 1)) w1).writeW (wa fp (q + 2)) w2) fp) (P + 3) =
      val (tw M fp) P + (w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128) * 2 ^ (64 * P) := by
  rw [show P + 3 = P + 2 + 1 from rfl, val_wr_top _ fp k (P + 2) _ w2 hf (by omega) (by omega),
    val_wr2 M fp k P q w0 w1 hf hq (by omega), show 64 * (P + 2) = 64 * P + 128 by ring, Nat.pow_add]
  ring

/-- Four stores into `t`, at words `P` to `P + 3`. -/
theorem val_wr4 (M : Mem) (fp : Addr) (k P q : Nat) (w0 w1 w2 w3 : BitVec 64) (hf : FB fp k) (hq : q = P + 7)
    (hP : P + 10 < 2 * k + 9) :
    val (tw ((((M.writeW (wa fp q) w0).writeW (wa fp (q + 1)) w1).writeW (wa fp (q + 2)) w2).writeW
      (wa fp (q + 3)) w3) fp) (P + 4) =
      val (tw M fp) P + (w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192) * 2 ^ (64 * P) := by
  rw [show P + 4 = P + 3 + 1 from rfl, val_wr_top _ fp k (P + 3) _ w3 hf (by omega) (by omega),
    val_wr3 M fp k P q w0 w1 w2 hf hq (by omega), show 64 * (P + 3) = 64 * P + 192 by ring, Nat.pow_add]
  ring

/-- What a phase's stores keep: memory as `Keeps` allows, and `a`'s words. -/
structure MemOk (M₀ M : Mem) (k : Nat) (ap fp : Addr) (a : Nat → BitVec 64) : Prop where
  keeps : Keeps M₀ M fp k
  hA : ∀ i < k, M.readW (wa ap i) 64 = a i

/-- A store into `t` keeps `MemOk`. -/
theorem MemOk.wr {M₀ M : Mem} {k : Nat} {ap np fp : Addr} {a : Nat → BitVec 64} {s : S}
    (h : MemOk M₀ M k ap fp a) (ar : Arr s k ap np fp) (q : Nat) (hq : 7 ≤ q ∧ q < 2 * k + 9) (v : BitVec 64) :
    MemOk M₀ (M.writeW (wa fp q) v) k ap fp a :=
  let ⟨h1, h2⟩ := keeps_write h.keeps h.hA ar.k29 ar.hap ar.hfp ar.sepA q (Or.inr hq) v
  ⟨h1, h2⟩

end rind.x86_64.sqr8x
