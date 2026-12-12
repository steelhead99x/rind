module
public import Rind.X86_64.AesGcmAvx2Loop
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open Rind.X86_64.AesGcmAvx2

/-!
# The AVX2 kernels' main loop, all passes

Both kernels cipher their buffer in place, 128 bytes a pass. After `t`
passes the first `t` batches hold their GCTR output and the rest their
input, and GHASH has absorbed every batch but, when encrypting, the last.
-/

namespace rind.x86_64.aesgcmavx2asm

/-! ## Memory after whole batches -/

/-- `mem₀` with pair `k` of each batch `u < t` overwritten by `f u k`. -/
def writeBatches (mem₀ : Mem) (buf : Addr) (f : Nat → Nat → BitVec 256) : Nat → Mem
  | 0 => mem₀
  | t + 1 => (List.range 4).foldl (fun mem k => mem.writeW (buf + BitVec.ofNat 64 (128 * t + 32 * k)) (f t k))
      (writeBatches mem₀ buf f t)

theorem offset_sub (buf : Addr) (x o : Nat) (hx : x ≤ o) (ho : o < 2 ^ 64) :
    (buf + BitVec.ofNat 64 o - (buf + BitVec.ofNat 64 x)).toNat = o - x := by
  rw [add_sub_add_left_eq_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem readW_writeW_apart (mem : Mem) (buf : Addr) (x o : Nat) {n : Nat} (v : BitVec n) (w : Nat)
    (h : x + n / 8 ≤ o ∨ o + w / 8 ≤ x) (hn : 0 < n / 8) (hw : 0 < w / 8)
    (hx : x + n / 8 ≤ 2 ^ 64) (ho : o + w / 8 ≤ 2 ^ 64) :
    (mem.writeW (buf + BitVec.ofNat 64 x) v).readW (buf + BitVec.ofNat 64 o) w =
      mem.readW (buf + BitVec.ofNat 64 o) w := by
  apply readW_writeW_disj
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, BitVec.toNat_sub, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Reads at or above the batches written are of the original memory. -/
theorem readW_writeBatches (mem₀ : Mem) (buf : Addr) (f : Nat → Nat → BitVec 256) (t o w : Nat)
    (ht : 128 * t ≤ o) (hw : 0 < w / 8) (ho : o + w / 8 ≤ 2 ^ 64) :
    (writeBatches mem₀ buf f t).readW (buf + BitVec.ofNat 64 o) w = mem₀.readW (buf + BitVec.ofNat 64 o) w := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [writeBatches, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil]
    rw [readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) hw (by omega) ho,
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) hw (by omega) ho,
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) hw (by omega) ho,
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) hw (by omega) ho, ih (by omega)]

/-- The last batch written reads back. -/
theorem readW_lastBatch (mem₀ : Mem) (buf : Addr) (f : Nat → Nat → BitVec 256) (t k : Nat) (hk : k < 4)
    (hb : 128 * (t + 1) ≤ 2 ^ 64) :
    (writeBatches mem₀ buf f (t + 1)).readW (buf + BitVec.ofNat 64 (128 * t + 32 * k)) 256 = f t k := by
  have self (mem : Mem) (a : Addr) (v : BitVec 256) : (mem.writeW a v).readW a 256 = v :=
    Mem.readW_writeW_self mem a 32 v (by decide)
  simp only [writeBatches, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil]
  interval_cases k
  · rw [readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega),
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega),
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega), self]
  · rw [readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega),
      readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega), self]
  · rw [readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega), self]
  · rw [self]

theorem inRegions_sub {rs : List Region} {buf : Addr} {len o n : Nat} (h : InRegions rs buf len)
    (ho : o + n ≤ len) : InRegions rs (buf + BitVec.ofNat 64 o) n := by
  obtain ⟨r, hr, hc⟩ := h
  refine ⟨r, hr, ?_⟩
  unfold Region.Contains at hc ⊢
  rw [add_sub_right_comm, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ea_pair (g : G) (r : Reg) (buf : Addr) (o k : Nat) (h : g.gpr r = buf + BitVec.ofNat 64 o) :
    g.ea (m r (32 * (k : Int))) = buf + BitVec.ofNat 64 (o + 32 * k) := by
  change g.gpr r + BitVec.ofInt 64 (32 * (k : Int)) = _
  rw [h, show (32 * (k : Int)) = ((32 * k : Nat) : Int) by push_cast; ring, BitVec.ofInt_natCast,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem extract_pair (a b : Quad32) (i : Nat) (hi : i < 2) :
    (a ++ b).extractLsb' (128 * i) 128 = if i = 0 then b else a := by
  interval_cases i
  · simp only [Nat.mul_zero, ite_true]; bv_decide
  · simp only [Nat.mul_one, one_ne_zero, ite_false]; bv_decide

/-- Lane `i` of a 256-bit read is the 128-bit read `16 i` bytes on. -/
theorem readW256_lane (mem : Mem) (a : Addr) (i : Nat) (hi : i < 2) :
    (mem.readW a 256).extractLsb' (128 * i) 128 = mem.readW (a + BitVec.ofNat 64 (16 * i)) 128 := by
  have e : ∀ j < 16, mem (a + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 j) =
      ((mem.readW a 256).extractLsb' (128 * i) 128).extractLsb' (8 * j) 8 := by
    intro j hj
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, ← Mem.extractLsb'_read mem a (n := 32) (by omega)]
    ext b hb
    simp only [Mem.readW, BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    have h1 : 8 * j + b < 128 := by omega
    have h2 : 128 * i + (8 * j + b) < 256 := by omega
    simp only [h1, h2, decide_true, Bool.true_and]
    congr 1
    omega
  have r := Mem.read_eq_of_bytes (m := mem) (a := a + BitVec.ofNat 64 (16 * i)) (n := 16) e
  simp only [Mem.readW, Nat.reduceDiv] at r ⊢
  rw [r]
  rfl

/-! ## Loops with any trace -/

/-- A loop that runs `n + 1` times from index `t`, each pass in range keeping `Inv`. -/
theorem loop_run {body : Prog I} {c : Rind.X86_64.Cond} (Inv : Nat → S → Prop) (R : Nat → Prop) (go : Nat → Bool)
    (hstep : ∀ t s, Inv t s → R t → ∃ s' tr, Exec I body s tr s' ∧ I.eval c s' = some (go t) ∧ Inv (t + 1) s') :
    ∀ n t s, Inv t s → (∀ i ≤ n, R (t + i)) → (∀ i < n, go (t + i) = true) → go (t + n) = false →
      ∃ s' tr, Exec I (.loop body c) s tr s' ∧ Inv (t + n + 1) s' := by
  intro n
  induction n with
  | zero =>
    intro t s hI hR _ hg
    obtain ⟨s', tr, hx, hc, hI'⟩ := hstep t s hI (hR 0 (Nat.le_refl 0))
    exact ⟨s', _, Exec.loopExit hx (by rw [hc]; simpa using hg), hI'⟩
  | succ n ih =>
    intro t s hI hR hgo hg
    obtain ⟨s₁, tr, hx, hc, hI₁⟩ := hstep t s hI (by simpa using hR 0 (by omega))
    obtain ⟨s', tr', hx', hI'⟩ := ih (t + 1) s₁ hI₁
      (fun i hi => by have := hR (i + 1) (by omega); rwa [show t + (i + 1) = t + 1 + i by omega] at this)
      (fun i hi => by have := hgo (i + 1) (by omega); rwa [show t + (i + 1) = t + 1 + i by omega] at this)
      (by rwa [show t + (n + 1) = t + 1 + n by omega] at hg)
    exact ⟨s', _, Exec.loopNext hx (by rw [hc]; simpa using hgo 0 (by omega)) hx',
      by rwa [show t + (n + 1) + 1 = t + 1 + n + 1 by omega]⟩

/-! ## The invariant -/

/-- Block `n` of the buffer at `buf`, as the kernels load it. -/
def inBlock (mem₀ : Mem) (buf : Addr) (n : Nat) : Quad32 :=
  (mem₀.readW (buf + BitVec.ofNat 64 (32 * (n / 2))) 256).extractLsb' (128 * (n % 2)) 128

/-- Block `n` of the GCTR output from the counter block `icb`. -/
def outBlock (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem) (buf : Addr) (n : Nat) : Quad32 :=
  aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb n)) ^^^ inBlock mem₀ buf n

/-- Pair `k` of the output of batch `u`, as a pass stores it. -/
def outPair (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem) (buf : Addr) (u k : Nat) :
    BitVec 256 :=
  outBlock alg kw icb mem₀ buf (8 * u + 2 * k + 1) ++ outBlock alg kw icb mem₀ buf (8 * u + 2 * k)

/-- Block `n` as GHASH absorbs it: the ciphertext, byte-reversed. -/
def hashBlock (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem) (buf : Addr)
    (n : Nat) : Quad32 :=
  reverseBytesQuad32 (if ENC then outBlock alg kw icb mem₀ buf n else inBlock mem₀ buf n)

/-- The passes GHASH trails the cipher by: one when encrypting, which hashes
the ciphertext it wrote on the previous pass. -/
def lag (ENC : Bool) : Nat := if ENC then 1 else 0

/-- What the main loop needs of its entry state `s₀`, the buffer's `len`
bytes at `buf`, and the original memory `mem₀`. The key schedule and the
GHASH powers lie outside the buffer. -/
structure LoopCtx (s₀ : S) (mem₀ : Mem) (buf : Addr) (len : Nat) (base : Addr) (alg : Algorithm)
    (kw : List (BitVec 32)) (h : Quad32) : Prop where
  len_lt : len < 2 ^ 64
  r10 : s₀.vg.gpr .r10 = BitVec.ofNat 64 (4 * nk alg)
  r11 : s₀.vg.gpr .r11 = roundAddr base (nr alg)
  keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s₀.vg.rd ++ s₀.vg.wr) (roundAddr base k) 16
  keyOff : ∀ k, 1 ≤ k → k < nr alg →
    ∃ o, roundAddr base k = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 16 ≤ 2 ^ 64
  keyAt : ∀ k, 1 ≤ k → k < nr alg → mem₀.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!
  keyFirst : ∀ i < 2, s₀.vg.lane .xmm9 i = (keyToRoundKeys alg kw)[0]!
  keyLast : ∀ i < 2, s₀.vg.lane .xmm10 i = (keyToRoundKeys alg kw)[nr alg]!
  mask : ∀ i < 2, s₀.vg.lane .xmm0 i = counterMask
  region : InRegions s₀.vg.wr buf len
  table : ∀ k < 4, InRegions (s₀.vg.rd ++ s₀.vg.wr) (s₀.vg.ea (m .r9 (bulkOffset k))) 32
  tableOff : ∀ k < 4,
    ∃ o, s₀.vg.ea (m .r9 (bulkOffset k)) = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 32 ≤ 2 ^ 64
  halves : ∀ i < 2, ∀ k < 4,
    let p := (mem₀.readW (s₀.vg.ea (m .r9 (bulkOffset k))) 256).extractLsb' (128 * i) 128
    (if k < 2 then
      if k = 0 then lo (s₀.vg.lane .xmm7 i) else hi (s₀.vg.lane .xmm7 i)
    else
      if k = 2 then lo (s₀.vg.lane .xmm8 i) else hi (s₀.vg.lane .xmm8 i)) = hi p ^^^ lo p
  powers : ∀ i < 2, ∀ k < 4,
    (mem₀.readW (s₀.vg.ea (m .r9 (bulkOffset k))) 256).extractLsb' (128 * i) 128 = pw h (8 - (2 * k + i))

/-- The state after `t` passes over the buffer: batches below `t` hold their
GCTR output, and GHASH has absorbed those below `t - lag ENC` from `c₀`. -/
structure Pass (ENC : Bool) (s₀ : S) (mem₀ : Mem) (buf : Addr) (len : Nat) (alg : Algorithm)
    (kw : List (BitVec 32)) (icb h c₀ : Quad32) (t : Nat) (s : S) : Prop where
  rdi : s.vg.gpr .rdi = buf + BitVec.ofNat 64 (128 * t)
  rsi : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (128 * (t - lag ENC))
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 (len - 128 * t)
  gpr : ∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → s.vg.gpr r = s₀.vg.gpr r
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = s₀.vg.wr
  mxcsr : s.vg.mxcsr = s₀.vg.mxcsr
  lo : s.lo = s₀.lo
  lanes : ∀ r ∈ [XReg.xmm0, .xmm7, .xmm8, .xmm9, .xmm10], ∀ i, s.vg.lane r i = s₀.vg.lane r i
  ctr : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb (8 * t + i)
  acc : toPoly (s.vg.lane .xmm1 0) = ghashPoly (toPoly h) (toPoly c₀)
    ((List.range (8 * (t - lag ENC))).map fun n => toPoly (hashBlock ENC alg kw icb mem₀ buf n))
  acc₁ : s.vg.lane .xmm1 1 = 0
  mem : s.vg.mem = writeBatches mem₀ buf (outPair alg kw icb mem₀ buf) t

/-! ## What a pass reads -/

section
variable {ENC : Bool} {s₀ : S} {mem₀ : Mem} {buf base : Addr} {len : Nat} {alg : Algorithm}
  {kw : List (BitVec 32)} {icb h c₀ : Quad32} {t : Nat} {s : S}

/-- The next batch's input pairs are still the original memory. -/
theorem Pass.input (hs : Pass ENC s₀ mem₀ buf len alg kw icb h c₀ t s) (hroom : 128 * (t + 1) ≤ len)
    (hlen : len < 2 ^ 64) (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 2) :
    pairLane s.vg .rdi (pairOffset k) i = inBlock mem₀ buf (8 * t + 2 * k + i) := by
  simp only [pairLane, pairOffset]
  rw [ea_pair _ _ _ _ _ hs.rdi, hs.mem, readW_writeBatches _ _ _ _ _ _ (by omega) (by decide) (by omega)]
  simp only [inBlock]
  rw [show (8 * t + 2 * k + i) / 2 = 4 * t + k by omega, show (8 * t + 2 * k + i) % 2 = i by omega,
    show 32 * (4 * t + k) = 128 * t + 32 * k by ring]

/-- The key powers lie outside the buffer, so the passes leave them. -/
theorem Pass.table (C : LoopCtx s₀ mem₀ buf len base alg kw h) (hs : Pass ENC s₀ mem₀ buf len alg kw icb h c₀ t s)
    (hroom : 128 * t ≤ len) (k : Nat) (hk : k < 4) (i : Nat) :
    pairLane s.vg .r9 (bulkOffset k) i =
      (mem₀.readW (s₀.vg.ea (m .r9 (bulkOffset k))) 256).extractLsb' (128 * i) 128 := by
  have e9 : s.vg.ea (m .r9 (bulkOffset k)) = s₀.vg.ea (m .r9 (bulkOffset k)) := by
    change s.vg.gpr .r9 + _ = s₀.vg.gpr .r9 + _; rw [hs.gpr .r9 (by decide) (by decide) (by decide)]
  obtain ⟨o, ho, hl, hb⟩ := C.tableOff k hk
  simp only [pairLane]
  rw [e9, hs.mem, ho, readW_writeBatches _ _ _ _ _ _ (by omega) (by decide) (by omega)]

/-- The batch GHASH reads next is the blocks it has yet to absorb. -/
theorem Pass.hashed (C : LoopCtx s₀ mem₀ buf len base alg kw h) (hs : Pass ENC s₀ mem₀ buf len alg kw icb h c₀ t s)
    (ht : lag ENC ≤ t) (hroom : 128 * (t - lag ENC + 1) ≤ len) :
    ∀ i < 2, ∀ k < 4, reverseBytesQuad32 (pairLane s.vg (ghashSrc ENC) (bulkOffset k) i) =
      hashBlock ENC alg kw icb mem₀ buf (8 * (t - lag ENC) + (2 * k + i)) := by
  have hlen := C.len_lt
  intro i hi k hk
  cases ENC with
  | false =>
    simp only [lag, Bool.false_eq_true, ite_false, Nat.sub_zero] at hroom ⊢
    simp only [ghashSrc, Bool.false_eq_true, ite_false, hashBlock]
    rw [show bulkOffset k = pairOffset k from rfl, hs.input hroom hlen k hk i hi, Nat.add_assoc]
  | true =>
    simp only [lag, ite_true] at ht hroom
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have hr : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (128 * u) := by rw [hs.rsi]; simp [lag]
    simp only [ghashSrc, ite_true, hashBlock, lag, Nat.add_sub_cancel, pairLane, bulkOffset]
    rw [ea_pair _ _ _ _ _ hr, hs.mem, readW_lastBatch _ _ _ _ _ hk (by omega), outPair, extract_pair _ _ _ hi]
    interval_cases i <;> rfl

/-- The GHASH batch and the key powers lie in readable memory. -/
theorem Pass.readable (C : LoopCtx s₀ mem₀ buf len base alg kw h)
    (hs : Pass ENC s₀ mem₀ buf len alg kw icb h c₀ t s) (ht : lag ENC ≤ t) (hroom : 128 * (t - lag ENC + 1) ≤ len) :
    ∀ k < 4, ∀ r ∈ [ghashSrc ENC, .r9], InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m r (bulkOffset k))) 32 := by
  intro k hk r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · cases ENC
    · simp only [lag, Bool.false_eq_true, ite_false, Nat.sub_zero] at hroom
      simp only [ghashSrc, Bool.false_eq_true, ite_false, bulkOffset]
      rw [ea_pair _ _ _ _ _ hs.rdi, hs.rd, hs.wr]
      exact inRegions_wr (inRegions_sub C.region (by omega))
    · simp only [lag, ite_true] at ht hroom
      have hr : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (128 * (t - 1)) := by rw [hs.rsi]; simp [lag]
      simp only [ghashSrc, ite_true, bulkOffset]
      rw [ea_pair _ _ _ _ _ hr, hs.rd, hs.wr]
      exact inRegions_wr (inRegions_sub C.region (by omega))
  · have e9 : s.vg.ea (m .r9 (bulkOffset k)) = s₀.vg.ea (m .r9 (bulkOffset k)) := by
      change s.vg.gpr .r9 + _ = s₀.vg.gpr .r9 + _; rw [hs.gpr .r9 (by decide) (by decide) (by decide)]
    rw [hs.rd, hs.wr, e9]
    exact C.table k hk

end

/-! ## The passes -/

theorem pass_step (ENC : Bool) (s₀ : S) (mem₀ : Mem) (buf base : Addr) (len : Nat) (alg : Algorithm)
    (kw : List (BitVec 32)) (icb h c₀ : Quad32) (C : LoopCtx s₀ mem₀ buf len base alg kw h)
    (t : Nat) (s : S) (hs : Pass ENC s₀ mem₀ buf len alg kw icb h c₀ t s) (ht : lag ENC ≤ t)
    (hroom : 128 * (t + 1) ≤ len) :
    ∃ out tr, Exec I (loopBody ENC) s tr out ∧ I.eval .a out = some (decide (128 * (t + 2) ≤ len)) ∧
      Pass ENC s₀ mem₀ buf len alg kw icb h c₀ (t + 1) out := by
  have hlen := C.len_lt
  have keep (r : Reg) (h₁ : r ≠ .rdi) (h₂ : r ≠ .rsi) (h₃ : r ≠ .rdx) := hs.gpr r h₁ h₂ h₃
  have l (r : XReg) (hr : r ∈ [XReg.xmm0, .xmm7, .xmm8, .xmm9, .xmm10]) (i : Nat) := hs.lanes r hr i
  have hroom' : 128 * (t - lag ENC + 1) ≤ len := by omega
  have tab := hs.table C (by omega)
  have hio : (if ENC then s.vg.gpr .rsi + 128#64 else s.vg.gpr .rsi) = s.vg.gpr .rdi := by
    rw [hs.rsi, hs.rdi]
    cases ENC
    · simp [lag]
    · simp only [lag, ite_true] at ht ⊢
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 128 * (t - 1) + 128 = 128 * t by omega]
  have hw (k : Nat) (hk : k < 4) : InRegions s.vg.wr (s.vg.ea (m .rdi (pairOffset k))) 32 := by
    rw [show pairOffset k = 32 * (k : Int) from rfl, ea_pair _ _ _ _ _ hs.rdi, hs.wr]
    exact inRegions_sub C.region (by omega)
  obtain ⟨out, tr, hx, di, si, dx, go, rd, wr, mx, lo, lanes, ctr, acc, acc₁, mem, cond⟩ :=
    loop_body ENC s base alg kw icb (8 * t) h (s.vg.lane .xmm1 0)
      (fun n => hashBlock ENC alg kw icb mem₀ buf (8 * (t - lag ENC) + n))
      (by rw [keep .r10 (by decide) (by decide) (by decide)]; exact C.r10)
      (by rw [keep .r11 (by decide) (by decide) (by decide)]; exact C.r11)
      (fun k h₁ h₂ => by rw [hs.rd, hs.wr]; exact C.keyRegion k h₁ h₂)
      (fun k h₁ h₂ => by
        obtain ⟨o, ho, hl, hb⟩ := C.keyOff k h₁ h₂
        rw [hs.mem, ho, readW_writeBatches _ _ _ _ _ _ (by omega) (by decide) (by omega), ← ho]
        exact C.keyAt k h₁ h₂)
      (fun i hi => by rw [l .xmm9 (by decide)]; exact C.keyFirst i hi)
      (fun i hi => by rw [l .xmm10 (by decide)]; exact C.keyLast i hi)
      (fun i hi => by rw [l .xmm0 (by decide)]; exact C.mask i hi)
      hs.ctr hio hw (hs.readable C ht hroom')
      (fun i hi k hk => by
        simp only [tab k hk i, l .xmm7 (by decide) i, l .xmm8 (by decide) i]; exact C.halves i hi k hk)
      rfl hs.acc₁ (hs.hashed C ht hroom')
      (fun i hi k hk => by rw [tab k hk i]; exact C.powers i hi k hk)
  refine ⟨out, tr, hx, ?_, ⟨?_, ?_, ?_, fun r h₁ h₂ h₃ => by rw [go r h₁ h₂ h₃, keep r h₁ h₂ h₃],
    rd.trans hs.rd, wr.trans hs.wr, mx.trans hs.mxcsr, lo.trans hs.lo,
    fun r hr i => by rw [lanes r hr i, l r hr i], ?_, ?_, acc₁, ?_⟩⟩
  · rw [cond, hs.rdx]
    have e : (BitVec.ofNat 64 (len - 128 * t) - 128#64).toNat = len - 128 * t - 128 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [e]
    simp only [Option.some.injEq, decide_eq_decide]
    omega
  · rw [di, hs.rdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 128 * t + 128 = 128 * (t + 1) by ring]
  · rw [si, hs.rsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
      show 128 * (t - lag ENC) + 128 = 128 * (t + 1 - lag ENC) by omega]
  · rw [dx, hs.rdx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [ctr i hi, show 8 * t + 8 + i = 8 * (t + 1) + i by ring]
  · rw [acc, hs.acc, ← ghashPoly_append, show 8 * (t + 1 - lag ENC) = 8 * (t - lag ENC) + 8 by omega,
      List.range_add, List.map_append, List.map_map]
    rfl
  · rw [mem, hs.mem]
    simp only [writeBatches]
    apply List.foldl_ext
    intro mm k hk
    have hk4 := List.mem_range.mp hk
    have hp : ctPair alg kw icb (8 * t) s.vg k = outPair alg kw icb mem₀ buf t k := by
      simp only [ctPair, outPair, outBlock, hs.input hroom hlen k hk4 1 (by decide),
        hs.input hroom hlen k hk4 0 (by decide), Nat.add_zero]
    rw [show s.vg.ea (m .rdi (pairOffset k)) = buf + BitVec.ofNat 64 (128 * t + 32 * k) from
      ea_pair _ _ _ _ _ hs.rdi, hp]

/-- The main loop of either kernel runs until fewer than 128 bytes remain
past its last pass. -/
theorem passes (ENC : Bool) (s₀ : S) (mem₀ : Mem) (buf base : Addr) (len : Nat) (alg : Algorithm)
    (kw : List (BitVec 32)) (icb h c₀ : Quad32) (C : LoopCtx s₀ mem₀ buf len base alg kw h)
    (t : Nat) (s : S) (hs : Pass ENC s₀ mem₀ buf len alg kw icb h c₀ t s) (ht : lag ENC ≤ t)
    (hroom : 128 * (t + 1) ≤ len) :
    ∃ out tr, Exec I (.loop (loopBody ENC) .a) s tr out ∧
      Pass ENC s₀ mem₀ buf len alg kw icb h c₀ (len / 128) out := by
  obtain ⟨out, tr, hx, hI⟩ := loop_run (body := loopBody ENC) (c := .a)
    (fun u st => Pass ENC s₀ mem₀ buf len alg kw icb h c₀ u st ∧ lag ENC ≤ u)
    (fun u => 128 * (u + 1) ≤ len) (fun u => decide (128 * (u + 2) ≤ len))
    (fun u st hI hR => by
      obtain ⟨out, tr, hx, hc, hp⟩ := pass_step ENC s₀ mem₀ buf base len alg kw icb h c₀ C u st hI.1 hI.2 hR
      exact ⟨out, tr, hx, hc, hp, by omega⟩)
    (len / 128 - t - 1) t s ⟨hs, ht⟩
    (fun i hi => by omega)
    (fun i hi => by simp only [decide_eq_true_eq]; omega)
    (by simp only [decide_eq_false_iff_not, not_le]; omega)
  rw [show t + (len / 128 - t - 1) + 1 = len / 128 by omega] at hI
  exact ⟨out, tr, hx, hI.1⟩

/-- info: 'rind.x86_64.aesgcmavx2asm.passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.passes

/-! ## The encrypting kernel's first batch -/

theorem load_halves (s : S) (h7 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 128)) 32)
    (h8 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 160)) 32) :
    ∃ out tr, execBlock I (EncUpdate.begin_1.take 2) s = some (out, tr) ∧ Keeps s out ∧
      out.vg.mem = s.vg.mem ∧ (∀ r ∉ [XReg.xmm7, .xmm8], ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ i < 2, out.vg.lane .xmm7 i = pairLane s.vg .r9 128 i ∧ out.vg.lane .xmm8 i = pairLane s.vg .r9 160 i := by
  have l7 : s.vg.load256 (s.vg.ea (m .r9 128)) = some (s.vg.mem.readW (s.vg.ea (m .r9 128)) 256) := by
    simp [State.load256, h7]
  have l8 : s.vg.load256 (s.vg.ea (m .r9 160)) = some (s.vg.mem.readW (s.vg.ea (m .r9 160)) 256) := by
    simp [State.load256, h8]
  have step (g : G) (r : XReg) (x y : Quad32) (a : Addr) : (g.setV .l256 r x y).load256 a = g.load256 a := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  pick_goal 3
  · run_block [EncUpdate.begin_1, List.take_succ_cons, List.take_zero, setV_ea, step, l7, l8]
    rfl
  · refine ⟨by keeps, by simp only [setV_mem], ?_, ?_⟩
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h₇, h₈⟩ := hr
      lanes
    · intro i hi
      interval_cases i <;> refine ⟨?_, ?_⟩ <;> lanes <;> simp only [pairLane, Nat.reduceMul]

theorem lea_rax (s : S) :
    ∃ out, execBlock I [.lea .rax (m .rcx 16)] s = some (out, []) ∧
      out.vg.gpr .rax = s.vg.gpr .rcx + 16#64 ∧ (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      (∀ r i, out.vg.lane r i = s.vg.lane r i) ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [m, State.ea, show BitVec.ofInt 64 16 = 16#64 from rfl, reduceCtorEq, ite_false]
    rfl
  · refine ⟨by simp only [gpr_setReg, ite_true], fun r h => by simp only [gpr_setReg, h, ite_false],
      rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩

theorem eval_below (out : S) (x : BitVec 64) (hc : out.vg.cf = some (decide (x.toNat < 127)))
    (hz : out.vg.zf = some (x == 127#64)) : I.eval .be out = some (decide (x.toNat ≤ 127)) := by
  have e : (x == 127#64) = decide (x.toNat = 127) := by
    by_cases h : x = 127#64
    · subst h; rfl
    · have : x.toNat ≠ 127 := fun h' => h (BitVec.eq_of_toNat_eq h')
      simp [h, this]
  simp only [Rind.X86_64.eval, hc, hz, e, Option.bind_some, Option.map_some, Option.some.injEq]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> intro <;> omega

/-- The encrypting kernel's first batch after its entry block: it ciphers
the buffer's first 128 bytes in place, which is the first pass's state,
GHASH not yet begun, and compares what remains with 128. -/
theorem first_batch (s : S) (buf base : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (icb h : Quad32)
    (hrdi : s.vg.gpr .rdi = buf) (hrsi : s.vg.gpr .rsi = buf) (hrdx : s.vg.gpr .rdx = BitVec.ofNat 64 len)
    (hlen : 128 ≤ len) (hlt : len < 2 ^ 64)
    (hrcx : s.vg.gpr .rcx = base) (hr11 : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!)
    (keyFirst : ∀ i < 2, s.vg.lane .xmm9 i = (keyToRoundKeys alg kw)[0]!)
    (keyLast : ∀ i < 2, s.vg.lane .xmm10 i = (keyToRoundKeys alg kw)[nr alg]!)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask)
    (hctr : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb i)
    (hacc₁ : s.vg.lane .xmm1 1 = 0)
    (region : InRegions s.vg.wr buf len)
    (h7 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 128)) 32)
    (h8 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 160)) 32) :
    ∃ a b out t₁ t₂ t₃, Exec I (.block EncUpdate.begin_1) s t₁ a ∧
      Exec I (.loop (.block EncUpdate.vaesencLoopFirst4Vecs) (.vg .ne)) a t₂ b ∧
      Exec I (.block EncUpdate.vaesencLoopFirst4Vecs_1) b t₃ out ∧
      Pass true out s.vg.mem buf len alg kw icb h (s.vg.lane .xmm1 0) 1 out ∧
      out.vg.gpr .rax = roundAddr base (nr alg) ∧
      (∀ r, r ≠ .rdi → r ≠ .rdx → r ≠ .rax → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      (∀ r ∈ [XReg.xmm0, .xmm9, .xmm10], ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      (∀ i < 2, out.vg.lane .xmm7 i = pairLane s.vg .r9 128 i ∧ out.vg.lane .xmm8 i = pairLane s.vg .r9 160 i) ∧
      I.eval .be out = some (decide (len < 256)) := by
  obtain ⟨a₁, t₁, h₁, k₁, m₁, f₁, l₁⟩ := load_halves s h7 h8
  obtain ⟨a₂, h₂, k₂, m₂, f₂, c₂, r₂⟩ := bulk_counter_batch a₁ icb 0 (keyToRoundKeys alg kw)[0]!
    (fun i hi => by rw [f₁ _ (by decide)]; exact hm i hi) (fun i hi => by rw [f₁ _ (by decide), Nat.zero_add]; exact hctr i hi)
    (fun i hi => by rw [f₁ _ (by decide)]; exact keyFirst i hi)
  obtain ⟨a, h₃, ax, ga, ma, rda, wra, la, mxa, loa⟩ := lea_rax a₂
  have hbegin : execBlock I EncUpdate.begin_1 s = some (a, t₁ ++ ([.addr 0] ++ [])) :=
    execBlock_app h₁ (execBlock_app h₂ h₃)
  have k12 := k₁.trans k₂
  have ma2 : a.vg.mem = s.vg.mem := ma.trans (m₂.trans m₁)
  have gpa (r : Reg) (hr : r ≠ .rax) : a.vg.gpr r = s.vg.gpr r := by rw [ga r hr, k12.gpr]
  have rda2 : a.vg.rd ++ a.vg.wr = s.vg.rd ++ s.vg.wr := by rw [rda, wra, k12.rd, k12.wr]
  obtain ⟨b, hb, bx, gb, mb, rdb, wrb, mxb, lob, ob, lb⟩ := round_loop true a base alg (keyToRoundKeys alg kw)
    (by rw [ax, k12.gpr, hrcx]; rfl) (by rw [gpa .r11 (by decide)]; exact hr11)
    (fun k h₁ h₂ => by rw [rda2]; exact keyRegion k h₁ h₂) (fun k h₁ h₂ => by rw [ma2]; exact keyAt k h₁ h₂)
  rw [first_round_body] at hb
  have gpb (r : Reg) (hr : r ≠ .rax) : b.vg.gpr r = s.vg.gpr r := by rw [gb r hr, gpa r hr]
  have mb2 : b.vg.mem = s.vg.mem := mb.trans ma2
  have eb (r : Reg) (hr : r ≠ .rax) (k : Nat) (hrr : s.vg.gpr r = buf) :
      b.vg.ea (m r (pairOffset k)) = buf + BitVec.ofNat 64 (0 + 32 * k) :=
    ea_pair _ _ _ _ _ (by rw [gpb r hr, hrr]; exact (BitVec.add_zero buf).symm)
  obtain ⟨c, hc, kc, fc, lc, mc⟩ := first_bulk_cipher b
    (fun k hk => by
      rw [rdb, wrb, rda2, eb .rdi (by decide) k hrdi]
      exact inRegions_wr (inRegions_sub region (by omega)))
    (fun k hk => by
      rw [wrb, wra, k12.wr, eb .rsi (by decide) k hrsi]
      exact inRegions_sub region (by omega))
  obtain ⟨out, ho, di, dx, go, mo, rdo, wro, xo, yo, mxo, loo, cfo, zfo⟩ := first_bulk_advance c
  have lo' (r : XReg) (i : Nat) : out.vg.lane r i = c.vg.lane r i := by simp only [State.lane, xo, yo]
  have yo' (r : XReg) : out.vg.ymm r = c.vg.ymm r := by simp only [State.ymm, xo, yo]
  have hrun : execBlock I EncUpdate.vaesencLoopFirst4Vecs_1 b = some (out, _ ++ []) := execBlock_app hc ho
  have keepB (r : XReg) (h₁ : r ∉ [XReg.xmm7, .xmm8]) (h₂ : r ∉ XReg.xmm2 :: XReg.xmm11 :: roundRegs true) (i : Nat) :
      b.vg.lane r i = s.vg.lane r i := by
    rw [ob r (by intro h; apply h₂; simp only [List.mem_cons] at h ⊢; tauto) i, la r i, f₂ r h₂ i, f₁ r h₁ i]
  have keepOut (r : XReg) (h₀ : r ∉ lastKeyRegs ++ roundRegs true) (h₁ : r ∉ [XReg.xmm7, .xmm8])
      (h₂ : r ∉ XReg.xmm2 :: XReg.xmm11 :: roundRegs true) (i : Nat) : out.vg.lane r i = s.vg.lane r i := by
    rw [lo', fc r h₀ i, keepB r h₁ h₂ i]
  have gpo (r : Reg) (h₁ : r ≠ .rdi) (h₂ : r ≠ .rdx) (h₃ : r ≠ .rax) : out.vg.gpr r = s.vg.gpr r := by
    rw [go r h₁ h₂, kc.gpr, gpb r h₃]
  have cdx : c.vg.gpr .rdx = BitVec.ofNat 64 len := by rw [kc.gpr, gpb .rdx (by decide), hrdx]
  rw [cdx] at dx cfo zfo
  have hdx : (BitVec.ofNat 64 len - 128#64).toNat = len - 128 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have input (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 2) :
      pairLane b.vg .rdi (pairOffset k) i = inBlock s.vg.mem buf (8 * 0 + 2 * k + i) := by
    simp only [pairLane]
    rw [eb .rdi (by decide) k hrdi, mb2]
    simp only [inBlock]
    rw [show (8 * 0 + 2 * k + i) / 2 = k by omega, show (8 * 0 + 2 * k + i) % 2 = i by omega, Nat.zero_add]
  have lane_out (k : Nat) (hk : k < 4) (i : Nat) (hi : i < 2) :
      out.vg.lane (roundRegs true)[k]! i = outBlock alg kw icb s.vg.mem buf (8 * 0 + 2 * k + i) := by
    have hreg : (roundRegs true)[k]! ∈ roundRegs true := by interval_cases k <;> decide
    rw [lo', lc k hk i hi, lb _ hreg i hi, la _ i, r₂ k hk i hi, ob .xmm10 (by decide) i, la .xmm10 i,
      f₂ .xmm10 (by decide) i, f₁ .xmm10 (by decide) i, keyLast i hi, input k hk i hi, outBlock,
      aesEncrypt, evalCipher, shiftRows_subBytes]
  refine ⟨a, b, out, _, _, _, Exec.block hbegin, hb, Exec.block hrun, ⟨?_, ?_, ?_, fun _ _ _ _ => rfl, rfl, rfl,
    rfl, rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩, ?_, gpo, rdo.trans (kc.rd.trans (rdb.trans (rda.trans k12.rd))),
    wro.trans (kc.wr.trans (wrb.trans (wra.trans k12.wr))),
    mxo.trans (kc.mxcsr.trans (by rw [mxb, mxa, k12.mxcsr])),
    loo.trans (kc.lo.trans (by rw [lob, loa, k12.lo])), ?_, ?_, ?_⟩
  · rw [di, kc.gpr, gpb .rdi (by decide), hrdi]
  · rw [go .rsi (by decide) (by decide), kc.gpr, gpb .rsi (by decide), hrsi]; simp [lag]
  · rw [dx]; apply BitVec.eq_of_toNat_eq; rw [hdx, BitVec.toNat_ofNat]; omega
  · intro i hi
    rw [lo', fc _ (by decide) i, ob _ (by decide) i, la _ i, c₂ i hi]
  · simp only [lag, ite_true, Nat.sub_self, Nat.mul_zero, List.range_zero, List.map_nil, ghashPoly_nil]
    rw [keepOut .xmm1 (by decide) (by decide) (by decide) 0]
  · rw [keepOut .xmm1 (by decide) (by decide) (by decide) 1]; exact hacc₁
  · rw [mo, mc, mb2]
    change _ = (List.range 4).foldl (fun mem k => mem.writeW (buf + BitVec.ofNat 64 (128 * 0 + 32 * k))
      (outPair alg kw icb s.vg.mem buf 0 k)) s.vg.mem
    apply List.foldl_ext
    intro mm k hk
    have hk4 := List.mem_range.mp hk
    have hp : c.vg.ymm (roundRegs true)[k]! = outPair alg kw icb s.vg.mem buf 0 k := by
      show c.vg.lane (roundRegs true)[k]! 1 ++ c.vg.lane (roundRegs true)[k]! 0 =
        outPair alg kw icb s.vg.mem buf 0 k
      rw [← lo' _ 1, ← lo' _ 0, lane_out k hk4 1 (by decide), lane_out k hk4 0 (by decide)]
      rfl
    rw [eb .rsi (by decide) k hrsi, hp, Nat.mul_zero]
  · rw [go .rax (by decide) (by decide), kc.gpr, bx]
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact keepOut _ (by decide) (by decide) (by decide) i
  · intro i hi
    refine ⟨?_, ?_⟩
    · rw [lo', fc _ (by decide) i, ob _ (by decide) i, la _ i, f₂ _ (by decide) i]; exact (l₁ i hi).1
    · rw [lo', fc _ (by decide) i, ob _ (by decide) i, la _ i, f₂ _ (by decide) i]; exact (l₁ i hi).2
  · rw [eval_below out _ cfo zfo, hdx]
    simp only [Option.some.injEq, decide_eq_decide]
    omega

end rind.x86_64.aesgcmavx2asm

/-- info: 'rind.x86_64.aesgcmavx2asm.first_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.first_batch
