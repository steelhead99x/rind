module
public import Rind.X86_64.AesGcmAvx2Main
public import Rind.X86_64.AesGcmAvx2Tail
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open Rind.X86_64.AesGcmAvx2

/-!
# The AVX2 kernels' remainder

After the bulk phase fewer than 128 bytes remain. Both kernels cipher four
blocks if at least four remain, then the last one to three, and reduce the
GHASH products they hold back.
-/

namespace rind.x86_64.aesgcmavx2asm

local notation "P" => Polynomial (ZMod 2)

/-! ## Memory as blocks -/

/-- The first `k` blocks at `buf` read as `f`. -/
def Blocks (mem : Mem) (buf : Addr) (f : Nat → Quad32) (k : Nat) : Prop :=
  ∀ n < k, mem.readW (buf + BitVec.ofNat 64 (16 * n)) 128 = f n

theorem inBlock_eq (mem : Mem) (buf : Addr) (n : Nat) :
    inBlock mem buf n = mem.readW (buf + BitVec.ofNat 64 (16 * n)) 128 := by
  rw [inBlock, readW256_lane _ _ _ (Nat.mod_lt _ (by decide)), BitVec.add_assoc, BitVec.ofNat_add_ofNat,
    show 32 * (n / 2) + 16 * (n % 2) = 16 * n by omega]

/-- Either half of a pair written as one 256-bit store. -/
theorem readW_pair (mem : Mem) (a : Addr) (x y : Quad32) (i : Nat) (hi : i < 2) :
    (mem.writeW a (x ++ y)).readW (a + BitVec.ofNat 64 (16 * i)) 128 = if i = 0 then y else x := by
  rw [← readW256_lane _ _ _ hi, Mem.readW_writeW_self _ _ 32 (x ++ y) (by decide), extract_pair _ _ _ hi]

theorem Blocks.pair {mem : Mem} {buf : Addr} {f : Nat → Quad32} {k : Nat} (hb : Blocks mem buf f k)
    (hk : 16 * (k + 2) ≤ 2 ^ 64) :
    Blocks (mem.writeW (buf + BitVec.ofNat 64 (16 * k)) (f (k + 1) ++ f k)) buf f (k + 2) := by
  intro n hn
  by_cases h : n < k
  · rw [readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega)]
    exact hb n h
  · rw [show 16 * n = 16 * k + 16 * (n - k) by omega, ← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc,
      readW_pair _ _ _ _ _ (by omega)]
    split
    · congr 1; omega
    · congr 1; omega

theorem Blocks.one {mem : Mem} {buf : Addr} {f : Nat → Quad32} {k : Nat} (hb : Blocks mem buf f k)
    (hk : 16 * (k + 1) ≤ 2 ^ 64) :
    Blocks (mem.writeW (buf + BitVec.ofNat 64 (16 * k)) (f k)) buf f (k + 1) := by
  intro n hn
  by_cases h : n < k
  · rw [readW_writeW_apart _ _ _ _ _ _ (by omega) (by decide) (by decide) (by omega) (by omega)]
    exact hb n h
  · rw [show n = k by omega]
    exact Mem.readW_writeW_self _ _ 16 (f k) (by decide)

theorem writeBatches_blocks (mem₀ : Mem) (buf : Addr) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32)
    (t : Nat) (ht : 128 * t ≤ 2 ^ 64) :
    Blocks (writeBatches mem₀ buf (outPair alg kw icb mem₀ buf) t) buf (outBlock alg kw icb mem₀ buf) (8 * t) := by
  induction t with
  | zero => intro n hn; omega
  | succ t ih =>
    simp only [writeBatches, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil, outPair]
    have b0 := (ih (by omega)).pair (k := 8 * t) (by omega)
    rw [show 16 * (8 * t) = 128 * t + 32 * 0 by ring] at b0
    have b1 := b0.pair (k := 8 * t + 2) (by omega)
    rw [show 16 * (8 * t + 2) = 128 * t + 32 * 1 by ring] at b1
    have b2 := b1.pair (k := 8 * t + 2 + 2) (by omega)
    rw [show 16 * (8 * t + 2 + 2) = 128 * t + 32 * 2 by ring] at b2
    have b3 := b2.pair (k := 8 * t + 2 + 2 + 2) (by omega)
    rw [show 16 * (8 * t + 2 + 2 + 2) = 128 * t + 32 * 3 by ring,
      show 8 * t + 2 + 2 + 2 + 2 = 8 * (t + 1) by ring] at b3
    simpa only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, show 2 * 2 = 4 from rfl, show 2 * 3 = 6 from rfl,
      Nat.add_assoc, Nat.reduceAdd] using b3

/-- Memory outside the buffer is the original. -/
abbrev InBuf (mem₀ : Mem) (buf : Addr) (len : Nat) (mem : Mem) : Prop := VG.Frame [⟨buf, len⟩] mem₀ mem

theorem InBuf.writeW {mem₀ mem : Mem} {buf : Addr} {len : Nat} (hf : InBuf mem₀ buf len mem) (o : Nat) {w : Nat}
    (v : BitVec w) (ho : o + w / 8 ≤ len) (hlen : len < 2 ^ 64) :
    InBuf mem₀ buf len (mem.writeW (buf + BitVec.ofNat 64 o) v) :=
  VG.Frame.writeW hf (List.mem_singleton_self _) v (by
    unfold Region.Contains
    rw [Mem.sub_ofNat_toNat buf (by omega)]
    omega)

theorem writeBatches_inBuf (mem₀ : Mem) (buf : Addr) (len : Nat) (f : Nat → Nat → BitVec 256) (t : Nat)
    (ht : 128 * t ≤ len) (hlen : len < 2 ^ 64) : InBuf mem₀ buf len (writeBatches mem₀ buf f t) := by
  induction t with
  | zero => exact VG.Frame.refl _ _
  | succ t ih =>
    simp only [writeBatches, show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl_cons, List.foldl_nil]
    exact ((((ih (by omega)).writeW _ _ (by omega) hlen).writeW _ _ (by omega) hlen).writeW _ _ (by omega)
      hlen).writeW _ _ (by omega) hlen

/-! ## Splitting blocks -/

theorem execBlock_split {A B : List Ins} {s out : S} {t : List Leak} (h : execBlock I (A ++ B) s = some (out, t)) :
    ∃ mid t₁ t₂, execBlock I A s = some (mid, t₁) ∧ execBlock I B mid = some (out, t₂) := by
  rw [execBlock_append] at h
  cases ha : execBlock I A s with
  | none => rw [ha] at h; exact absurd h (by simp)
  | some p =>
    rw [ha] at h
    cases hb : execBlock I B p.1 with
    | none => rw [Option.bind_some, hb] at h; exact absurd h (by simp)
    | some q =>
      rw [Option.bind_some, hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      refine ⟨p.1, p.2, q.2, rfl, ?_⟩
      rw [hb, ← h.1]

/-! ## Small blocks -/

theorem pairLane_at (g : G) (r : Reg) (a : Addr) (d : Int) (e : Nat) (hd : d = e) (i : Nat) (hi : i < 2)
    (h : g.gpr r = a) : pairLane g r d i = g.mem.readW (a + BitVec.ofNat 64 (e + 16 * i)) 128 := by
  rw [pairLane, readW256_lane _ _ _ hi]
  change g.mem.readW (g.gpr r + BitVec.ofInt 64 d + _) 128 = _
  rw [h, hd, BitVec.ofInt_natCast, BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem ea_at (g : G) (r : Reg) (a : Addr) (d : Int) (e : Nat) (hd : d = e) (h : g.gpr r = a) :
    g.ea (m r d) = a + BitVec.ofNat 64 e := by
  change g.gpr r + BitVec.ofInt 64 d = _
  rw [h, hd, BitVec.ofInt_natCast]

/-- `test rdx, rdx`: whether nothing remains. -/
theorem done_run (s : S) :
    ∃ out, execBlock I EncUpdate.cryptLoop4xDone s = some (out, []) ∧ out.vg.gpr = s.vg.gpr ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.lo = s.lo ∧ (∀ r i, out.vg.lane r i = s.vg.lane r i) ∧
      I.eval (.vg .e) out = some (s.vg.gpr .rdx == 0#64) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.cryptLoop4xDone, execAlu, readSrc, Option.bind_some]
    rfl
  · refine ⟨by simp only [gpr_arithFlags], rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_⟩
    simp only [Rind.X86_64.eval, VG.X86_64.eval, arithFlags, State.setFlags, BitVec.and_self]
    rfl

/-- Clearing the accumulator between the four-block tail and the last blocks. -/
theorem clear_run (s : S) :
    ∃ out, execBlock I EncUpdate.vaesencLoopTail1_2 s = some (out, []) ∧ Keeps s out ∧
      out.vg.mem = s.vg.mem ∧ out.vg.zf = s.vg.zf ∧
      (∀ r ≠ .xmm1, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧ ∀ i < 2, out.vg.lane .xmm1 i = 0 := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopTail1_2, v]
    rfl
  · refine ⟨by keeps, by simp only [vexec_mem], rfl, fun r hr i => by lanes, ?_⟩
    intro i hi
    interval_cases i <;> lanes [BitVec.xor_self, show (0#128 : BitVec 128) = 0 from rfl]

/-- `cmp rdx, 32` after the last blocks' rounds. -/
theorem cmp32_run (s : S) :
    ∃ out, execBlock I (EncUpdate.vaesencLoopTail2_1.drop 2) s = some (out, []) ∧ out.vg.gpr = s.vg.gpr ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.lo = s.lo ∧ (∀ r i, out.vg.lane r i = s.vg.lane r i) ∧
      out.vg.cf = some (decide ((s.vg.gpr .rdx).toNat < 32)) ∧ out.vg.zf = some (s.vg.gpr .rdx == 32) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.vaesencLoopTail2_1, List.drop_succ_cons, List.drop_zero, execAlu, readSrc,
      Option.bind_some]
    rfl
  · refine ⟨by simp only [gpr_arithFlags], rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, ?_⟩
    · simp only [arithFlags, State.setFlags]
      rfl
    · exact congrArg some (cmp_eq _ _)

theorem sep_shift (p q : Addr) (i j : Nat) (hi : i ≤ 32) (hj : j ≤ 32)
    (h : 64 ≤ (q - p).toNat ∧ 64 ≤ (p - q).toNat) :
    32 ≤ (q + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 j)).toNat ∧
      32 ≤ (p + BitVec.ofNat 64 j - (q + BitVec.ofNat 64 i)).toNat := by
  bv_omega

/-! ## Four blocks -/

/-- The four-block tail block of either kernel. -/
def tail1 (ENC : Bool) : List Ins :=
  if ENC then EncUpdate.vaesencLoopTail1_1 else DecUpdate.vaesencLoopTail1_1

/-- Four blocks of the remainder, then clearing the accumulator the products
absorbed if more remain. -/
def fourTail (ENC : Bool) : Prog I :=
  seqs [.block EncUpdate.cryptLoop4xDone_2, .loop (.block EncUpdate.vaesencLoopTail1) (.vg .ne),
    .block (tail1 ENC), .ite (.vg .e) (.block []) (.block EncUpdate.vaesencLoopTail1_2)]

/-- The rounds of either remainder part, for both counter pairs from `j`. -/
theorem rest_cipher (s : S) (base : Addr) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat)
    (hrax : s.vg.gpr .rax = s.vg.gpr .rcx + 16#64) (hrcx : s.vg.gpr .rcx = base)
    (hr11 : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!)
    (keyLast : ∀ i < 2, s.vg.lane .xmm10 i = (keyToRoundKeys alg kw)[nr alg]!)
    (hin : ∀ i < 2, s.vg.lane .xmm12 i = reverseBytesQuad32 (inc32 icb (j + i)) ^^^ (keyToRoundKeys alg kw)[0]! ∧
      s.vg.lane .xmm13 i = reverseBytesQuad32 (inc32 icb (j + 2 + i)) ^^^ (keyToRoundKeys alg kw)[0]!) :
    ∃ mid out tr, Exec I (.loop (.block (roundBody false)) (.vg .ne)) s tr mid ∧
      execBlock I (EncUpdate.vaesencLoopTail2_1.take 2) mid = some (out, []) ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      (∀ r ∉ .xmm2 :: roundRegs false, ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      ∀ i < 2, out.vg.lane .xmm12 i = aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + i))) ∧
        out.vg.lane .xmm13 i = aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + 2 + i))) := by
  obtain ⟨mid, out, tr, hl, hf, -, g, mm, rd, wr, mx, lo, keep, lanes⟩ :=
    tail_cipher s base alg (keyToRoundKeys alg kw)
      (fun r i => if r = .xmm12 then reverseBytesQuad32 (inc32 icb (j + i))
        else reverseBytesQuad32 (inc32 icb (j + 2 + i)))
      (by rw [hrax, hrcx]; rfl) hr11 keyRegion keyAt
      (fun r hr i hi => by
        simp only [roundRegs, Bool.false_eq_true, ite_false, List.append_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hr
        rcases hr with rfl | rfl
        · rw [ite_eq_left rfl]; exact (hin i hi).1
        · rw [ite_eq_right (by decide)]; exact (hin i hi).2)
      keyLast
  refine ⟨mid, out, tr, hl, hf, g, mm, rd, wr, mx, lo, keep, fun i hi => ⟨?_, ?_⟩⟩
  · rw [lanes .xmm12 (by decide) i hi, ite_eq_left rfl]; rfl
  · rw [lanes .xmm13 (by decide) i hi, ite_eq_right (by decide)]; rfl

set_option maxHeartbeats 800000 in
/-- At least four blocks remain: the four-block tail ciphers them in place
and holds back their GHASH products, with the accumulator folded into the
first, at the powers for the `n` blocks that remain. -/
theorem four_run (ENC : Bool) (s : S) (p q base : Addr) (n u : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (icb h : Quad32) (x : Nat → Quad32) (hn : 4 ≤ n ∧ n < 8)
    (hrdi : s.vg.gpr .rdi = p) (hrsi : s.vg.gpr .rsi = p) (hrdx : s.vg.gpr .rdx = BitVec.ofNat 64 (16 * n))
    (hr8 : s.vg.gpr .r8 = q) (hrcx : s.vg.gpr .rcx = base) (hr11 : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!)
    (keyFirst : ∀ i < 2, s.vg.lane .xmm9 i = (keyToRoundKeys alg kw)[0]!)
    (keyLast : ∀ i < 2, s.vg.lane .xmm10 i = (keyToRoundKeys alg kw)[nr alg]!)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask)
    (hctr : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb (u + i))
    (hacc₁ : s.vg.lane .xmm1 1 = 0)
    (hw : InRegions s.vg.wr p 64) (hp : InRegions (s.vg.rd ++ s.vg.wr) q 64)
    (hsep : 64 ≤ (q - p).toNat ∧ 64 ≤ (p - q).toNat)
    (hx : ∀ j < 4, s.vg.mem.readW (p + BitVec.ofNat 64 (16 * j)) 128 = x j)
    (hpw : ∀ j < 4, s.vg.mem.readW (q + BitVec.ofNat 64 (16 * j)) 128 = pw h (n - j)) :
    let y := fun j => aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (u + j))) ^^^ x j
    let z := fun j => reverseBytesQuad32 (if ENC then y j else x j)
    ∃ out tr, Exec I (fourTail ENC) s tr out ∧
      out.vg.gpr .rdi = p + 64#64 ∧ out.vg.gpr .rsi = p + 64#64 ∧
      out.vg.gpr .rdx = BitVec.ofNat 64 (16 * (n - 4)) ∧ out.vg.gpr .r8 = q + 64#64 ∧
      (∀ r, r ∉ [Reg.rdi, .rsi, .rdx, .r8, .rax] → out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      out.vg.mem = (s.vg.mem.writeW p (y 1 ++ y 0)).writeW (p + 32#64) (y 3 ++ y 2) ∧
      (∀ r ∈ [XReg.xmm0, .xmm9, .xmm10], ∀ i, out.vg.lane r i = s.vg.lane r i) ∧
      (∀ i < 2, out.vg.lane .xmm11 i = inc32 icb (u + 4 + i)) ∧
      I.eval (.vg .e) out = some (decide (n = 4)) ∧
      out.vg.lane .xmm1 1 = 0 ∧ (n ≠ 4 → out.vg.lane .xmm1 0 = 0) ∧
      pendingTail out.vg =
        mulModel (z 0 ^^^ s.vg.lane .xmm1 0) (pw h n) ^^^ mulModel (z 1) (pw h (n - 1)) ^^^
        mulModel (z 2) (pw h (n - 2)) ^^^ mulModel (z 3) (pw h (n - 3)) := by
  intro y z
  obtain ⟨b, tb, xb, bax, bg, bm, brd, bwr, bmx, blo, -, -, bl, b11, b12⟩ :=
    tail_counter_batch true s icb u (keyToRoundKeys alg kw)[0]! hm hctr keyFirst
  obtain ⟨mid, c, tc, xloop, xfin, cg, cm, crd, cwr, cmx, clo, cl, cc⟩ :=
    rest_cipher b base alg kw icb u (by rw [bax, bg .rcx (by decide)])
      (by rw [bg .rcx (by decide), hrcx]) (by rw [bg .r11 (by decide), hr11])
      (fun k h₁ h₂ => by rw [brd, bwr]; exact keyRegion k h₁ h₂)
      (fun k h₁ h₂ => by rw [bm]; exact keyAt k h₁ h₂)
      (fun i hi => by rw [bl .xmm10 (by decide)]; exact keyLast i hi) b12
  have gc (r : Reg) (hr : r ≠ .rax) : c.vg.gpr r = s.vg.gpr r := by rw [cg r hr, bg r hr]
  have mc : c.vg.mem = s.vg.mem := cm.trans bm
  have rdc : c.vg.rd ++ c.vg.wr = s.vg.rd ++ s.vg.wr := by rw [crd, cwr, brd, bwr]
  have wrc : c.vg.wr = s.vg.wr := by rw [cwr, bwr]
  have lc (r : XReg) (h₁ : r ∉ XReg.xmm2 :: roundRegs false) (h₂ : r ∉ [XReg.xmm11, .xmm12, .xmm13]) (i : Nat) :
      c.vg.lane r i = s.vg.lane r i := by rw [cl r h₁ i, bl r h₂ i]
  have eaRdi (e : Nat) : c.vg.ea (m .rdi (e : Int)) = p + BitVec.ofNat 64 e :=
    ea_at _ _ _ _ _ rfl (by rw [gc .rdi (by decide), hrdi])
  have eaRsi (e : Nat) : c.vg.ea (m .rsi (e : Int)) = p + BitVec.ofNat 64 e :=
    ea_at _ _ _ _ _ rfl (by rw [gc .rsi (by decide), hrsi])
  have eaR8 (e : Nat) : c.vg.ea (m .r8 (e : Int)) = q + BitVec.ofNat 64 e :=
    ea_at _ _ _ _ _ rfl (by rw [gc .r8 (by decide), hr8])
  obtain ⟨d, td, xd, d8, ddi, dsi, ddx, dg, dm, drd, dwr, dmx, dlo, dzf, dl, dp⟩ :=
    tail_four_blocks ENC c
      (by rw [rdc, show (0 : Int) = ((0 : Nat) : Int) from rfl, eaRdi]
          exact inRegions_wr (inRegions_sub hw (by omega)))
      (by rw [rdc, show (32 : Int) = ((32 : Nat) : Int) from rfl, eaRdi]
          exact inRegions_wr (inRegions_sub hw (by omega)))
      (by rw [wrc, show (0 : Int) = ((0 : Nat) : Int) from rfl, eaRsi]; exact inRegions_sub hw (by omega))
      (by rw [wrc, show (32 : Int) = ((32 : Nat) : Int) from rfl, eaRsi]; exact inRegions_sub hw (by omega))
      (by rw [rdc, show (0 : Int) = ((0 : Nat) : Int) from rfl, eaR8]; exact inRegions_sub hp (by omega))
      (by rw [rdc, show (32 : Int) = ((32 : Nat) : Int) from rfl, eaR8]; exact inRegions_sub hp (by omega))
      (fun i j hi hj => by
        rw [show 32 * (i : Int) = ((32 * i : Nat) : Int) by push_cast; ring,
          show 32 * (j : Int) = ((32 * j : Nat) : Int) by push_cast; ring, eaR8, eaRsi]
        exact sep_shift p q _ _ (by omega) (by omega) hsep)
      (fun i hi => by rw [lc .xmm0 (by decide) (by decide)]; exact hm i hi)
      (by rw [lc .xmm1 (by decide) (by decide)]; exact hacc₁)
  have hsplit : tail1 ENC = EncUpdate.vaesencLoopTail2_1.take 2 ++
      (if ENC then EncUpdate.vaesencLoopTail1_1 else DecUpdate.vaesencLoopTail1_1).drop 2 := by
    cases ENC <;> rfl
  have xC : execBlock I (tail1 ENC) mid = some (d, [] ++ td) := by rw [hsplit]; exact execBlock_app xfin xd
  have cdx : c.vg.gpr .rdx = BitVec.ofNat 64 (16 * n) := by rw [gc .rdx (by decide), hrdx]
  have zfd : I.eval (.vg .e) d = some (decide (n = 4)) := by
    change d.vg.zf = _
    rw [dzf, cdx]
    rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have d1 : d.vg.lane .xmm1 1 = 0 := by
    rw [dl .xmm1 (by decide), lc .xmm1 (by decide) (by decide)]; exact hacc₁
  obtain ⟨e, te, xe, ke, me, ze, le, e1, e0⟩ : ∃ e te,
      Exec I (.ite (.vg .e) (.block []) (.block EncUpdate.vaesencLoopTail1_2)) d te e ∧
      Keeps d e ∧ e.vg.mem = d.vg.mem ∧ e.vg.zf = d.vg.zf ∧ (∀ r ≠ .xmm1, ∀ i, e.vg.lane r i = d.vg.lane r i) ∧
      e.vg.lane .xmm1 1 = 0 ∧ (n ≠ 4 → e.vg.lane .xmm1 0 = 0) := by
    by_cases h4 : n = 4
    · exact ⟨d, _, Exec.iteT (by rw [zfd]; simp [h4]) (Exec.block rfl), ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
        fun _ _ _ => rfl, d1, fun h => absurd h4 h⟩
    · obtain ⟨e, xe, ke, me, ze, le, l1⟩ := clear_run d
      exact ⟨e, _, Exec.iteF (by rw [zfd]; simp [h4]) (Exec.block xe), ke, me, ze, le, l1 1 (by decide),
        fun _ => l1 0 (by decide)⟩
  have inp0 (i : Nat) (hi : i < 2) : pairLane c.vg .rdi 0 i = x i := by
    rw [pairLane_at c.vg .rdi p 0 0 rfl i hi (by rw [gc .rdi (by decide), hrdi]), mc, Nat.zero_add]
    exact hx i (by omega)
  have inp1 (i : Nat) (hi : i < 2) : pairLane c.vg .rdi 32 i = x (2 + i) := by
    rw [pairLane_at c.vg .rdi p 32 32 rfl i hi (by rw [gc .rdi (by decide), hrdi]), mc,
      show 32 + 16 * i = 16 * (2 + i) by ring]
    exact hx _ (by omega)
  have pw0 (i : Nat) (hi : i < 2) : pairLane c.vg .r8 0 i = pw h (n - i) := by
    rw [pairLane_at c.vg .r8 q 0 0 rfl i hi (by rw [gc .r8 (by decide), hr8]), mc, Nat.zero_add]
    exact hpw i (by omega)
  have pw1 (i : Nat) (hi : i < 2) : pairLane c.vg .r8 32 i = pw h (n - (2 + i)) := by
    rw [pairLane_at c.vg .r8 q 32 32 rfl i hi (by rw [gc .r8 (by decide), hr8]), mc,
      show 32 + 16 * i = 16 * (2 + i) by ring]
    exact hpw _ (by omega)
  have out0 (i : Nat) (hi : i < 2) : tailOutput true c.vg 0 i = y i := by
    simp only [tailOutput, tailInput, ite_true, inp0 i hi, (cc i hi).1, y]
  have out1 (i : Nat) (hi : i < 2) : tailOutput true c.vg 1 i = y (2 + i) := by
    simp only [tailOutput, tailInput, one_ne_zero, ite_false, ite_true, true_or, inp1 i hi, (cc i hi).2, y,
      Nat.add_assoc]
  have ct0 (i : Nat) (hi : i < 2) : tailCt true ENC c.vg 0 i = z i := by
    simp only [tailCt, z]
    cases ENC
    · simp only [Bool.false_eq_true, ite_false, tailInput, ite_true, inp0 i hi]
    · simp only [ite_true, out0 i hi]
  have ct1 (i : Nat) (hi : i < 2) : tailCt true ENC c.vg 1 i = z (2 + i) := by
    simp only [tailCt, z]
    cases ENC
    · simp only [Bool.false_eq_true, ite_false, tailInput, one_ne_zero, ite_true, inp1 i hi]
    · simp only [ite_true, out1 i hi]
  have eaRsi0 : c.vg.ea (m .rsi 0) = p := by simpa using eaRsi 0
  have eaRsi32 : c.vg.ea (m .rsi 32) = p + 32#64 := by simpa using eaRsi 32
  have hgd (r : Reg) (hr : r ∉ [Reg.rdi, .rsi, .rdx, .r8, .rax]) : d.vg.gpr r = s.vg.gpr r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [dg r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hr.2.2.2.1, hr.1, hr.2.1,
      hr.2.2.1⟩), gc r hr.2.2.2.2]
  refine ⟨e, _, Exec.seq (Exec.block xb) (Exec.seq xloop (Exec.seq (Exec.block xC) xe)),
    ?_, ?_, ?_, ?_, fun r hr => by rw [ke.gpr, hgd r hr], by rw [ke.rd, drd, crd, brd],
    by rw [ke.wr, dwr, cwr, bwr], by rw [ke.mxcsr, dmx, cmx, bmx], by rw [ke.lo, dlo, clo, blo], ?_, ?_, ?_,
    by change e.vg.zf = _; rw [ze]; exact zfd, e1, e0, ?_⟩
  · rw [ke.gpr, ddi, gc .rdi (by decide), hrdi]
  · rw [ke.gpr, dsi, gc .rsi (by decide), hrsi]
  · rw [ke.gpr, ddx, cdx]
    rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 by omega) with rfl | rfl | rfl | rfl <;> rfl
  · rw [ke.gpr, d8, gc .r8 (by decide), hr8]
  · rw [me, dm]
    simp only [tailMemory, ite_true, eaRsi0, eaRsi32, out0 0 (by decide), out0 1 (by decide),
      out1 0 (by decide), out1 1 (by decide), mc]
  · intro r hr i
    have hne : r ≠ .xmm1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide
    rw [le r hne i, dl r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto) i,
      lc r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide)]
  · intro i hi
    rw [le .xmm11 (by decide) i, dl .xmm11 (by decide) i, cl .xmm11 (by decide) i, b11 i hi]
    rfl
  · have p5 : pendingTail e.vg = pendingTail d.vg := by
      simp only [pendingTail, le .xmm5 (by decide), le .xmm6 (by decide), le .xmm7 (by decide)]
    rw [p5, dp, ct0 0 (by decide), ct0 1 (by decide), ct1 0 (by decide), ct1 1 (by decide), pw0 0 (by decide),
      pw0 1 (by decide), pw1 0 (by decide), pw1 1 (by decide), lc .xmm1 (by decide) (by decide), Nat.sub_zero]

/-! ## The last one to three blocks -/

/-- The direction-dependent three-block tail. -/
def xorThree (ENC : Bool) : List Ins := if ENC then EncUpdate.xorThreeBlocks else DecUpdate.xorThreeBlocks

/-- The last one to three blocks of the remainder, before the reduction. -/
def shortTail (ENC : Bool) : Prog I :=
  seqs [.block EncUpdate.lessthan64bytes, .loop (.block EncUpdate.vaesencLoopTail2) (.vg .ne),
    .block EncUpdate.vaesencLoopTail2_1,
    .ite (.vg .b) (.block (xorOneBlock ENC))
      (.ite (.vg .e) (.block (xorTwoBlocks ENC)) (.block (xorThree ENC))),
    .block EncUpdate.ghashMulOneVecUnreduced]

/-- Memory after the last `k` blocks `y` are stored at `p`. -/
def restMem (mem : Mem) (p : Addr) (y : Nat → Quad32) (k : Nat) : Mem :=
  if k = 1 then mem.writeW p (y 0)
  else if k = 2 then mem.writeW p (y 1 ++ y 0)
  else (mem.writeW p (y 1 ++ y 0)).writeW (p + 32#64) (y 2)

set_option maxHeartbeats 1600000 in
/-- One to three blocks remain: the kernel ciphers them in place and reduces
their GHASH with the products held back. -/
theorem short_run (ENC : Bool) (s : S) (p q base : Addr) (k u : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (icb h : Quad32) (x : Nat → Quad32) (hk : 1 ≤ k ∧ k ≤ 3)
    (hrdi : s.vg.gpr .rdi = p) (hrsi : s.vg.gpr .rsi = p) (hrdx : s.vg.gpr .rdx = BitVec.ofNat 64 (16 * k))
    (hr8 : s.vg.gpr .r8 = q) (hrcx : s.vg.gpr .rcx = base) (hr11 : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!)
    (keyFirst : ∀ i < 2, s.vg.lane .xmm9 i = (keyToRoundKeys alg kw)[0]!)
    (keyLast : ∀ i < 2, s.vg.lane .xmm10 i = (keyToRoundKeys alg kw)[nr alg]!)
    (hm : ∀ i < 2, s.vg.lane .xmm0 i = counterMask)
    (hctr : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb (u + i))
    (hacc₁ : s.vg.lane .xmm1 1 = 0)
    (hw : InRegions s.vg.wr p (16 * k)) (hp : InRegions (s.vg.rd ++ s.vg.wr) q (16 * k))
    (hsep : 64 ≤ (q - p).toNat ∧ 64 ≤ (p - q).toNat)
    (hx : ∀ j < k, s.vg.mem.readW (p + BitVec.ofNat 64 (16 * j)) 128 = x j)
    (hpw : ∀ j < k, s.vg.mem.readW (q + BitVec.ofNat 64 (16 * j)) 128 = pw h (k - j)) :
    let y := fun j => aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (u + j))) ^^^ x j
    let z := fun j => reverseBytesQuad32 (if ENC then y j else x j)
    ∃ mid tr out t, Exec I (shortTail ENC) s tr mid ∧ execBlock I EncUpdate.reduction mid = some (out, t) ∧
      (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      out.vg.mem = restMem s.vg.mem p y k ∧ out.vg.lane .xmm0 0 = s.vg.lane .xmm0 0 ∧
      toPoly (out.vg.lane .xmm1 0) = toPoly (pendingTail s.vg) +
        ghashPoly (toPoly h) (toPoly (s.vg.lane .xmm1 0)) ((List.range k).map fun j => toPoly (z j)) := by
  intro y z
  obtain ⟨b, tb, xb, bax, bg, bm, brd, bwr, bmx, blo, -, -, bl, -, b12⟩ :=
    tail_counter_batch false s icb u (keyToRoundKeys alg kw)[0]! hm hctr keyFirst
  obtain ⟨mid, c₁, tc, xloop, xfin, cg, cm, crd, cwr, cmx, clo, cl, cc⟩ :=
    rest_cipher b base alg kw icb u (by rw [bax, bg .rcx (by decide)])
      (by rw [bg .rcx (by decide), hrcx]) (by rw [bg .r11 (by decide), hr11])
      (fun k h₁ h₂ => by rw [brd, bwr]; exact keyRegion k h₁ h₂)
      (fun k h₁ h₂ => by rw [bm]; exact keyAt k h₁ h₂)
      (fun i hi => by rw [bl .xmm10 (by decide)]; exact keyLast i hi) b12
  obtain ⟨c, xcmp, cg', cm', crd', cwr', cmx', clo', cl', ccf, czf⟩ := cmp32_run c₁
  have xT : execBlock I EncUpdate.vaesencLoopTail2_1 mid = some (c, [] ++ []) := by
    rw [← List.take_append_drop 2 EncUpdate.vaesencLoopTail2_1]; exact execBlock_app xfin xcmp
  have gc (r : Reg) (hr : r ≠ .rax) : c.vg.gpr r = s.vg.gpr r := by rw [cg', cg r hr, bg r hr]
  have mc : c.vg.mem = s.vg.mem := by rw [cm', cm, bm]
  have rdc : c.vg.rd ++ c.vg.wr = s.vg.rd ++ s.vg.wr := by rw [crd', cwr', crd, cwr, brd, bwr]
  have wrc : c.vg.wr = s.vg.wr := by rw [cwr', cwr, bwr]
  have lc (r : XReg) (h₁ : r ∉ XReg.xmm2 :: roundRegs false) (h₂ : r ∉ [XReg.xmm11, .xmm12, .xmm13]) (i : Nat) :
      c.vg.lane r i = s.vg.lane r i := by rw [cl' r i, cl r h₁ i, bl r h₂ i]
  have pend : pendingTail c.vg = pendingTail s.vg := by
    simp only [pendingTail, lc .xmm5 (by decide) (by decide), lc .xmm6 (by decide) (by decide),
      lc .xmm7 (by decide) (by decide)]
  have acc : c.vg.lane .xmm1 0 = s.vg.lane .xmm1 0 := lc .xmm1 (by decide) (by decide) 0
  have mask (i : Nat) (hi : i < 2) : c.vg.lane .xmm0 i = counterMask := by
    rw [lc .xmm0 (by decide) (by decide)]; exact hm i hi
  have c12 (i : Nat) (hi : i < 2) : c.vg.lane .xmm12 i = aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (u + i))) :=
    by rw [cl' .xmm12 i]; exact (cc i hi).1
  have c13 : c.vg.lane .xmm13 0 = aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (u + 2))) :=
    by rw [cl' .xmm13 0]; exact (cc 0 (by decide)).2
  have cdx : c.vg.gpr .rdx = BitVec.ofNat 64 (16 * k) := by rw [gc .rdx (by decide), hrdx]
  have cdi : c.vg.gpr .rdi = p := by rw [gc .rdi (by decide), hrdi]
  have csi : c.vg.gpr .rsi = p := by rw [gc .rsi (by decide), hrsi]
  have c8 : c.vg.gpr .r8 = q := by rw [gc .r8 (by decide), hr8]
  have frame (out : S) (ko : Keeps c out) : (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo :=
    ⟨fun r hr => by rw [ko.gpr, gc r hr], by rw [ko.rd, crd', crd, brd], by rw [ko.wr, cwr', cwr, bwr],
      by rw [ko.mxcsr, cmx', cmx, bmx], by rw [ko.lo, clo', clo, blo]⟩
  have run {tX tG : List Leak} {m₀ m₁ : S} (hX : Exec I (.ite (.vg .b) (.block (xorOneBlock ENC))
      (.ite (.vg .e) (.block (xorTwoBlocks ENC)) (.block (xorThree ENC)))) c tX m₀)
      (hG : execBlock I EncUpdate.ghashMulOneVecUnreduced m₀ = some (m₁, tG)) :
      Exec I (shortTail ENC) s (tb ++ (tc ++ (([] ++ []) ++ (tX ++ tG)))) m₁ :=
    Exec.seq (Exec.block xb) (Exec.seq xloop (Exec.seq (Exec.block xT) (Exec.seq hX (Exec.block hG))))
  have cdx₁ : c₁.vg.gpr .rdx = BitVec.ofNat 64 (16 * k) := by
    rw [cg .rdx (by decide), bg .rdx (by decide), hrdx]
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · have input : c.vg.mem.readW (c.vg.gpr .rdi) 128 = x 0 := by
      rw [cdi, mc]; simpa using hx 0 (by decide)
    obtain ⟨out, tr, xo, ko, mo, mko, ho⟩ := last_one_block ENC c h
      (by rw [rdc, cdi]; exact inRegions_wr (by simpa using hw))
      (by rw [wrc, csi]; simpa using hw) (by rw [rdc, c8]; simpa using hp)
      (by rw [c8, csi]; omega) (mask 0 (by decide)) (by rw [c8, mc]; simpa using hpw 0 (by decide))
    obtain ⟨m₁, t₁, t₂, x₁, xr⟩ := execBlock_split xo
    obtain ⟨m₀, t₃, t₄, x₀, xg⟩ := execBlock_split x₁
    have hb : I.eval (.vg .b) c = some true := by change c.vg.cf = _; rw [ccf, cdx₁]; rfl
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := frame out ko
    refine ⟨m₁, _, out, t₂, run (Exec.iteT hb (Exec.block x₀)) xg, xr, f₁, f₂, f₃, f₄, f₅, ?_,
      by rw [mko, lc .xmm0 (by decide) (by decide)], ?_⟩
    · rw [mo, csi, input, c12 0 (by decide), mc]; rfl
    · rw [ho, input, c12 0 (by decide), acc, ← pend]
      simp only [pendingTail, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, z, y, Nat.add_zero]
  · have input (i : Nat) (hi : i < 2) : pairLane c.vg .rdi 0 i = x i := by
      rw [pairLane_at c.vg .rdi p 0 0 rfl i hi cdi, mc, Nat.zero_add]; exact hx i (by omega)
    obtain ⟨out, tr, xo, ko, mo, mko, ho⟩ := last_two_blocks ENC c h
      (by rw [rdc, cdi]; exact inRegions_wr hw) (by rw [wrc, csi]; exact hw) (by rw [rdc, c8]; exact hp)
      (by rw [c8, csi]; omega) mask (by rw [lc .xmm1 (by decide) (by decide)]; exact hacc₁)
      (by rw [pairLane_at c.vg .r8 q 0 0 rfl 0 (by decide) c8, mc]; simpa using hpw 0 (by decide))
      (by rw [pairLane_at c.vg .r8 q 0 0 rfl 1 (by decide) c8, mc]; simpa using hpw 1 (by decide))
    obtain ⟨m₁, t₁, t₂, x₁, xr⟩ := execBlock_split xo
    obtain ⟨m₀, t₃, t₄, x₀, xg⟩ := execBlock_split x₁
    have hb : I.eval (.vg .b) c = some false := by change c.vg.cf = _; rw [ccf, cdx₁]; rfl
    have he : I.eval (.vg .e) c = some true := by change c.vg.zf = _; rw [czf, cdx₁]; rfl
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := frame out ko
    refine ⟨m₁, _, out, t₂, run (Exec.iteF hb (Exec.iteT he (Exec.block x₀))) xg, xr, f₁, f₂, f₃, f₄, f₅, ?_,
      by rw [mko, lc .xmm0 (by decide) (by decide)], ?_⟩
    · rw [mo]
      simp only [restMem, Nat.reduceEqDiff, ite_false, ite_true, csi, mc, input 0 (by decide), input 1 (by decide),
        c12 0 (by decide), c12 1 (by decide), y, Nat.add_zero]
    · rw [ho, acc, ← pend]
      simp only [pendingTail, show List.range 2 = [0, 1] from rfl, List.map_cons, List.map_nil, z, y,
        input 0 (by decide), input 1 (by decide), c12 0 (by decide), c12 1 (by decide), Nat.add_zero]
  · have eaDi (e : Nat) : c.vg.ea (m .rdi (e : Int)) = p + BitVec.ofNat 64 e := ea_at _ _ _ _ _ rfl cdi
    have eaSi (e : Nat) : c.vg.ea (m .rsi (e : Int)) = p + BitVec.ofNat 64 e := ea_at _ _ _ _ _ rfl csi
    have ea8 (e : Nat) : c.vg.ea (m .r8 (e : Int)) = q + BitVec.ofNat 64 e := ea_at _ _ _ _ _ rfl c8
    have input (i : Nat) (hi : i < 2) : pairLane c.vg .rdi 0 i = x i := by
      rw [pairLane_at c.vg .rdi p 0 0 rfl i hi cdi, mc, Nat.zero_add]; exact hx i (by omega)
    have input₂ : c.vg.mem.readW (c.vg.ea (m .rdi 32)) 128 = x 2 := by
      rw [show (32 : Int) = ((32 : Nat) : Int) from rfl, eaDi, mc]; exact hx 2 (by decide)
    obtain ⟨out, tr, xo, ko, mo, mko, ho⟩ := last_three_blocks ENC c h
      (by rw [rdc, show (0 : Int) = ((0 : Nat) : Int) from rfl, eaDi]; exact inRegions_wr (inRegions_sub hw (by omega)))
      (by rw [rdc, show (32 : Int) = ((32 : Nat) : Int) from rfl, eaDi]
          exact inRegions_wr (inRegions_sub hw (by omega)))
      (by rw [wrc, show (0 : Int) = ((0 : Nat) : Int) from rfl, eaSi]; exact inRegions_sub hw (by omega))
      (by rw [wrc, show (32 : Int) = ((32 : Nat) : Int) from rfl, eaSi]; exact inRegions_sub hw (by omega))
      (by rw [rdc, show (0 : Int) = ((0 : Nat) : Int) from rfl, ea8]; exact inRegions_sub hp (by omega))
      (by rw [rdc, show (32 : Int) = ((32 : Nat) : Int) from rfl, ea8]; exact inRegions_sub hp (by omega))
      (fun i j hi hj => by
        rw [show 32 * (i : Int) = ((32 * i : Nat) : Int) by push_cast; ring,
          show 32 * (j : Int) = ((32 * j : Nat) : Int) by push_cast; ring, ea8, eaSi]
        have := sep_shift p q (32 * i) (32 * j) (by omega) (by omega) hsep
        constructor <;> split <;> omega)
      mask (by rw [lc .xmm1 (by decide) (by decide)]; exact hacc₁)
      (by rw [pairLane_at c.vg .r8 q 0 0 rfl 0 (by decide) c8, mc]; simpa using hpw 0 (by decide))
      (by rw [pairLane_at c.vg .r8 q 0 0 rfl 1 (by decide) c8, mc]; simpa using hpw 1 (by decide))
      (by rw [show (32 : Int) = ((32 : Nat) : Int) from rfl, ea8, mc]; simpa using hpw 2 (by decide))
    obtain ⟨m₁, t₁, t₂, x₁, xr⟩ := execBlock_split xo
    obtain ⟨m₀, t₃, t₄, x₀, xg⟩ := execBlock_split x₁
    have hb : I.eval (.vg .b) c = some false := by change c.vg.cf = _; rw [ccf, cdx₁]; rfl
    have he : I.eval (.vg .e) c = some false := by change c.vg.zf = _; rw [czf, cdx₁]; rfl
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := frame out ko
    have out0 (i : Nat) (hi : i < 2) : tailOutput false c.vg 0 i = y i := by
      simp only [tailOutput, tailInput, ite_true, input i hi, c12 i hi, y]
    have out1 : tailOutput false c.vg 1 0 = y 2 := by
      simp only [tailOutput, tailInput, one_ne_zero, ite_false, ite_true, Bool.false_eq_true, or_true,
        input₂, c13, y]
    have ct0 (i : Nat) (hi : i < 2) : tailCt false ENC c.vg 0 i = z i := by
      simp only [tailCt, z]
      cases ENC
      · simp only [Bool.false_eq_true, ite_false, tailInput, ite_true, input i hi]
      · simp only [ite_true, out0 i hi]
    have ct1 : tailCt false ENC c.vg 1 0 = z 2 := by
      simp only [tailCt, z]
      cases ENC
      · simp only [Bool.false_eq_true, ite_false, tailInput, one_ne_zero, ite_true, input₂]
      · simp only [ite_true, out1]
    refine ⟨m₁, _, out, t₂, run (Exec.iteF hb (Exec.iteF he (Exec.block x₀))) xg, xr, f₁, f₂, f₃, f₄, f₅, ?_,
      by rw [mko, lc .xmm0 (by decide) (by decide)], ?_⟩
    · rw [mo]
      have e0 : c.vg.ea (m .rsi 0) = p := by simpa using eaSi 0
      have e32 : c.vg.ea (m .rsi 32) = p + 32#64 := by simpa using eaSi 32
      simp only [tailMemory, Bool.false_eq_true, ite_false, e0, e32, out0 0 (by decide), out0 1 (by decide),
        out1, mc, restMem, Nat.reduceEqDiff]
    · rw [ho, acc, pend, ct0 0 (by decide), ct0 1 (by decide), ct1]
      rfl

/-! ## Joining the remainder -/

theorem ghash_zero (H : P) (ys : List P) : ghashPoly H 0 ys = sumPow H ys := by
  cases ys with
  | nil => rw [ghashPoly_nil, sumPow_nil]
  | cons y ys => rw [ghashPoly_eq H _ _ (by simp), mulRev_zero_left, zero_add]

private theorem mul_pw (h x : Quad32) (k : Nat) (hk : 1 ≤ k) :
    toPoly (mulModel x (pw h k)) = gf128MulRev (toPoly x) (gPower (toPoly h) k) :=
  mul_data _ _ _ (small_gPower _ (small_toPoly h) k) (pw_spec h k hk)

set_option maxRecDepth 20000 in
/-- The four-block products at the powers for `ys.length + 4` blocks, with
the GHASH of the blocks `ys` after them from zero, are GHASH from `acc` of
all of them. -/
theorem four_ghash (h acc : Quad32) (z : Nat → Quad32) (ys : List P) :
    toPoly (mulModel (z 0 ^^^ acc) (pw h (ys.length + 4)) ^^^ mulModel (z 1) (pw h (ys.length + 3)) ^^^
      mulModel (z 2) (pw h (ys.length + 2)) ^^^ mulModel (z 3) (pw h (ys.length + 1))) +
      ghashPoly (toPoly h) 0 ys =
    ghashPoly (toPoly h) (toPoly acc) ((List.range 4).map (fun j => toPoly (z j)) ++ ys) := by
  rw [toPoly_xor, toPoly_xor, toPoly_xor, mul_pw _ _ _ (by omega), mul_pw _ _ _ (by omega),
    mul_pw _ _ _ (by omega), mul_pw _ _ _ (by omega), ghash_zero, ghashPoly_eq _ _ _ (by simp)]
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, sumPow_cons, List.length_cons]
  rw [toPoly_xor (z 0) acc, mulRev_add_left]
  simp only [show ys.length + 1 + 1 = ys.length + 2 by omega, show ys.length + 2 + 1 = ys.length + 3 by omega,
    show ys.length + 3 + 1 = ys.length + 4 by omega]
  ring

/-- The four-block products at the powers for `k + 4` blocks, with the GHASH
of the `k` blocks after them from zero, are GHASH from `A` of all of them. -/
theorem four_join (h A : Quad32) (g : Nat → Quad32) (m k : Nat) :
    toPoly (mulModel (g m ^^^ A) (pw h (k + 4)) ^^^ mulModel (g (m + 1)) (pw h (k + 4 - 1)) ^^^
      mulModel (g (m + 2)) (pw h (k + 4 - 2)) ^^^ mulModel (g (m + 3)) (pw h (k + 4 - 3))) +
      ghashPoly (toPoly h) 0 ((List.range k).map fun j => toPoly (g (m + 4 + j))) =
    ghashPoly (toPoly h) (toPoly A) ((List.range (k + 4)).map fun j => toPoly (g (m + j))) := by
  have e := four_ghash h A (fun j => g (m + j)) ((List.range k).map fun j => toPoly (g (m + 4 + j)))
  simp only [List.length_map, List.length_range, Nat.add_zero] at e
  rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega, show k + 4 - 3 = k + 1 by omega, e,
    Nat.add_comm k 4, List.range_add, List.map_append, List.map_map]
  simp only [Function.comp_def, Nat.add_assoc]

/-! ## The remainder from the bulk phase's result -/

theorem addr_add (buf : Addr) (a b : Nat) :
    buf + BitVec.ofNat 64 a + BitVec.ofNat 64 b = buf + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem sep_offsets (buf : Addr) (a b : Nat) (ha : a + 64 ≤ b) (hb : b + 64 ≤ 2 ^ 64) :
    64 ≤ (buf + BitVec.ofNat 64 b - (buf + BitVec.ofNat 64 a)).toNat ∧
      64 ≤ (buf + BitVec.ofNat 64 a - (buf + BitVec.ofNat 64 b)).toNat := by
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

theorem r8_eq (x : Addr) (n : Nat) (hn : n ≤ 8) :
    x + 128 - BitVec.ofNat 64 (16 * n) = x + BitVec.ofNat 64 (128 - 16 * n) := by
  bv_omega

theorem ofNat_beq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; rfl

/-- Reads from offset `lo` of `buf` on still see the original memory. -/
def Fresh (mem₀ : Mem) (buf : Addr) (lo : Nat) (mem : Mem) : Prop :=
  ∀ o w, lo ≤ o → 0 < w / 8 → o + w / 8 ≤ 2 ^ 64 →
    mem.readW (buf + BitVec.ofNat 64 o) w = mem₀.readW (buf + BitVec.ofNat 64 o) w

theorem Fresh.writeW {mem₀ mem : Mem} {buf : Addr} {lo : Nat} (hf : Fresh mem₀ buf lo mem) (x lo' : Nat) {n : Nat}
    (v : BitVec n) (hn : 0 < n / 8) (hx : x + n / 8 ≤ lo') (hlo : lo ≤ lo') :
    Fresh mem₀ buf lo' (mem.writeW (buf + BitVec.ofNat 64 x) v) := fun o w ho hw hb => by
  rw [readW_writeW_apart _ _ _ _ _ _ (.inl (by omega)) hn hw (by omega) hb]
  exact hf o w (by omega) hw hb

theorem writeBatches_fresh (mem₀ : Mem) (buf : Addr) (f : Nat → Nat → BitVec 256) (t : Nat) :
    Fresh mem₀ buf (128 * t) (writeBatches mem₀ buf f t) :=
  fun o w ho hw hb => readW_writeBatches mem₀ buf f t o w ho hw hb

theorem restMem_blocks {mem : Mem} {buf : Addr} {f : Nat → Quad32} {m : Nat} (hb : Blocks mem buf f m)
    (y : Nat → Quad32) {k : Nat} (hy : ∀ j < k, y j = f (m + j)) (hk : 1 ≤ k ∧ k ≤ 3)
    (hm : 16 * (m + k) ≤ 2 ^ 64) :
    Blocks (restMem mem (buf + BitVec.ofNat 64 (16 * m)) y k) buf f (m + k) := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · simp only [restMem, ite_true]
    rw [hy 0 (by decide)]
    exact hb.one (by omega)
  · simp only [restMem, Nat.reduceEqDiff, ite_true, ite_false]
    rw [hy 0 (by decide), hy 1 (by decide)]
    exact hb.pair (by omega)
  · simp only [restMem, Nat.reduceEqDiff, ite_false]
    rw [hy 0 (by decide), hy 1 (by decide), hy 2 (by decide), addr_add,
      show 16 * m + 32 = 16 * (m + 2) by ring]
    exact (hb.pair (by omega)).one (by omega)

theorem restMem_inBuf {mem₀ mem : Mem} {buf : Addr} {len m k : Nat} (hf : InBuf mem₀ buf len mem)
    (y : Nat → Quad32) (hk : 1 ≤ k ∧ k ≤ 3) (ho : 16 * (m + k) ≤ len) (hlen : len < 2 ^ 64) :
    InBuf mem₀ buf len (restMem mem (buf + BitVec.ofNat 64 (16 * m)) y k) := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · simp only [restMem, ite_true]
    exact hf.writeW _ _ (by omega) hlen
  · simp only [restMem, Nat.reduceEqDiff, ite_true, ite_false]
    exact hf.writeW _ _ (by omega) hlen
  · simp only [restMem, Nat.reduceEqDiff, ite_false]
    rw [addr_add]
    exact (hf.writeW _ _ (by omega) hlen).writeW _ _ (by omega) hlen

theorem pendingTail_zero (g : G)
    (h : ∀ i < 2, g.lane .xmm5 i = 0#128 ∧ g.lane .xmm6 i = 0#128 ∧ g.lane .xmm7 i = 0#128) :
    pendingTail g = 0 := by
  simp only [pendingTail, (h 0 (by decide)).1, (h 0 (by decide)).2.1, (h 0 (by decide)).2.2, (h 1 (by decide)).1,
    (h 1 (by decide)).2.1, (h 1 (by decide)).2.2, BitVec.xor_self]
  rfl

/-- The reduction of the products held back. -/
theorem reduction_pending (s : S) :
    ∃ out, execBlock I EncUpdate.reduction s = some (out, [.addr 0]) ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      (∀ i, out.vg.lane .xmm0 i = s.vg.lane .xmm0 i) ∧ out.vg.lane .xmm1 0 = pendingTail s.vg := by
  obtain ⟨out, x, k, m, l, a⟩ := reduction_run s
  exact ⟨out, x, k, m, l, by rw [a, ← foldLane_eq, ← foldLane_eq]; rfl⟩

/-- What the remainder leaves of the entry state `s₀`, besides the
accumulator: the buffer's blocks hold their GCTR output, the rest of memory
is the original, and all but the pointers, length, and power and round
pointers are kept, with the mask. -/
structure Stored (s₀ : S) (buf : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32)
    (s : S) : Prop where
  gpr : ∀ r, r ∉ [Reg.rdi, .rsi, .rdx, .r8, .rax] → s.vg.gpr r = s₀.vg.gpr r
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = s₀.vg.wr
  mxcsr : s.vg.mxcsr = s₀.vg.mxcsr
  lo : s.lo = s₀.lo
  mask : s.vg.lane .xmm0 0 = s₀.vg.lane .xmm0 0
  blocks : Blocks s.vg.mem buf (outBlock alg kw icb s₀.vg.mem buf) (len / 16)
  inBuf : InBuf s₀.vg.mem buf len s.vg.mem

/-- The state before a remainder part, from the entry state `s₀`: `m`
blocks are done and `k` remain, with the power pointer at `h^k`. -/
structure Ready (s₀ : S) (buf : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32)
    (m k : Nat) (s : S) : Prop where
  size : 16 * (m + k) = len
  small : k < 8
  rdi : s.vg.gpr .rdi = buf + BitVec.ofNat 64 (16 * m)
  rsi : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (16 * m)
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 (16 * k)
  r8 : s.vg.gpr .r8 = s₀.vg.gpr .r9 + BitVec.ofNat 64 (128 - 16 * k)
  gpr : ∀ r, r ∉ [Reg.rdi, .rsi, .rdx, .r8, .rax] → s.vg.gpr r = s₀.vg.gpr r
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = s₀.vg.wr
  mxcsr : s.vg.mxcsr = s₀.vg.mxcsr
  lo : s.lo = s₀.lo
  lanes : ∀ r ∈ [XReg.xmm0, .xmm9, .xmm10], ∀ i, s.vg.lane r i = s₀.vg.lane r i
  ctr : ∀ i < 2, s.vg.lane .xmm11 i = inc32 icb (m + i)
  acc₁ : s.vg.lane .xmm1 1 = 0
  fresh : Fresh s₀.vg.mem buf (16 * m) s.vg.mem
  blocks : Blocks s.vg.mem buf (outBlock alg kw icb s₀.vg.mem buf) m
  inBuf : InBuf s₀.vg.mem buf len s.vg.mem

theorem Kept.stored_gpr {s₀ s : S} (F : Kept s₀ s) (r : Reg) (hr : r ∉ [Reg.rdi, .rsi, .rdx, .r8, .rax]) :
    s.vg.gpr r = s₀.vg.gpr r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact F.gpr r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.2

section
variable {s₀ s : S} {buf base : Addr} {len : Nat} {alg : Algorithm} {kw : List (BitVec 32)} {icb h : Quad32}
  {m k : Nat}

theorem Ready.rcx (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) :
    s.vg.gpr .rcx = base := by
  rw [R.gpr .rcx (by decide), E.rcx]

theorem Ready.r11 (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) :
    s.vg.gpr .r11 = roundAddr base (nr alg) := by
  rw [R.gpr .r11 (by decide), E.r11]

theorem Ready.keyRegion (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) :
    ∀ j, 1 ≤ j → j < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base j) 16 := by
  intro j h₁ h₂; rw [R.rd, R.wr]; exact E.keyRegion j h₁ h₂

theorem Ready.keyAt (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) :
    ∀ j, 1 ≤ j → j < nr alg → s.vg.mem.readW (roundAddr base j) 128 = (keyToRoundKeys alg kw)[j]! := by
  intro j h₁ h₂
  obtain ⟨o, ho, hl, hb⟩ := E.keyOff j h₁ h₂
  have := R.size
  rw [ho, R.fresh o 128 (by omega) (by decide) (by omega), ← ho]
  exact E.keyAt j h₁ h₂

theorem Ready.keyFirst (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) :
    ∀ i < 2, s.vg.lane .xmm9 i = (keyToRoundKeys alg kw)[0]! := by
  intro i hi; rw [R.lanes .xmm9 (by decide)]; exact E.keyFirst i hi

theorem Ready.keyLast (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) :
    ∀ i < 2, s.vg.lane .xmm10 i = (keyToRoundKeys alg kw)[nr alg]! := by
  intro i hi; rw [R.lanes .xmm10 (by decide)]; exact E.keyLast i hi

theorem Ready.mask (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) :
    ∀ i < 2, s.vg.lane .xmm0 i = counterMask := by
  intro i hi; rw [R.lanes .xmm0 (by decide)]; exact E.mask i hi

theorem Ready.out (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) (c : Nat)
    (hc : c ≤ 16 * k) : InRegions s.vg.wr (buf + BitVec.ofNat 64 (16 * m)) c := by
  have := R.size
  rw [R.wr]; exact inRegions_sub E.region (by omega)

theorem Ready.powers (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) (c : Nat)
    (hc : c ≤ 64 + 16 * k) :
    InRegions (s.vg.rd ++ s.vg.wr) (s₀.vg.gpr .r9 + BitVec.ofNat 64 (128 - 16 * k)) c := by
  have := R.small
  rw [R.rd, R.wr]; exact inRegions_sub E.table (by omega)

theorem Ready.sep (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) :
    64 ≤ (s₀.vg.gpr .r9 + BitVec.ofNat 64 (128 - 16 * k) - (buf + BitVec.ofNat 64 (16 * m))).toNat ∧
      64 ≤ (buf + BitVec.ofNat 64 (16 * m) - (s₀.vg.gpr .r9 + BitVec.ofNat 64 (128 - 16 * k))).toNat := by
  obtain ⟨o, ho, hl, hb⟩ := E.tableOff
  have := R.size
  have := R.small
  rw [ho, addr_add]
  exact sep_offsets buf _ _ (by omega) (by omega)

theorem Ready.input (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) (j : Nat)
    (hj : j < k) :
    s.vg.mem.readW (buf + BitVec.ofNat 64 (16 * m) + BitVec.ofNat 64 (16 * j)) 128 =
      inBlock s₀.vg.mem buf (m + j) := by
  have := R.size
  have := E.len_lt
  rw [addr_add, R.fresh _ 128 (by omega) (by decide) (by omega), inBlock_eq, Nat.mul_add]

theorem Ready.power (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s) (j : Nat)
    (hj : j < k) :
    s.vg.mem.readW (s₀.vg.gpr .r9 + BitVec.ofNat 64 (128 - 16 * k) + BitVec.ofNat 64 (16 * j)) 128 =
      pw h (k - j) := by
  obtain ⟨o, ho, hl, hb⟩ := E.tableOff
  have := R.size
  have := R.small
  rw [addr_add, show 128 - 16 * k + 16 * j = 16 * (8 - k + j) by omega, ho, addr_add,
    R.fresh _ 128 (by omega) (by decide) (by omega), ← addr_add, ← ho, E.powers (8 - k + j) (by omega)]
  congr 1
  omega

theorem Ready.stored (R : Ready s₀ buf len alg kw icb m 0 s) {out : S} (ko : Keeps s out)
    (mo : out.vg.mem = s.vg.mem) (l0 : out.vg.lane .xmm0 0 = s.vg.lane .xmm0 0) :
    Stored s₀ buf len alg kw icb out where
  gpr r hr := by rw [ko.gpr, R.gpr r hr]
  rd := by rw [ko.rd, R.rd]
  wr := by rw [ko.wr, R.wr]
  mxcsr := by rw [ko.mxcsr, R.mxcsr]
  lo := by rw [ko.lo, R.lo]
  mask := by rw [l0, R.lanes .xmm0 (by decide)]
  blocks := by
    have := R.size
    rw [mo, show len / 16 = m by omega]
    exact R.blocks
  inBuf := by rw [mo]; exact R.inBuf

set_option maxHeartbeats 800000 in
/-- One to three blocks remain: the kernel ciphers them and reduces. -/
theorem Ready.short (ENC : Bool) (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s)
    (hk : 1 ≤ k ∧ k ≤ 3) :
    ∃ mid tr out t, Exec I (shortTail ENC) s tr mid ∧ execBlock I EncUpdate.reduction mid = some (out, t) ∧
      Stored s₀ buf len alg kw icb out ∧
      toPoly (out.vg.lane .xmm1 0) = toPoly (pendingTail s.vg) + ghashPoly (toPoly h) (toPoly (s.vg.lane .xmm1 0))
        ((List.range k).map fun j => toPoly (hashBlock ENC alg kw icb s₀.vg.mem buf (m + j))) := by
  have hlen := E.len_lt
  have size := R.size
  obtain ⟨mid, tr, out, t, xs, xr, g, rd, wr, mx, lo, mo, l0, acc⟩ :=
    short_run ENC s (buf + BitVec.ofNat 64 (16 * m)) (s₀.vg.gpr .r9 + BitVec.ofNat 64 (128 - 16 * k)) base k m alg
      kw icb h (fun j => inBlock s₀.vg.mem buf (m + j)) hk R.rdi R.rsi R.rdx R.r8 (R.rcx E) (R.r11 E)
      (R.keyRegion E) (R.keyAt E) (R.keyFirst E) (R.keyLast E) (R.mask E) R.ctr R.acc₁ (R.out E _ le_rfl)
      (R.powers E _ (by omega)) (R.sep E) (R.input E) (R.power E)
  refine ⟨mid, tr, out, t, xs, xr, ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, acc⟩
  · rw [g r (by rintro rfl; exact hr (by simp)), R.gpr r hr]
  · rw [rd, R.rd]
  · rw [wr, R.wr]
  · rw [mx, R.mxcsr]
  · rw [lo, R.lo]
  · rw [l0, R.lanes .xmm0 (by decide)]
  · rw [mo, show len / 16 = m + k by omega]
    exact restMem_blocks R.blocks _ (fun j _ => rfl) hk (by omega)
  · rw [mo]
    exact restMem_inBuf R.inBuf _ hk (by omega) hlen

set_option maxHeartbeats 800000 in
/-- At least four blocks remain: the kernel ciphers four and holds back their
products. -/
theorem Ready.four (ENC : Bool) (E : Entry s₀ buf len base alg kw icb h) (R : Ready s₀ buf len alg kw icb m k s)
    (hk : 4 ≤ k) :
    ∃ out tr, Exec I (fourTail ENC) s tr out ∧ Ready s₀ buf len alg kw icb (m + 4) (k - 4) out ∧
      I.eval (.vg .e) out = some (decide (k = 4)) ∧ (k ≠ 4 → out.vg.lane .xmm1 0 = 0) ∧
      pendingTail out.vg =
        mulModel (hashBlock ENC alg kw icb s₀.vg.mem buf m ^^^ s.vg.lane .xmm1 0) (pw h k) ^^^
        mulModel (hashBlock ENC alg kw icb s₀.vg.mem buf (m + 1)) (pw h (k - 1)) ^^^
        mulModel (hashBlock ENC alg kw icb s₀.vg.mem buf (m + 2)) (pw h (k - 2)) ^^^
        mulModel (hashBlock ENC alg kw icb s₀.vg.mem buf (m + 3)) (pw h (k - 3)) := by
  have hlen := E.len_lt
  have size := R.size
  have small := R.small
  obtain ⟨out, tr, x, rdi, rsi, rdx, r8, g, rd, wr, mx, lo, mo, l, ctr, e, a₁, a₀, pend⟩ :=
    four_run ENC s (buf + BitVec.ofNat 64 (16 * m)) (s₀.vg.gpr .r9 + BitVec.ofNat 64 (128 - 16 * k)) base k m alg
      kw icb h (fun j => inBlock s₀.vg.mem buf (m + j)) ⟨hk, small⟩ R.rdi R.rsi R.rdx R.r8 (R.rcx E) (R.r11 E)
      (R.keyRegion E) (R.keyAt E) (R.keyFirst E) (R.keyLast E) (R.mask E) R.ctr R.acc₁ (R.out E _ (by omega))
      (R.powers E _ (by omega)) (R.sep E) (fun j hj => R.input E j (by omega))
      (fun j hj => R.power E j (by omega))
  have p64 : buf + BitVec.ofNat 64 (16 * m) + 64#64 = buf + BitVec.ofNat 64 (16 * (m + 4)) := by
    rw [addr_add, show 16 * m + 64 = 16 * (m + 4) by ring]
  have q64 : s₀.vg.gpr .r9 + BitVec.ofNat 64 (128 - 16 * k) + 64#64 =
      s₀.vg.gpr .r9 + BitVec.ofNat 64 (128 - 16 * (k - 4)) := by
    rw [addr_add]; congr 2; omega
  have p32 : buf + BitVec.ofNat 64 (16 * m) + 32#64 = buf + BitVec.ofNat 64 (16 * m + 32) := addr_add _ _ _
  refine ⟨out, tr, x,
    { size := by omega
      small := by omega
      rdi := by rw [rdi, p64]
      rsi := by rw [rsi, p64]
      rdx := rdx
      r8 := by rw [r8, q64]
      gpr := fun r hr => by rw [g r hr, R.gpr r hr]
      rd := by rw [rd, R.rd]
      wr := by rw [wr, R.wr]
      mxcsr := by rw [mx, R.mxcsr]
      lo := by rw [lo, R.lo]
      lanes := fun r hr i => by rw [l r hr i, R.lanes r hr i]
      ctr := ctr
      acc₁ := a₁
      fresh := by
        rw [mo, p32]
        exact (R.fresh.writeW (16 * m) (16 * m + 32) _ (by decide) (by omega) (by omega)).writeW (16 * m + 32)
          (16 * (m + 4)) _ (by decide) (by omega) (by omega)
      blocks := by
        rw [mo, p32, show 16 * m + 32 = 16 * (m + 2) by ring]
        exact (R.blocks.pair (by omega)).pair (by omega)
      inBuf := by
        rw [mo, p32]
        exact (R.inBuf.writeW (16 * m) _ (by omega) hlen).writeW (16 * m + 32) _ (by omega) hlen },
    e, a₀, pend⟩

end

/-- The remainder after the bulk phase: four blocks if at least four remain,
then the last one to three, and the reduction of the products held back. -/
def restBody (ENC : Bool) : Prog I :=
  .ite (.vg .e) (.block [])
    (seqs [.block EncUpdate.cryptLoop4xDone_1, .ite (.vg .b) (.block []) (fourTail ENC),
      .ite (.vg .e) (.block []) (shortTail ENC), .block EncUpdate.reduction])

set_option maxHeartbeats 1600000 in
/-- Either kernel's remainder, after the bulk phase, ciphers the blocks left
and completes GHASH over every block. -/
theorem rest (ENC : Bool) (s₀ s : S) (buf base : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (icb h : Quad32) (E : Entry s₀ buf len base alg kw icb h) (B : Bulk ENC s₀ buf len alg kw icb h (len / 128) s)
    (h16 : len % 16 = 0) :
    ∃ out tr, Exec I (.seq (.block EncUpdate.cryptLoop4xDone) (restBody ENC)) s tr out ∧
      Stored s₀ buf len alg kw icb out ∧
      toPoly (out.vg.lane .xmm1 0) = ghashPoly (toPoly h) (toPoly (s₀.vg.lane .xmm1 0))
        ((List.range (len / 16)).map fun n => toPoly (hashBlock ENC alg kw icb s₀.vg.mem buf n)) := by
  have hlen := E.len_lt
  obtain ⟨t, ht⟩ : ∃ t, len / 128 = t := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, len % 128 / 16 = n := ⟨_, rfl⟩
  rw [ht] at B
  have split : len / 16 = 8 * t + n := by omega
  have rdx : s.vg.gpr .rdx = BitVec.ofNat 64 (16 * n) := by rw [B.rdx]; congr 1; omega
  have join (ys : List P)
      (hy : ys = (List.range n).map fun j => toPoly (hashBlock ENC alg kw icb s₀.vg.mem buf (8 * t + j))) :
      ghashPoly (toPoly h) (toPoly (s.vg.lane .xmm1 0)) ys = ghashPoly (toPoly h) (toPoly (s₀.vg.lane .xmm1 0))
        ((List.range (len / 16)).map fun n => toPoly (hashBlock ENC alg kw icb s₀.vg.mem buf n)) := by
    rw [B.acc, ← ghashPoly_append, hy, split, List.range_add, List.map_append, List.map_map]
    rfl
  obtain ⟨a, xa, ga, ma, rda, wra, mxa, loa, la, za⟩ := done_run s
  by_cases h0 : n = 0
  · subst h0
    have he : I.eval (.vg .e) a = some true := by rw [za, rdx]; rfl
    refine ⟨a, _, Exec.seq (Exec.block xa) (Exec.iteT he (Exec.block rfl)), ?_, ?_⟩
    · exact
        { gpr := fun r hr => by rw [ga, B.stored_gpr r hr]
          rd := by rw [rda, B.rd]
          wr := by rw [wra, B.wr]
          mxcsr := by rw [mxa, B.mxcsr]
          lo := by rw [loa, B.lo]
          mask := by rw [la, B.lanes .xmm0 (by decide)]
          blocks := by
            rw [ma, B.mem, show len / 16 = 8 * t by omega]
            exact writeBatches_blocks _ _ _ _ _ _ (by omega)
          inBuf := by rw [ma, B.mem]; exact writeBatches_inBuf _ _ _ _ _ (by omega) hlen }
    · rw [la, ← join [] (by rw [List.range_zero, List.map_nil]), ghashPoly_nil]
  have he : I.eval (.vg .e) a = some false := by
    rw [za, rdx, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ofNat_beq _ _ (by omega) (by omega)]
    congr 1
    exact decide_eq_false (by omega)
  obtain ⟨c, xc, c8, cg, cm, crd, cwr, clo, cmx, ccf, czf, cl, c0⟩ := tail_select a
  have gc (r : Reg) (hr : r ≠ .r8) : c.vg.gpr r = s.vg.gpr r := by rw [cg r hr, ga]
  have cx (i : Nat) : c.vg.lane .xmm1 i = s.vg.lane .xmm1 i := by rw [cl .xmm1 (by decide), la]
  have m8 : 16 * (8 * t) = 128 * t := by ring
  have R : Ready s₀ buf len alg kw icb (8 * t) n c :=
    { size := by omega
      small := by omega
      rdi := by rw [gc .rdi (by decide), B.rdi, m8]
      rsi := by rw [gc .rsi (by decide), B.rsi, m8]
      rdx := by rw [gc .rdx (by decide), rdx]
      r8 := by
        rw [c8, ga, rdx, B.gpr .r9 (by decide) (by decide) (by decide) (by decide)]
        exact r8_eq _ _ (by omega)
      gpr := fun r hr => by rw [gc r (by rintro rfl; exact hr (by simp)), B.stored_gpr r hr]
      rd := by rw [crd, rda, B.rd]
      wr := by rw [cwr, wra, B.wr]
      mxcsr := by rw [cmx, mxa, B.mxcsr]
      lo := by rw [clo, loa, B.lo]
      lanes := fun r hr i => by
        have hr' : r ∉ [XReg.xmm5, .xmm6, .xmm7] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          rcases hr with rfl | rfl | rfl <;> decide
        rw [cl r hr' i, la, B.lanes r hr i]
      ctr := fun i hi => by rw [cl .xmm11 (by decide) i, la, B.ctr i hi]
      acc₁ := by rw [cx, B.acc₁]
      fresh := by rw [cm, ma, B.mem, m8]; exact writeBatches_fresh _ _ _ _
      blocks := by rw [cm, ma, B.mem]; exact writeBatches_blocks _ _ _ _ _ _ (by omega)
      inBuf := by rw [cm, ma, B.mem]; exact writeBatches_inBuf _ _ _ _ _ (by omega) hlen }
  have cdx : (a.vg.gpr .rdx).toNat = 16 * n := by
    rw [ga, rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ceq : c.vg.zf = some (decide (n = 4)) := by
    rw [czf, ga, rdx, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ofNat_beq _ _ (by omega) (by omega)]
    congr 1
    exact decide_eq_decide.mpr (by omega)
  by_cases h4 : n < 4
  · have hb : I.eval (.vg .b) c = some true := by
      change c.vg.cf = _; rw [ccf, cdx]; congr 1; exact decide_eq_true (by omega)
    have he' : I.eval (.vg .e) c = some false := by
      change c.vg.zf = _; rw [ceq]; congr 1; exact decide_eq_false (by omega)
    obtain ⟨mid, tr, out, t', xs, xr, S', acc⟩ := R.short ENC E ⟨by omega, by omega⟩
    refine ⟨out, _, Exec.seq (Exec.block xa) (Exec.iteF he (Exec.seq (Exec.block xc)
      (Exec.seq (Exec.iteT hb (Exec.block rfl)) (Exec.seq (Exec.iteF he' xs) (Exec.block xr))))), S', ?_⟩
    rw [acc, pendingTail_zero c.vg c0, toPoly_zero, zero_add, cx]
    exact join _ rfl
  have hb : I.eval (.vg .b) c = some false := by
    change c.vg.cf = _; rw [ccf, cdx]; congr 1; exact decide_eq_false (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  obtain ⟨o₁, tr₁, x₁, R₁, e₁, a₀, pend⟩ := R.four ENC E (by omega)
  rw [show k + 4 - 4 = k by omega] at R₁
  have g := four_join h (c.vg.lane .xmm1 0) (hashBlock ENC alg kw icb s₀.vg.mem buf) (8 * t) k
  by_cases hk0 : k = 0
  · subst hk0
    have he' : I.eval (.vg .e) o₁ = some true := by rw [e₁]; rfl
    obtain ⟨out, xr, ko, mo, l0, ho⟩ := reduction_pending o₁
    refine ⟨out, _, Exec.seq (Exec.block xa) (Exec.iteF he (Exec.seq (Exec.block xc)
      (Exec.seq (Exec.iteF hb x₁) (Exec.seq (Exec.iteT he' (Exec.block rfl)) (Exec.block xr))))),
      R₁.stored ko mo (l0 0), ?_⟩
    rw [ho, pend, ← join _ rfl, ← cx, ← g]
    simp only [List.range_zero, List.map_nil, ghashPoly_nil, add_zero]
  · have he' : I.eval (.vg .e) o₁ = some false := by
      rw [e₁]; congr 1; exact decide_eq_false (by omega)
    obtain ⟨mid, tr, out, t', xs, xr, S', acc⟩ := R₁.short ENC E ⟨by omega, by have := R.small; omega⟩
    refine ⟨out, _, Exec.seq (Exec.block xa) (Exec.iteF he (Exec.seq (Exec.block xc)
      (Exec.seq (Exec.iteF hb x₁) (Exec.seq (Exec.iteF he' xs) (Exec.block xr))))), S', ?_⟩
    rw [acc, pend, a₀ (by omega), toPoly_zero, g, cx]
    exact join _ rfl

end rind.x86_64.aesgcmavx2asm
