module
public import Rind.X86_64.AesGcmAvx512Loop
public import Rind.X86_64.AesGcmAvx512Rest
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512
open Rind.X86_64.AesGcmAvx512
open rind.vale rind.simd
open rind.x86_64.aesgcmavx2asm (roundAddr inRegions_sub loop_run lag)

/-!
# The AVX-512 kernels' main loop, all passes

Both kernels cipher their buffer in place, 256 bytes a pass. After `t`
passes the first `4 t` vectors hold their GCTR output and the rest their
input, and GHASH has absorbed every vector but, when encrypting, the last
four, whose ciphertext the encrypting kernel keeps in registers to hash on
the next pass.
-/

namespace rind.x86_64.aesgcmavx512asm

theorem ea_vec (g : G) (r : Reg) (buf : Addr) (o v : Nat) (h : g.gpr r = buf + BitVec.ofNat 64 o) :
    g.ea (m r (vectorOffset v)) = buf + BitVec.ofNat 64 (o + 64 * v) := by
  change g.gpr r + BitVec.ofInt 64 (64 * (v : Int)) = _
  rw [h, show (64 * (v : Int)) = ((64 * v : Nat) : Int) by push_cast; ring, BitVec.ofInt_natCast,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem ofLanes128_congr {f g : Nat → Quad32} (h : ∀ i < 4, f i = g i) : ofLanes128 f = ofLanes128 g := by
  simp only [ofLanes128, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

/-- Four more vectors written are a fold over them. -/
theorem writeVectors_four (mem₀ : Mem) (buf : Addr) (f : Nat → BitVec 512) (u : Nat) :
    writeVectors mem₀ buf f (4 * (u + 1)) = (List.range 4).foldl
      (fun mem v => mem.writeW (buf + BitVec.ofNat 64 (64 * (4 * u + v))) (f (4 * u + v)))
      (writeVectors mem₀ buf f (4 * u)) := by
  rw [show 4 * (u + 1) = 4 * u + 3 + 1 by ring]
  rfl

theorem key_not_body (q : Nat) (hq : q < 9) : keyRegs.getD q r0 ∉ bodyRegs := by
  interval_cases q <;> decide

theorem pow_not_body (q : Nat) (hq : q < 4) : powRegs.getD q r0 ∉ bodyRegs := by
  interval_cases q <;> decide

/-! ## The invariant -/

/-- Block `n` of the buffer at `buf`, as the kernels load it. -/
def inBlk (mem₀ : Mem) (buf : Addr) (n : Nat) : Quad32 :=
  lane128 (mem₀.readW (buf + BitVec.ofNat 64 (64 * (n / 4))) 512) (n % 4)

/-- Block `n` of the GCTR output from the counter block `icb`. -/
def outBlk (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem) (buf : Addr) (n : Nat) :
    Quad32 :=
  aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb n)) ^^^ inBlk mem₀ buf n

/-- Block `n` as GHASH absorbs it: the ciphertext, byte-reversed. -/
def hashBlk (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem) (buf : Addr)
    (n : Nat) : Quad32 :=
  reverseBytesQuad32 (if ENC then outBlk alg kw icb mem₀ buf n else inBlk mem₀ buf n)

/-- What the main loop needs of its entry state `s₀`, the buffer's `len`
bytes at `buf`, and the original memory `mem₀`: the key schedule outside
the buffer, the round keys and powers in their registers, and the constant
lanes. -/
structure MainCtx (s₀ : S) (mem₀ : Mem) (buf : Addr) (len : Nat) (base : Addr) (alg : Algorithm)
    (kw : List (BitVec 32)) (h : Quad32) : Prop where
  len_lt : len < 2 ^ 64
  r10 : s₀.vg.gpr .r10 = BitVec.ofNat 64 (4 * nk alg)
  r11 : s₀.vg.gpr .r11 = roundAddr base (nr alg)
  keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s₀.vg.rd ++ s₀.vg.wr) (roundAddr base k) 16
  keyOff : ∀ k, 1 ≤ k → k < nr alg →
    ∃ o, roundAddr base k = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 16 ≤ 2 ^ 64
  keyAt : ∀ k, 1 ≤ k → k < nr alg → mem₀.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!
  keys : ∀ q < 9, ∀ i < 4, s₀.vg.vz (keyRegs.getD q r0) i = (keyToRoundKeys alg kw)[nr alg - 9 + q]!
  key0 : ∀ i < 4, s₀.vg.vz (.lo .xmm13) i = (keyToRoundKeys alg kw)[0]!
  keyN : ∀ i < 4, s₀.vg.vz r14 i = (keyToRoundKeys alg kw)[nr alg]!
  mask : ∀ i < 4, s₀.vg.vz r8 i = counterMask
  poly : ∀ i < 4, s₀.vg.vz r31 i = gfv
  inc : ∀ i < 4, s₀.vg.vz (.lo .xmm11) i = 0#96 ++ 4#32
  powers : ∀ k < 16, s₀.vg.vz (powRegs.getD (k / 4) r0) (k % 4) = pz h (16 - k)
  region : InRegions s₀.vg.wr buf len

/-- The state after `t` passes over the buffer: vectors below `4 t` hold
their GCTR output, GHASH has absorbed the blocks below `16 (t - lag ENC)`
from `c₀`, and when encrypting the last pass's ciphertext waits in
`cipherRegs`. -/
structure MainPass (ENC : Bool) (s₀ : S) (mem₀ : Mem) (buf : Addr) (len : Nat) (alg : Algorithm)
    (kw : List (BitVec 32)) (icb h c₀ : Quad32) (t : Nat) (s : S) : Prop where
  rdi : s.vg.gpr .rdi = buf + BitVec.ofNat 64 (256 * t)
  rsi : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (256 * t)
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 (len - 256 * t)
  gpr : ∀ r ∉ [Reg.rdi, .rsi, .rdx], s.vg.gpr r = s₀.vg.gpr r
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = s₀.vg.wr
  mxcsr : s.vg.mxcsr = s₀.vg.mxcsr
  lo : s.lo = s₀.lo
  frame : ∀ r ∉ bodyRegs, ∀ i, s.vg.vz r i = s₀.vg.vz r i
  ctr : ∀ i < 4, s.vg.vz (.lo .xmm12) i = inc32 icb (16 * t + i)
  acc : toPoly (s.vg.vz r10 0) = ghashPoly (toPoly h) (toPoly c₀)
    ((List.range (16 * (t - lag ENC))).map fun n => toPoly (hashBlk ENC alg kw icb mem₀ buf n))
  acc₁ : ∀ i, 1 ≤ i → i < 4 → s.vg.vz r10 i = 0
  last : ENC = true → ∀ v < 4, ∀ i < 4,
    s.vg.vz (.lo cipherRegs[v]!) i = outBlk alg kw icb mem₀ buf (16 * (t - 1) + 4 * v + i)
  mem : s.vg.mem = writeVectors mem₀ buf (fullOut alg kw icb 0 mem₀ buf) (4 * t)

/-! ## The passes -/

theorem main_step (ENC : Bool) {s₀ : S} {mem₀ : Mem} {buf base : Addr} {len : Nat} {alg : Algorithm}
    {kw : List (BitVec 32)} {icb h c₀ : Quad32} (C : MainCtx s₀ mem₀ buf len base alg kw h)
    {t : Nat} {s : S} (hs : MainPass ENC s₀ mem₀ buf len alg kw icb h c₀ t s) (ht : lag ENC ≤ t)
    (hroom : 256 * (t + 1) ≤ len) :
    ∃ out tr, Exec I (mainBody ENC) s tr out ∧ I.eval (.vg .ae) out = some (decide (256 * (t + 2) ≤ len)) ∧
      MainPass ENC s₀ mem₀ buf len alg kw icb h c₀ (t + 1) out := by
  have hlen := C.len_lt
  have keep (r : Reg) (hr : r ∉ [Reg.rdi, .rsi, .rdx]) := hs.gpr r hr
  have fz (r : VReg) (hr : r ∉ bodyRegs) (i : Nat) := hs.frame r hr i
  have ev (v : Nat) : s.vg.ea (m .rdi (vectorOffset v)) = buf + BitVec.ofNat 64 (256 * t + 64 * v) :=
    ea_vec _ _ _ _ _ hs.rdi
  have rdv (v : Nat) (hv : v < 4) : s.vg.mem.readW (s.vg.ea (m .rdi (vectorOffset v))) 512 =
      mem₀.readW (buf + BitVec.ofNat 64 (64 * (4 * t + v))) 512 := by
    rw [ev, hs.mem, show 256 * t + 64 * v = 64 * (4 * t + v) by ring,
      readW_writeVectors _ _ _ _ _ _ (by omega) (by decide) (by omega)]
  obtain ⟨out, tr, hx, di, si, dx, go, rd, wr, mx, lo, fr, ctr, acc, acc₁, cip, mem, cond⟩ :=
    main_body ENC s base alg kw icb (16 * t) h (s.vg.vz r10 0)
      (by rw [keep .r10 (by decide)]; exact C.r10)
      (by rw [keep .r11 (by decide)]; exact C.r11)
      (fun k h₁ h₂ => by rw [hs.rd, hs.wr]; exact C.keyRegion k h₁ h₂)
      (fun k h₁ h₂ => by
        obtain ⟨o, ho, hl, hb⟩ := C.keyOff k h₁ h₂
        rw [hs.mem, ho, readW_writeVectors _ _ _ _ _ _ (by omega) (by decide) (by omega), ← ho]
        exact C.keyAt k h₁ h₂)
      (fun q hq i hi => by rw [fz _ (key_not_body q hq) i]; exact C.keys q hq i hi)
      (fun i hi => by rw [fz _ (by decide) i]; exact C.key0 i hi)
      (fun i hi => by rw [fz _ (by decide) i]; exact C.keyN i hi)
      (fun i hi => by rw [fz _ (by decide) i]; exact C.mask i hi)
      (fun i hi => by rw [fz _ (by decide) i]; exact C.poly i hi)
      (fun i hi => by rw [fz _ (by decide) i]; exact C.inc i hi)
      hs.ctr (by rw [hs.rsi, hs.rdi])
      (fun v hv => by rw [ev, hs.wr]; exact inRegions_sub C.region (by omega))
      rfl hs.acc₁
      (fun k hk => by rw [fz _ (pow_not_body (k / 4) (by omega)) (k % 4)]; exact C.powers k hk)
  have vec_out (v : Nat) (hv : v < 4) :
      ofLanes128 (fun i => out.vg.vz (.lo cipherRegs[v]!) i) = fullOut alg kw icb 0 mem₀ buf (4 * t + v) := by
    unfold fullOut
    apply ofLanes128_congr
    intro i hi
    rw [cip v hv i hi, rdv v hv, show 0 + 4 * (4 * t + v) + i = 16 * t + 4 * v + i by ring]
  refine ⟨out, tr, hx, ?_, ⟨?_, ?_, ?_, fun r hr => by rw [go r hr, keep r hr], rd.trans hs.rd,
    wr.trans hs.wr, mx.trans hs.mxcsr, lo.trans hs.lo, fun r hr i => by rw [fr r hr i, fz r hr i], ?_, ?_,
    acc₁, ?_, ?_⟩⟩
  · rw [cond, hs.rdx]
    have e : (BitVec.ofNat 64 (len - 256 * t) - 256#64).toNat = len - 256 * t - 256 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [e]
    simp only [Option.some.injEq, decide_eq_decide]
    omega
  · rw [di, hs.rdi, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 256 * t + 256 = 256 * (t + 1) by ring]
  · rw [si, hs.rsi, BitVec.add_assoc, BitVec.ofNat_add_ofNat, show 256 * t + 256 = 256 * (t + 1) by ring]
  · rw [dx, hs.rdx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · intro i hi
    rw [ctr i hi, show 16 * t + 16 + i = 16 * (t + 1) + i by ring]
  · rw [acc, hs.acc, ← ghashPoly_append, show 16 * (t + 1 - lag ENC) = 16 * (t - lag ENC) + 16 by omega,
      List.range_add, List.map_append, List.map_map]
    refine congrArg (ghashPoly _ _) (congrArg (_ ++ ·) (List.map_congr_left fun k hk => ?_))
    rw [List.mem_range] at hk
    simp only [Function.comp_apply, hashBlk]
    cases ENC with
    | false =>
      simp only [ghIn, Bool.false_eq_true, ite_false, lag, Nat.sub_zero]
      rw [rdv (k / 4) (by omega), inBlk, show (16 * t + k) / 4 = 4 * t + k / 4 by omega,
        show (16 * t + k) % 4 = k % 4 by omega]
    | true =>
      simp only [ghIn, ite_true, lag]
      rw [hs.last rfl (k / 4) (by omega) (k % 4) (by omega), Nat.add_assoc,
        show 4 * (k / 4) + k % 4 = k by omega]
  · intro hE v hv i hi
    rw [cip v hv i hi, rdv v hv, show 16 * (t + 1 - 1) + 4 * v + i = 16 * t + 4 * v + i by omega, outBlk,
      inBlk, show (16 * t + 4 * v + i) / 4 = 4 * t + v by omega, show (16 * t + 4 * v + i) % 4 = i by omega]
  · rw [mem, hs.mem, writeVectors_four]
    apply List.foldl_ext
    intro mm v hv
    have hv4 := List.mem_range.mp hv
    rw [ev v, show 256 * t + 64 * v = 64 * (4 * t + v) by ring, vec_out v hv4]

/-- The main loop of either kernel runs until fewer than 256 bytes remain
past its last pass. -/
theorem main_passes (ENC : Bool) {s₀ : S} {mem₀ : Mem} {buf base : Addr} {len : Nat} {alg : Algorithm}
    {kw : List (BitVec 32)} {icb h c₀ : Quad32} (C : MainCtx s₀ mem₀ buf len base alg kw h)
    (t : Nat) (s : S) (hs : MainPass ENC s₀ mem₀ buf len alg kw icb h c₀ t s) (ht : lag ENC ≤ t)
    (hroom : 256 * (t + 1) ≤ len) :
    ∃ out tr, Exec I (.loop (mainBody ENC) (.vg .ae)) s tr out ∧
      MainPass ENC s₀ mem₀ buf len alg kw icb h c₀ (len / 256) out := by
  obtain ⟨out, tr, hx, hI⟩ := loop_run (body := mainBody ENC) (c := .vg .ae)
    (fun u st => MainPass ENC s₀ mem₀ buf len alg kw icb h c₀ u st ∧ lag ENC ≤ u)
    (fun u => 256 * (u + 1) ≤ len) (fun u => decide (256 * (u + 2) ≤ len))
    (fun u st hI hR => by
      obtain ⟨out, tr, hx, hc, hp⟩ := main_step ENC C hI.1 hI.2 hR
      exact ⟨out, tr, hx, hc, hp, by omega⟩)
    (len / 256 - t - 1) t s ⟨hs, ht⟩
    (fun i hi => by omega)
    (fun i hi => by simp only [decide_eq_true_eq]; omega)
    (by simp only [decide_eq_false_iff_not, not_le]; omega)
  rw [show t + (len / 256 - t - 1) + 1 = len / 256 by omega] at hI
  exact ⟨out, tr, hx, hI.1⟩

end rind.x86_64.aesgcmavx512asm

/-- info: 'rind.x86_64.aesgcmavx512asm.main_passes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx512asm.main_passes
