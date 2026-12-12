module
public import Rind.VgAesInverse
public import RindIsa.X86_64.AesCbcVaes
public import VerifiedGarbage.Proof.Aes.X86_64.AesNi.Dec
public import VerifiedGarbage.Proof.Aes.X86_64.Vaes.Rounds
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Block
@[expose] public section

namespace Rind.X86_64.AesCbcVaes

open VG VG.X86_64 VG.Proof.Aes.X86_64.AesNi
open VG.Spec.Aes (bytesAt roundKey)
open Rind.Spec.Cbc (eqInvCipher eqInvRound)

/-- A block of unchanged VG instructions has the same behavior in rind. -/
theorem vgBlock {xs : List VG.X86_64.Instr} {s : Rind.X86_64.State} {Q : VG.X86_64.State → Prop}
    (h : WP VG.X86_64.isa (.block xs) s.vg Q) :
    WP Rind.X86_64.isa (.block (xs.map Instr.vg)) s (fun t => Q t.vg) := by
  induction xs generalizing s with
  | nil => exact WP.block_nil (WP.block_nil_iff.mp h)
  | cons i xs ih =>
    obtain ⟨t, he, hq⟩ := WP.block_cons_iff.mp h
    refine WP.block_cons_iff.mpr ⟨{ s with vg := t }, ?_, ih hq⟩
    change (VG.X86_64.exec i s.vg).map _ = _
    simp only [show VG.X86_64.exec i s.vg = some t from he, Option.map_some]

private theorem keyOp128_ok (regs : List XReg) (op : XBinOp) (a : MemOp) (s : Rind.X86_64.State)
    (hnd : regs.Nodup) (h8 : .xmm8 ∉ regs) (hin : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea a) 16) :
    WP Rind.X86_64.isa (.block (keyOp128 regs op a)) s fun t =>
      (∀ b ∈ regs, t.vg.xmm b = op.eval (s.vg.xmm b) (s.vg.mem.readW (s.vg.ea a) 128)) ∧
      XFrame (.xmm8 :: regs) s.vg t.vg := by
  simpa only [VG.Impl.Aes.X86_64.AesNi.keyOp, keyOp128, List.map_cons, List.map_map, Function.comp_def] using
    (vgBlock (s := s) (keyOp_ok regs op a s.vg hnd h8 hin))

private theorem keyOp256_ok (regs : List XReg) (op : VBinOp) (a : MemOp) (s : Rind.X86_64.State)
    (hnd : regs.Nodup) (h8 : .xmm8 ∉ regs) (hin : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea a) 16) :
    WP Rind.X86_64.isa (.block (keyOp256 regs op a)) s fun t =>
      (∀ b ∈ regs, ∀ l < 2, t.vg.lane b l = op.sse.eval (s.vg.lane b l) (s.vg.mem.readW (s.vg.ea a) 128)) ∧
      YFrame (.xmm8 :: regs) s.vg t.vg := by
  simpa only [VG.Impl.Aes.X86_64.Vaes.keyOpL, VG.Impl.Aes.X86_64.Vaes.keyLd,
    VG.Proof.Aes.X86_64.Vaes.lanes, keyOp256, List.map_cons, List.map_map, Function.comp_def] using
    (vgBlock (s := s) (VG.Proof.Aes.X86_64.Vaes.keyOpL_ok .l256 .xmm8 regs op a s.vg hnd h8 hin))

private theorem first_ea (s : VG.X86_64.State) : s.ea first = s.gpr .rdi := by
  simp [first, at_, VG.X86_64.State.ea]

private theorem middle_ea (s : VG.X86_64.State) {nr j : Nat} (hj : j ≤ nr)
    (hr : s.gpr .r10 = s.gpr .rdi + BitVec.ofNat 64 (16 * nr)) :
    s.ea (middle j) = s.gpr .rdi + BitVec.ofNat 64 (16 * (nr - j)) := by
  change s.gpr .r10 + BitVec.ofInt 64 (-(16 * (j : Int))) = _
  have hd : 16 * (j : Int) = ((16 * j : Nat) : Int) := by simp
  rw [hr, hd, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
    VG.Offset.ofNat_sub_ofNat (by omega), ← Nat.mul_sub_left_distrib]

private theorem last_ea (s : VG.X86_64.State) : s.ea last = s.gpr .r10 := by
  simp [last, at_, VG.X86_64.State.ea]

abbrev VgState := VG.X86_64.State

/-- A round's preservation of the schedule, address state, and registers
outside the blocks and the key register. `lanes` is one for SSE and two for VAES. -/
private structure RoundFrame (lanes : Nat) (regs : List XReg) (s t : VgState) : Prop where
  gpr : t.gpr = s.gpr
  mem : t.mem = s.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr
  lane : ∀ b ∉ regs, ∀ l < lanes, t.lane b l = s.lane b l

private theorem RoundFrame.refl (lanes : Nat) (regs : List XReg) (s : VgState) :
    RoundFrame lanes regs s s := ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

private theorem RoundFrame.trans {lanes : Nat} {regs : List XReg} {s t u : VgState}
    (h : RoundFrame lanes regs s t) (h' : RoundFrame lanes regs t u) :
    RoundFrame lanes regs s u :=
  ⟨h'.gpr.trans h.gpr, h'.mem.trans h.mem, h'.rd.trans h.rd, h'.wr.trans h.wr,
    fun b hb l hl => (h'.lane b hb l hl).trans (h.lane b hb l hl)⟩

private def keyWord (s : VgState) (j : Nat) : BitVec 128 :=
  s.mem.readW (s.gpr .rdi + BitVec.ofNat 64 (16 * j)) 128

/-- All round keys at `rdi` are readable. -/
def KeyReadable (s : VG.X86_64.State) (nr : Nat) : Prop :=
  ∀ j ≤ nr, InRegions (s.rd ++ s.wr) (s.gpr .rdi + BitVec.ofNat 64 (16 * j)) 16

private theorem RoundFrame.keyReadable {lanes : Nat} {regs : List XReg} {nr : Nat} {s t : VgState}
    (h : RoundFrame lanes regs s t) (hk : KeyReadable s nr) : KeyReadable t nr := by
  intro j hj
  rw [h.rd, h.wr, h.gpr]
  exact hk j hj

private theorem RoundFrame.keyWord_eq {lanes : Nat} {regs : List XReg} {s t : VgState}
    (h : RoundFrame lanes regs s t) (j : Nat) : keyWord t j = keyWord s j := by
  simp only [keyWord, h.gpr, h.mem]

private def RoundOp (lanes : Nat) (regs : List XReg) (op : XBinOp) (code : MemOp → List Instr) : Prop :=
  ∀ (s : Rind.X86_64.State) (a : MemOp),
    InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea a) 16 →
    WP Rind.X86_64.isa (.block (code a)) s fun t =>
      (∀ b ∈ regs, ∀ l < lanes, t.vg.lane b l = op.eval (s.vg.lane b l) (s.vg.mem.readW (s.vg.ea a) 128)) ∧
        RoundFrame lanes (.xmm8 :: regs) s.vg t.vg

private theorem sseRoundOp (regs : List XReg) (op : XBinOp) (hnd : regs.Nodup) (h8 : .xmm8 ∉ regs) :
    RoundOp 1 regs op (keyOp128 regs op) := by
  intro s a ha
  refine WP.mono (keyOp128_ok regs op a s hnd h8 ha) fun t ⟨h, hf⟩ => ?_
  refine ⟨fun b hb l hl => ?_, ⟨hf.gpr, hf.mem, hf.rd, hf.wr, fun b hb l hl => ?_⟩⟩
  · have : l = 0 := by omega
    subst l
    exact h b hb
  · have : l = 0 := by omega
    subst l
    exact hf.xmm b hb

private theorem vaesRoundOp (regs : List XReg) (op : VBinOp) (hnd : regs.Nodup) (h8 : .xmm8 ∉ regs) :
    RoundOp 2 regs op.sse (keyOp256 regs op) := by
  intro s a ha
  exact WP.mono (keyOp256_ok regs op a s hnd h8 ha) fun _ ⟨h, hf⟩ =>
    ⟨h, ⟨hf.gpr, hf.mem, hf.rd, hf.wr, hf.lane⟩⟩

private theorem keyOpAt_ok {lanes : Nat} {regs : List XReg} {op : XBinOp}
    {code : MemOp → List Instr} (hOp : RoundOp lanes regs op code) {nr j : Nat}
    {s : Rind.X86_64.State} (hk : KeyReadable s.vg nr) (hj : j ≤ nr) (a : MemOp)
    (ha : s.vg.ea a = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * j)) :
    WP Rind.X86_64.isa (.block (code a)) s fun t =>
      (∀ b ∈ regs, ∀ l < lanes, t.vg.lane b l = op.eval (s.vg.lane b l) (keyWord s.vg j)) ∧
        RoundFrame lanes (.xmm8 :: regs) s.vg t.vg := by
  refine WP.mono (hOp s a (by rw [ha]; exact hk j hj)) fun _ ⟨h, hf⟩ => ?_
  exact ⟨by simpa only [keyWord, ha] using h, hf⟩

/-- Consecutive inverse rounds read the transformed keys in memory. The
program indexes their displacements by the original, descending key number. -/
private theorem middleRun_ok {lanes : Nat} {regs : List XReg} {nr : Nat}
    {dec : MemOp → List Instr} (hDec : RoundOp lanes regs .aesdec dec)
    (js : List Nat) (s : Rind.X86_64.State) (hj : ∀ j ∈ js, j ≤ nr)
    (hk : KeyReadable s.vg nr) (hr : s.vg.gpr .r10 = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * nr)) :
    WP Rind.X86_64.isa (.block (js.flatMap fun j => dec (middle j))) s fun t =>
      (∀ b ∈ regs, ∀ l < lanes, t.vg.lane b l =
        js.foldl (fun x j => XBinOp.eval .aesdec x (keyWord s.vg (nr - j))) (s.vg.lane b l)) ∧
        RoundFrame lanes (.xmm8 :: regs) s.vg t.vg := by
  induction js generalizing s with
  | nil => exact WP.block_nil ⟨fun _ _ _ _ => rfl, RoundFrame.refl _ _ _⟩
  | cons j js ih =>
    have hj' : j ≤ nr := hj j (by simp)
    rw [List.flatMap_cons, WP.block_append_iff]
    refine WP.mono (keyOpAt_ok hDec hk (Nat.sub_le _ _) _ (middle_ea _ hj' hr))
      fun u ⟨hu, hfu⟩ => ?_
    refine WP.mono (ih u (fun k hk => hj k (List.mem_cons_of_mem _ hk)) (hfu.keyReadable hk)
      (by rwa [hfu.gpr])) fun t ⟨ht, hft⟩ => ?_
    refine ⟨fun b hb l hl => ?_, hfu.trans hft⟩
    simp only [ht b hb l hl, hfu.keyWord_eq, hu b hb l hl, List.foldl_cons]

private theorem aesdec_eqInvRound (x k : BitVec 128) (rk : List Byte)
    (hk : ∀ i < 16, byte k i = rk.getD i 0) :
    st (XBinOp.eval .aesdec x k) = eqInvRound (st x) rk := by
  change st (XBinOp.eval .pxor (aesInvMixColumns (aesMapBytes aesInvSbox (aesInvShiftRows x))) k) = _
  rw [pxor_st _ _ _ hk, st_aesimc, st_invSub, eqInvRound]

private def decWord (nr : Nat) (key : Nat → BitVec 128) (x : BitVec 128) : BitVec 128 :=
  let x := XBinOp.eval .pxor x (key 0)
  let x := (List.range (nr - 1)).foldl (fun x j => XBinOp.eval .aesdec x (key (j + 1))) x
  XBinOp.eval .aesdeclast x (key nr)

private theorem cmpRsi_ok (lanes : Nat) (regs : List XReg) (s : Rind.X86_64.State) (c : BitVec 32) :
    WP Rind.X86_64.isa (.block [.vg (.alu .cmp .rsi (.imm c))]) s fun t =>
      t.vg.zf = some (s.vg.gpr .rsi - c.signExtend 64 == 0) ∧ RoundFrame lanes regs s.vg t.vg ∧
        (∀ b l, t.vg.lane b l = s.vg.lane b l) := by
  rw [WP.block_cons_iff]
  exact ⟨_, rfl, WP.block_nil ⟨rfl, ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, fun _ _ => rfl⟩⟩

private theorem pair_flatMap (dec : MemOp → List Instr) (a b : Nat) :
    dec (middle a) ++ dec (middle b) = [a, b].flatMap fun j => dec (middle j) := by
  simp

private def extra (nr : Nat) : List Nat :=
  if nr = 10 then [] else if nr = 12 then [11, 10] else [13, 12, 11, 10]

private theorem extraRounds_ok {lanes : Nat} {regs : List XReg} {nr : Nat}
    {dec : MemOp → List Instr} (hDec : RoundOp lanes regs .aesdec dec)
    (s : Rind.X86_64.State) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14)
    (hk : KeyReadable s.vg nr) (hr : s.vg.gpr .r10 = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * nr))
    (hs : s.vg.gpr .rsi = BitVec.ofNat 64 nr) (hz : s.vg.zf = some (decide (nr = 10))) :
    WP Rind.X86_64.isa (extraRounds dec) s fun t =>
      (∀ b ∈ regs, ∀ l < lanes, t.vg.lane b l =
        (extra nr).foldl (fun x j => XBinOp.eval .aesdec x (keyWord s.vg (nr - j))) (s.vg.lane b l)) ∧
        RoundFrame lanes (.xmm8 :: regs) s.vg t.vg := by
  unfold extraRounds
  refine WP.ite _ (by exact hz) (fun h => ?_) (fun h => ?_)
  · have he : nr = 10 := of_decide_eq_true h
    subst nr
    exact WP.block_nil ⟨fun _ _ _ _ => rfl, RoundFrame.refl _ _ _⟩
  · have hn : nr ≠ 10 := of_decide_eq_false h
    refine WP.seq (WP.mono (cmpRsi_ok lanes (.xmm8 :: regs) s 12) fun u ⟨hzu, hfu, hu⟩ => ?_)
    have hcheck : u.vg.zf = some (decide (nr = 12)) := by
      rw [hzu, hs]
      rcases hnr with rfl | rfl | rfl <;> decide
    refine WP.seq (WP.ite _ (by exact hcheck) (fun h => ?_) (fun h => ?_))
    · have he : nr = 12 := of_decide_eq_true h
      subst nr
      refine WP.block_nil ?_
      rw [pair_flatMap]
      refine WP.mono (middleRun_ok hDec [11, 10] u (by decide) (hfu.keyReadable hk) (by rwa [hfu.gpr]))
        fun t ⟨ht, hft⟩ => ⟨fun b hb l hl => ?_, hfu.trans hft⟩
      simpa only [show extra 12 = [11, 10] from rfl, hfu.keyWord_eq, hu] using ht b hb l hl
    · have hn' : nr ≠ 12 := of_decide_eq_false h
      have he : nr = 14 := by omega
      subst nr
      rw [pair_flatMap]
      refine WP.mono (middleRun_ok hDec [13, 12] u (by decide) (hfu.keyReadable hk) (by rwa [hfu.gpr]))
        fun v ⟨hv, hfv⟩ => ?_
      have hf := hfu.trans hfv
      rw [pair_flatMap]
      refine WP.mono (middleRun_ok hDec [11, 10] v (by decide) (hf.keyReadable hk) (by rwa [hf.gpr]))
        fun t ⟨ht, hft⟩ => ⟨fun b hb l hl => ?_, hf.trans hft⟩
      rw [show extra 14 = [13, 12] ++ [11, 10] from rfl, List.foldl_append, ht b hb l hl, hv b hb l hl]
      simp only [hf.keyWord_eq, hfu.keyWord_eq, hu]

private theorem roundsWord_ok {lanes : Nat} {regs : List XReg} {nr : Nat}
    {pre dec decLast : MemOp → List Instr} (hPre : RoundOp lanes regs .pxor pre)
    (hDec : RoundOp lanes regs .aesdec dec) (hLast : RoundOp lanes regs .aesdeclast decLast)
    (s : Rind.X86_64.State) (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (hk : KeyReadable s.vg nr)
    (hr : s.vg.gpr .r10 = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * nr))
    (hs : s.vg.gpr .rsi = BitVec.ofNat 64 nr) :
    WP Rind.X86_64.isa (rounds pre dec decLast) s fun t =>
      (∀ b ∈ regs, ∀ l < lanes, t.vg.lane b l = decWord nr (keyWord s.vg) (s.vg.lane b l)) ∧
        RoundFrame lanes (.xmm8 :: regs) s.vg t.vg := by
  let tail := (List.range 9).map (9 - ·)
  have htail : ∀ j ∈ tail, j ≤ nr := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
    omega
  unfold rounds
  refine WP.seq ?_
  rw [WP.block_append_iff]
  refine WP.mono (keyOpAt_ok hPre hk (Nat.zero_le _) first (by simpa using first_ea s.vg))
    fun u ⟨hu, hfu⟩ => ?_
  refine WP.mono (cmpRsi_ok lanes (.xmm8 :: regs) u 10) fun v ⟨hz, hfv, hv⟩ => ?_
  have hf := hfu.trans hfv
  have hcheck : v.vg.zf = some (decide (nr = 10)) := by
    rw [hz, hfu.gpr, hs]
    rcases hnr with rfl | rfl | rfl <;> decide
  refine WP.seq (WP.mono (extraRounds_ok hDec v hnr (hf.keyReadable hk) (by rwa [hf.gpr])
    (by rwa [hf.gpr]) hcheck) fun w ⟨hw, hfw⟩ => ?_)
  have hfw' := hf.trans hfw
  rw [WP.block_append_iff, show (List.range 9).flatMap (fun j => dec (middle (9 - j))) =
    tail.flatMap (dec ∘ middle) by simp [tail, List.flatMap_map, Function.comp_def]]
  refine WP.mono (middleRun_ok hDec tail w htail (hfw'.keyReadable hk) (by rwa [hfw'.gpr]))
    fun x ⟨hx, hfx⟩ => ?_
  have hfx' := hfw'.trans hfx
  refine WP.mono (keyOpAt_ok hLast (hfx'.keyReadable hk) (Nat.le_refl _) last
    (by rw [last_ea, hfx'.gpr, hr])) fun t ⟨ht, hft⟩ => ⟨fun b hb l hl => ?_, hfx'.trans hft⟩
  rw [ht b hb l hl, hx b hb l hl, hw b hb l hl, hv, hu b hb l hl]
  simp only [hfx'.keyWord_eq, hfw'.keyWord_eq, hf.keyWord_eq]
  rw [← List.foldl_append]
  have indices : ((extra nr ++ tail).map (nr - ·)) = (List.range (nr - 1)).map (· + 1) := by
    rcases hnr with rfl | rfl | rfl <;> decide
  have step := congrArg (fun js => js.foldl (fun a j => XBinOp.eval .aesdec a (keyWord s.vg j))
    (XBinOp.eval .pxor (s.vg.lane b l) (keyWord s.vg 0))) indices
  simp only [List.foldl_map] at step
  rw [step]
  rfl

private theorem middleRounds (nr : Nat) (key : Nat → BitVec 128) (w : List Byte)
    (hk : ∀ j ≤ nr, ∀ i < 16, byte (key j) i = (roundKey w j).getD i 0)
    (js : List Nat) (hjs : ∀ j ∈ js, j + 1 ≤ nr) (x : BitVec 128) :
    st (js.foldl (fun x j => XBinOp.eval .aesdec x (key (j + 1))) x) =
      js.foldl (fun s j => eqInvRound s (roundKey w (j + 1))) (st x) := by
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    simp only [List.foldl_cons]
    rw [ih (fun k hk => hjs k (List.mem_cons_of_mem _ hk)),
      aesdec_eqInvRound _ _ _ (hk _ (hjs j (by simp)))]

private theorem decWord_eqInvCipher (m : VG.Mem) (p : Addr) (nr : Nat) (x : BitVec 128) :
    st (decWord nr (fun j => m.readW (p + BitVec.ofNat 64 (16 * j)) 128) x) =
      eqInvCipher nr (bytesAt m p (16 * (nr + 1))) (st x) := by
  let key (j : Nat) := m.readW (p + BitVec.ofNat 64 (16 * j)) 128
  let w := bytesAt m p (16 * (nr + 1))
  have hk (j : Nat) (hj : j ≤ nr) : ∀ i < 16, byte (key j) i = (roundKey w j).getD i 0 := by
    simpa only [key, w, BitVec.ofInt_natCast] using
      (byte_roundKey m p (L := 16 * (nr + 1)) (j := j) (by omega))
  change st (decWord nr key x) = eqInvCipher nr w (st x)
  simp only [decWord, eqInvCipher]
  rw [aesdeclast_st _ _ _ (hk nr (Nat.le_refl _)),
    middleRounds nr key w hk _ (fun j hj => by have := List.mem_range.mp hj; omega),
    pxor_st _ _ _ (hk 0 (Nat.zero_le _))]

/-- The AES-NI stages decrypt one block per register with the transformed keys. -/
theorem aesDec128_ok (regs : List XReg) (hnd : regs.Nodup) (h8 : .xmm8 ∉ regs)
    {nr : Nat} (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (s : Rind.X86_64.State) (hk : KeyReadable s.vg nr)
    (hr : s.vg.gpr .r10 = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * nr))
    (hs : s.vg.gpr .rsi = BitVec.ofNat 64 nr) :
    WP Rind.X86_64.isa (aesDec128 regs) s fun t =>
      (∀ b ∈ regs, st (t.vg.xmm b) = eqInvCipher nr
        (bytesAt s.vg.mem (s.vg.gpr .rdi) (16 * (nr + 1))) (st (s.vg.xmm b))) ∧
        XFrame (.xmm8 :: regs) s.vg t.vg := by
  refine WP.mono (roundsWord_ok (sseRoundOp regs .pxor hnd h8) (sseRoundOp regs .aesdec hnd h8)
    (sseRoundOp regs .aesdeclast hnd h8) s hnr hk hr hs) fun _ ⟨h, hf⟩ => ?_
  refine ⟨fun b hb => ?_, ⟨hf.gpr, hf.mem, hf.rd, hf.wr, fun b hb => hf.lane b hb 0 (by decide)⟩⟩
  rw [← show ∀ u : VgState, u.lane b 0 = u.xmm b from fun _ => rfl, h b hb 0 (by decide)]
  exact decWord_eqInvCipher _ _ _ _

/-- The VAES stages decrypt two blocks per register with the transformed keys. -/
theorem aesDec256_ok (regs : List XReg) (hnd : regs.Nodup) (h8 : .xmm8 ∉ regs)
    {nr : Nat} (hnr : nr = 10 ∨ nr = 12 ∨ nr = 14) (s : Rind.X86_64.State) (hk : KeyReadable s.vg nr)
    (hr : s.vg.gpr .r10 = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * nr))
    (hs : s.vg.gpr .rsi = BitVec.ofNat 64 nr) :
    WP Rind.X86_64.isa (aesDec256 regs) s fun t =>
      (∀ b ∈ regs, ∀ l < 2, st (t.vg.lane b l) = eqInvCipher nr
        (bytesAt s.vg.mem (s.vg.gpr .rdi) (16 * (nr + 1))) (st (s.vg.lane b l))) ∧
        YFrame (.xmm8 :: regs) s.vg t.vg := by
  refine WP.mono (roundsWord_ok (vaesRoundOp regs .vpxor hnd h8) (vaesRoundOp regs .vaesdec hnd h8)
    (vaesRoundOp regs .vaesdeclast hnd h8) s hnr hk hr hs) fun _ ⟨h, hf⟩ => ?_
  refine ⟨fun b hb l hl => ?_, ⟨hf.gpr, hf.mem, hf.rd, hf.wr, hf.lane⟩⟩
  rw [h b hb l hl]
  exact decWord_eqInvCipher _ _ _ _

end Rind.X86_64.AesCbcVaes
