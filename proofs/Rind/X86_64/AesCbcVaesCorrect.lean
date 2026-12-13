module
public import Rind.X86_64.AesCbcVaesRounds
import VerifiedGarbage.Proof.AesCbc.Decrypt
import VerifiedGarbage.Proof.AesCbc.Spec
import VerifiedGarbage.Proof.AesCbc.X86_64.Decrypt
import VerifiedGarbage.Proof.AesCbc.X86_64.VaesDecrypt
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
@[expose] public section

namespace Rind.X86_64.AesCbcVaes

open VG VG.X86_64
open VG.Proof.Aes.X86_64.AesNi hiding blk
open VG.Proof.AesCbc.X86_64 (W R Iv Dp N S schR ivR dataR scrR blk blks iv0)
open VG.Proof.AesCbc.X86_64.Decrypt (DataInv chaining list_getD vector_listD chaining_bytes)
open VG.Proof.AesCbc (decrypt_getD length_decrypt getElem_blocksAt length_blocksAt bytesAt_toList)
open VG.Spec.Aes (bytesAt stateAt)
open Rind.Spec.Cbc (eqInvCipher InvKeySchedule)

/-- The buffers and round count needed by the in-place CBC program. -/
private structure CbcPre (s : VgState) : Prop where
  rd : s.rd = [schR s]
  wr : s.wr = [ivR s, dataR s, scrR s]
  sch_data : (schR s).Disjoint (dataR s)
  iv_data : (ivR s).Disjoint (dataR s)
  iv_scr : (ivR s).Disjoint (scrR s)
  data_scr : (dataR s).Disjoint (scrR s)
  data_wrap : (Dp s).toNat + 16 * N s ≤ 2 ^ 64
  rounds : R s = 10 ∨ R s = 12 ∨ R s = 14

private def schedule (s : VgState) : List Byte := bytesAt s.mem (W s) (16 * (R s + 1))

private def output (s : VgState) (k : Nat) : Spec.Aes.State :=
  Vector.ofFn fun i =>
    (eqInvCipher (R s) (schedule s) (stateAt s.mem (blk s k))).getD i 0 ^^^ byte (chaining s k) i

/-- `c` blocks are decrypted. `p` becomes `c` once the group advances the
pointer, and `xmm15` retains the last ciphertext for the next group. -/
private structure Inv (s₀ : VgState) (c p : Nat) (s : VgState) : Prop where
  le : c ≤ N s₀
  rdi : s.gpr .rdi = W s₀
  rsi : s.gpr .rsi = s₀.gpr .rsi
  r10 : s.gpr .r10 = W s₀ + BitVec.ofNat 64 (16 * R s₀)
  r11 : s.gpr .r11 = Iv s₀
  rdx : s.gpr .rdx = blk s₀ p
  rcx : s.gpr .rcx = BitVec.ofNat 64 (N s₀ - p)
  chain : s.xmm .xmm15 = chaining s₀ c
  data : DataInv s₀.mem s.mem (Dp s₀) (N s₀) c (output s₀)
  frame : Frame [dataR s₀] s₀.mem s.mem
  rd : s.rd = s₀.rd
  wr : s.wr = s₀.wr

private theorem keys_readable {s₀ s : VgState} (hp : CbcPre s₀)
    (hg : s.gpr .rdi = W s₀) (hr : s.rd = s₀.rd) (hw : s.wr = s₀.wr) : KeyReadable s (R s₀) := by
  intro j hj
  rw [hg, hr, hw, hp.rd]
  have hround := hp.rounds
  exact ⟨schR s₀, by simp, Offset.contains_base _ (by omega) (by omega)⟩

private theorem schedule_eq {s₀ s : VgState} {c p : Nat} (hp : CbcPre s₀) (hi : Inv s₀ c p s) :
    bytesAt s.mem (s.gpr .rdi) (16 * (R s₀ + 1)) = schedule s₀ := by
  rw [hi.rdi, schedule]
  have hround := hp.rounds
  exact VG.Proof.Cmac.bytesAt_frame hi.frame (fun r hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact hp.sch_data.sub_left (Region.sub_prefix (by omega))) (by omega)

private theorem Inv.afterStores {s₀ s t : VgState} {c p k : Nat} (hi : Inv s₀ c p s) (hk : k ≤ N s₀)
    (hg : t.gpr = s.gpr) (hr : t.rd = s.rd) (hw : t.wr = s.wr) (hf : Frame [dataR s₀] s.mem t.mem)
    (hd : DataInv s₀.mem t.mem (Dp s₀) (N s₀) k (output s₀))
    (hx : t.xmm .xmm15 = chaining s₀ k) : Inv s₀ k p t :=
  ⟨hk, hg ▸ hi.rdi, hg ▸ hi.rsi, hg ▸ hi.r10, hg ▸ hi.r11, hg ▸ hi.rdx, hg ▸ hi.rcx,
    hx, hd, hi.frame.trans hf, hr.trans hi.rd, hw.trans hi.wr⟩

private theorem combine_block {s₀ : VgState} {j : Nat} {v : BitVec 128}
    (h : st v = eqInvCipher (R s₀) (schedule s₀) (stateAt s₀.mem (blk s₀ j))) :
    st (v ^^^ chaining s₀ j) = output s₀ j := by
  apply st_ext
  intro i hi
  rw [getD_st _ hi, byte_xor, ← getD_st _ hi, h, output, getD_ofFn hi]

private theorem group128_ok {s₀ : VgState} {s : Rind.X86_64.State} (hp : CbcPre s₀) (rs : List XReg)
    (hrs : rs = regs8 ∨ rs = [.xmm0]) {c : Nat} (hc : c + rs.length ≤ N s₀) (hi : Inv s₀ c c s.vg)
    (after : List Instr) {Q : Rind.X86_64.State → Prop}
    (hQ : ∀ t, Inv s₀ (c + rs.length) c t.vg → WP Rind.X86_64.isa (.block after) t Q) :
    WP Rind.X86_64.isa (group rs after) s Q := by
  have hnd : rs.Nodup := by rcases hrs with rfl | rfl <;> decide
  have h8 : .xmm8 ∉ rs := by rcases hrs with rfl | rfl <;> decide
  have h15 : .xmm15 ∉ rs := by rcases hrs with rfl | rfl <;> decide
  have hlen := hp.data_wrap
  have addr (k : Nat) : s.vg.gpr .rdx + BitVec.ofNat 64 (16 * (0 + k)) = blk s₀ (c + k) := by
    rw [hi.rdx, blk, blk, Offset.add_add_eq _ (c := 16 * (c + k)) (by omega)]
  refine WP.seq (WP.mono (vgBlock (loadData_ok rs 0 s.vg hnd (fun k hk => by
    rw [ofInt_natCast, addr k, hi.rd, hi.wr, hp.wr]
    exact ⟨dataR s₀, by simp, Offset.contains_base _ (by omega) (by omega)⟩)))
    fun u ⟨hl, gl, ml, rl, wl, xl⟩ => ?_)
  refine WP.seq (WP.mono (aesDec128_ok rs hnd h8 hp.rounds u
    (keys_readable hp (gl ▸ hi.rdi) (rl.trans hi.rd) (wl.trans hi.wr))
    (by rw [gl, hi.r10, hi.rdi]) (by rw [gl, hi.rsi]; simp [R])) fun v ⟨ha, fa⟩ => ?_)
  have gv := fa.gpr.trans gl
  have mv := fa.mem.trans ml
  have hx : v.vg.xmm .xmm15 = chaining s₀ c := by rw [fa.xmm _ (by simp [h15]), xl _ h15, hi.chain]
  rw [WP.block_append_iff]
  refine WP.mono (vgBlock (VG.Proof.AesCbc.X86_64.Decrypt.finishData_ok
    (m₀ := s₀.mem) (D := Dp s₀) (n := N s₀) (c := c) (F := output s₀) (chain := chaining s₀)
    (by omega) (fun _ _ => rfl) rs 0 v.vg hnd h15 (gv ▸ hi.rdx) (by simpa using hc)
    (by rw [fa.wr, wl, hi.wr, hp.wr]; simp) (by simpa only [mv, Nat.add_zero] using hi.data) (by simpa using hx)
    (fun k hk => by
      have he := ha _ (List.getElem_mem hk)
      rw [ml, gl, schedule_eq hp hi, hl k hk, addr k, hi.data _ (by omega), ite_eq_right (by omega)] at he
      exact combine_block he))) fun t ⟨hd, hchain, hf, hg, hr, hw, _, _⟩ => ?_
  rw [mv] at hf
  exact hQ t (hi.afterStores hc (hg.trans gv) (hr.trans (fa.rd.trans rl)) (hw.trans (fa.wr.trans wl))
    hf (by simpa using hd) (by simpa using hchain))

private theorem group256_ok {s₀ : VgState} {s : Rind.X86_64.State} (hp : CbcPre s₀)
    {c : Nat} (hc : c + 16 ≤ N s₀) (hi : Inv s₀ c c s.vg) (after : List Instr)
    {Q : Rind.X86_64.State → Prop}
    (hQ : ∀ t, Inv s₀ (c + 16) c t.vg → WP Rind.X86_64.isa (.block after) t Q) :
    WP Rind.X86_64.isa (.seq (.block (loadData256 regs8 0))
      (.seq (aesDec256 regs8) (.block (finishData256 regs8 0 ++ after)))) s Q := by
  have hnd : regs8.Nodup := by decide
  have hlen := hp.data_wrap
  have addr (k l : Nat) :
      s.vg.gpr .rdx + BitVec.ofNat 64 (16 * (2 * (0 + k) + l)) = blk s₀ (c + 2 * k + l) := by
    rw [hi.rdx, blk, blk, Offset.add_add_eq _ (c := 16 * (c + 2 * k + l)) (by omega)]
  refine WP.seq (WP.mono (vgBlock (VG.Proof.Aes.X86_64.VaesBlocks.loadData_ok regs8 0 s.vg hnd (fun k hk => by
    have hk' : k < 8 := hk
    rw [ofInt_natCast, hi.rdx, blk, Offset.add_add_eq _ (c := 16 * c + 32 * (0 + k)) (by omega),
      hi.rd, hi.wr, hp.wr]
    exact ⟨dataR s₀, by simp, Offset.contains_base _ (by omega) (by omega)⟩)))
    fun u ⟨hl, gl, ml, rl, wl, xl⟩ => ?_)
  refine WP.seq (WP.mono (aesDec256_ok regs8 hnd (by decide) hp.rounds u
    (keys_readable hp (gl ▸ hi.rdi) (rl.trans hi.rd) (wl.trans hi.wr))
    (by rw [gl, hi.r10, hi.rdi]) (by rw [gl, hi.rsi]; simp [R])) fun v ⟨ha, fa⟩ => ?_)
  have gv := fa.gpr.trans gl
  have mv := fa.mem.trans ml
  have hx : v.vg.xmm .xmm15 = chaining s₀ c := by
    rw [← show ∀ t : VgState, t.lane .xmm15 0 = t.xmm .xmm15 from fun _ => rfl,
      fa.lane _ (by decide) 0 (by decide), xl _ (by decide) 0 (by decide)]
    exact hi.chain
  rw [WP.block_append_iff]
  refine WP.mono (vgBlock (VG.Proof.AesCbc.X86_64.VaesDecrypt.finishData_ok
    (m₀ := s₀.mem) (D := Dp s₀) (n := N s₀) (c := c) (F := output s₀) (chain := chaining s₀)
    (by omega) (fun _ _ => rfl) regs8 0 v.vg hnd (by decide) (by decide) (gv ▸ hi.rdx)
    (by change c + 16 ≤ N s₀; exact hc) (by rw [fa.wr, wl, hi.wr, hp.wr]; simp)
    (by simpa only [mv, Nat.mul_zero, Nat.add_zero] using hi.data) (by simpa using hx) (fun k hk l hl' => by
      have hk' : k < 8 := hk
      have he := ha _ (List.getElem_mem hk) l hl'
      rw [ml, gl, schedule_eq hp hi, hl k hk l hl', addr k l, hi.data _ (by omega), ite_eq_right (by omega)] at he
      simpa using combine_block he))) fun t ⟨hd, hchain, hf, hg, hr, hw, _⟩ => ?_
  rw [mv] at hf
  exact hQ t (hi.afterStores hc (hg.trans gv) (hr.trans (fa.rd.trans rl)) (hw.trans (fa.wr.trans wl))
    hf (by simpa [regs8] using hd) (by simpa [regs8] using hchain))

private theorem setup_ok (s : Rind.X86_64.State) (hp : CbcPre s.vg) :
    WP Rind.X86_64.isa (.block setup) s fun t =>
      Inv s.vg 0 0 t.vg ∧ t.vg.cf = some (decide (N s.vg < 16)) := by
  have hin : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdx) 16 := by
    rw [hp.wr]
    exact ⟨ivR s.vg, by simp, Region.contains_self _ _⟩
  have haz (p : Addr) : p + BitVec.ofInt 64 0 = p := by bv_omega
  refine vgBlock (s := s) (Q := fun t => Inv s.vg 0 0 t ∧ t.cf = some (decide (N s.vg < 16))) (xs :=
    [.mov .r11 (.reg .rdx), .mov .rdx (.reg .rcx), .mov .rcx (.reg .r8), .movdquLoad .xmm15 (at_ .r11 0),
     .mov .r10 (.reg .rsi), .alu .add .r10 (.reg .r10), .alu .add .r10 (.reg .r10),
     .alu .add .r10 (.reg .r10), .alu .add .r10 (.reg .r10), .alu .add .r10 (.reg .rdi), .alu .cmp .rcx (.imm 16)]) ?_
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, VG.X86_64.isa, VG.X86_64.exec, readSrc, execAlu,
    arithFlags, VG.X86_64.State.setFlags, VG.X86_64.State.setReg, at_, VG.X86_64.State.ea,
    VG.X86_64.State.load128, VG.X86_64.State.setXmm, reduceCtorEq, ↓reduceIte, haz, hin,
    Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨⟨Nat.zero_le _, rfl, rfl, ?_, rfl, ?_, ?_, rfl, ?_, Frame.refl _ _, rfl, rfl⟩, rfl⟩
  · change _ = s.vg.gpr .rdi + BitVec.ofNat 64 (16 * (s.vg.gpr .rsi).toNat)
    simp only [ite_true]
    bv_omega
  · simp [blk]
  · simp [N]
  · intro k hk
    rw [ite_eq_right (Nat.not_lt_zero k)]

private theorem advance_ok {s₀ : VgState} {s : Rind.X86_64.State} {c g : Nat}
    (hi : Inv s₀ (c + g) c s.vg) (hg : g = 8 ∨ g = 16) :
    WP Rind.X86_64.isa (.block
      [.vg (.alu .add .rdx (.imm (BitVec.ofNat 32 (16 * g)))),
       .vg (.alu .sub .rcx (.imm (BitVec.ofNat 32 g))), .vg (.alu .cmp .rcx (.imm (BitVec.ofNat 32 g)))]) s fun t =>
      Inv s₀ (c + g) (c + g) t.vg ∧ t.vg.cf = some (decide (N s₀ - (c + g) < g)) := by
  have hstep : (BitVec.ofNat 32 (16 * g)).signExtend 64 = BitVec.ofNat 64 (16 * g) := by
    rcases hg with rfl | rfl <;> decide
  have hgroup : (BitVec.ofNat 32 g).signExtend 64 = BitVec.ofNat 64 g := by
    rcases hg with rfl | rfl <;> decide
  have hn : N s₀ < 2 ^ 64 := (s₀.gpr .r8).isLt
  have hle := hi.le
  have hsub : BitVec.ofNat 64 (N s₀ - c) - BitVec.ofNat 64 g = BitVec.ofNat 64 (N s₀ - (c + g)) := by
    bv_omega
  have haddr : blk s₀ c + BitVec.ofNat 64 (16 * g) = blk s₀ (c + g) := by
    simp only [blk]
    exact Offset.add_add_eq _ (by omega)
  refine vgBlock (s := s)
    (Q := fun t => Inv s₀ (c + g) (c + g) t ∧ t.cf = some (decide (N s₀ - (c + g) < g)))
    (xs := [.alu .add .rdx (.imm (BitVec.ofNat 32 (16 * g))),
    .alu .sub .rcx (.imm (BitVec.ofNat 32 g)), .alu .cmp .rcx (.imm (BitVec.ofNat 32 g))]) ?_
  apply WP.of_runBlock
  simp only [reduceCtorEq, ↓reduceIte, runBlock_cons, runStep_some, runBlock_nil, VG.X86_64.isa, VG.X86_64.exec,
    execAlu, readSrc, arithFlags, VG.X86_64.State.setFlags, VG.X86_64.State.setReg,
    hstep, hgroup, hi.rdx, hi.rcx, hsub, haddr, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨⟨hi.le, hi.rdi, hi.rsi, hi.r10, hi.r11, rfl, rfl, hi.chain, hi.data, hi.frame, hi.rd, hi.wr⟩, ?_⟩
  have hg' : g < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg', Nat.mod_eq_of_lt (show N s₀ - (c + g) < 2 ^ 64 by omega)]

private theorem blocks16_ok {s₀ : VgState} {s : Rind.X86_64.State} (hp : CbcPre s₀)
    {c : Nat} (hc : c + 16 ≤ N s₀) (hi : Inv s₀ c c s.vg) :
    WP Rind.X86_64.isa blocks16 s fun t =>
      Inv s₀ (c + 16) (c + 16) t.vg ∧ t.vg.cf = some (decide (N s₀ - (c + 16) < 16)) :=
  group256_ok hp hc hi _ fun _ h => advance_ok h (.inr rfl)

private theorem blocks8_ok {s₀ : VgState} {s : Rind.X86_64.State} (hp : CbcPre s₀)
    {c : Nat} (hc : c + 8 ≤ N s₀) (hi : Inv s₀ c c s.vg) :
    WP Rind.X86_64.isa blocks8 s fun t =>
      Inv s₀ (c + 8) (c + 8) t.vg ∧ t.vg.cf = some (decide (N s₀ - (c + 8) < 8)) :=
  group128_ok hp regs8 (.inl rfl) hc hi _ fun _ h => advance_ok h (.inl rfl)

private theorem wide_ok {s₀ : VgState} {s : Rind.X86_64.State} {p : Nat} {body : Prog Rind.X86_64.isa}
    {g : Nat} (hg : 0 < g) (hi : Inv s₀ p p s.vg) (hcf : s.vg.cf = some (decide (N s₀ - p < g)))
    (hbody : ∀ {c : Nat} {u : Rind.X86_64.State}, c + g ≤ N s₀ → Inv s₀ c c u.vg →
      WP Rind.X86_64.isa body u fun t =>
        Inv s₀ (c + g) (c + g) t.vg ∧ t.vg.cf = some (decide (N s₀ - (c + g) < g))) :
    WP Rind.X86_64.isa (.ite (.vg .b) (.block []) (.loop body (.vg .ae))) s fun t =>
      ∃ c, N s₀ - c < g ∧ Inv s₀ c c t.vg := by
  refine WP.ite _ (by exact hcf) (fun h => WP.block_nil ⟨p, of_decide_eq_true h, hi⟩) (fun h => ?_)
  let I (m : Nat) (u : Rind.X86_64.State) : Prop :=
    ∃ c, m = N s₀ - c ∧ c + g ≤ N s₀ ∧ Inv s₀ c c u.vg
  have hstep : ∀ m u, I m u → WP Rind.X86_64.isa body u fun t =>
      (Rind.X86_64.isa.eval (.vg .ae) t = some false ∧ ∃ c, N s₀ - c < g ∧ Inv s₀ c c t.vg) ∨
      (Rind.X86_64.isa.eval (.vg .ae) t = some true ∧ ∃ m' < m, I m' t) := by
    rintro m u ⟨c, rfl, hc, hI⟩
    refine WP.mono (hbody hc hI) fun t ⟨hIt, hct⟩ => ?_
    change (t.vg.cf.map (!·) = some false ∧ _) ∨ (t.vg.cf.map (!·) = some true ∧ _)
    have hle := hIt.le
    by_cases hlt : N s₀ - (c + g) < g
    · exact .inl ⟨by simp [hct, hlt], c + g, hlt, hIt⟩
    · exact .inr ⟨by simp [hct, hlt], N s₀ - (c + g), by omega, c + g, rfl, by omega, hIt⟩
  have hn : ¬N s₀ - p < g := of_decide_eq_false h
  exact WP.loop (M := Rind.X86_64.isa) I hstep (N s₀ - p) s ⟨p, rfl, by omega, hi⟩

private theorem exit16_ok {s₀ : VgState} {s : Rind.X86_64.State} {c : Nat} (hi : Inv s₀ c c s.vg) :
    WP Rind.X86_64.isa (.block [.vg (.vop .vzeroupper), .vg (.alu .cmp .rcx (.imm 8))]) s fun t =>
      Inv s₀ c c t.vg ∧ t.vg.cf = some (decide (N s₀ - c < 8)) := by
  refine vgBlock (s := s) (Q := fun t => Inv s₀ c c t ∧ t.cf = some (decide (N s₀ - c < 8)))
    (xs := [.vop .vzeroupper, .alu .cmp .rcx (.imm 8)]) ?_
  apply WP.of_runBlock
  have e8 : BitVec.signExtend 64 (8 : BitVec 32) = 8 := by decide
  simp only [runBlock_cons, runStep_some, runBlock_nil, VG.X86_64.exec, execAlu, readSrc, reduceVOpExec,
    arithFlags, VG.X86_64.State.setFlags, VG.X86_64.isa, e8, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨⟨hi.le, hi.rdi, hi.rsi, hi.r10, hi.r11, hi.rdx, hi.rcx, hi.chain, hi.data, hi.frame, hi.rd, hi.wr⟩, ?_⟩
  rw [hi.rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have hn : N s₀ < 2 ^ 64 := (s₀.gpr .r8).isLt; omega)]
  rfl

private theorem blocks1_ok {s₀ : VgState} {s : Rind.X86_64.State} (hp : CbcPre s₀)
    {c : Nat} (hc : c < N s₀) (hi : Inv s₀ c c s.vg) :
    WP Rind.X86_64.isa blocks1 s fun t =>
      Inv s₀ (c + 1) (c + 1) t.vg ∧ t.vg.zf = some (decide (N s₀ - (c + 1) = 0)) := by
  refine group128_ok hp [.xmm0] (.inr rfl) hc hi _ fun u hu => ?_
  refine vgBlock (s := u)
    (Q := fun t => Inv s₀ (c + 1) (c + 1) t ∧ t.zf = some (decide (N s₀ - (c + 1) = 0)))
    (xs := [.alu .add .rdx (.imm 16), .alu .sub .rcx (.imm 1)]) ?_
  apply WP.of_runBlock
  have hn : N s₀ < 2 ^ 64 := (s₀.gpr .r8).isLt
  have hsub : BitVec.ofNat 64 (N s₀ - c) - 1#64 = BitVec.ofNat 64 (N s₀ - (c + 1)) := by bv_omega
  have haddr : blk s₀ c + 16#64 = blk s₀ (c + 1) := by
    simpa only [blk] using Offset.add_add_eq (Dp s₀) (b := 16) (c := 16 * (c + 1)) (by omega)
  simp only [runBlock_cons, runStep_some, runBlock_nil, VG.X86_64.exec, execAlu, readSrc, arithFlags,
    VG.X86_64.State.setFlags, VG.X86_64.State.setReg, VG.X86_64.isa, reduceCtorEq, ↓reduceIte,
    BitVec.reduceSignExtend, hu.rcx, hu.rdx, hsub, haddr, Option.bind_some, Option.some.injEq, exists_eq_left']
  refine ⟨⟨hu.le, hu.rdi, hu.rsi, hu.r10, hu.r11, rfl, rfl, hu.chain, hu.data, hu.frame, hu.rd, hu.wr⟩, ?_⟩
  rw [Ecb.beq_ofNat_zero' (by omega)]

private theorem tail_ok {s₀ : VgState} {s : Rind.X86_64.State} (hp : CbcPre s₀) {c : Nat}
    (hi : Inv s₀ c c s.vg) (after : Prog Rind.X86_64.isa) {Q : Rind.X86_64.State → Prop}
    (hQ : ∀ t, Inv s₀ (N s₀) (N s₀) t.vg → WP Rind.X86_64.isa after t Q) :
    WP Rind.X86_64.isa (.seq (.block [.vg (.alu .test .rcx (.reg .rcx))])
      (.seq (.ite (.vg .e) (.block []) (.loop blocks1 (.vg .ne))) after)) s Q := by
  have hn : N s₀ < 2 ^ 64 := (s₀.gpr .r8).isLt
  have ht : WP VG.X86_64.isa (.block [.alu .test .rcx (.reg .rcx)]) s.vg fun t =>
      Inv s₀ c c t ∧ t.zf = some (decide (N s₀ - c = 0)) := by
    apply WP.of_runBlock
    simp only [runBlock_cons, runStep_some, runBlock_nil, VG.X86_64.exec, execAlu, readSrc, arithFlags,
      VG.X86_64.State.setFlags, VG.X86_64.isa, hi.rcx, BitVec.and_self, Option.bind_some,
      Option.some.injEq, exists_eq_left']
    exact ⟨⟨hi.le, hi.rdi, hi.rsi, hi.r10, hi.r11, hi.rdx, hi.rcx, hi.chain, hi.data, hi.frame, hi.rd, hi.wr⟩,
      by rw [Ecb.beq_ofNat_zero' (by omega)]⟩
  refine WP.seq (WP.mono (vgBlock ht) fun u ⟨hu, hz⟩ => ?_)
  refine WP.seq (WP.mono (Q := fun t : Rind.X86_64.State => Inv s₀ (N s₀) (N s₀) t.vg) ?_ hQ)
  have hle := hu.le
  refine WP.ite _ (by exact hz) (fun h => ?_) (fun h => ?_)
  · have he := of_decide_eq_true h
    have hc : c = N s₀ := by omega
    exact WP.block_nil (hc ▸ hu)
  · let I (m : Nat) (u : Rind.X86_64.State) : Prop :=
      ∃ k, m = N s₀ - k ∧ k < N s₀ ∧ Inv s₀ k k u.vg
    have hstep : ∀ m u, I m u → WP Rind.X86_64.isa blocks1 u fun t =>
        (Rind.X86_64.isa.eval (.vg .ne) t = some false ∧ Inv s₀ (N s₀) (N s₀) t.vg) ∨
        (Rind.X86_64.isa.eval (.vg .ne) t = some true ∧ ∃ m' < m, I m' t) := by
      rintro m u ⟨k, rfl, hk, hI⟩
      refine WP.mono (blocks1_ok hp hk hI) fun t ⟨hI', hf⟩ => ?_
      change (t.vg.zf.map (!·) = some false ∧ _) ∨ (t.vg.zf.map (!·) = some true ∧ _)
      by_cases hlast : N s₀ - (k + 1) = 0
      · have he : k + 1 = N s₀ := by omega
        exact .inl ⟨by simp [hf, hlast], he ▸ hI'⟩
      · exact .inr ⟨by simp [hf, hlast], N s₀ - (k + 1), by omega, k + 1, rfl, by omega, hI'⟩
    have he := of_decide_eq_false h
    exact WP.loop (M := Rind.X86_64.isa) I hstep (N s₀ - c) u ⟨c, rfl, by omega, hu⟩

private theorem block_bytes (s₀ : VgState) (key : List Byte) (hk : InvKeySchedule s₀.mem (W s₀) (R s₀) key)
    (k : Nat) (hn : k < N s₀) :
    (output s₀ k).toList = (Spec.Cbc.decrypt (Spec.Cbc.aesInv key) (iv0 s₀) (blks s₀)).getD k [] := by
  rw [decrypt_getD _ _ _ k (by rwa [length_blocksAt]), list_getD (by rwa [length_blocksAt]),
    getElem_blocksAt (hk := hn), ← chaining_bytes _ _ (Nat.le_of_lt hn)]
  have hst : stateAt s₀.mem (blk s₀ k) =
      Vector.ofFn fun i : Fin 16 => (bytesAt s₀.mem (blk s₀ k) 16).getD i 0 := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn, bytesAt_toList, vector_listD _ _ hi]
    simp [Vector.getD, hi]
  have he : (eqInvCipher (R s₀) (schedule s₀) (stateAt s₀.mem (blk s₀ k))).toList =
      Spec.Cbc.aesInv key (bytesAt s₀.mem (blk s₀ k) 16) := by
    rw [hst, schedule, hk.2.2, hk.2.1]
    exact Rind.Spec.Cbc.eqInvCipher_aesInv key _ hk.1
  rw [← he]
  apply VG.Proof.Cmac.ext16 (by simp) (by simp [Spec.Cbc.xor])
  intro i hi
  rw [vector_listD _ _ hi, VG.Proof.AesCbc.xor_eq, VG.Proof.Cmac.getD_xor (by simp) (by simpa using hi),
    vector_listD _ _ hi, vector_listD _ _ hi, getD_st _ hi]
  exact getD_ofFn hi

private theorem finish_ok {s₀ : Rind.X86_64.State} {s : Rind.X86_64.State} (hp : CbcPre s₀.vg)
    (hi : Inv s₀.vg (N s₀.vg) (N s₀.vg) s.vg) :
    WP Rind.X86_64.isa (.block [.vg (.movdquStore (at_ .r11 0) .xmm15)]) s (contract.post s₀) := by
  refine vgBlock (s := s) (xs := [.movdquStore (at_ .r11 0) .xmm15])
    (Q := fun t => contract.post s₀ {s with vg := t}) ?_
  rw [WP.block_cons_iff]
  refine ⟨_, VG.Proof.AesCbc.X86_64.Encrypt.exec_store (by
    rw [hi.wr, hi.r11, hp.wr, BitVec.add_zero]
    exact ⟨ivR s₀.vg, by simp, Region.contains_self _ _⟩), WP.block_nil ?_⟩
  let m := s.vg.mem.writeW (Iv s₀.vg) (s.vg.xmm .xmm15)
  have hf : Frame [ivR s₀.vg] s.vg.mem m :=
    (Frame.refl _ _).writeW List.mem_cons_self _ (Region.contains_self _ _)
  simp only [hi.r11, BitVec.add_zero]
  change (∀ key, InvKeySchedule s₀.vg.mem (W s₀.vg) (R s₀.vg) key →
      Spec.Cbc.blocksAt m (Dp s₀.vg) (N s₀.vg) = Spec.Cbc.decrypt (Spec.Cbc.aesInv key) (iv0 s₀.vg) (blks s₀.vg) ∧
      bytesAt m (Iv s₀.vg) 16 = Spec.Cbc.next (iv0 s₀.vg) (blks s₀.vg)) ∧
    Spec.Zeroize.scrubbed s₀.vg.mem m (S s₀.vg) 2176
  refine ⟨fun key hk => ⟨?_, ?_⟩, ?_⟩
  · have hb : Spec.Cbc.blocksAt m (Dp s₀.vg) (N s₀.vg) =
        Spec.Cbc.blocksAt s.vg.mem (Dp s₀.vg) (N s₀.vg) := by
      apply List.map_congr_left
      intro k hk
      exact VG.Proof.Cmac.bytesAt_frame hf (fun r hr => by
        simp only [List.mem_singleton] at hr
        subst r
        exact hp.iv_data.symm.sub_left (Offset.sub_base _ (by have := List.mem_range.mp hk; omega))) (by decide)
    rw [hb]
    apply List.ext_getElem
    · simp [length_decrypt, length_blocksAt]
    · intro k hk' _
      have hn : k < N s₀.vg := by simpa [length_blocksAt] using hk'
      rw [getElem_blocksAt _ _ hn, bytesAt_toList, hi.data k hn, ite_eq_left hn, block_bytes _ key hk k hn,
        list_getD (by simp [length_decrypt, length_blocksAt]; exact hn)]
  · change bytesAt (s.vg.mem.writeW (Iv s₀.vg) (s.vg.xmm .xmm15)) (Iv s₀.vg) 16 = _
    rw [← VG.Proof.AesCbc.X86_64.Encrypt.bytes_read, Mem.readW_writeW_self _ _ 16 _ (by decide), hi.chain]
    change (st (chaining s₀.vg (N s₀.vg))).toList = _
    rw [chaining_bytes _ _ (Nat.le_refl _), List.take_of_length_le (by simp [Spec.Cbc.blocksAt])]
  · intro a ha
    exact .inl ((hf a (by simpa using fun h => hp.iv_scr a h ha)).trans
      (hi.frame a (by simpa using fun h => hp.data_scr a h ha)))

private theorem CbcPre.of_contract {s : Rind.X86_64.State} (h : contract.pre s) : CbcPre s.vg := by
  have h' : (Rind.Spec.Cbc.aesDecryptInvContract VG.X86_64.abi).pre s.vg := h
  sig_pre [Rind.Spec.Cbc.aesDecryptInvContract, VG.Spec.Cbc.aesSig, VG.X86_64.abi, VG.X86_64.argRegs] at h'
  sig_split h'
  have hm : (s.vg.gpr .r8).toNat * 16 = 16 * N s.vg := Nat.mul_comm _ _
  simp only [hm] at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, h'⟩ <;> assumption

/-- The body emitted for rind's VAES kernel meets the CBC decryption contract. -/
theorem correct (s : Rind.X86_64.State) (h : contract.pre s) :
    WP Rind.X86_64.isa prog s (contract.post s) := by
  have hp := CbcPre.of_contract h
  refine WP.seq (WP.mono (setup_ok s hp) fun u ⟨hu, hf⟩ => ?_)
  refine WP.seq (WP.mono (wide_ok (by decide : 0 < 16) hu (by simpa using hf)
    (fun hn hi => blocks16_ok hp hn hi)) fun v ⟨c, _, hv⟩ => ?_)
  refine WP.seq (WP.mono (exit16_ok hv) fun w ⟨hw, hf⟩ => ?_)
  refine WP.seq (WP.mono (wide_ok (by decide : 0 < 8) hw hf
    (fun hn hi => blocks8_ok hp hn hi)) fun x ⟨_, _, hx⟩ => ?_)
  exact tail_ok hp hx _ fun y hy => finish_ok hp hy

end Rind.X86_64.AesCbcVaes
