module
public import Rind.Aarch64.ChaCha20Poly1305Tail
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# The partial block and the end of rind's copy of aws-lc's aarch64 ChaCha20-Poly1305

The tails' last bytes, fewer than 16, composed into `v20` a byte at a time
from the last, XORed with the key stream masked to their length, stored a
byte at a time, and, in seal, hashed; then `finish`, and each tail whole
(`sealTail`, `openTail`, `Rind.Aarch64.ChaCha20Poly1305Named`).
-/

namespace rind.aarch64.chacha20poly1305asm

/-! ## Seal's partial block -/

theorem SubFlags.gt {g : VG.AArch64.State} {a : BitVec 64} {imm : Nat} (h : SubFlags g a imm) :
    CondCode.holds g .gt = decide (imm < a.toNat) := by
  simp only [CondCode.holds, h.nf, h.vf, h.zf]
  by_cases e1 : a.toNat < imm
  · have e2 : a.toNat ≠ imm := by omega
    have e3 : ¬ imm < a.toNat := by omega
    simp [e1, e2, e3]
  · by_cases e2 : a.toNat = imm
    · simp [e1, e2]
    · have e3 : imm < a.toNat := by omega
      simp [e1, e2, e3]

theorem byte8 (x : BitVec 8) : ((x.setWidth 32).setWidth 64).setWidth 8 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_setWidth, Nat.reducePow]
  omega

theorem toLEBytes_byte (b : BitVec 8) : b.toLEBytes = [b] :=
  bytes_ext (by simp) (by rw [leNum_toLEBytes]; simp [leNum, Nat.ofDigits_cons, Nat.ofDigits_nil])

/-- `ext v21, v22, v21, #15` with `v22` all ones: a byte of ones shifted in below `v21`. -/
theorem mask_step (v : BitVec 128) (h : v.toNat < 2 ^ 120) :
    (((v ++ ~~~0#128) >>> 120).extractLsb' 0 128).toNat = v.toNat * 256 + 255 := by
  have e : (~~~0#128 : BitVec 128).toNat = 2 ^ 128 - 1 := by simp
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_append, e,
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : 2 ^ 128 - 1 < 2 ^ 128)]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_zero]
  omega

/-- `ext v20, v20, v20, #1` moves each byte of `v20` one down. -/
theorem shr8_byte (v : BitVec 128) (i : Nat) (hi : i + 1 < 16) :
    (((v ++ v) >>> 8).extractLsb' 0 128).extractLsb' (8 * i) 8 = v.extractLsb' (8 * (i + 1)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have e1 : 8 + (0 + (8 * i + k)) < 128 := by omega
  have e2 : 8 + (0 + (8 * i + k)) = 8 * (i + 1) + k := by ring
  have e3 : 8 * i + k < 128 := by omega
  have e4 : 8 * (i + 1) + k < 128 := by omega
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, e1, e2, e3, e4,
    ↓reduceIte, hk, decide_true, Bool.true_and]

theorem two_pow_succ8 (k : Nat) : 2 ^ (8 * (k + 1)) = 2 ^ (8 * k) * 256 := by
  rw [show 8 * (k + 1) = 8 * k + 8 by ring, pow_add]; norm_num

theorem sub_one_addr (b : Addr) (n : Nat) :
    b + BitVec.ofNat 64 (n + 1) - 1 = b + BitVec.ofNat 64 n := by
  bv_omega

theorem memOut_byte {M Mb : Mem} {buf : Addr} {out : List (BitVec 8)} (h : MemOut M Mb buf out) (off : Nat)
    (ho : out.length ≤ off) (hn : off < 2 ^ 64) : M (buf + BitVec.ofNat 64 off) = Mb (buf + BitVec.ofNat 64 off) := by
  rw [h, add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, List.getElem?_eq_none ho, Option.getD_none]

theorem leNum_take_mod (l : List (BitVec 8)) (k : Nat) (hk : k ≤ l.length) :
    leNum (l.take k) = leNum l % 256 ^ k := by
  have hlt := leNum_lt (l.take k)
  rw [List.length_take, Nat.min_eq_left hk] at hlt
  conv_rhs => rw [← List.take_append_drop k l]
  rw [leNum_append, List.length_take, Nat.min_eq_left hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem zipWith_take_right' {α β γ : Type} (f : α → β → γ) (l : List α) (l' : List β) :
    List.zipWith f l l' = List.zipWith f l (l'.take l.length) := by
  induction l generalizing l' with
  | nil => simp
  | cons a l ih =>
    cases l' with
    | nil => simp
    | cons b l' =>
      simp only [List.zipWith_cons_cons, List.length_cons, List.take_succ_cons]
      exact congrArg _ (ih l')

theorem sealPartialInit_ok (s : S) :
    ∃ s', execBlock I sealPartialInit s = some (s', []) ∧ s'.vg.v .v20 = 0#128 ∧ s'.vg.v .v21 = 0#128 ∧
      s'.vg.v .v22 = ~~~0#128 ∧ s'.vg.gpr .x6 = s.vg.gpr .x2 ∧ s'.vg.gpr .x1 = s.vg.gpr .x1 + s.vg.gpr .x2 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.v20, .v21, .v22] [.x1, .x6] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [sealPartialInit, vop, BitVec.xor_self]
    rfl
  · rfl
  · a64_out

/-- The byte before the register `r` (`x1` in seal, `x7` in open) shifted in
below `v20`, a byte of ones below `v21`, and `x2` counted down. -/
def compose (r : Reg) : List Ins :=
  [vop (.ext .v20 .v20 .v20 15),
   .ldrbPreDec .x11 r,
   vop (.ins .b16 .v20 0 .x11),
   vop (.ext .v21 .v22 .v21 15),
   .subsImm .x2 .x2 1]

theorem sealCompose_eq : sealCompose = compose .x1 := rfl
theorem openCompose_eq : openCompose = compose .x7 := rfl

theorem compose_ok (r : Reg) (hr : r = .x1 ∨ r = .x7) (s : S)
    (h : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr r - 1) 1) (h2 : (s.vg.gpr .x2).toNat < 2 ^ 63) :
    ∃ s' t, execBlock I (compose r) s = some (s', t) ∧
      s'.vg.v .v20 = setLane (((s.vg.v .v20 ++ s.vg.v .v20) >>> 120).extractLsb' 0 128) 8 0
        (s.vg.mem (s.vg.gpr r - 1)) ∧
      s'.vg.v .v21 = ((s.vg.v .v21 ++ s.vg.v .v22) >>> 120).extractLsb' 0 128 ∧
      s'.vg.gpr r = s.vg.gpr r - 1 ∧ s'.vg.gpr .x2 = s.vg.gpr .x2 - 1#64 ∧
      SubFlags s'.vg (s.vg.gpr .x2) 1 ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' [.v20, .v21] [r, .x2, .x11] := by
  rcases hr with rfl | rfl
  all_goals
    apply ex2_of_eq
    · rw [execBlock_acc]
      a64_run [compose, vop, byte_eq]
      rfl
    · refine ⟨?_, ?_, ?_, ?_, subFlags_addWithCarry _ .x2 _ 1 (by norm_num) h2, ?_⟩
      · a64_out
      · a64_out
      · a64_out
      · simp only [gpr_addWithCarry, ↓reduceIte]
        exact adcV_not _ _
      · a64_out

/-- The partial block after `k` of its bytes, the last first: the register
`r` at the next, `x2` counting them down, `v20` the `k` bytes as a number,
`v21` `k` bytes of ones, and `v22` all ones. -/
structure CInv (c : Tc) (sb : S) (r : Reg) (j0 k : Nat) (s : S) : Prop where
  ptr : s.vg.gpr r = c.buf + BitVec.ofNat 64 (c.len - k)
  x2 : s.vg.gpr .x2 = BitVec.ofNat 64 (c.len - j0 - k)
  le : k ≤ c.len - j0
  v20 : (s.vg.v .v20).toNat = leNum (bytesAt c.Mb (c.buf + BitVec.ofNat 64 (c.len - k)) k)
  v21 : (s.vg.v .v21).toNat = 2 ^ (8 * k) - 1
  v22 : s.vg.v .v22 = ~~~0#128
  mem : s.vg.mem = sb.vg.mem
  frame : Frame sb s [.v20, .v21] [r, .x2, .x11]

theorem compose_step (c : Tc) (s0 sb : S) (ok : c.Ok s0) (hrd : sb.vg.rd = s0.vg.rd)
    (hwr : sb.vg.wr = s0.vg.wr) (j0 : Nat) (hj0 : j0 ≤ c.len) (hrem : c.len < j0 + 16)
    (hm : MemOut sb.vg.mem c.Mb c.buf (c.out.take j0)) (r : Reg) (hr : r = .x1 ∨ r = .x7) (k : Nat) (s : S)
    (inv : CInv c sb r j0 k s) (hk : k < c.len - j0) :
    ∃ t s', Exec I (.block (compose r)) s t s' ∧
      I.eval (.flags .gt) s' = some (decide (k + 1 < c.len - j0)) ∧ CInv c sb r j0 (k + 1) s' := by
  obtain ⟨hp, hx2, hle, h20, h21, h22, hmem, fr⟩ := inv
  have hl := ok.len
  have ea : s.vg.gpr r - 1 = c.buf + BitVec.ofNat 64 (c.len - (k + 1)) := by
    rw [hp, show c.len - k = c.len - (k + 1) + 1 by omega, sub_one_addr]
  obtain ⟨s₁, t₁, x₁, a20, a21, a1, a2, fl, m₁, f₁⟩ := compose_ok r hr s
    (by rw [ea, fr.rd, fr.wr, hrd, hwr]; exact inRegions_rw (ok.region _ 1 (by omega) (by norm_num)))
    (by rw [hx2, BitVec.toNat_ofNat]; omega)
  rw [ea] at a20
  refine ⟨t₁, s₁, Exec.block x₁, ?_, ?_⟩
  · show some (CondCode.holds s₁.vg .gt) = _
    rw [fl.gt, hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases h : k + 1 < c.len - j0 <;> simp [h] <;> omega
  · have hb : (s.vg.v .v20).toNat < 2 ^ 120 := by
      rw [h20]
      have := leNum_lt (bytesAt c.Mb (c.buf + BitVec.ofNat 64 (c.len - k)) k)
      rw [bytesAt_length] at this
      calc _ < 256 ^ k := this
        _ ≤ 256 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ < 2 ^ 120 := by norm_num
    have hb21 : (s.vg.v .v21).toNat < 2 ^ 120 := by
      have : 2 ^ (8 * k) ≤ 2 ^ 112 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [h21]; omega
    refine ⟨by rw [a1, ea], ?_, by omega, ?_, ?_, by rw [f₁.v _ (by decide), h22], by rw [m₁, hmem],
      fr.trans f₁⟩
    · rw [a2, hx2, one_eq, ofNat_sub _ _ (by omega) (by omega)]
      all_goals exact congrArg _ (by omega)
    · rw [a20, compose_toNat _ _ hb, h20, hmem,
        memOut_byte hm _ (by rw [take_len c ok.ks j0 hj0]; omega) (by omega), bytesAt_succ, leNum_cons,
        one_eq', add_ofNat, show c.len - (k + 1) + 1 = c.len - k by omega]
      ring
    · rw [a21, h22, mask_step _ hb21, h21, two_pow_succ8]
      have := Nat.one_le_two_pow (n := 8 * k)
      omega

theorem compose_loop (c : Tc) (s0 sb : S) (ok : c.Ok s0) (hrd : sb.vg.rd = s0.vg.rd)
    (hwr : sb.vg.wr = s0.vg.wr) (j0 : Nat) (hj0 : j0 < c.len) (hrem : c.len < j0 + 16)
    (hm : MemOut sb.vg.mem c.Mb c.buf (c.out.take j0)) (r : Reg) (hr : r = .x1 ∨ r = .x7)
    (inv : CInv c sb r j0 0 sb) :
    ∃ t s', Exec I (.loop (.block (compose r)) (.flags .gt)) sb t s' ∧ CInv c sb r j0 (c.len - j0) s' := by
  obtain ⟨t, s', x, inv'⟩ := loop_ex (CInv c sb r j0) (fun k => k < c.len - j0)
    (fun k => decide (k + 1 < c.len - j0)) 1
    (fun k s inv hk => compose_step c s0 sb ok hrd hwr j0 hj0.le hrem hm r hr k s inv hk)
    (c.len - j0 - 1) 0 sb inv (fun i hi => by omega) (fun i hi => by simp only [decide_eq_true_eq]; omega)
    (by simp only [decide_eq_false_iff_not]; omega)
  exact ⟨t, s', x, by rwa [show 0 + 1 * (c.len - j0 - 1 + 1) = c.len - j0 by omega] at inv'⟩

theorem sealMix_ok (s : S) :
    ∃ s', execBlock I sealMix s = some (s', []) ∧
      s'.vg.v .v20 = s.vg.v .v20 ^^^ (s.vg.v .v0 &&& s.vg.v .v21) ∧
      s'.vg.v .v21 = s.vg.v .v20 ^^^ (s.vg.v .v0 &&& s.vg.v .v21) ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v0, .v20, .v21] [] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [sealMix, vop]
    rfl
  · rfl
  · a64_out

theorem tailStore_ok (s : S) (h : InRegions s.vg.wr (s.vg.gpr .x0) 1) (h6 : (s.vg.gpr .x6).toNat < 2 ^ 63) :
    ∃ s' t, execBlock I tailStore s = some (s', t) ∧
      s'.vg.mem = s.vg.mem.write (s.vg.gpr .x0) 1 ((s.vg.v .v20).extractLsb' 0 8) ∧
      s'.vg.gpr .x0 = s.vg.gpr .x0 + 1 ∧ s'.vg.v .v20 = ((s.vg.v .v20 ++ s.vg.v .v20) >>> 8).extractLsb' 0 128 ∧
      s'.vg.gpr .x6 = s.vg.gpr .x6 - 1#64 ∧ SubFlags s'.vg (s.vg.gpr .x6) 1 ∧
      Frame s s' [.v20] [.x0, .x6, .x11] := by
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [tailStore, vop, byte8]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, subFlags_addWithCarry _ .x6 (s.vg.gpr .x6) 1 (by norm_num) h6, ?_⟩
    · a64_out
    · a64_out
    · a64_out
    · simp only [gpr_addWithCarry, ↓reduceIte]
      exact adcV_not _ _
    · a64_out

/-- The partial block's store after `k` of its bytes: `x0` at the next,
`x6` counting them down, and `v20` the bytes of `w` from `k` on. -/
structure WInv (c : Tc) (sb : S) (j0 : Nat) (w : BitVec 128) (k : Nat) (s : S) : Prop where
  x0 : s.vg.gpr .x0 = c.buf + BitVec.ofNat 64 (j0 + k)
  x6 : s.vg.gpr .x6 = BitVec.ofNat 64 (c.len - j0 - k)
  le : k ≤ c.len - j0
  v20 : ∀ i, i + k < 16 → (s.vg.v .v20).extractLsb' (8 * i) 8 = w.extractLsb' (8 * (i + k)) 8
  mem : MemOut s.vg.mem c.Mb c.buf (c.out.take (j0 + k))
  frame : Frame sb s [.v20] [.x0, .x6, .x11]

theorem store_step (c : Tc) (s0 sb : S) (ok : c.Ok s0) (hwr : sb.vg.wr = s0.vg.wr) (j0 : Nat)
    (hj0 : j0 ≤ c.len) (hrem : c.len < j0 + 16) (w : BitVec 128)
    (hw : ∀ i < c.len - j0, c.out[j0 + i]? = some (w.extractLsb' (8 * i) 8)) (k : Nat) (s : S)
    (inv : WInv c sb j0 w k s) (hk : k < c.len - j0) :
    ∃ t s', Exec I (.block tailStore) s t s' ∧
      I.eval (.flags .gt) s' = some (decide (k + 1 < c.len - j0)) ∧ WInv c sb j0 w (k + 1) s' := by
  obtain ⟨hx0, hx6, hle, h20, hmem, fr⟩ := inv
  have hl := ok.len
  obtain ⟨s₁, t₁, x₁, m₁, a0, a20, a6, fl, f₁⟩ := tailStore_ok s
    (by rw [hx0, fr.wr, hwr]; exact ok.region _ 1 (by omega) (by norm_num))
    (by rw [hx6, BitVec.toNat_ofNat]; omega)
  have b : (s.vg.v .v20).extractLsb' 0 8 = w.extractLsb' (8 * k) 8 := by
    have := h20 0 (by omega); simpa using this
  refine ⟨t₁, s₁, Exec.block x₁, ?_, ?_⟩
  · show some (CondCode.holds s₁.vg .gt) = _
    rw [fl.gt, hx6, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases h : k + 1 < c.len - j0 <;> simp [h] <;> omega
  · refine ⟨?_, ?_, by omega, ?_, ?_, fr.trans f₁⟩
    · rw [a0, hx0, one_eq', add_ofNat, Nat.add_assoc]
    · rw [a6, hx6, one_eq, ofNat_sub _ _ (by omega) (by omega)]
      all_goals exact congrArg _ (by omega)
    · intro i hi
      rw [a20, shr8_byte _ _ (by omega), h20 (i + 1) (by omega), show i + 1 + k = i + (k + 1) by ring]
    · have wm := memOut_write hmem (j0 + k) 1 (take_len c ok.ks _ (by omega)) ((s.vg.v .v20).extractLsb' 0 8)
        (by omega)
      rw [toLEBytes_byte, b, ← Option.toList_some, ← hw k hk, ← List.take_add_one] at wm
      rw [m₁, hx0, b]
      exact wm

theorem store_loop (c : Tc) (s0 sb : S) (ok : c.Ok s0) (hwr : sb.vg.wr = s0.vg.wr) (j0 : Nat)
    (hj0 : j0 < c.len) (hrem : c.len < j0 + 16) (w : BitVec 128)
    (hw : ∀ i < c.len - j0, c.out[j0 + i]? = some (w.extractLsb' (8 * i) 8)) (inv : WInv c sb j0 w 0 sb) :
    ∃ t s', Exec I (.loop (.block tailStore) (.flags .gt)) sb t s' ∧ WInv c sb j0 w (c.len - j0) s' := by
  obtain ⟨t, s', x, inv'⟩ := loop_ex (WInv c sb j0 w) (fun k => k < c.len - j0)
    (fun k => decide (k + 1 < c.len - j0)) 1
    (fun k s inv hk => store_step c s0 sb ok hwr j0 hj0.le hrem w hw k s inv hk)
    (c.len - j0 - 1) 0 sb inv (fun i hi => by omega) (fun i hi => by simp only [decide_eq_true_eq]; omega)
    (by simp only [decide_eq_false_iff_not]; omega)
  exact ⟨t, s', x, by rwa [show 0 + 1 * (c.len - j0 - 1 + 1) = c.len - j0 by omega] at inv'⟩

/-- The partial block composed in `v20`, as bytes: the input's last bytes, then zeros. -/
theorem compose_bytes (Mb : Mem) (a : Addr) (n : Nat) (hn : n ≤ 16) (v : BitVec 128)
    (h : v.toNat = leNum (bytesAt Mb a n)) : v.toLEBytes = bytesAt Mb a n ++ List.replicate (16 - n) 0 := by
  have l : v.toLEBytes.length = 16 := by simp
  exact bytes_ext (by rw [l, List.length_append, bytesAt_length, List.length_replicate]; omega)
    (by rw [leNum_toLEBytes, leNum_zeros, h])

/-- The partial block, XOR the key stream masked to its length, as bytes:
the output's last bytes, then zeros. -/
theorem mix_bytes (c : Tc) (hks : c.len ≤ c.ks.length) (j0 : Nat) (hj : j0 < c.len) (hr : c.len < j0 + 16)
    (v20 v0 v21 : BitVec 128)
    (h20 : v20.toNat = leNum (bytesAt c.Mb (c.buf + BitVec.ofNat 64 j0) (c.len - j0)))
    (h0 : v0.toLEBytes = (c.ks.drop j0).take 16) (h21 : v21.toNat = 2 ^ (8 * (c.len - j0)) - 1) :
    (v20 ^^^ (v0 &&& v21)).toLEBytes = c.out.drop j0 ++ List.replicate (16 - (c.len - j0)) 0 := by
  have l16 : ∀ v : BitVec 128, v.toLEBytes.length = 16 := fun v => by simp
  have hmp := bytesAt_length c.Mb (c.buf + BitVec.ofNat 64 j0) (c.len - j0)
  have hkl : ((c.ks.drop j0).take (c.len - j0)).length = c.len - j0 := by
    simp only [List.length_take, List.length_drop]; omega
  have e20 := compose_bytes c.Mb _ _ (by omega) v20 h20
  have e0 : (v0 &&& v21).toLEBytes =
      (c.ks.drop j0).take (c.len - j0) ++ List.replicate (16 - (c.len - j0)) 0 := by
    apply bytes_ext (by simp only [l16, List.length_append, hkl, List.length_replicate]; omega)
    have ht : (c.ks.drop j0).take (c.len - j0) = ((c.ks.drop j0).take 16).take (c.len - j0) := by
      rw [List.take_take, Nat.min_eq_left (by omega : c.len - j0 ≤ 16)]
    rw [leNum_toLEBytes, leNum_zeros, BitVec.toNat_and, h21, Nat.and_two_pow_sub_one_eq_mod,
      ← leNum_toLEBytes v0, h0, ht, leNum_take_mod ((c.ks.drop j0).take 16) (c.len - j0)
        (by simp only [List.length_take, List.length_drop]; omega),
      pow_mul]
    norm_num
  rw [toLEBytes_xor, e20, e0, List.zipWith_append (by rw [hmp, hkl])]
  congr 1
  · rw [List.drop_zipWith, bytesAt_drop _ _ (by omega), zipWith_take_right' _ _ (c.ks.drop j0), hmp]
  · simp

theorem SInv.ks0 {c : Tc} {s0 s : S} {j : Nat} (inv : SInv c s0 j s) (hj : j < c.len) :
    (s.vg.v .v0).toLEBytes = (c.ks.drop j).take 16 :=
  inv.ks.row 0 .v0 rfl j (by omega) hj

/-- Seal's partial block: from fewer than 16 bytes left, but some, the
output's last bytes stored and hashed. -/
theorem sealPartial_ok (c : Tc) (s0 s : S) (ok : c.Ok s0) (j0 : Nat) (inv : SInv c s0 j0 s) (hj : j0 < c.len)
    (hr : c.len < j0 + 16) :
    ∃ t s', Exec I (seqs [.block sealPartialInit, .loop (.block sealCompose) (.flags .gt), .block sealMix,
        .loop (.block tailStore) (.flags .gt), .block sealPartialHash]) s t s' ∧
      MemOut s'.vg.mem c.Mb c.buf c.out ∧ Hashed c c.out c.len s' ∧ Frame s0 s' tailV tailG := by
  have k0 := inv.ks0 hj
  obtain ⟨hx0, hx1, hx2, hle, hroom, hd, hmem, hks, fr, hh⟩ := inv
  have hl := ok.len
  have hol := c.out_length ok.ks
  -- `sealPartialInit`
  obtain ⟨s₁, x₁, b20, b21, b22, b6, b1, m₁, f₁⟩ := sealPartialInit_ok s
  have fr₁ : Frame s0 s₁ tailV tailG := fr.trans (f₁.mono (by decide) (by decide))
  have hm₁ : MemOut s₁.vg.mem c.Mb c.buf (c.out.take j0) := by rw [m₁]; exact hmem
  have cinv : CInv c s₁ .x1 j0 0 s₁ := by
    refine ⟨?_, ?_, by omega, ?_, ?_, b22, rfl, Frame.refl _ _ _⟩
    · rw [b1, hx1, hx2, add_ofNat]; exact congrArg _ (congrArg _ (by omega))
    · rw [f₁.gpr _ (by decide), hx2, Nat.sub_zero]
    · rw [b20]; simp [bytesAt, leNum]
    · rw [b21]; simp
  -- the bytes, the last first
  obtain ⟨t₂, s₂, x₂, cinv₂⟩ := compose_loop c s0 s₁ ok fr₁.rd fr₁.wr j0 hj hr hm₁ .x1 (Or.inl rfl) cinv
  obtain ⟨-, -, -, h20, h21, -, hm₂, f₂⟩ := cinv₂
  rw [show c.len - (c.len - j0) = j0 by omega] at h20
  have fr₂ : Frame s0 s₂ tailV tailG := fr₁.trans (f₂.mono (by decide) (by decide))
  -- `sealMix`
  obtain ⟨s₃, x₃, c20, c21, m₃, f₃⟩ := sealMix_ok s₂
  have v0₂ : s₂.vg.v .v0 = s.vg.v .v0 := by rw [f₂.v _ (by decide), f₁.v _ (by decide)]
  have hmix := mix_bytes c ok.ks j0 hj hr (s₂.vg.v .v20) (s₂.vg.v .v0) (s₂.vg.v .v21) h20
    (by rw [v0₂]; exact k0) h21
  set w := s₂.vg.v .v20 ^^^ (s₂.vg.v .v0 &&& s₂.vg.v .v21) with hwdef
  have fr₃ : Frame s0 s₃ tailV tailG := fr₂.trans (f₃.mono (by decide) (by decide))
  have hw : ∀ i < c.len - j0, c.out[j0 + i]? = some (w.extractLsb' (8 * i) 8) := by
    intro i hi
    have hlt : i < w.toLEBytes.length := by rw [show w.toLEBytes.length = 16 by simp]; omega
    have e1 : w.toLEBytes[i]? = c.out[j0 + i]? := by
      rw [hmix, List.getElem?_append_left (by simp only [List.length_drop, hol]; omega), List.getElem?_drop]
    rw [← e1, List.getElem?_eq_getElem hlt, getElem_toLEBytes' (n := 16)]
  -- the store
  have winv : WInv c s₃ j0 w 0 s₃ := by
    refine ⟨?_, ?_, by omega, fun i _ => by rw [c20, Nat.add_zero], by rw [m₃, hm₂, m₁, Nat.add_zero]; exact hmem,
      Frame.refl _ _ _⟩
    · rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), f₁.gpr _ (by decide), hx0, Nat.add_zero]
    · rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), b6, hx2, Nat.sub_zero]
  obtain ⟨t₄, s₄, x₄, winv₄⟩ := store_loop c s0 s₃ ok fr₃.wr j0 hj hr w hw winv
  obtain ⟨-, -, -, -, hm₄, f₄⟩ := winv₄
  rw [show j0 + (c.len - j0) = c.len by omega, List.take_of_length_le (by rw [hol])] at hm₄
  have fr₄ : Frame s0 s₄ tailV tailG := fr₃.trans (f₄.mono (by decide) (by decide))
  -- `sealPartialHash`
  have v21₄ : s₄.vg.v .v21 = w := by rw [f₄.v _ (by decide), c21]
  obtain ⟨k15, k16, k17⟩ := ok.keys fr₄ (by decide) (by decide) (by decide)
  have hpad : padBlocks c.r c.a (c.out.take j0) < p := padBlocks_lt _ _ _ _ le_rfl ok.a
  have hh₄ : Hashed c c.out j0 s₄ :=
    ((hh.frame f₁ (by decide) (by decide) (by decide)).frame f₂ (by decide) (by decide) (by decide)).frame f₃
      (by decide) (by decide) (by decide) |>.frame f₄ (by decide) (by decide) (by decide)
  obtain ⟨s₅, x₅, lt₅, acc₅, m₅, f₅⟩ := umovStep_ok s₄ .v21 c.r0 c.r1 ok.hr0 ok.hr1 k15 k16 k17
    (padBlocks c.r c.a (c.out.take j0)) hh₄.lt (by rw [hh₄.acc, Nat.mod_eq_of_lt hpad])
  refine ⟨_, s₅, Exec.seq (Exec.block x₁) (Exec.seq x₂ (Exec.seq (Exec.block x₃) (Exec.seq x₄ (Exec.block x₅)))),
    by rw [m₅]; exact hm₄, ⟨lt₅, ?_⟩, fr₄.trans (f₅.mono (by simp) (by decide))⟩
  have hne : c.out.drop j0 ≠ [] := List.ne_nil_of_length_pos (by simp only [List.length_drop, hol]; omega)
  have hwn : w.toNat = leNum (c.out.drop j0) := by rw [← leNum_toLEBytes, hmix, leNum_zeros]
  have ht : c.out.take c.len = c.out := List.take_of_length_le (by rw [hol])
  rw [acc₅, v21₄, hwn]
  conv_rhs => rw [ht, ← List.take_append_drop j0 c.out]
  rw [padBlocks_append _ (j0 / 16) _ _ _ (by rw [take_len c ok.ks j0 hle]; omega),
    padBlocks_block _ _ hne (by simp only [List.length_drop, hol]; omega)]

/-! ## Seal's tail -/

theorem cmpX2_ok (s : S) (imm : Nat) (hi : imm < 4096) (h : (s.vg.gpr .x2).toNat < 2 ^ 63) :
    ∃ s', execBlock I [.cmpImm .x2 imm] s = some (s', []) ∧ SubFlags s'.vg (s.vg.gpr .x2) imm ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [] [] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [hi]
    rfl
  · rfl
  · refine ⟨subFlags_flagsAdd _ _ _ (by omega) h, ?_⟩
    a64_out

theorem SInv.keep {c : Tc} {s0 s s' : S} {j : Nat} (inv : SInv c s0 j s) (m : s'.vg.mem = s.vg.mem)
    (f : Frame s s' [] []) : SInv c s0 j s' := by
  obtain ⟨hx0, hx1, hx2, hle, hroom, hd, hmem, hks, fr, hh⟩ := inv
  refine ⟨by rw [f.gpr _ (by simp), hx0], by rw [f.gpr _ (by simp), hx1], by rw [f.gpr _ (by simp), hx2], hle,
    hroom, hd, by rw [m]; exact hmem, fun q hq => by rw [f.v _ (by simp)]; exact hks q hq,
    fr.trans (f.mono (by simp) (by simp)), hh.frame f (by simp) (by simp) (by simp)⟩

/-- What `finish` needs of the state the tail starts from: a 16-byte-aligned
stack pointer, the 64 bytes above it readable, and the tag's 16 bytes at
`x5` writable and clear of them. -/
structure FinOk (s0 : S) : Prop where
  sp : s0.vg.sp.toNat % 16 = 0
  tag : InRegions s0.vg.wr (s0.vg.gpr .x5) 16
  fr : InRegions (s0.vg.rd ++ s0.vg.wr) s0.vg.sp 64
  d : ∀ k < 64, 16 ≤ (s0.vg.sp + BitVec.ofNat 64 k - s0.vg.gpr .x5).toNat

/-- What a tail leaves: the output stored, then the tag over it at `x5`,
`d8` to `d15` loaded from the stack, the stack pointer 64 bytes up, and the
rest of the state but `tailG` and `tailV` as it was. -/
structure TailDone (c : Tc) (x : List (BitVec 8)) (s0 s' : S) : Prop where
  out : ∃ M, MemOut M c.Mb c.buf c.out ∧
    s'.vg.mem = M.write (s0.vg.gpr .x5) 16 (BitVec.ofNat 128
      ((padBlocks c.r c.a x + (s0.vg.v .v31).toNat + 2 ^ 128) * c.r % p + (s0.vg.v .v27).toNat)) ∧
    Restored M s0.vg.sp s'.vg
  sp : s'.vg.sp = s0.vg.sp + 64#64
  gpr : ∀ r, r ∉ tailG → s'.vg.gpr r = s0.vg.gpr r
  v : ∀ r, r ∉ tailV → s'.vg.v r = s0.vg.v r
  others : others s'.vg = others s0.vg
  x29 : s'.x29 = s0.x29

/-- `finish`, after the output is stored and hashed over `x`. -/
theorem finish_done (c : Tc) (s0 s : S) (ok : c.Ok s0) (fin : FinOk s0) (x : List (BitVec 8))
    (hm : MemOut s.vg.mem c.Mb c.buf c.out) (hh : Hashed c x x.length s) (fr : Frame s0 s tailV tailG) :
    ∃ t s', Exec I (.block finish) s t s' ∧ TailDone c x s0 s' := by
  obtain ⟨k15, k16, k17⟩ := ok.keys fr (by decide) (by decide) (by decide)
  have hpad : padBlocks c.r c.a x < p := padBlocks_lt _ _ _ _ le_rfl ok.a
  have e5 : s.vg.gpr .x5 = s0.vg.gpr .x5 := fr.gpr _ (by decide)
  obtain ⟨s', t, x', m', r', sp', g', v', o', z'⟩ := finish_ok s c.r0 c.r1 (padBlocks c.r c.a x) ok.hr0 ok.hr1
    k15 k16 k17 hh.lt (by rw [hh.acc, List.take_length, Nat.mod_eq_of_lt hpad])
    (by rw [fr.sp]; exact fin.sp) (by rw [fr.wr, e5]; exact fin.tag) (by rw [fr.sp, fr.rd, fr.wr]; exact fin.fr)
    (by rw [fr.sp, e5]; exact fin.d)
  have sg : ∀ r ∈ ([.x8, .x9, .x10, .x11, .x12, .x13, .x14] : List Reg), r ∈ tailG := by decide
  have sv : ∀ r ∈ frameRegs, r ∈ tailV := by decide
  refine ⟨t, s', Exec.block x', ⟨⟨s.vg.mem, hm, ?_, by rw [← fr.sp]; exact r'⟩, by rw [sp', fr.sp], ?_, ?_,
    by rw [o', fr.others], by rw [z', fr.x29]⟩⟩
  · rw [m', e5, fr.v _ (by decide), fr.v _ (by decide)]
  · intro r hr
    rw [g' r (fun h => hr (sg r h)), fr.gpr r hr]
  · intro r hr
    rw [v' r (fun h => hr (sv r h)), fr.v r hr]

/-- Seal's tail: from `SInv` at `j`, the rest of the output stored and
hashed, and `finish`. -/
theorem sealTail_ok (c : Tc) (s0 s : S) (ok : c.Ok s0) (fin : FinOk s0) (j : Nat) (inv : SInv c s0 j s) :
    ∃ t s', Exec I sealTail s t s' ∧ TailDone c c.out s0 s' := by
  have hl := ok.len
  have hol := c.out_length ok.ks
  -- the 64-byte blocks
  obtain ⟨s₁, x₁, fl₁, m₁, f₁⟩ := cmpX2_ok s 64 (by norm_num) (by rw [inv.x2, BitVec.toNat_ofNat]; omega)
  have inv₁ := inv.keep m₁ f₁
  obtain ⟨t₂, s₂, x₂, inv₂⟩ := seal64_ok c s0 s₁ ok j inv₁ (by rw [f₁.gpr _ (by simp)]; exact fl₁)
  set j₂ := j + 64 * ((c.len - j) / 64) with hj₂
  have hl₂ : c.len < j₂ + 64 := by have := inv.le; omega
  -- the 16-byte blocks
  obtain ⟨s₃, x₃, fl₃, m₃, f₃⟩ := cmpX2_ok s₂ 16 (by norm_num) (by rw [inv₂.x2, BitVec.toNat_ofNat]; omega)
  have inv₃ := inv₂.keep m₃ f₃
  obtain ⟨t₄, s₄, x₄, inv₄⟩ := seal16_ok c s0 s₃ ok j₂ inv₃ hl₂ (by rw [f₃.gpr _ (by simp)]; exact fl₃)
  set j₄ := j₂ + 16 * ((c.len - j₂) / 16) with hj₄
  have hl₄ : c.len < j₄ + 16 := by have := inv₂.le; omega
  have hle₄ := inv₄.le
  have hz : I.eval (.vg (.zero .x .x2)) s₄ = some (decide (c.len - j₄ = 0)) := by
    show some (s₄.vg.read .x .x2 == 0) = _
    rw [read_x, inv₄.x2, ofNat_eq_zero _ (by omega)]
  -- the partial block, if any, then `finish`
  have hpart : ∃ t s₅, Exec I (.ite (.vg (.zero .x .x2)) (.block [])
      (seqs [.block sealPartialInit, .loop (.block sealCompose) (.flags .gt), .block sealMix,
        .loop (.block tailStore) (.flags .gt), .block sealPartialHash])) s₄ t s₅ ∧
      MemOut s₅.vg.mem c.Mb c.buf c.out ∧ Hashed c c.out c.out.length s₅ ∧ Frame s0 s₅ tailV tailG := by
    by_cases h : c.len - j₄ = 0
    · have e : j₄ = c.len := by omega
      refine ⟨_, s₄, Exec.iteT (by rw [hz]; simp [h]) (Exec.block rfl), ?_, ?_, inv₄.frame⟩
      · have := inv₄.mem; rwa [e, List.take_of_length_le (by rw [hol])] at this
      · have := inv₄.hashed; rwa [e, ← hol] at this
    · obtain ⟨t, s₅, x, hm, hh, fr⟩ := sealPartial_ok c s0 s₄ ok j₄ inv₄ (by omega) hl₄
      exact ⟨_, s₅, Exec.iteF (by rw [hz]; simp [h]) x, hm, by rw [hol]; exact hh, fr⟩
  obtain ⟨t₅, s₅, x₅, hm₅, hh₅, fr₅⟩ := hpart
  obtain ⟨t₆, s₆, x₆, done⟩ := finish_done c s0 s₅ ok fin c.out hm₅ hh₅ fr₅
  exact ⟨_, s₆, Exec.seq (Exec.block x₁) (Exec.seq x₂ (Exec.seq (Exec.block x₃) (Exec.seq x₄
    (Exec.seq x₅ x₆)))), done⟩

end rind.aarch64.chacha20poly1305asm

/-- info: 'rind.aarch64.chacha20poly1305asm.sealTail_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.chacha20poly1305asm.sealTail_ok
