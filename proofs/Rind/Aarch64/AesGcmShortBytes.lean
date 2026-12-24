module
public import Rind.Aarch64.AsmRuns
public import RindIsa.AArch64.AesGcmShort
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-! # The partial words of rind's one-pass AES-GCM

`loadBytes` reads fewer than eight bytes as a zero-extended word, `storeBytes`
writes them back, and `cryptBytes` XORs a word of keystream into them. -/

open VG VG.AArch64 Rind.AArch64.AesGcmShort rind.aarch64.asm

namespace rind.aarch64.gcmShort

/-- `m` with `f i` XORed into byte `i` of the `n` from `p`. -/
def xorInto (m : Mem) (p : Addr) (f : Nat → Byte) (n : Nat) : Mem :=
  fun x => if (x - p).toNat < n then m x ^^^ f (x - p).toNat else m x

/-- Byte `i` of `x`. -/
def byteOf {w : Nat} (x : BitVec w) (i : Nat) : Byte := x.extractLsb' (8 * i) 8

/-- What `p` runs to, without its trace. -/
def Run (p : Prog I) (s t : S) : Prop := ∃ tr, Exec I p s tr t

theorem _root_.rind.aarch64.asm.Runs.run {is : List Ins} {s t : S} (h : Runs is s t) : Run (.block is) s t :=
  h.imp fun _ => Exec.block

theorem Run.seq {p q : Prog I} {s t u : S} (h : Run p s t) (h' : Run q t u) : Run (.seq p q) s u := by
  obtain ⟨_, h⟩ := h; obtain ⟨_, h'⟩ := h'; exact ⟨_, .seq h h'⟩

theorem Run.ite {c : Rind.AArch64.Cond} {p q : Prog I} {s u : S} (b : Bool) (e : I.eval c s = some b)
    (h : Run (if b then p else q) s u) : Run (.ite c p q) s u := by
  obtain ⟨_, h⟩ := h
  cases b
  · exact ⟨_, .iteF e h⟩
  · exact ⟨_, .iteT e h⟩

theorem Run.nil (s : S) : Run (.block []) s s := ⟨_, .block rfl⟩

/-! ## Bytes of words and of memory -/

theorem getLsbD_read (m : Mem) (p : Addr) (n i : Nat) :
    (m.read p n).getLsbD i = (decide (i < 8 * n) && (m (p + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  by_cases h : i < 8 * n
  · rw [← Mem.extractLsb'_read m p (n := n) (j := i / 8) (by omega), BitVec.getLsbD_extractLsb',
      Nat.div_add_mod]
    simp [h, Nat.mod_lt]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [h]

/-- `w` bytes from byte `k` on, as a register shifted back into place holds
them. -/
theorem getLsbD_shifted (m : Mem) (p : Addr) (k w i : Nat) (hi : i < 64) :
    ((m.read (p + BitVec.ofNat 64 k) w).setWidth 64 <<< (8 * k)).getLsbD i =
      (decide (8 * k ≤ i ∧ i < 8 * (k + w)) && (m (p + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, getLsbD_read]
  by_cases h : 8 * k ≤ i
  · rw [add_ofNat, show k + (i - 8 * k) / 8 = i / 8 by omega, show (i - 8 * k) % 8 = i % 8 by omega]
    by_cases h' : i < 8 * (k + w)
    · simp [hi, h, h', show ¬ i < 8 * k by omega, show i - 8 * k < 8 * w by omega, show i - 8 * k < 64 by omega]
    · simp [h', show ¬ i - 8 * k < 8 * w by omega]
  · simp [h, show i < 8 * k by omega]

theorem write_apply (m : Mem) (p x : Addr) (n : Nat) (v : BitVec (8 * n)) :
    m.write p n v x = if (x - p).toNat < n then byteOf v (x - p).toNat else m x := rfl

theorem byteOf_setWidth {w v : Nat} (x : BitVec w) (i : Nat) (h : 8 * i + 8 ≤ v) :
    byteOf (x.setWidth v) i = byteOf x i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [byteOf, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, show 8 * i + j < v by omega,
    decide_true, Bool.true_and]

/-- A shifted word's `w` low bytes, stored back in place. -/
theorem write_shifted (m : Mem) (p x : Addr) (k w v : Nat) (y : BitVec 64) (hk : k + w ≤ 8) (hv : 8 * w ≤ v) :
    m.write (p + BitVec.ofNat 64 k) w (((y >>> (8 * k)).setWidth v).setWidth (8 * w)) x =
      if k ≤ (x - p).toNat ∧ (x - p).toNat < k + w then byteOf y (x - p).toNat else m x := by
  rw [write_apply]
  by_cases h : k ≤ (x - p).toNat ∧ (x - p).toNat < k + w
  · have e : (x - (p + BitVec.ofNat 64 k)).toNat = (x - p).toNat - k := by bv_omega
    rw [ite_eq_left h, ite_eq_left (by omega), e, byteOf_setWidth _ _ (by omega), byteOf_setWidth _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [byteOf, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
    congr 2; omega
  · rw [ite_eq_right h, ite_eq_right (by bv_omega)]

theorem write_low (m : Mem) (p x : Addr) (w v : Nat) (y : BitVec 64) (hv : 8 * w ≤ v) :
    m.write p w ((y.setWidth v).setWidth (8 * w)) x =
      if (x - p).toNat < w then byteOf y (x - p).toNat else m x := by
  rw [write_apply]; split
  · rw [byteOf_setWidth _ _ (by omega), byteOf_setWidth _ _ (by omega)]
  · rfl

theorem write_word (m : Mem) (p x : Addr) (n : Nat) (y : BitVec 64) :
    m.write p n (y.setWidth (8 * n)) x = if (x - p).toNat < n then byteOf y (x - p).toNat else m x := by
  rw [write_apply]; split
  · rw [byteOf_setWidth _ _ (by omega)]
  · rfl

/-- Keystream XORed into `n` bytes, as a store of the sum writes it. -/
theorem write_xor (m : Mem) (p : Addr) (n : Nat) (k : BitVec (8 * n)) :
    m.write p n (m.read p n ^^^ k) = xorInto m p (byteOf k) n := by
  funext x
  rw [write_apply, xorInto]; split
  · rename_i h
    rw [byteOf, show ∀ a b : BitVec (8 * n), (a ^^^ b).extractLsb' (8 * (x - p).toNat) 8 =
        a.extractLsb' (8 * (x - p).toNat) 8 ^^^ b.extractLsb' (8 * (x - p).toNat) 8 from fun _ _ => by
          apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj],
      Mem.extractLsb'_read _ _ h, byteOf]
    congr 2; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  · rfl

/-! ## Loads -/

variable {s : S} {n : Nat}

/-- The `n < 8` bytes at `p`, zero-extended. -/
def loadWord (m : Mem) (p : Addr) (n : Nat) : BitVec 64 := (m.read p n).setWidth 64

theorem cbz_ofNat {r : Reg} (h : s.vg.gpr r = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    I.eval (.vg (.zero .x r)) s = some (decide (n = 0)) := eval_cbz (by rw [h]; simp; omega)

/-- The register arithmetic of the offsets. -/
theorem sub_word (h : k ≤ n) (hn : n < 8) : BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n - k) :=
  ofNat_sub _ _ h (by omega)
theorem half_word (hn : n < 8) : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  interval_cases n <;> rfl
theorem bits_word (hn : n < 8) : (BitVec.ofNat 64 n <<< 3).toNat % 64 = 8 * n := by
  interval_cases n <;> rfl


theorem widen {w : Nat} (hw : w ≤ 32) (x : BitVec w) : (x.setWidth 32).setWidth 64 = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : i < 32
  · simp [h]
  · rw [BitVec.getLsbD_of_ge x i (by omega), Bool.and_false]

theorem loadFour_ok (p : Reg) (hp : p ∉ [Reg.x15, .x16, .x17]) (h4 : 4 ≤ n) (hn : n < 8)
    (x13 : s.vg.gpr .x13 = BitVec.ofNat 64 n)
    (w₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr p) 4)
    (w₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr p + BitVec.ofNat 64 (n - 4)) 4) :
    ∃ u, Runs [.vg (.ldr .w .x15 p 0), .vg (.subImm .x .x16 .x13 4), .vg (.add .x .x17 p .x16),
        .vg (.ldr .w .x17 .x17 0), .vg (.lsl .x .x16 .x16 3), .lslv .x17 .x17 .x16,
        .vg (.logic .orr .x .x15 .x15 .x17)] s u ∧
      u.vg.gpr .x15 = loadWord s.vg.mem (s.vg.gpr p) n ∧ Keeps s u [] [.x15, .x16, .x17] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
  apply runOf
  · rw [execBlock_acc]
    a64_run [VG.AArch64.addr, VG.AArch64.Size.bytes, BitVec.add_zero, x13, sub_word h4 hn, hp,
      bits_word (show n - 4 < 8 by omega)]
    rfl
  · refine ⟨?_, by unfold Keeps; a64_out⟩
    simp only [gpr_write, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or]
    rw [widen (by decide), widen (by decide), getLsbD_shifted _ _ _ _ _ hi, loadWord, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
      getLsbD_read, getLsbD_read]
    cases (s.vg.mem _).getLsbD (i % 8)
    · simp
    · simp only [hi, decide_true, Bool.true_and, Bool.and_true, ← Bool.decide_or]
      apply decide_eq_decide.2; omega

theorem loadFew_ok (p : Reg) (hp : p ∉ [Reg.x15, .x16, .x17]) (h0 : 0 < n) (hn : n < 4)
    (x13 : s.vg.gpr .x13 = BitVec.ofNat 64 n)
    (w₀ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr p) 1)
    (w₁ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr p + BitVec.ofNat 64 (n / 2)) 1)
    (w₂ : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr p + BitVec.ofNat 64 (n - 1)) 1) :
    ∃ u, Runs [.vg (.ldrb .x15 p 0), .vg (.lsr .x .x16 .x13 1), .ldrbReg .x17 p .x16,
        .vg (.lsl .x .x16 .x16 3), .lslv .x17 .x17 .x16, .vg (.logic .orr .x .x15 .x15 .x17),
        .vg (.subImm .x .x16 .x13 1), .ldrbReg .x17 p .x16,
        .vg (.lsl .x .x16 .x16 3), .lslv .x17 .x17 .x16, .vg (.logic .orr .x .x15 .x15 .x17)] s u ∧
      u.vg.gpr .x15 = loadWord s.vg.mem (s.vg.gpr p) n ∧ Keeps s u [] [.x15, .x16, .x17] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp
  apply runOf
  · rw [execBlock_acc]
    a64_run [VG.AArch64.addr, VG.AArch64.Size.bytes, BitVec.add_zero, Nat.mod_one, x13, hp,
      sub_word (show 1 ≤ n by omega) (show n < 8 by omega), half_word (show n < 8 by omega),
      bits_word (show n / 2 < 8 by omega), bits_word (show n - 1 < 8 by omega)]
    rfl
  · refine ⟨?_, by unfold Keeps; a64_out⟩
    simp only [gpr_write, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or]
    rw [widen (by decide), widen (by decide), widen (by decide), getLsbD_shifted _ _ _ _ _ hi, getLsbD_shifted _ _ _ _ _ hi, loadWord,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, getLsbD_read, getLsbD_read]
    cases (s.vg.mem _).getLsbD (i % 8)
    · simp
    · simp only [hi, decide_true, Bool.true_and, Bool.and_true, ← Bool.decide_or]
      apply decide_eq_decide.2; interval_cases n <;> omega


theorem cmp_ok (s : S) (r : Reg) (k : Nat) (hk : k < 4096) : ∃ u, Runs [.cmpImm r k] s u ∧
    u.vg.c = carry (s.vg.gpr r) (~~~(BitVec.ofNat 64 k)) true ∧ Keeps s u [] [] := by
  apply runOf
  · rw [execBlock_acc]; a64_run [hk]; rfl
  · exact ⟨rfl, ⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl⟩⟩

theorem eval_hs {u : S} {n k : Nat} (h : u.vg.c = carry (BitVec.ofNat 64 n) (~~~(BitVec.ofNat 64 k)) true)
    (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) (hk0 : 0 < k) : I.eval (.flags .hs) u = some (decide (k ≤ n)) := by
  change some u.vg.c = _
  rw [h, carry]; congr 1
  apply decide_eq_decide.2
  simp only [BitVec.toNat_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hk, Bool.toNat_true]
  omega

theorem loadBytes_ok {p : Reg} (hp : p ∉ [Reg.x15, .x16, .x17]) (hn : n < 8)
    (x13 : s.vg.gpr .x13 = BitVec.ofNat 64 n) (r : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr p) n) :
    ∃ u, Run (loadBytes p) s u ∧ u.vg.gpr .x15 = loadWord s.vg.mem (s.vg.gpr p) n ∧
      Keeps s u [] [.x15, .x16, .x17] := by
  obtain ⟨u₀, r₀, z₀, k₀⟩ : ∃ u, Runs [.movZero .x15] s u ∧ u.vg.gpr .x15 = 0 ∧ Keeps s u [] [.x15] := by
    apply runOf
    · rw [execBlock_acc]; a64_run [BitVec.add_zero]; rfl
    · unfold Keeps; a64_out
  have x13₀ : u₀.vg.gpr .x13 = BitVec.ofNat 64 n := by rw [k₀.frame.gpr _ (by decide), x13]
  by_cases h0 : n = 0
  · refine ⟨u₀, (Runs.run r₀).seq (.ite _ (cbz_ofNat x13₀ (by omega)) (by simpa [h0] using Run.nil _)), ?_,
      k₀.mono (by simp) (by simp)⟩
    subst h0; rw [z₀, loadWord, BitVec.eq_nil (Mem.read _ _ 0)]; simp
  obtain ⟨u₁, r₁, c₁, k₁⟩ := cmp_ok u₀ .x13 4 (by decide)
  have x13₁ : u₁.vg.gpr .x13 = BitVec.ofNat 64 n := by rw [k₁.frame.gpr _ (by decide), x13₀]
  have k : Keeps s u₁ [] [.x15] := k₀.trans (k₁.mono (by simp) (by simp))
  have hp' : p ∉ [Reg.x15] := fun h => hp (by simp at h; simp [h])
  have e : u₁.vg.gpr p = s.vg.gpr p := k.frame.gpr _ hp'
  have rg (i w : Nat) (h : i + w ≤ n) : InRegions (u₁.vg.rd ++ u₁.vg.wr) (u₁.vg.gpr p + BitVec.ofNat 64 i) w := by
    rw [k.frame.rd, k.frame.wr, e]; exact InRegions.sub r i w h
  have rz := rg 0
  simp only [BitVec.add_zero, Nat.zero_add] at rz
  have done {u : S} {is : List Ins} (r₂ : Runs is u₁ u) (hi : (.block is : Prog I) =
      if decide (4 ≤ n) then _ else _) (v : u.vg.gpr .x15 = loadWord u₁.vg.mem (u₁.vg.gpr p) n)
      (k₂ : Keeps u₁ u [] [.x15, .x16, .x17]) :
      ∃ u, Run (loadBytes p) s u ∧ u.vg.gpr .x15 = loadWord s.vg.mem (s.vg.gpr p) n ∧
        Keeps s u [] [.x15, .x16, .x17] :=
    ⟨u, (Runs.run r₀).seq (.ite _ (cbz_ofNat x13₀ (by omega)) (by
      rw [decide_eq_false h0]
      exact (Runs.run r₁).seq (.ite _ (eval_hs (x13₀ ▸ c₁) (by omega) (by omega) (by omega)) (hi ▸ Runs.run r₂)))),
      by rw [v, k.2, e], (k.mono (by simp) (by simp)).trans k₂⟩
  by_cases h4 : 4 ≤ n
  · obtain ⟨u, r₂, v, k₂⟩ := loadFour_ok p hp h4 hn x13₁ (rz 4 h4) (rg (n - 4) 4 (by omega))
    exact done r₂ (by rw [decide_eq_true h4]; rfl) v k₂
  · obtain ⟨u, r₂, v, k₂⟩ := loadFew_ok p hp (by omega) (by omega) x13₁ (rz 1 (by omega))
      (rg (n / 2) 1 (by omega)) (rg (n - 1) 1 (by omega))
    exact done r₂ (by rw [decide_eq_false h4]; rfl) v k₂

/-! ## Stores -/

theorem read_w (g : VG.AArch64.State) (r : Reg) : g.read .w r = (g.gpr r).setWidth 32 := rfl

theorem storeFour_ok (h4 : 4 ≤ n) (hn : n < 8) (x13 : s.vg.gpr .x13 = BitVec.ofNat 64 n)
    (w₀ : InRegions s.vg.wr (s.vg.gpr .x6) 4)
    (w₁ : InRegions s.vg.wr (s.vg.gpr .x6 + BitVec.ofNat 64 (n - 4)) 4) :
    ∃ u, Runs [.vg (.str .w .x15 .x6 0), .vg (.subImm .x .x16 .x13 4), .vg (.lsl .x .x17 .x16 3),
        .lsrv .x17 .x15 .x17, .vg (.add .x .x16 .x6 .x16), .vg (.str .w .x17 .x16 0)] s u ∧
      u.vg.mem = s.vg.mem.write (s.vg.gpr .x6) n ((s.vg.gpr .x15).setWidth (8 * n)) ∧
      Frame s u [] [.x16, .x17] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [VG.AArch64.addr, VG.AArch64.Size.bytes, read_w, BitVec.add_zero, x13, sub_word h4 hn,
      bits_word (show n - 4 < 8 by omega)]
    rfl
  · refine ⟨?_, by a64_out⟩
    simp only [mem_setMem]
    funext x
    rw [write_shifted _ _ _ _ _ _ _ (by omega) (by decide), write_low _ _ _ _ _ _ (by decide), write_word]
    split_ifs <;> first | rfl | omega

theorem storeFew_ok (h0 : 0 < n) (hn : n < 4) (x13 : s.vg.gpr .x13 = BitVec.ofNat 64 n)
    (w₀ : InRegions s.vg.wr (s.vg.gpr .x6) 1)
    (w₁ : InRegions s.vg.wr (s.vg.gpr .x6 + BitVec.ofNat 64 (n / 2)) 1)
    (w₂ : InRegions s.vg.wr (s.vg.gpr .x6 + BitVec.ofNat 64 (n - 1)) 1) :
    ∃ u, Runs [.vg (.strb .x15 .x6 0),
        .vg (.lsr .x .x16 .x13 1), .vg (.lsl .x .x17 .x16 3), .lsrv .x17 .x15 .x17,
        .vg (.add .x .x16 .x6 .x16), .vg (.strb .x17 .x16 0),
        .vg (.subImm .x .x16 .x13 1), .vg (.lsl .x .x17 .x16 3), .lsrv .x17 .x15 .x17,
        .vg (.add .x .x16 .x6 .x16), .vg (.strb .x17 .x16 0)] s u ∧
      u.vg.mem = s.vg.mem.write (s.vg.gpr .x6) n ((s.vg.gpr .x15).setWidth (8 * n)) ∧
      Frame s u [] [.x16, .x17] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [VG.AArch64.addr, VG.AArch64.Size.bytes, read_w, BitVec.add_zero, Nat.mod_one, x13,
      sub_word (show 1 ≤ n by omega) (show n < 8 by omega), half_word (show n < 8 by omega),
      bits_word (show n / 2 < 8 by omega), bits_word (show n - 1 < 8 by omega)]
    rfl
  · refine ⟨?_, by a64_out⟩
    simp only [mem_setMem]
    funext x
    rw [write_shifted _ _ _ _ 1 _ _ (by omega) (by decide), write_shifted _ _ _ _ 1 _ _ (by omega) (by decide),
      write_low _ _ _ 1 _ _ (by decide), write_word]
    split_ifs <;> first | rfl | omega

theorem storeBytes_ok (hn : n < 8) (x13 : s.vg.gpr .x13 = BitVec.ofNat 64 n)
    (r : InRegions s.vg.wr (s.vg.gpr .x6) n) :
    ∃ u, Run storeBytes s u ∧
      u.vg.mem = s.vg.mem.write (s.vg.gpr .x6) n ((s.vg.gpr .x15).setWidth (8 * n)) ∧
      Frame s u [] [.x16, .x17] := by
  by_cases h0 : n = 0
  · refine ⟨s, .ite _ (cbz_ofNat x13 (by omega)) (by simpa [h0] using Run.nil _), ?_, .refl _ _ _⟩
    subst h0; funext x; rw [write_word, ite_eq_right (Nat.not_lt_zero _)]
  obtain ⟨u₁, r₁, c₁, k₁⟩ := cmp_ok s .x13 4 (by decide)
  have x13₁ : u₁.vg.gpr .x13 = BitVec.ofNat 64 n := by rw [k₁.frame.gpr _ (by decide), x13]
  have e : u₁.vg.gpr .x6 = s.vg.gpr .x6 := k₁.frame.gpr _ (by decide)
  have rg (i w : Nat) (h : i + w ≤ n) : InRegions u₁.vg.wr (u₁.vg.gpr .x6 + BitVec.ofNat 64 i) w := by
    rw [k₁.frame.wr, e]; exact InRegions.sub r i w h
  have rz := rg 0
  simp only [BitVec.add_zero, Nat.zero_add] at rz
  have done {u : S} {is : List Ins} (r₂ : Runs is u₁ u) (hi : (.block is : Prog I) =
      if decide (4 ≤ n) then _ else _)
      (v : u.vg.mem = u₁.vg.mem.write (u₁.vg.gpr .x6) n ((u₁.vg.gpr .x15).setWidth (8 * n)))
      (k₂ : Frame u₁ u [] [.x16, .x17]) :
      ∃ u, Run storeBytes s u ∧
        u.vg.mem = s.vg.mem.write (s.vg.gpr .x6) n ((s.vg.gpr .x15).setWidth (8 * n)) ∧
        Frame s u [] [.x16, .x17] :=
    ⟨u, .ite _ (cbz_ofNat x13 (by omega)) (by
      rw [decide_eq_false h0]
      exact (Runs.run r₁).seq (.ite _ (eval_hs (x13 ▸ c₁) (by omega) (by omega) (by omega)) (hi ▸ Runs.run r₂))),
      by rw [v, k₁.2, e, k₁.frame.gpr _ (by decide)], (k₁.frame.mono (by simp) (by simp)).trans k₂⟩
  by_cases h4 : 4 ≤ n
  · obtain ⟨u, r₂, v, k₂⟩ := storeFour_ok h4 hn x13₁ (rz 4 h4) (rg (n - 4) 4 (by omega))
    exact done r₂ (by rw [decide_eq_true h4]; rfl) v k₂
  · obtain ⟨u, r₂, v, k₂⟩ := storeFew_ok (by omega) (by omega) x13₁ (rz 1 (by omega))
      (rg (n / 2) 1 (by omega)) (rg (n - 1) 1 (by omega))
    exact done r₂ (by rw [decide_eq_false h4]; rfl) v k₂

/-! ## Keystream -/

/-- A word of up to eight bytes stored back with keystream XORed in. -/
theorem write_loadWord (m : Mem) (p : Addr) (k : BitVec 64) (hn : n ≤ 8) :
    m.write p n ((loadWord m p n ^^^ k).setWidth (8 * n)) = xorInto m p (byteOf k) n := by
  have e : (loadWord m p n ^^^ k).setWidth (8 * n) = m.read p n ^^^ k.setWidth (8 * n) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [loadWord, hi, show i < 64 by omega]
  rw [e, write_xor]; funext x; simp only [xorInto]; split
  · rw [byteOf_setWidth _ _ (by omega)]
  · rfl

theorem getLsbD_byteOf {w : Nat} (x : BitVec w) (i : Nat) : (byteOf x (i / 8)).getLsbD (i % 8) = x.getLsbD i := by
  rw [byteOf, BitVec.getLsbD_extractLsb', Nat.div_add_mod]; simp [Nat.mod_lt]

/-- Reading back what `xorInto` wrote. -/
theorem getLsbD_read_xorInto (m : Mem) (p : Addr) (f : Nat → Byte) (n i : Nat) (hn : n < 2 ^ 64) :
    ((xorInto m p f n).read p n).getLsbD i =
      (decide (i < 8 * n) && ((m.read p n).getLsbD i ^^ (f (i / 8)).getLsbD (i % 8))) := by
  rw [getLsbD_read, getLsbD_read]
  by_cases h : i < 8 * n
  · have e : (p + BitVec.ofNat 64 (i / 8) - p).toNat = i / 8 := Mem.sub_ofNat_toNat p (by omega)
    simp only [xorInto, e, show i / 8 < n by omega, ↓reduceIte, BitVec.getLsbD_xor, h, decide_true, Bool.true_and]
  · simp [h]

/-- The ciphertext a seal hashes: the sum, with the keystream past its end
masked off. -/
theorem mask_word (m : Mem) (p : Addr) (k : BitVec 64) (hn : n < 8) :
    (loadWord m p n ^^^ k) &&& ~~~(~~~0#64 <<< (8 * n)) = loadWord (xorInto m p (byteOf k) n) p n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show ~~~0#64 = BitVec.allOnes 64 from rfl, loadWord, loadWord, BitVec.getLsbD_setWidth, getLsbD_read_xorInto _ _ _ _ _ (by omega), getLsbD_byteOf]
  by_cases h : i < 8 * n
  · simp [hi, h]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hi, h,
      show i - 8 * n < 64 by omega, decide_true, decide_false, Bool.not_false, Bool.and_self, Bool.not_true,
      Bool.and_false, Bool.false_and]

/-- What `cryptBytes` and `cryptWord` do to the `n` bytes at x6: XOR in the
keystream word `k`, and leave the ciphertext in x14. -/
structure Crypted (dec : Bool) (n : Nat) (k : BitVec 64) (s u : S) : Prop where
  mem : u.vg.mem = xorInto s.vg.mem (s.vg.gpr .x6) (byteOf k) n
  text : u.vg.gpr .x14 = loadWord (if dec then s.vg.mem else u.vg.mem) (s.vg.gpr .x6) n
  frame : Frame s u [] [.x14, .x15, .x16, .x17]

theorem cryptBytes_ok (dec : Bool) {ks : Reg} (hk : ks ∉ [Reg.x14, .x15, .x16, .x17]) (hn : n < 8)
    (x13 : s.vg.gpr .x13 = BitVec.ofNat 64 n) (r : InRegions s.vg.wr (s.vg.gpr .x6) n) :
    ∃ u, Run (cryptBytes dec ks) s u ∧ Crypted dec n (s.vg.gpr ks) s u := by
  obtain ⟨u₁, r₁, v₁, k₁⟩ := loadBytes_ok (p := .x6) (by decide) hn x13 (inRead r)
  have hk' := hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk'
  have x13₁ : u₁.vg.gpr .x13 = BitVec.ofNat 64 n := by rw [k₁.frame.gpr _ (by decide), x13]
  have ek : u₁.vg.gpr ks = s.vg.gpr ks := k₁.frame.gpr _ (by simp [hk'])
  obtain ⟨u₂, r₂, v₂, t₂, k₂⟩ : ∃ u, Runs (if dec then [.movReg .x14 .x15, .vg (.logic .eor .x .x15 .x15 ks)]
      else [.vg (.logic .eor .x .x15 .x15 ks), .vg (.lsl .x .x16 .x13 3), .mvnZr .x17,
        .lslv .x17 .x17 .x16, .mvnReg .x17 .x17, .vg (.logic .and .x .x14 .x15 .x17)]) u₁ u ∧
      u.vg.gpr .x15 = u₁.vg.gpr .x15 ^^^ u₁.vg.gpr ks ∧
      u.vg.gpr .x14 = (if dec then u₁.vg.gpr .x15 else
        (u₁.vg.gpr .x15 ^^^ u₁.vg.gpr ks) &&& ~~~(~~~0#64 <<< (8 * n))) ∧
      Keeps u₁ u [] [.x14, .x15, .x16, .x17] := by
    cases dec <;> apply runOf
    · rw [execBlock_acc]
      a64_run [Bool.false_eq_true, hk', x13₁, bits_word hn]
      rfl
    · unfold Keeps; a64_out
    · rw [execBlock_acc]
      a64_run [hk']
      rfl
    · unfold Keeps; a64_out
  have k : Keeps s u₂ [] [.x14, .x15, .x16, .x17] := (k₁.mono (by simp) (by simp)).trans k₂
  obtain ⟨u₃, r₃, m₃, f₃⟩ := storeBytes_ok (s := u₂) hn (by rw [k.frame.gpr _ (by decide), x13])
    (by rw [k.frame.wr, k.frame.gpr _ (by decide)]; exact r)
  have hm : u₃.vg.mem = xorInto s.vg.mem (s.vg.gpr .x6) (byteOf (s.vg.gpr ks)) n := by
    rw [m₃, k.2, k.frame.gpr _ (by decide), v₂, v₁, ek, write_loadWord _ _ _ (by omega)]
  refine ⟨u₃, r₁.seq (.seq (by cases dec <;> exact Runs.run r₂) r₃), hm, ?_,
    k.frame.trans (f₃.mono (by simp) (by simp))⟩
  rw [f₃.gpr _ (by decide), t₂, hm, v₁, ek]
  cases dec
  · exact mask_word _ _ _ hn
  · rfl

theorem cryptWord_ok (dec : Bool) (s : S) (r : InRegions s.vg.wr (s.vg.gpr .x6) 8) :
    ∃ u, Runs (cryptWord dec) s u ∧ Crypted dec 8 (s.vg.gpr .x0) s u := by
  have r' := inRead r
  have w (x : BitVec 64) : x.setWidth (8 * 8) = x := BitVec.setWidth_eq x
  obtain ⟨u, run, hm, t, f⟩ : ∃ u, Runs (cryptWord dec) s u ∧
      u.vg.mem = s.vg.mem.write (s.vg.gpr .x6) 8
        ((loadWord s.vg.mem (s.vg.gpr .x6) 8 ^^^ s.vg.gpr .x0).setWidth (8 * 8)) ∧
      u.vg.gpr .x14 = (if dec then loadWord s.vg.mem (s.vg.gpr .x6) 8 else
        loadWord s.vg.mem (s.vg.gpr .x6) 8 ^^^ s.vg.gpr .x0) ∧ Frame s u [] [.x14, .x15, .x16, .x17] := by
    cases dec <;> apply runOf
    · rw [execBlock_acc]
      a64_run [cryptWord, Bool.false_eq_true, VG.AArch64.addr, VG.AArch64.Size.bytes, BitVec.add_zero]
      rfl
    · a64_out
    · rw [execBlock_acc]
      a64_run [cryptWord, VG.AArch64.addr, VG.AArch64.Size.bytes, BitVec.add_zero]
      rfl
    · a64_out
  rw [write_loadWord _ _ _ (by omega)] at hm
  refine ⟨u, run, hm, ?_, f⟩
  rw [t, hm]
  cases dec
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [Bool.false_eq_true, ↓reduceIte, loadWord, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth]
    rw [getLsbD_read_xorInto _ _ _ _ _ (by omega), getLsbD_byteOf]; simp [hi]
  · rfl

end rind.aarch64.gcmShort
