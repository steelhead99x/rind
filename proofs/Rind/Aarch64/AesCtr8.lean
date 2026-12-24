module
public import Rind.Aarch64.AesBlock
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-! # AES-CTR, a chunk of eight blocks at a time

The crypto-extension CTR kernels on the RindIsa programs checked against the
ELF objects. Each chunk takes eight counter blocks in v0–v7 through the
rounds, then XORs in its input through v17 and v18, which the next chunk
reloads with keys 0 and 1. The loop invariant is the memory after the
chunks so far, with the counter, chunk pointer and count advanced. The
instruction model still needs the ArmPilot refinement. -/

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64.AesBlock rind.aarch64.asm

namespace rind.aarch64.aesBlock

/-- Counter block `c`: the nonce's twelve bytes, then `c` big-endian. -/
def ctrIn (nonce : BitVec 96) (c : BitVec 32) : BitVec 128 := rev32 c ++ nonce

/-- Keystream block `i` from the counter `ctr`, which wraps within 32 bits. -/
def keystream (n : Nat) (nonce : BitVec 96) (ctr : BitVec 32) (rk : List (BitVec 128)) (i : Nat) :
    BitVec 128 :=
  result false n (ctrIn nonce (ctr + BitVec.ofNat 32 i)) rk

/-- `m` with `ks` XORed into its first `k` blocks from `a`. -/
def xorBlocks (m : Mem) (a : Addr) (ks : Nat → BitVec 128) : Nat → Mem
  | 0 => m
  | i + 1 => (xorBlocks m a ks i).write (a + BitVec.ofNat 64 (16 * i)) 16
      (m.read (a + BitVec.ofNat 64 (16 * i)) 16 ^^^ ks i)

/-- x0 holds the nonce, x1 the `n + 1` round keys, x2 `count` chunks, x3
`count`, at least one, and w4 the first counter. Keys 0 and 1, which every
chunk reloads, lie outside the chunks. -/
structure Ctr8Pre (n : Nat) (rk : List (BitVec 128)) (count : Nat) (s : S) : Prop where
  rounds : n = 10 ∨ n = 12 ∨ n = 14
  length : rk.length = n + 1
  keys : Keys s rk
  nonce : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x0) 12
  chunks : InRegions s.vg.wr (s.vg.gpr .x2) (128 * count)
  x3 : (s.vg.gpr .x3).toNat = count
  nonempty : 0 < count
  fits : 128 * count < 2 ^ 64
  apart : ∀ k < 32, 128 * count ≤ (s.vg.gpr .x1 + BitVec.ofNat 64 k - s.vg.gpr .x2).toNat

/-- The vector registers the kernels write. -/
def ctrVectors : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v16, .v17, .v18, .v19, .v20, .v21, .v22, .v23,
   .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31]

/-- The general registers the kernels write. -/
def ctrGprs : List Reg := [.x2, .x3, .x4, .x5, .x6]

/-- Every block of the chunks is its input XOR its keystream block, and the
kernels write no other memory or register outside their lists. -/
structure Ctr8Post (n : Nat) (rk : List (BitVec 128)) (count : Nat) (s t : S) : Prop where
  mem : t.vg.mem = xorBlocks s.vg.mem (s.vg.gpr .x2)
    (keystream n (s.vg.mem.read (s.vg.gpr .x0) 12) ((s.vg.gpr .x4).setWidth 32) rk) (8 * count)
  frame : Frame s t ctrVectors ctrGprs

/-! ## Running blocks -/

/-- A block made of `m` pieces, each keeping `Q` one step further. -/
private theorem runs_range (f : Nat → List Ins) (Q : Nat → S → Prop) {s : S} (h0 : Q 0 s) :
    ∀ m, (∀ j u, j < m → Q j u → ∃ u', Runs (f j) u u' ∧ Q (j + 1) u') →
      ∃ u, Runs ((List.range m).flatMap f) s u ∧ Q m u
  | 0, _ => ⟨s, ⟨[], rfl⟩, h0⟩
  | m + 1, step => by
    obtain ⟨u, r, q⟩ := runs_range f Q h0 m (fun j u hj => step j u (by omega))
    obtain ⟨u', r', q'⟩ := step m u (by omega) q
    refine ⟨u', ?_, q'⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact r.append r'

/-! ## Registers -/

/-- The eight lanes. -/
def ctrLanes : List VReg := [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7]

private theorem lane_mem : ∀ j < 8, lane j ∈ ctrLanes := by decide
private theorem lane_inj : ∀ i < 8, ∀ j < 8, lane i = lane j → i = j := by decide
private theorem key_lane : ∀ i ≤ 14, ctrKey i ∉ ctrLanes := by decide
private theorem key_inj : ∀ i ≤ 14, ∀ j ≤ 14, ctrKey i = ctrKey j → i = j := by decide
private theorem key_ne_v16 : ∀ i ≤ 14, ctrKey i ≠ .v16 := by decide
private theorem key_vectors : ∀ i ≤ 14, ctrKey i ∈ ctrVectors := by decide
private theorem lanes_vectors : ∀ r ∈ ctrLanes, r ∈ ctrVectors := by decide
private theorem lane_ne_v17 : ∀ j < 8, lane j ≠ .v17 := by decide
private theorem lane_ne_v18 : ∀ j < 8, lane j ≠ .v18 := by decide
private theorem v16_lane : VReg.v16 ∉ ctrLanes := by decide

private theorem lane_ne {i j : Nat} (hi : i < 8) (hj : j < 8) (h : i ≠ j) : lane i ≠ lane j :=
  fun e => h (lane_inj i hi j hj e)

private theorem not_lane {r : VReg} (h : r ∉ ctrLanes) {j : Nat} (hj : j < 8) : r ≠ lane j := by
  rintro rfl; exact h (lane_mem j hj)

/-! ## Counter blocks -/

private theorem lanes_eq (v : BitVec 128) (a : BitVec 64) (b w : BitVec 32) :
    setLane (setLane (setLane v 64 0 a) 32 2 b) 32 3 w = w ++ b ++ a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [setLane, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and, Nat.reduceMul, Nat.sub_zero,
    Nat.not_lt_zero, decide_false, Bool.not_false]
  by_cases h₁ : i < 64
  · simp [h₁, show i < 96 by omega, show i < 128 by omega]
  · by_cases h₂ : i < 96
    · simp [h₁, h₂, show i - 64 < 32 by omega, show i - 64 < 128 by omega]
    · simp [h₁, h₂, show ¬ i - 64 < 32 by omega, show i - 64 < 128 by omega,
        show i - 96 < 32 by omega, show i - 96 < 128 by omega, show i - 64 - 32 = i - 96 by omega]

private theorem read12 (m : Mem) (a : Addr) : m.read a 12 = m.read (a + 8#64) 4 ++ m.read a 8 := by
  apply Mem.read_eq_of_bytes
  intro i hi
  by_cases h : i < 8
  · rw [← Mem.extractLsb'_read m a (n := 8) h]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_append,
      show 8 * i + j < 64 by omega, ↓reduceIte]
  · rw [show a + BitVec.ofNat 64 i = a + 8#64 + BitVec.ofNat 64 (i - 8) by bv_omega,
      ← Mem.extractLsb'_read m (a + 8#64) (n := 4) (j := i - 8) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_append,
      show ¬ 8 * i + j < 64 by omega, ↓reduceIte]
    congr 1; omega

/-- The counter blocks of one chunk. -/
private theorem counter (u : S) (j : Nat) (hj : j < 8) :
    ∃ u', Runs [.vg (.addImm .w .x5 .x4 j), .vg (.vop (.mov (lane j) .v16)),
      .vg (.rev32 .x5 .x5), .vg (.vop (.ins .s4 (lane j) 3 .x5))] u u' ∧
      u'.vg.v (lane j) = setLane (u.vg.v .v16) 32 3 (rev32 ((u.vg.gpr .x4).setWidth 32 + BitVec.ofNat 32 j)) ∧
      Keeps u u' [lane j] [.x5] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [show j < 4096 by omega, VG.AArch64.State.read, BitVec.setWidth_setWidth_of_le]
    rfl
  · refine ⟨?_, ⟨⟨?_, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    · simp
    · intro r hr; simp only [List.mem_singleton] at hr; simp [hr]
    · intro r hr; simp only [List.mem_singleton] at hr; simp [hr]


/-- Counter blocks `ctr`, `ctr + 1`, ... `ctr + 7` in the lanes. -/
private theorem counters (t : S) (nonce : BitVec 96)
    (hn : ∀ w, setLane (t.vg.v .v16) 32 3 w = w ++ nonce) :
    ∃ u, Runs ctrCounters t u ∧ Keeps t u ctrLanes [.x5] ∧
      ∀ j < 8, u.vg.v (lane j) = ctrIn nonce ((t.vg.gpr .x4).setWidth 32 + BitVec.ofNat 32 j) := by
  obtain ⟨u, run, keep, lanes⟩ := runs_range _
    (fun k u => Keeps t u ctrLanes [.x5] ∧
      ∀ j < k, u.vg.v (lane j) = ctrIn nonce ((t.vg.gpr .x4).setWidth 32 + BitVec.ofNat 32 j))
    ⟨⟨Frame.refl _ _ _, rfl⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩ 8 (by
      intro k u hk ⟨keep, lanes⟩
      obtain ⟨u', run, hv, keep'⟩ := counter u k hk
      refine ⟨u', run, keep.trans (keep'.mono (by simp [lane_mem k hk]) (by simp)), ?_⟩
      intro j hj
      by_cases e : j = k
      · subst e
        rw [hv, keep.frame.v _ v16_lane, keep.frame.gpr _ (by decide), hn, ctrIn]
      · rw [keep'.frame.v _ (by simp [lane_ne (by omega) hk e]), lanes j (by omega)])
  exact ⟨u, run, keep, lanes⟩

/-! ## Rounds -/

private theorem roundLane (u : S) (j : Nat) (k : VReg) (mix : Bool) :
    ∃ u', Runs (.vg (.vop (.aese (lane j) k)) ::
        if mix then [.vg (.vop (.aesmc (lane j) (lane j)))] else []) u u' ∧
      u'.vg.v (lane j) = (if mix then step false else last false) (u.vg.v (lane j)) (u.vg.v k) ∧
      Keeps u u' [lane j] [] := by
  cases mix
  · apply runOf
    · rw [execBlock_acc]
      a64_run [ne_eq]
      rfl
    · refine ⟨?_, ⟨⟨fun _ _ => rfl, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
      · simp [last, gcm8x192.aese_eq]
      · intro r hr; simp only [List.mem_singleton] at hr; simp [hr]
  · apply runOf
    · rw [execBlock_acc]
      a64_run [ne_eq]
      rfl
    · refine ⟨?_, ⟨⟨fun _ _ => rfl, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
      · simp [step, last, gcm8x192.aese_eq, gcm8x192.aesMixColumns_eq]
      · intro r hr; simp only [List.mem_singleton] at hr; simp [hr]

/-- An operation on each lane in turn, with the same second operand `k`. -/
private theorem allLanes (f : Nat → List Ins) (g : BitVec 128 → BitVec 128 → BitVec 128) (k : VReg)
    (hk : k ∉ ctrLanes)
    (piece : ∀ j u, ∃ u', Runs (f j) u u' ∧ u'.vg.v (lane j) = g (u.vg.v (lane j)) (u.vg.v k) ∧
      Keeps u u' [lane j] []) (t : S) :
    ∃ u, Runs ((List.range 8).flatMap f) t u ∧ Keeps t u ctrLanes [] ∧
      ∀ j < 8, u.vg.v (lane j) = g (t.vg.v (lane j)) (t.vg.v k) := by
  obtain ⟨u, run, keep, lanes⟩ := runs_range _
    (fun m u => Keeps t u ctrLanes [] ∧ ∀ j < 8, u.vg.v (lane j) =
      if j < m then g (t.vg.v (lane j)) (t.vg.v k) else t.vg.v (lane j))
    ⟨⟨Frame.refl _ _ _, rfl⟩, fun _ _ => by simp⟩ 8 (by
      intro m u hm ⟨keep, lanes⟩
      obtain ⟨u', run, hv, keep'⟩ := piece m u
      refine ⟨u', run, keep.trans (keep'.mono (by simp [lane_mem m hm]) (by simp)), ?_⟩
      intro j hj
      by_cases e : j = m
      · subst e
        simp only [hv, lanes j hj, Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, keep.frame.v _ hk]
      · rw [keep'.frame.v _ (by simp [lane_ne hj hm e]), lanes j hj]
        by_cases h : j < m
        · simp only [h, show j < m + 1 by omega, ↓reduceIte]
        · simp only [h, show ¬ j < m + 1 by omega, ↓reduceIte])
  exact ⟨u, run, keep, fun j hj => by simp only [lanes j hj, hj, ↓reduceIte]⟩

private theorem eorLane (u : S) (j : Nat) (k : VReg) :
    ∃ u', Runs [.vg (.vop (.logic .eor (lane j) (lane j) k))] u u' ∧
      u'.vg.v (lane j) = u.vg.v (lane j) ^^^ u.vg.v k ∧ Keeps u u' [lane j] [] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [ne_eq]
    rfl
  · refine ⟨?_, ⟨⟨fun _ _ => rfl, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    · simp
    · intro r hr; simp only [List.mem_singleton] at hr; simp [hr]

/-- The rounds after the counter blocks, which leave each lane's cipher. -/
private theorem cipher (n : Nat) (hn : n ≤ 14) (h1 : 1 ≤ n) (rk : List (BitVec 128))
    (hl : rk.length = n + 1) (t : S) (hk : ∀ i ≤ n, t.vg.v (ctrKey i) = rk[i]!) :
    ∃ u, Runs ((List.range (n - 1)).flatMap (fun i => ctrRound (ctrKey i) true) ++
        (ctrRound (ctrKey (n - 1)) false ++
        (List.range 8).map (fun j => .vg (.vop (.logic .eor (lane j) (lane j) (ctrKey n)))))) t u ∧
      Keeps t u ctrLanes [] ∧ ∀ j < 8, u.vg.v (lane j) = result false n (t.vg.v (lane j)) rk := by
  obtain ⟨u, run, keep, lanes⟩ := runs_range (fun i => ctrRound (ctrKey i) true)
    (fun i u => Keeps t u ctrLanes [] ∧
      ∀ j < 8, u.vg.v (lane j) = (rk.take i).foldl (step false) (t.vg.v (lane j)))
    ⟨⟨Frame.refl _ _ _, rfl⟩, fun _ _ => rfl⟩ (n - 1) (by
      intro i u hi ⟨keep, lanes⟩
      obtain ⟨u', run, keep', lanes'⟩ := allLanes _ _ _ (key_lane i (by omega))
        (fun j u => roundLane u j (ctrKey i) true) u
      refine ⟨u', run, keep.trans keep', fun j hj => ?_⟩
      rw [lanes' j hj, lanes j hj, keep.frame.v _ (key_lane i (by omega)), hk i (by omega),
        List.take_add_one, List.getElem?_eq_getElem (show i < rk.length by omega), List.foldl_append,
        getElem!_pos rk i (by omega)]
      rfl)
  obtain ⟨u₁, run₁, keep₁, lanes₁⟩ := allLanes _ _ _ (key_lane (n - 1) (by omega))
    (fun j u => roundLane u j (ctrKey (n - 1)) false) u
  obtain ⟨u₂, run₂, keep₂, lanes₂⟩ := allLanes (fun j => [.vg (.vop (.logic .eor (lane j) (lane j) (ctrKey n)))])
    _ _ (key_lane n hn) (fun j u => eorLane u j (ctrKey n)) u₁
  refine ⟨u₂, run.append (run₁.append ?_), (keep.trans keep₁).trans keep₂, fun j hj => ?_⟩
  · rw [List.map_eq_flatMap]; exact run₂
  · rw [lanes₂ j hj, lanes₁ j hj, lanes j hj, keep₁.frame.v _ (key_lane n hn),
      keep.frame.v _ (key_lane n hn), keep.frame.v _ (key_lane (n - 1) (by omega)), hk n le_rfl,
      hk (n - 1) (by omega)]
    rfl

/-! ## Loads and stores -/

@[simp] private theorem load_write (g : VG.AArch64.State) (sz : Size) (r : Reg) (x : BitVec sz.bits)
    (a : Addr) (k : Nat) : (g.write sz r x).load a k = g.load a k := rfl

/-- Keys 0 and 1 into v17 and v18, and one chunk fewer to go. -/
private theorem head (t : S) (k0 k1 : BitVec 128) (h0 : t.vg.load (t.vg.gpr .x1) 16 = some k0)
    (h1 : t.vg.load (t.vg.gpr .x1 + 16#64) 16 = some k1) :
    ∃ u, Runs [.vg (.subImm .x .x3 .x3 1), .ldpQ .v17 .v18 .x1 0] t u ∧
      u.vg.gpr .x3 = t.vg.gpr .x3 - 1#64 ∧ u.vg.v .v17 = k0 ∧ u.vg.v .v18 = k1 ∧
      Keeps t u [.v17, .v18] [.x3] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [Rind.AArch64.ldQ, BitVec.add_zero, load_write, h0, h1]
    rfl
  · refine ⟨by simp, by simp, by simp, ⟨⟨?_, ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    · intro r hr; simp only [List.mem_singleton] at hr; simp [hr]
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [hr]

/-- One pair of blocks of the chunk at x2: load, XOR into its lanes and store. -/
private theorem pair (u : S) (p : Nat) (hp : p < 4) (x y : BitVec 128)
    (hx : u.vg.load (u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p)) 16 = some x)
    (hy : u.vg.load (u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p + 16)) 16 = some y)
    (hw : InRegions u.vg.wr (u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p)) 16)
    (hw' : InRegions u.vg.wr (u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p) + 16#64) 16) :
    ∃ u', Runs [.ldpQ .v17 .v18 .x2 ((32 * p : Nat) : Int),
        .vg (.vop (.logic .eor (lane (2 * p)) (lane (2 * p)) .v17)),
        .vg (.vop (.logic .eor (lane (2 * p + 1)) (lane (2 * p + 1)) .v18)),
        .stpQ (lane (2 * p)) (lane (2 * p + 1)) .x2 (Fin.ofNat 64 (2 * p))] u u' ∧
      u'.vg.mem = (u.vg.mem.write (u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p)) 16
        (u.vg.v (lane (2 * p)) ^^^ x)).write (u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p) + 16#64) 16
        (u.vg.v (lane (2 * p + 1)) ^^^ y) ∧
      Frame u u' [lane (2 * p), lane (2 * p + 1), .v17, .v18] [] := by
  have c : ((32 * p : Nat) : Int) % 16 = 0 ∧ -1024 ≤ ((32 * p : Nat) : Int) ∧
      ((32 * p : Nat) : Int) < 1024 := by omega
  have a0 : BitVec.ofInt 64 ((32 * p : Nat) : Int) = BitVec.ofNat 64 (32 * p) := BitVec.ofInt_natCast _ _
  have a1 : BitVec.ofInt 64 (((32 * p : Nat) : Int) + 16) = BitVec.ofNat 64 (32 * p + 16) := by
    rw [show ((32 * p : Nat) : Int) + 16 = ((32 * p + 16 : Nat) : Int) by push_cast; ring]
    exact BitVec.ofInt_natCast _ _
  have off : 16 * (Fin.ofNat 64 (2 * p)).val = 32 * p := by simp; omega
  have l0 := lane_ne_v17 (2 * p) (by omega)
  have l0' := lane_ne_v18 (2 * p) (by omega)
  have l1 := lane_ne_v17 (2 * p + 1) (by omega)
  have l1' := lane_ne_v18 (2 * p + 1) (by omega)
  have l01 := lane_ne (show 2 * p + 1 < 8 by omega) (show 2 * p < 8 by omega) (by omega)
  apply runOf
  · rw [execBlock_acc]
    a64_run [Rind.AArch64.ldQ, Rind.AArch64.stQ, c, a0, a1, off, hx, hy, l0, l0', l1, l1', l01,
      Ne.symm l0, Ne.symm l0', Ne.symm l1, Ne.symm l1', Ne.symm l01]
    rfl
  · refine ⟨by simp only [mem_setMem], ⟨fun r _ => by simp only [gpr_setMem, gpr_setV], ?_,
      by simp only [sp_setMem, sp_setV], by simp only [others_setMem, others_setV], rfl⟩⟩
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [v_setMem, v_setV, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ↓reduceIte]

/-- The next chunk and its counter. -/
private theorem tail (u : S) :
    ∃ u', Runs [.vg (.addImm .x .x2 .x2 128), .vg (.addImm .w .x4 .x4 8)] u u' ∧
      u'.vg.gpr .x2 = u.vg.gpr .x2 + 128#64 ∧
      (u'.vg.gpr .x4).setWidth 32 = (u.vg.gpr .x4).setWidth 32 + 8#32 ∧ Keeps u u' [] [.x2, .x4] := by
  apply runOf
  · rw [execBlock_acc]
    a64_run [VG.AArch64.State.read]
    rfl
  · refine ⟨by simp, by simp, ⟨⟨?_, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl⟩⟩
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [hr]

/-! ## The chunks in memory -/

private theorem xorBlocks_apply (m : Mem) (a : Addr) (ks : Nat → BitVec 128) (i : Nat) (x : Addr)
    (hi : 16 * i ≤ 2 ^ 64) (hx : 16 * i ≤ (x - a).toNat) : xorBlocks m a ks i x = m x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [xorBlocks]
    have : (BitVec.ofNat 64 (16 * i)).toNat = 16 * i := by simp; omega
    rw [write_other _ _ _ _ _ (by bv_omega), ih (by omega) (by omega)]

/-- Bytes past the first `i` blocks keep their input. -/
private theorem xorBlocks_read_out (m : Mem) (a : Addr) (ks : Nat → BitVec 128) (i : Nat) (b : Addr)
    (n : Nat) (hi : 16 * i ≤ 2 ^ 64) (h : ∀ j < n, 16 * i ≤ (b + BitVec.ofNat 64 j - a).toNat) :
    (xorBlocks m a ks i).read b n = m.read b n :=
  read_congr _ _ _ _ fun j hj => xorBlocks_apply m a ks i _ hi (h j hj)

private theorem xorBlocks_read (m : Mem) (a : Addr) (ks : Nat → BitVec 128) (i k : Nat) (hk : i ≤ k)
    (hfit : 16 * (k + 1) ≤ 2 ^ 64) :
    (xorBlocks m a ks i).read (a + BitVec.ofNat 64 (16 * k)) 16 = m.read (a + BitVec.ofNat 64 (16 * k)) 16 :=
  xorBlocks_read_out m a ks i _ 16 (by omega) fun j hj => by
    rw [add_ofNat, add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-- The chunk at `a + 128 c`, its lanes holding keystream blocks `8 c` to `8 c + 7`, XORed into
memory. -/
private theorem stream (m : Mem) (a : Addr) (ks : Nat → BitVec 128) (c count : Nat) (hc : c < count)
    (hfit : 128 * count < 2 ^ 64) (t : S) (hw : InRegions t.vg.wr a (128 * count))
    (hx2 : t.vg.gpr .x2 = a + BitVec.ofNat 64 (128 * c)) (hmem : t.vg.mem = xorBlocks m a ks (8 * c))
    (hl : ∀ j < 8, t.vg.v (lane j) = ks (8 * c + j)) :
    ∃ u, Runs ctrStream t u ∧ u.vg.mem = xorBlocks m a ks (8 * (c + 1)) ∧
      Frame t u (ctrLanes ++ [.v17, .v18]) [] := by
  have r := runs_range (fun j : Nat => [Rind.AArch64.Instr.ldpQ .v17 .v18 .x2 ((32 * j : Nat) : Int),
      .vg (.vop (.logic .eor (lane (2 * j)) (lane (2 * j)) .v17)),
      .vg (.vop (.logic .eor (lane (2 * j + 1)) (lane (2 * j + 1)) .v18)),
      .stpQ (lane (2 * j)) (lane (2 * j + 1)) .x2 (Fin.ofNat 64 (2 * j))])
    (fun p u => Frame t u (ctrLanes ++ [.v17, .v18]) [] ∧
      u.vg.mem = xorBlocks m a ks (8 * c + 2 * p) ∧
      ∀ j, 2 * p ≤ j → j < 8 → u.vg.v (lane j) = t.vg.v (lane j))
    ⟨Frame.refl _ _ _, hmem, fun _ _ _ => rfl⟩ 4 (fun p u hp ⟨f, hm, hl'⟩ => by
      have b0 : u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p) = a + BitVec.ofNat 64 (16 * (8 * c + 2 * p)) := by
        rw [f.gpr .x2 (by simp), hx2, add_ofNat, show 128 * c + 32 * p = 16 * (8 * c + 2 * p) by ring]
      have b1 : u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p + 16) =
          a + BitVec.ofNat 64 (16 * (8 * c + 2 * p + 1)) := by
        rw [f.gpr .x2 (by simp), hx2, add_ofNat, show 128 * c + (32 * p + 16) = 16 * (8 * c + 2 * p + 1) by ring]
      have b1' : u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p) + 16#64 =
          a + BitVec.ofNat 64 (16 * (8 * c + 2 * p + 1)) := by rw [add_ofNat, b1]
      have w0 : InRegions u.vg.wr (a + BitVec.ofNat 64 (16 * (8 * c + 2 * p))) 16 :=
        f.wr ▸ InRegions.sub hw _ _ (by omega)
      have w1 : InRegions u.vg.wr (a + BitVec.ofNat 64 (16 * (8 * c + 2 * p + 1))) 16 :=
        f.wr ▸ InRegions.sub hw _ _ (by omega)
      have x0 : u.vg.load (u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p)) 16 =
          some (m.read (a + BitVec.ofNat 64 (16 * (8 * c + 2 * p))) 16) := by
        rw [b0, load_of _ (inRead w0), hm, xorBlocks_read _ _ _ _ _ le_rfl (by omega)]
      have x1 : u.vg.load (u.vg.gpr .x2 + BitVec.ofNat 64 (32 * p + 16)) 16 =
          some (m.read (a + BitVec.ofNat 64 (16 * (8 * c + 2 * p + 1))) 16) := by
        rw [b1, load_of _ (inRead w1), hm, xorBlocks_read _ _ _ _ _ (by omega) (by omega)]
      obtain ⟨u', run, hm', f'⟩ := pair u p hp _ _ x0 x1 (b0 ▸ w0) (b1' ▸ w1)
      refine ⟨u', run, f.trans (f'.mono (fun r hr => ?_) (fun _ h => h)), ?_, fun j hj hj' => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact List.mem_append_left _ (lane_mem _ (by omega))
        · exact List.mem_append_left _ (lane_mem _ (by omega))
        · simp
        · simp
      · rw [hm', b1', b0, hm, hl' _ le_rfl (by omega), hl' _ (by omega) (by omega),
          hl _ (by omega), hl _ (by omega), show 8 * c + 2 * (p + 1) = 8 * c + 2 * p + 1 + 1 by ring]
        simp only [xorBlocks, BitVec.xor_comm (ks _), Nat.add_assoc]
      · rw [f'.v _ ?_, hl' j (by omega) hj']
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨lane_ne (by omega) (by omega) (by omega), lane_ne (by omega) (by omega) (by omega),
          lane_ne_v17 j hj', lane_ne_v18 j hj'⟩)
  obtain ⟨u, run, f, hm, -⟩ := r
  exact ⟨u, run, by rw [hm, show 8 * c + 2 * 4 = 8 * (c + 1) by ring], f⟩

/-! ## The loop -/

/-- The state after `c` chunks from `s`. -/
private structure Inv (n : Nat) (rk : List (BitVec 128)) (s : S) (count c : Nat) (t : S) : Prop where
  x2 : t.vg.gpr .x2 = s.vg.gpr .x2 + BitVec.ofNat 64 (128 * c)
  x3 : (t.vg.gpr .x3).toNat = count - c
  x4 : (t.vg.gpr .x4).setWidth 32 = (s.vg.gpr .x4).setWidth 32 + BitVec.ofNat 32 (8 * c)
  keys : ∀ i, 2 ≤ i → i ≤ n → t.vg.v (ctrKey i) = rk[i]!
  nonce : ∀ w, setLane (t.vg.v .v16) 32 3 w = w ++ s.vg.mem.read (s.vg.gpr .x0) 12
  mem : t.vg.mem = xorBlocks s.vg.mem (s.vg.gpr .x2)
    (keystream n (s.vg.mem.read (s.vg.gpr .x0) 12) ((s.vg.gpr .x4).setWidth 32) rk) (8 * c)
  frame : Frame s t ctrVectors ctrGprs

private theorem key_stream : ∀ i, 2 ≤ i → i ≤ 14 → ctrKey i ∉ ctrLanes ++ [.v17, .v18] := by decide

/-- One chunk. -/
private theorem body {n : Nat} {rk : List (BitVec 128)} {count : Nat} {s : S} (h : Ctr8Pre n rk count s)
    {c : Nat} {t : S} (hc : c < count) (hi : Inv n rk s count c t) :
    ∃ t' tr, Exec I (.block (ctrBody n)) t tr t' ∧
      I.eval (.vg (.nonzero .x .x3)) t' = some (decide (c + 1 < count)) ∧
      Inv n rk s count (c + 1) t' := by
  have hn : n ≤ 14 := by rcases h.rounds with rfl | rfl | rfl <;> omega
  have hn1 : 1 ≤ n := by rcases h.rounds with rfl | rfl | rfl <;> omega
  have hx1 : t.vg.gpr .x1 = s.vg.gpr .x1 := hi.frame.gpr .x1 (by decide)
  have key (k : Nat) (hk : k < 2) :
      t.vg.load (t.vg.gpr .x1 + BitVec.ofNat 64 (16 * k)) 16 = some rk[k]! := by
    rw [hx1, load_congr (a := s.vg.gpr .x1 + BitVec.ofNat 64 (16 * k)) (n := 16) hi.frame.rd
      hi.frame.wr ?_]
    · exact h.keys k (by rw [h.length]; omega)
    · rw [hi.mem]
      refine xorBlocks_read_out _ _ _ _ _ _ (by have := h.fits; omega) fun j hj => ?_
      rw [add_ofNat]; have := h.apart (16 * k + j) (by omega); omega
  obtain ⟨t1, r1, x3₁, v17₁, v18₁, k1⟩ :=
    head t rk[0]! rk[1]! (by simpa using key 0 (by omega)) (by simpa using key 1 (by omega))
  obtain ⟨t2, r2, k2, l2⟩ := counters t1 (s.vg.mem.read (s.vg.gpr .x0) 12)
    (by rw [k1.frame.v .v16 (by decide)]; exact hi.nonce)
  obtain ⟨t3, r3, k3, l3⟩ := cipher n hn hn1 rk h.length t2 fun i hi' => by
    rw [k2.frame.v _ (key_lane i (by omega))]
    rcases i with _ | _ | i
    · exact v17₁
    · exact v18₁
    · rw [k1.frame.v _ (fun e => key_stream (i + 2) (by omega) (by omega) (List.mem_append_right _ e))]
      exact hi.keys _ (by omega) hi'
  obtain ⟨t4, r4, m4, f4⟩ := stream s.vg.mem (s.vg.gpr .x2) _ c count hc h.fits t3
    (by rw [k3.frame.wr, k2.frame.wr, k1.frame.wr, hi.frame.wr]; exact h.chunks)
    (by rw [k3.frame.gpr .x2 (by decide), k2.frame.gpr .x2 (by decide), k1.frame.gpr .x2 (by decide),
      hi.x2])
    (by rw [k3.2, k2.2, k1.2, hi.mem])
    (fun j hj => by
      rw [l3 j hj, l2 j hj, k1.frame.gpr .x4 (by decide), hi.x4, keystream, BitVec.ofNat_add,
        BitVec.add_assoc])
  obtain ⟨t5, r5, x2₅, x4₅, k5⟩ := tail t4
  obtain ⟨tr, run⟩ := r1.append (r2.append (r3.append (r4.append r5)))
  have shape : ctrBody n = [.vg (.subImm .x .x3 .x3 1), .ldpQ .v17 .v18 .x1 0] ++ (ctrCounters ++
      (((List.range (n - 1)).flatMap (fun i => ctrRound (ctrKey i) true) ++
        (ctrRound (ctrKey (n - 1)) false ++
        (List.range 8).map (fun j => .vg (.vop (.logic .eor (lane j) (lane j) (ctrKey n)))))) ++
      (ctrStream ++ [.vg (.addImm .x .x2 .x2 128), .vg (.addImm .w .x4 .x4 8)]))) := by
    simp only [ctrBody, List.append_assoc]
  have x3₅ : t5.vg.gpr .x3 = t.vg.gpr .x3 - 1#64 := by
    rw [k5.frame.gpr .x3 (by decide), f4.gpr .x3 (by decide), k3.frame.gpr .x3 (by decide),
      k2.frame.gpr .x3 (by decide), x3₁]
  have hx3 := hi.x3
  have test : I.eval (.vg (.nonzero .x .x3)) t5 = some (t5.vg.gpr .x3 != 0) := rfl
  refine ⟨t5, tr, Exec.block (shape ▸ run), ?_, ⟨?_, ?_, ?_, fun i hi2 hin => ?_, fun w => ?_, ?_, ?_⟩⟩
  · rw [test, x3₅]; congr 1
    by_cases hb : c + 1 < count
    · simp only [hb, decide_true, bne_iff_ne, ne_eq]; bv_omega
    · simp only [hb, decide_false, bne_eq_false_iff_eq]; bv_omega
  · rw [x2₅, f4.gpr .x2 (by decide), k3.frame.gpr .x2 (by decide), k2.frame.gpr .x2 (by decide),
      k1.frame.gpr .x2 (by decide), hi.x2, add_ofNat, show 128 * c + 128 = 128 * (c + 1) by ring]
  · rw [x3₅]; bv_omega
  · rw [x4₅, f4.gpr .x4 (by decide), k3.frame.gpr .x4 (by decide), k2.frame.gpr .x4 (by decide),
      k1.frame.gpr .x4 (by decide), hi.x4, BitVec.add_assoc, show 8 * (c + 1) = 8 * c + 8 by ring,
      BitVec.ofNat_add]
  · have ks := key_stream i hi2 (by omega)
    rw [k5.frame.v _ (by simp), f4.v _ ks, k3.frame.v _ (fun e => ks (List.mem_append_left _ e)),
      k2.frame.v _ (fun e => ks (List.mem_append_left _ e)),
      k1.frame.v _ (fun e => ks (List.mem_append_right _ e))]
    exact hi.keys i hi2 hin
  · rw [k5.frame.v _ (by simp), f4.v _ (by decide), k3.frame.v _ (by decide), k2.frame.v _ (by decide),
      k1.frame.v _ (by decide)]
    exact hi.nonce w
  · rw [k5.2, m4]
  · refine hi.frame.trans ((((k1.frame.mono (by decide) (by decide)).trans
      (k2.frame.mono (by decide) (by decide))).trans (k3.frame.mono (by decide) (by decide))).trans
      ((f4.mono (by decide) (by decide)).trans (k5.frame.mono (by decide) (by decide))))

/-! ## Setup -/

@[simp] private theorem load_setV (g : VG.AArch64.State) (r : VReg) (x : BitVec 128) (a : Addr)
    (k : Nat) : (g.setV r x).load a k = g.load a k := rfl

private theorem nonce_eq (v : BitVec 128) (m : Mem) (a : Addr) (w : BitVec 32) :
    setLane (setLane (setLane v 64 0 (BitVec.setWidth 64 (m.read a 8))) 32 2
      (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (m.read (a + 8#64) 4))))) 32 3 w =
      w ++ m.read a 12 := by
  rw [lanes_eq, read12]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  by_cases h₁ : i < 64
  · simp [h₁, show i < 96 by omega]
  · by_cases h₂ : i < 96
    · simp [h₁, h₂, show i - 64 < 32 by omega, show i - 64 < 64 by omega]
    · simp [h₁, h₂, show ¬ i - 64 < 32 by omega, show i - 64 - 32 = i - 96 by omega]

/-- The nonce into v16's low 96 bits. -/
private theorem nonceIn (t : S) (hr : InRegions (t.vg.rd ++ t.vg.wr) (t.vg.gpr .x0) 12) :
    ∃ u, Runs [.vg (.ldr .x .x5 .x0 0), .vg (.ldr .w .x6 .x0 8),
        .vg (.vop (.ins .d2 .v16 0 .x5)), .vg (.vop (.ins .s4 .v16 2 .x6))] t u ∧
      (∀ w, setLane (u.vg.v .v16) 32 3 w = w ++ t.vg.mem.read (t.vg.gpr .x0) 12) ∧
      Keeps t u [.v16] [.x5, .x6] := by
  have h8 := load_of t.vg (InRegions.sub hr 0 8 (by omega))
  have h4 := load_of t.vg (InRegions.sub hr 8 4 (by omega))
  simp only [BitVec.add_zero] at h8 h4
  apply runOf
  · rw [execBlock_acc]
    a64_run [VG.AArch64.addr, VG.AArch64.Size.bytes, BitVec.add_zero, load_write, h8, h4]
    rfl
  · refine ⟨fun w => ?_, ⟨⟨fun r hr => ?_, fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    · simp only [v_setV, ↓reduceIte]; exact nonce_eq _ _ _ w
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [hr]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; simp [hr]

/-- The registers keys 2 to 14 stay in. -/
def ctrKeyRegs : List VReg :=
  [.v19, .v20, .v21, .v22, .v23, .v24, .v25, .v26, .v27, .v28, .v29, .v30, .v31]

private theorem key_regs : ∀ i, 2 ≤ i → i ≤ 14 → ctrKey i ∈ ctrKeyRegs := by decide

private theorem Keys.keep {t u : S} {rk : List (BitVec 128)} {vs : List VReg} {gs : List Reg}
    (hk : Keys t rk) (h : Keeps t u vs gs) (hx : Reg.x1 ∉ gs) : Keys u rk := fun i hi => by
  rw [h.frame.gpr .x1 hx, load_congr h.frame.rd h.frame.wr (by rw [h.2])]; exact hk i hi

/-- Keys `2 j + 2` and `2 j + 3`. -/
private theorem keyPair (u : S) (j : Nat) (hj : 2 * j + 3 ≤ 14) (x y : BitVec 128)
    (hx : u.vg.load (u.vg.gpr .x1 + BitVec.ofNat 64 (16 * (2 * j + 2))) 16 = some x)
    (hy : u.vg.load (u.vg.gpr .x1 + BitVec.ofNat 64 (16 * (2 * j + 3))) 16 = some y) :
    ∃ u', Runs [.ldpQ (ctrKey (2 * j + 2)) (ctrKey (2 * j + 3)) .x1 ((16 * (2 * j + 2) : Nat) : Int)]
        u u' ∧ u'.vg.v (ctrKey (2 * j + 2)) = x ∧ u'.vg.v (ctrKey (2 * j + 3)) = y ∧
      Keeps u u' [ctrKey (2 * j + 2), ctrKey (2 * j + 3)] [] := by
  have c : ((16 * (2 * j + 2) : Nat) : Int) % 16 = 0 ∧ -1024 ≤ ((16 * (2 * j + 2) : Nat) : Int) ∧
      ((16 * (2 * j + 2) : Nat) : Int) < 1024 := by omega
  have a0 : BitVec.ofInt 64 ((16 * (2 * j + 2) : Nat) : Int) = BitVec.ofNat 64 (16 * (2 * j + 2)) :=
    BitVec.ofInt_natCast _ _
  have a1 : BitVec.ofInt 64 (((16 * (2 * j + 2) : Nat) : Int) + 16) =
      BitVec.ofNat 64 (16 * (2 * j + 3)) := by
    rw [show ((16 * (2 * j + 2) : Nat) : Int) + 16 = ((16 * (2 * j + 3) : Nat) : Int) by push_cast; ring]
    exact BitVec.ofInt_natCast _ _
  have ne : ctrKey (2 * j + 3) ≠ ctrKey (2 * j + 2) := fun e =>
    (show 2 * j + 3 ≠ 2 * j + 2 by omega) (key_inj _ (by omega) _ (by omega) e)
  apply runOf
  · rw [execBlock_acc]
    a64_run [Rind.AArch64.ldQ, c, a0, a1, hx, hy, ne, Ne.symm ne]
    rfl
  · refine ⟨by simp [Ne.symm ne], by simp, ⟨⟨fun r _ => rfl, fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; simp [hr]

/-- Keys 2 to n into v19 on. -/
private theorem keysIn (n : Nat) (hn : n = 10 ∨ n = 12 ∨ n = 14) (rk : List (BitVec 128))
    (hl : rk.length = n + 1) (t : S) (hk : Keys t rk) :
    ∃ u, Runs ((List.range ((n - 2) / 2)).map (fun j => Rind.AArch64.Instr.ldpQ (ctrKey (2 * j + 2))
        (ctrKey (2 * j + 3)) .x1 ((16 * (2 * j + 2) : Nat) : Int)) ++
        [.vg (.ldrq (ctrKey n) .x1 (16 * n))]) t u ∧
      Keeps t u ctrKeyRegs [] ∧ ∀ i, 2 ≤ i → i ≤ n → u.vg.v (ctrKey i) = rk[i]! := by
  have h14 : n ≤ 14 := by omega
  have he : 2 * ((n - 2) / 2) + 2 = n := by omega
  rw [List.map_eq_flatMap]
  obtain ⟨u, r, k, hu⟩ := runs_range _ (fun j u => Keeps t u ctrKeyRegs [] ∧
      ∀ i, 2 ≤ i → i < 2 * j + 2 → u.vg.v (ctrKey i) = rk[i]!)
    ⟨⟨Frame.refl _ _ _, rfl⟩, fun i hi hi' => by omega⟩ ((n - 2) / 2) (fun j u hj ⟨k, hu⟩ => by
      have hk' := hk.keep k (by simp)
      obtain ⟨u', r, x, y, k'⟩ := keyPair u j (by omega) rk[2 * j + 2]! rk[2 * j + 3]!
        (hk' _ (by omega)) (hk' _ (by omega))
      refine ⟨u', r, k.trans (k'.mono (fun r hr => ?_) (fun _ h => h)), fun i hi hi' => ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> exact key_regs _ (by omega) (by omega)
      · by_cases e2 : i = 2 * j + 2
        · subst e2; exact x
        by_cases e3 : i = 2 * j + 3
        · subst e3; exact y
        rw [k'.frame.v _ ?_, hu i hi (by omega)]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨fun e => e2 (key_inj _ (by omega) _ (by omega) e),
          fun e => e3 (key_inj _ (by omega) _ (by omega) e)⟩)
  have hk' := hk.keep k (by simp)
  have last := hk' n (by omega)
  obtain ⟨u', r', v', k'⟩ : ∃ u', Runs [.vg (.ldrq (ctrKey n) .x1 (16 * n))] u u' ∧
      u'.vg.v (ctrKey n) = rk[n]! ∧ Keeps u u' [ctrKey n] [] := by
    apply runOf
    · rw [execBlock_acc]
      a64_run [VG.AArch64.addr, Nat.mul_mod_right, show 16 * n < 4096 * 16 by omega, last]
      rfl
    · refine ⟨by simp, ⟨⟨fun r _ => rfl, fun r hr => ?_, rfl, rfl, rfl⟩, rfl⟩⟩
      simp only [List.mem_singleton] at hr; simp [hr]
  refine ⟨u', r.append r', k.trans (k'.mono (fun r hr => ?_) (fun _ h => h)), fun i hi hi' => ?_⟩
  · simp only [List.mem_singleton] at hr; exact hr ▸ key_regs n (by omega) h14
  · by_cases e : i = n
    · subst e; exact v'
    · rw [k'.frame.v _ (by simpa using fun e' => e (key_inj _ (by omega) _ (by omega) e')),
        hu i hi (by omega)]

private theorem nops (k : Nat) (u : S) : Runs (List.replicate k .nop) u u := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih => exact (show Runs [.nop] u u from ⟨[], rfl⟩).append ih

/-- The setup: the nonce into v16 and keys 2 to n into v19 on. -/
private theorem setup {n : Nat} {rk : List (BitVec 128)} {count : Nat} {s : S}
    (h : Ctr8Pre n rk count s) : ∃ t, Runs (ctrSetup n ++ ctrPad n) s t ∧ Inv n rk s count 0 t := by
  obtain ⟨t1, r1, hn1, k1⟩ := nonceIn s h.nonce
  obtain ⟨t2, r2, k2, hk2⟩ := keysIn n h.rounds rk h.length t1 (h.keys.keep k1 (by decide))
  have shape : ctrSetup n ++ ctrPad n = [.vg (.ldr .x .x5 .x0 0), .vg (.ldr .w .x6 .x0 8),
      .vg (.vop (.ins .d2 .v16 0 .x5)), .vg (.vop (.ins .s4 .v16 2 .x6))] ++
      (((List.range ((n - 2) / 2)).map (fun j => Rind.AArch64.Instr.ldpQ (ctrKey (2 * j + 2))
        (ctrKey (2 * j + 3)) .x1 ((16 * (2 * j + 2) : Nat) : Int)) ++
        [.vg (.ldrq (ctrKey n) .x1 (16 * n))]) ++ ctrPad n) := by
    simp only [ctrSetup, List.append_assoc]
  have x4 : (t2.vg.gpr .x4).setWidth 32 = (s.vg.gpr .x4).setWidth 32 := by
    rw [k2.frame.gpr .x4 (by decide), k1.frame.gpr .x4 (by decide)]
  refine ⟨t2, by rw [shape]; exact r1.append (r2.append (nops _ t2)), ⟨?_, ?_, ?_, hk2, ?_, ?_, ?_⟩⟩
  · rw [k2.frame.gpr .x2 (by decide), k1.frame.gpr .x2 (by decide)]; simp
  · rw [k2.frame.gpr .x3 (by decide), k1.frame.gpr .x3 (by decide), h.x3]; rfl
  · rw [x4]; simp
  · rw [k2.frame.v .v16 (by decide)]; exact hn1
  · rw [k2.2, k1.2]; rfl
  · exact (k1.frame.mono (by decide) (by decide)).trans (k2.frame.mono (by decide) (by decide))

/-- The CTR kernels XOR the keystream from w4 into the `count` chunks at x2. -/
theorem ctr8_correct {n : Nat} {rk : List (BitVec 128)} {count : Nat} {s : S}
    (h : Ctr8Pre n rk count s) : ∃ t tr, Exec I (ctr8 n) s tr t ∧ Ctr8Post n rk count s t := by
  obtain ⟨t0, ⟨tr0, r0⟩, i0⟩ := setup h
  obtain ⟨t, tr, x, it⟩ := loop_run (body := .block (ctrBody n)) (Inv n rk s count) count
    (fun c t hi hc => body h hc hi) (count - 1) 0 t0 i0 (by have := h.nonempty; omega)
  exact ⟨t, _, Exec.seq (Exec.block r0) x, it.mem, it.frame⟩

end rind.aarch64.aesBlock
