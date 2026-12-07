module
public import Rind.Aarch64.ChaCha20Poly1305Mix
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305 rind.spec
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# Seal's main loop

Once more than 256 bytes are left after its first four blocks, seal stores
them (`enc256`) and runs its main loop (`sealBody`): each iteration computes
five blocks of the key stream while it hashes the 256 or 320 bytes it stored
last, then stores the next 320 bytes unless at most 320 are left, which the
tail takes from the five blocks in registers. `SM` is the loop's invariant
and `SQ` what it leaves, the tail's `SInv`; `sealMain_ok` runs from the AAD's
end to it.
-/

namespace rind.aarch64.chacha20poly1305asm

local notation "W" => ofVWords

/-! ## Memory the output has not reached -/

/-- `M` holds what `Mb` did at the `n` bytes from `a`. -/
def Agree (M Mb : Mem) (a : Addr) (n : Nat) : Prop :=
  ∀ k < n, M (a + BitVec.ofNat 64 k) = Mb (a + BitVec.ofNat 64 k)

theorem bytesAt_agree {M Mb : Mem} {a : Addr} {n : Nat} (h : Agree M Mb a n) :
    bytesAt M a n = bytesAt Mb a n := by
  simp only [bytesAt]
  exact List.map_congr_left fun k hk => h k (List.mem_range.1 hk)

theorem wordsAt_agree {M Mb : Mem} {a : Addr} {n : Nat} (h : Agree M Mb a (4 * n)) :
    wordsAt M a n = wordsAt Mb a n := by
  simp only [wordsAt]
  refine List.map_congr_left fun j hj => ?_
  have hj := List.mem_range.1 hj
  exact read_congr Mb M _ 4 fun k hk => by rw [add_ofNat]; exact h _ (by omega)

/-- Memory past the output is as it was. -/
theorem MemOut.agree {M Mb : Mem} {buf : Addr} {out : List (BitVec 8)} (h : MemOut M Mb buf out) (a : Addr)
    (n : Nat) (ha : ∀ k < n, out.length ≤ (a + BitVec.ofNat 64 k - buf).toNat) : Agree M Mb a n :=
  fun k hk => by rw [h, List.getElem?_eq_none (ha k hk), Option.getD_none]

/-- The output's bytes, read back. -/
theorem MemOut.bytes {M Mb : Mem} {buf : Addr} {out : List (BitVec 8)} (h : MemOut M Mb buf out) (i n : Nat)
    (hi : i + n ≤ out.length) (hl : out.length < 2 ^ 64) :
    bytesAt M (buf + BitVec.ofNat 64 i) n = (out.drop i).take n := by
  apply List.ext_getElem
  · simp only [bytesAt_length, List.length_take, List.length_drop]; omega
  · intro k h1 h2
    have hk : k < n := by rw [bytesAt_length] at h1; exact h1
    simp only [bytesAt, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [h, add_ofNat, add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]

/-! ## What the frames keep -/

theorem Tc.Ok.move {c : Tc} {s0 s : S} (ok : c.Ok s0) (kk : Keys c s) (hw : s.vg.wr = s0.vg.wr) : c.Ok s :=
  ⟨kk.x15, kk.x16, kk.x17, ok.hr0, ok.hr1, ok.len, ok.ks, ok.a, fun h => by rw [hw]; exact ok.buf h⟩

theorem HeadRegions.move {g g' : VG.AArch64.State} {k a : Addr} (h : HeadRegions g k a) (hrd : g'.rd = g.rd)
    (hwr : g'.wr = g.wr) : HeadRegions g' k a := by
  have e : g'.rd ++ g'.wr = g.rd ++ g.wr := by rw [hrd, hwr]
  obtain ⟨c0, c1, c2, c3, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩ := h
  exact ⟨e ▸ c0, e ▸ c1, e ▸ c2, e ▸ c3, e ▸ d0, e ▸ d1, e ▸ d2, e ▸ d3, e ▸ d4, e ▸ d5, e ▸ d6, e ▸ d7,
    e ▸ d8, e ▸ d9, e ▸ d10, e ▸ d11⟩

theorem Rows.frame {s s' : S} {r0 r1 r2 r3 : VReg} {y : List chacha20.Word} (h : Rows s r0 r1 r2 r3 y) {vs gs}
    (f : Frame s s' vs gs) (h0 : r0 ∉ vs) (h1 : r1 ∉ vs) (h2 : r2 ∉ vs) (h3 : r3 ∉ vs) :
    Rows s' r0 r1 r2 r3 y := by
  obtain ⟨e0, e1, e2, e3⟩ := h
  exact ⟨(f.v _ h0).trans e0, (f.v _ h1).trans e1, (f.v _ h2).trans e2, (f.v _ h3).trans e3⟩

theorem vr_lt (q : Nat) (hq : q < 20) : vr q ∉ ([.v20, .v21, .v22, .v23] : List VReg) := by
  interval_cases q <;> decide

theorem RowsAt.frame {s s' : S} {i : Nat} {y : List chacha20.Word} (h : RowsAt s i y) (hi : i < 5) {vs gs}
    (f : Frame s s' vs gs) (hv : ∀ q < 20, vr q ∉ vs) : RowsAt s' i y :=
  Rows.frame h f (hv _ (by omega)) (hv _ (by omega)) (hv _ (by omega)) (hv _ (by omega))

theorem SubFlags.le {g : VG.AArch64.State} {a : BitVec 64} {imm : Nat} (h : SubFlags g a imm) :
    CondCode.holds g .le = decide (a.toNat ≤ imm) := by
  simp only [CondCode.holds, h.nf, h.vf, h.zf]
  by_cases e1 : a.toNat < imm
  · have e2 : a.toNat ≠ imm := by omega
    have e3 : a.toNat ≤ imm := by omega
    simp [e1, e2, e3]
  · by_cases e2 : a.toNat = imm
    · simp [e1, e2]
    · have e3 : ¬ a.toNat ≤ imm := by omega
      simp [e1, e2, e3]

theorem add_ofNat_zero (a : Addr) : a + BitVec.ofNat 64 0 = a := by bv_omega

/-! ## The stores -/

/-- `xs64` on `m` of the five blocks from block `i` on. -/
def xsN : Nat → Nat → List Ins
  | 0, _ => []
  | m + 1, i => xs64 (vr i) (vr (5 + i)) (vr (10 + i)) (vr (15 + i)) ++ xsN m (i + 1)

/-- `xsN` with blocks `i` on of the five in registers, blocks `b` on of the key stream. -/
theorem xsN_ok (c : Tc) (x : List chacha20.Word) (hx : x.length = 16) (N : Nat) (hks : c.ks = ksOf x N)
    (hkl : c.len ≤ c.ks.length) (hl : c.len < 2 ^ 62) (m : Nat) :
    ∀ (i b : Nat) (s : S), i + m ≤ 5 → b + m ≤ N → 64 * (b + m) ≤ c.len →
      s.vg.gpr .x0 = c.buf + BitVec.ofNat 64 (64 * b) → s.vg.gpr .x1 = c.buf + BitVec.ofNat 64 (64 * b) →
      InRegions s.vg.wr c.buf c.len → MemOut s.vg.mem c.Mb c.buf (c.out.take (64 * b)) →
      (∀ k < m, RowsAt s (i + k) (keyBlock (bump x (b + k + 1)))) →
      ∃ s' t, execBlock I (xsN m i) s = some (s', t) ∧
        MemOut s'.vg.mem c.Mb c.buf (c.out.take (64 * (b + m))) ∧
        s'.vg.gpr .x0 = c.buf + BitVec.ofNat 64 (64 * (b + m)) ∧
        s'.vg.gpr .x1 = c.buf + BitVec.ofNat 64 (64 * (b + m)) ∧ SameFlags s.vg s'.vg ∧
        Frame s s' [.v20, .v21, .v22, .v23] [.x0, .x1] := by
  induction m with
  | zero =>
    intro i b s _ _ _ hx0 hx1 _ hm _
    exact ⟨s, [], rfl, by simpa using hm, by simpa using hx0, by simpa using hx1, SameFlags.refl _,
      Frame.refl _ _ _⟩
  | succ m ih =>
    intro i b s him hbm hj hx0 hx1 hw hm hr
    obtain ⟨s₁, t₁, x₁, m₁, a0, a1, fl₁, f₁⟩ := xs64_ok c x hx N hks hkl hl s i b (by omega) (by omega)
      (by omega) hx0 hx1 hw hm (by simpa using hr 0 (by omega))
    obtain ⟨s₂, t₂, x₂, m₂, b0, b1, fl₂, f₂⟩ := ih (i + 1) (b + 1) s₁ (by omega) (by omega) (by omega)
      (by rw [a0, show 64 * b + 64 = 64 * (b + 1) by ring]) (by rw [a1, show 64 * b + 64 = 64 * (b + 1) by ring])
      (by rw [f₁.wr]; exact hw) (by rw [show 64 * (b + 1) = 64 * b + 64 by ring]; exact m₁)
      (fun k hk => by
        have := (hr (k + 1) (by omega)).frame (by omega) f₁ vr_lt
        rwa [show i + (k + 1) = i + 1 + k by ring, show b + (k + 1) + 1 = b + 1 + k + 1 by ring] at this)
    refine ⟨s₂, t₁ ++ t₂, by simp only [xsN]; exact execBlock_append_of x₁ x₂, ?_, ?_, ?_, fl₁.trans fl₂,
      f₁.trans f₂⟩
    · rw [show 64 * (b + (m + 1)) = 64 * (b + 1 + m) by ring]; exact m₂
    · rw [b0, show b + 1 + m = b + (m + 1) by ring]
    · rw [b1, show b + 1 + m = b + (m + 1) by ring]

/-- The counts after the main loop's stores. -/
def count320 : List Ins := [.vg (.subImm .x .x2 .x2 320), .vg (.movz .x .x6 0 0), .vg (.movz .x .x7 10 0)]

/-- The counts after the first four blocks' stores. -/
def count256 : List Ins := [.vg (.subImm .x .x2 .x2 256), .vg (.movz .x .x6 4 0), .vg (.movz .x .x7 6 0)]

theorem count320_ok (s : S) :
    ∃ s', execBlock I count320 s = some (s', []) ∧ s'.vg.gpr .x2 = s.vg.gpr .x2 - 320#64 ∧
      s'.vg.gpr .x6 = 0#64 ∧ s'.vg.gpr .x7 = 10#64 ∧ s'.vg.mem = s.vg.mem ∧ s'.vg.nf = s.vg.nf ∧
      s'.vg.zf = s.vg.zf ∧ s'.vg.vf = s.vg.vf ∧ s'.vg.c = s.vg.c ∧ Frame s s' [] [.x2, .x6, .x7] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [count320]
    a64_run [and_self]
    rfl
  · rfl
  · a64_out'

theorem count256_ok (s : S) :
    ∃ s', execBlock I count256 s = some (s', []) ∧ s'.vg.gpr .x2 = s.vg.gpr .x2 - 256#64 ∧
      s'.vg.gpr .x6 = 4#64 ∧ s'.vg.gpr .x7 = 6#64 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [] [.x2, .x6, .x7] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [count256]
    a64_run [and_self]
    rfl
  · rfl
  · a64_out'

/-- The main loop's stores, the five blocks', with the counts for the next iteration. -/
def enc320 : List Ins := xsN 5 0 ++ count320

/-- The first four blocks' stores, with the counts for the main loop's first iteration. -/
def enc256 : List Ins := xsN 4 0 ++ count256

/-- `x3` and the flags of `x2` against 256, after the AAD. -/
theorem movCmp_ok (s : S) (h : (s.vg.gpr .x2).toNat < 2 ^ 63) :
    ∃ s', execBlock I [.movReg .x3 .x0, .cmpImm .x2 256] s = some (s', []) ∧ s'.vg.gpr .x3 = s.vg.gpr .x0 ∧
      SubFlags s'.vg (s.vg.gpr .x2) 256 ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' [] [.x3] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [and_self]
    rfl
  · rfl
  · refine ⟨?_, subFlags_flagsAdd _ _ _ (by norm_num) h, ?_⟩
    all_goals a64_out'

/-! ## The loop -/

/-- What seal's main loop is given: the tails' inputs, the state `x` its
blocks start from, the key stream's length in blocks, and the addresses of
the constants and of the key, counter, and nonce. -/
structure LCtx where
  c : Tc
  x : List chacha20.Word
  N : Nat
  K : Addr
  A : Addr

/-- `sR` holds `l`: `c`'s keys, the key stream from `x`, the constants and
`x`'s words in memory clear of the buffer, and their regions readable. -/
structure LCtx.Ok (l : LCtx) (sR : S) : Prop where
  tc : l.c.Ok sR
  hx : l.x.length = 16
  ks : l.c.ks = ksOf l.x l.N
  N : l.c.len + 320 ≤ 64 * l.N
  consts : ConstsAt l.c.Mb l.K
  data : l.x = dataState l.c.Mb l.A
  dK : ∀ k < 64, l.c.len ≤ (l.K + BitVec.ofNat 64 k - l.c.buf).toNat
  dA : ∀ k < 48, l.c.len ≤ (l.A + BitVec.ofNat 64 k - l.c.buf).toNat
  hr : HeadRegions sR.vg l.K l.A
  syms : sR.vg.syms constsName = l.K

/-- The state's words in memory once part of the output is stored. -/
theorem LCtx.Ok.words {l : LCtx} {sR : S} (ok : l.Ok sR) (M : Mem) (o : List (BitVec 8))
    (hm : MemOut M l.c.Mb l.c.buf o) (ho : o.length ≤ l.c.len) : Words M l.K l.A l.x := by
  have aK := hm.agree l.K 64 fun k hk => le_trans ho (ok.dK k hk)
  have aA := hm.agree l.A (4 * 12) fun k hk => le_trans ho (ok.dA k (by omega))
  have hc : ConstsAt M l.K := by unfold ConstsAt; rw [bytesAt_agree aK]; exact ok.consts
  have hd : dataState M l.A = l.x := by rw [ok.data, dataState, dataState, wordsAt_agree aA]
  have := words_of M l.K l.A hc
  rwa [hd] at this

/-- Where the hash has reached at iteration `k`'s start. -/
def sh (k : Nat) : Nat := if k = 0 then 0 else 320 * k - 64

/-- `x6` at iteration `k`'s start. -/
def a6 (k : Nat) : Nat := if k = 0 then 4 else 0

/-- `x7` at iteration `k`'s start. -/
def a7 (k : Nat) : Nat := if k = 0 then 6 else 10

theorem sh_hash (k : Nat) : sh k + 16 * (a6 k + 2 * a7 k) = 256 + 320 * k := by
  unfold sh a6 a7; split <;> omega

theorem sh_succ (k : Nat) : sh (k + 1) = 256 + 320 * k := by
  unfold sh; rw [if_neg (by omega)]; omega

theorem sh_zero : sh 0 = 0 := rfl

theorem sh_d16 (k : Nat) : sh k % 16 = 0 := by unfold sh; split <;> omega

theorem a67 (k : Nat) : a6 k + a7 k = 10 := by unfold a6 a7; split <;> rfl

theorem a6_succ (k : Nat) : a6 (k + 1) = 0 := rfl

theorem a7_succ (k : Nat) : a7 (k + 1) = 10 := rfl

/-- The vector registers seal's main loop changes. -/
abbrev loopV : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18,
   .v19, .v20, .v21, .v22, .v23, .v25]

/-- The general registers seal's main loop, and the AAD's hash before it, change. -/
abbrev loopG : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14]

/-- Seal's main loop at iteration `k`'s start, `256 + 320 k` bytes stored
and `sh k` of them hashed. -/
structure SM (l : LCtx) (sR : S) (k : Nat) (s : S) : Prop where
  x0 : s.vg.gpr .x0 = l.c.buf + BitVec.ofNat 64 (256 + 320 * k)
  x1 : s.vg.gpr .x1 = l.c.buf + BitVec.ofNat 64 (256 + 320 * k)
  x2 : s.vg.gpr .x2 = BitVec.ofNat 64 (l.c.len - (256 + 320 * k))
  lt : 256 + 320 * k < l.c.len
  x3 : s.vg.gpr .x3 = l.c.buf + BitVec.ofNat 64 (sh k)
  x5 : s.vg.gpr .x5 = l.A
  x6 : s.vg.gpr .x6 = BitVec.ofNat 64 (a6 k)
  x7 : s.vg.gpr .x7 = BitVec.ofNat 64 (a7 k)
  hashed : Hashed l.c l.c.out (sh k) s
  mem : MemOut s.vg.mem l.c.Mb l.c.buf (l.c.out.take (256 + 320 * k))
  rows : Rows s .v24 .v28 .v29 .v30 l.x
  v25 : s.vg.v .v25 = ctrs (5 + 5 * k)
  v26 : s.vg.v .v26 = rot8Tbl
  keys : Keys l.c s
  frame : Frame sR s loopV loopG

/-- What seal's main loop leaves: the tail's start, with `c`'s keys and the data block's address. -/
def SQ (l : LCtx) (sR : S) (s : S) : Prop :=
  ∃ j, SInv l.c s j s ∧ Keys l.c s ∧ s.vg.gpr .x5 = l.A ∧ Frame sR s loopV loopG

/-- Seal's main loop's body. -/
def sealBody : Prog I :=
  seqs [.block mainHead,
    .loop (seqs [.loop (.block (roundA ++ polyBlock ++ roundB ++ [.subsImm .x6 .x6 1])) (.flags .ge),
      .block (polyBlock ++ [.subsImm .x7 .x7 1])]) (.flags .gt),
    .block finalMain,
    .ite (.flags .le) (.block []) (.block enc320)]

set_option maxHeartbeats 1000000 in
/-- One iteration: the five blocks, the hash of the last bytes stored, and the next stores, or the exit. -/
theorem sealIter_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (k : Nat) (s : S) (inv : SM l sR k s) :
    ∃ t s', Exec I sealBody s t s' ∧
      ((I.eval (.flags .gt) s' = some true ∧ k < l.c.len ∧ SM l sR (k + 1) s') ∨
       (I.eval (.flags .gt) s' = some false ∧ SQ l sR s')) := by
  obtain ⟨hx0, hx1, hx2, hlt, hx3, hx5, hx6, hx7, hh, hm, hrows, h25, h26, kk, fr⟩ := inv
  have hx := ok.hx
  have hl := ok.tc.len
  have hkl := ok.tc.ks
  have hol := l.c.out_length hkl
  have hN := ok.N
  have hks := ok.ks
  -- the five blocks' states
  have hsy : s.vg.syms constsName = l.K := by rw [fr.syms]; exact ok.syms
  obtain ⟨s₁, t₁, x₁, hv₁, he₁, e5₁, m₁, f₁⟩ := mainHead_ok s l.x hx (5 + 5 * k)
    (by rw [hsy, hx5]; exact ok.words s.vg.mem _ hm (by rw [List.length_take]; omega))
    (by rw [hsy, hx5]; exact ok.hr.move fr.rd fr.wr) hrows h25
  -- the rounds, hashing the bytes from `sh k` to `256 + 320 k`
  have ha6 : a6 k < 10 := by unfold a6; split <;> omega
  have ha7 : 1 ≤ a7 k ∧ a7 k ≤ 10 := by unfold a7; split <;> omega
  have src : Src l.c.out l.c.buf (sh k) (256 + 320 * k) s₁.vg := by
    refine ⟨by omega, fun h hlo hhi => ⟨?_, ?_⟩⟩
    · rw [m₁, hm.bytes h 16 (by rw [List.length_take]; omega) (by rw [List.length_take]; omega),
        List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    · rw [f₁.rd, f₁.wr, fr.rd, fr.wr]
      exact inRegions_rw (ok.tc.region h 16 (by omega) (by norm_num))
  have inv₁ : RS l.c l.c.out (sh k) (256 + 320 * k) l.x (5 + 5 * k) 0 (sh k) s₁ := by
    refine ⟨?_, hh.frame f₁ (by decide) (by decide) (by decide), by rw [f₁.gpr _ (by decide), hx3], sh_d16 k,
      le_rfl, src, kk.frame f₁ (by decide) (by decide) (by decide)⟩
    simp only [Five, Function.iterate_zero_apply]
    exact ⟨hv₁, he₁, by rw [f₁.v _ (by decide), h26]⟩
  obtain ⟨t₂, s₂, x₂, inv₂, m₂, f₂⟩ := sealNest_ok l.c sR ok.tc l.c.out (sh k) (256 + 320 * k) l.x hx
    (5 + 5 * k) (a6 k) (a7 k) ha6 ha7.1 ha7.2 (sh k) s₁ inv₁ (by rw [f₁.gpr _ (by decide), hx6])
    (by rw [f₁.gpr _ (by decide), hx7]) (le_of_eq (sh_hash k))
  rw [a67, sh_hash] at inv₂
  obtain ⟨⟨hv₂, he₂, h26₂⟩, hh₂, h3₂, -, -, -, kk₂⟩ := inv₂
  -- the final additions, and `x2` against 320
  have e2 : s₂.vg.gpr .x2 = BitVec.ofNat 64 (l.c.len - (256 + 320 * k)) := by
    rw [f₂.gpr _ (by decide), f₁.gpr _ (by decide), hx2]
  have tn : (s₂.vg.gpr .x2).toNat = l.c.len - (256 + 320 * k) := by
    rw [e2, BitVec.toNat_ofNat]; omega
  obtain ⟨s₃, x₃, r0₃, r1₃, r2₃, r3₃, r4₃, h25₃, fl₃, m₃, f₃⟩ := finalMain_ok s₂ l.x hx (5 + 5 * k)
    ((hrows.frame f₁ (by decide) (by decide) (by decide) (by decide)).frame f₂ (by decide) (by decide)
      (by decide) (by decide))
    (by rw [f₂.v _ (by decide), f₁.v _ (by decide), h25]) hv₂ he₂ (by rw [tn]; omega)
  have hle : I.eval (.flags .le) s₃ = some (decide (l.c.len - (256 + 320 * k) ≤ 320)) := by
    show some (CondCode.holds s₃.vg .le) = _
    rw [fl₃.le, tn]
  have hr : ∀ i < 5, RowsAt s₃ i (keyBlock (bump l.x (5 + 5 * k + i))) := by
    intro i hi
    interval_cases i
    · exact r0₃
    · exact r1₃
    · exact r2₃
    · exact r3₃
    · exact r4₃
  have fr₃ : Frame sR s₃ loopV loopG :=
    fr.trans ((f₁.mono (by decide) (by decide)).trans ((f₂.mono (by decide) (by decide)).trans
      (f₃.mono (by decide) (by decide))))
  have kk₃ : Keys l.c s₃ := kk₂.frame f₃ (by decide) (by decide) (by decide)
  have e5₃ : s₃.vg.gpr .x5 = l.A := by rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), e5₁, hx5]
  have hh₃ : Hashed l.c l.c.out (256 + 320 * k) s₃ := hh₂.frame f₃ (by decide) (by decide) (by decide)
  have e0₃ : s₃.vg.gpr .x0 = l.c.buf + BitVec.ofNat 64 (256 + 320 * k) := by
    rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), f₁.gpr _ (by decide), hx0]
  have e1₃ : s₃.vg.gpr .x1 = l.c.buf + BitVec.ofNat 64 (256 + 320 * k) := by
    rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), f₁.gpr _ (by decide), hx1]
  have mm₃ : MemOut s₃.vg.mem l.c.Mb l.c.buf (l.c.out.take (256 + 320 * k)) := by rw [m₃, m₂, m₁]; exact hm
  by_cases hc : l.c.len - (256 + 320 * k) ≤ 320
  · -- the last iteration: the tail takes the rest from the five blocks
    refine ⟨_, s₃, Exec.seq (Exec.block x₁) (Exec.seq x₂ (Exec.seq (Exec.block x₃)
      (Exec.iteT (by rw [hle, decide_eq_true hc]) (Exec.block rfl)))), Or.inr ⟨?_, 256 + 320 * k,
      ⟨e0₃, e1₃, by rw [f₃.gpr _ (by decide), e2], by omega, by omega, by omega, mm₃, ?_, Frame.refl _ _ _, hh₃⟩,
      kk₃, e5₃, fr₃⟩⟩
    · show some (CondCode.holds s₃.vg .gt) = _
      rw [fl₃.gt, tn, decide_eq_false (by omega)]
    · rw [hks, show 256 + 320 * k = 64 * (4 + 5 * k) by ring]
      exact KS_rows l.x hx s₃ l.N (4 + 5 * k) 5 l.c.len (by omega) le_rfl (by omega) fun i hi => by
        rw [show 4 + 5 * k + i + 1 = 5 + 5 * k + i by omega]; exact hr i hi
  · -- the next 320 bytes stored
    have hc' : 320 < l.c.len - (256 + 320 * k) := by omega
    obtain ⟨s₄, t₄, x₄, m₄, a0₄, a1₄, fl₄, f₄⟩ := xsN_ok l.c l.x hx l.N hks hkl hl 5 0 (4 + 5 * k) s₃
      (by norm_num) (by omega) (by omega)
      (by rw [e0₃, show 64 * (4 + 5 * k) = 256 + 320 * k by ring])
      (by rw [e1₃, show 64 * (4 + 5 * k) = 256 + 320 * k by ring])
      (by rw [fr₃.wr]; exact ok.tc.buf (by omega))
      (by rw [show 64 * (4 + 5 * k) = 256 + 320 * k by ring]; exact mm₃)
      (fun i hi => by rw [Nat.zero_add, show 4 + 5 * k + i + 1 = 5 + 5 * k + i by omega]; exact hr i hi)
    obtain ⟨s₅, x₅, c2, c6, c7, m₅, n₅, z₅, v₅, cc₅, f₅⟩ := count320_ok s₄
    have fl₅ : SubFlags s₅.vg (s₂.vg.gpr .x2) 320 := fl₃.move (fl₄.trans ⟨n₅, z₅, v₅, cc₅⟩)
    refine ⟨_, s₅, Exec.seq (Exec.block x₁) (Exec.seq x₂ (Exec.seq (Exec.block x₃)
      (Exec.iteF (by rw [hle, decide_eq_false hc]) (Exec.block (execBlock_append_of x₄ x₅))))),
      Or.inl ⟨?_, by omega, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · show some (CondCode.holds s₅.vg .gt) = _
      rw [fl₅.gt, tn, decide_eq_true hc']
    · rw [f₅.gpr _ (by decide), a0₄, show 64 * (4 + 5 * k + 5) = 256 + 320 * (k + 1) by ring]
    · rw [f₅.gpr _ (by decide), a1₄, show 64 * (4 + 5 * k + 5) = 256 + 320 * (k + 1) by ring]
    · rw [c2, f₄.gpr _ (by decide), f₃.gpr _ (by decide), e2, show (320#64 : BitVec 64) = BitVec.ofNat 64 320 from rfl,
        ofNat_sub _ _ (by omega) (by omega)]
      congr 1
    · rw [f₅.gpr _ (by decide), f₄.gpr _ (by decide), f₃.gpr _ (by decide), h3₂, sh_succ]
    · rw [f₅.gpr _ (by decide), f₄.gpr _ (by decide), e5₃]
    · rw [c6, a6_succ]
    · rw [c7, a7_succ]
    · rw [sh_succ]
      exact (hh₃.frame f₄ (by decide) (by decide) (by decide)).frame f₅ (by decide) (by decide) (by decide)
    · rw [m₅, show 256 + 320 * (k + 1) = 64 * (4 + 5 * k + 5) by ring]; exact m₄
    · exact ((((hrows.frame f₁ (by decide) (by decide) (by decide) (by decide)).frame f₂ (by decide) (by decide)
        (by decide) (by decide)).frame f₃ (by decide) (by decide) (by decide) (by decide)).frame f₄ (by decide)
        (by decide) (by decide) (by decide)).frame f₅ (by decide) (by decide) (by decide) (by decide)
    · rw [f₅.v _ (by decide), f₄.v _ (by decide), h25₃, show 5 + 5 * k + 5 = 5 + 5 * (k + 1) by ring]
    · rw [f₅.v _ (by decide), f₄.v _ (by decide), f₃.v _ (by decide), h26₂]
    · exact (kk₃.frame f₄ (by decide) (by decide) (by decide)).frame f₅ (by decide) (by decide) (by decide)
    · exact fr₃.trans ((f₄.mono (by decide) (by decide)).trans (f₅.mono (by decide) (by decide)))

/-- The main loop, from its first iteration to the tail's start. -/
theorem sealLoop_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (s : S) (inv : SM l sR 0 s) :
    ∃ t s', Exec I (.loop sealBody (.flags .gt)) s t s' ∧ SQ l sR s' :=
  loop_until (SM l sR) (SQ l sR) l.c.len (fun k s inv => sealIter_ok l sR ok k s inv) 0 s inv

/-! ## From the AAD's end -/

/-- Seal after the AAD's hash, with the first four blocks of the key stream in rows. -/
structure SP (l : LCtx) (sR : S) (s : S) : Prop where
  x0 : s.vg.gpr .x0 = l.c.buf
  x1 : s.vg.gpr .x1 = l.c.buf
  x2 : s.vg.gpr .x2 = BitVec.ofNat 64 l.c.len
  x5 : s.vg.gpr .x5 = l.A
  hashed : Hashed l.c l.c.out 0 s
  mem : s.vg.mem = l.c.Mb
  ks : ∀ i < 4, RowsAt s i (keyBlock (bump l.x (i + 1)))
  rows : Rows s .v24 .v28 .v29 .v30 l.x
  v25 : s.vg.v .v25 = ctrs 5
  v26 : s.vg.v .v26 = rot8Tbl
  keys : Keys l.c s
  frame : Frame sR s loopV loopG

set_option maxHeartbeats 1000000 in
/-- After the AAD: the first 256 bytes stored and the main loop, if more than 256 are left, to the tail's start. -/
theorem sealMain_ok (l : LCtx) (sR : S) (ok : l.Ok sR) (s : S) (sp : SP l sR s) :
    ∃ t s', Exec I (seqs [.block [.movReg .x3 .x0, .cmpImm .x2 256],
      .ite (.flags .le) (.block []) (seqs [.block enc256, .loop sealBody (.flags .gt)])]) s t s' ∧
      SQ l sR s' := by
  have hx := ok.hx
  have hl := ok.tc.len
  have hkl := ok.tc.ks
  have hN := ok.N
  have hks := ok.ks
  have tn : (s.vg.gpr .x2).toNat = l.c.len := by rw [sp.x2, BitVec.toNat_ofNat]; omega
  obtain ⟨s₁, x₁, h3₁, fl₁, m₁, f₁⟩ := movCmp_ok s (by rw [tn]; omega)
  have hle : I.eval (.flags .le) s₁ = some (decide (l.c.len ≤ 256)) := by
    show some (CondCode.holds s₁.vg .le) = _
    rw [fl₁.le, tn]
  have fr₁ : Frame sR s₁ loopV loopG := sp.frame.trans (f₁.mono (by decide) (by decide))
  have kk₁ : Keys l.c s₁ := sp.keys.frame f₁ (by decide) (by decide) (by decide)
  have mm₁ : MemOut s₁.vg.mem l.c.Mb l.c.buf (l.c.out.take 0) := by
    intro y; rw [List.take_zero, m₁, sp.mem]; simp
  have ks₁ : ∀ i < 4, RowsAt s₁ i (keyBlock (bump l.x (0 + i + 1))) := fun i hi => by
    rw [Nat.zero_add]; exact (sp.ks i hi).frame (by omega) f₁ fun _ _ h => by simp at h
  have e0₁ : s₁.vg.gpr .x0 = l.c.buf + BitVec.ofNat 64 0 := by
    rw [f₁.gpr _ (by decide), sp.x0, add_ofNat_zero]
  have e1₁ : s₁.vg.gpr .x1 = l.c.buf + BitVec.ofNat 64 0 := by
    rw [f₁.gpr _ (by decide), sp.x1, add_ofNat_zero]
  by_cases hc : l.c.len ≤ 256
  · -- the tail takes it all from the four blocks
    refine ⟨_, s₁, Exec.seq (Exec.block x₁) (Exec.iteT (by rw [hle, decide_eq_true hc]) (Exec.block rfl)),
      0, ⟨e0₁, e1₁, by rw [f₁.gpr _ (by decide), sp.x2, Nat.sub_zero], by omega, by omega, rfl, mm₁, ?_,
      Frame.refl _ _ _, sp.hashed.frame f₁ (by decide) (by decide) (by decide)⟩, kk₁,
      by rw [f₁.gpr _ (by decide), sp.x5], fr₁⟩
    have := KS_rows l.x hx s₁ l.N 0 4 l.c.len (by omega) (by norm_num) (by omega) ks₁
    rwa [hks]
  · -- the first 256 bytes, then the main loop
    obtain ⟨s₂, t₂, x₂, m₂, a0₂, a1₂, -, f₂⟩ := xsN_ok l.c l.x hx l.N hks hkl hl 4 0 0 s₁ (by norm_num)
      (by omega) (by omega) e0₁ e1₁ (by rw [fr₁.wr]; exact ok.tc.buf (by omega)) mm₁
      (fun k hk => by simpa only [Nat.zero_add] using ks₁ k hk)
    obtain ⟨s₃, x₃, c2, c6, c7, m₃, f₃⟩ := count256_ok s₂
    have inv : SM l sR 0 s₃ := by
      refine ⟨?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show s₃.vg.gpr .x0 = l.c.buf + BitVec.ofNat 64 256
        rw [f₃.gpr _ (by decide), a0₂]
      · show s₃.vg.gpr .x1 = l.c.buf + BitVec.ofNat 64 256
        rw [f₃.gpr _ (by decide), a1₂]
      · show s₃.vg.gpr .x2 = BitVec.ofNat 64 (l.c.len - 256)
        rw [c2, f₂.gpr _ (by decide), f₁.gpr _ (by decide), sp.x2,
          show (256#64 : BitVec 64) = BitVec.ofNat 64 256 from rfl, ofNat_sub _ _ (by omega) (by omega)]
      · rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), h3₁, sp.x0, sh_zero, add_ofNat_zero]
      · rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), f₁.gpr _ (by decide), sp.x5]
      · rw [c6]; rfl
      · rw [c7]; rfl
      · rw [sh_zero]
        exact ((sp.hashed.frame f₁ (by decide) (by decide) (by decide)).frame f₂ (by decide) (by decide)
          (by decide)).frame f₃ (by decide) (by decide) (by decide)
      · show MemOut s₃.vg.mem l.c.Mb l.c.buf (l.c.out.take 256)
        rw [m₃]; exact m₂
      · exact ((sp.rows.frame f₁ (by decide) (by decide) (by decide) (by decide)).frame f₂ (by decide)
          (by decide) (by decide) (by decide)).frame f₃ (by decide) (by decide) (by decide) (by decide)
      · show s₃.vg.v .v25 = ctrs 5
        rw [f₃.v _ (by decide), f₂.v _ (by decide), f₁.v _ (by decide), sp.v25]
      · rw [f₃.v _ (by decide), f₂.v _ (by decide), f₁.v _ (by decide), sp.v26]
      · exact (kk₁.frame f₂ (by decide) (by decide) (by decide)).frame f₃ (by decide) (by decide) (by decide)
      · exact fr₁.trans ((f₂.mono (by decide) (by decide)).trans (f₃.mono (by decide) (by decide)))
    obtain ⟨t₄, s₄, x₄, q₄⟩ := sealLoop_ok l sR ok s₃ inv
    exact ⟨_, s₄, Exec.seq (Exec.block x₁) (Exec.iteF (by rw [hle, decide_eq_false hc])
      (Exec.seq (Exec.block (execBlock_append_of x₂ x₃)) x₄)), q₄⟩

end rind.aarch64.chacha20poly1305asm

/-- info: 'rind.aarch64.chacha20poly1305asm.sealMain_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.chacha20poly1305asm.sealMain_ok
