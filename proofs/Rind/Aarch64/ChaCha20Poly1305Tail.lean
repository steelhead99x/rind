module
public import Rind.Aarch64.ChaCha20Poly1305Finish
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# The tails of rind's copy of aws-lc's aarch64 ChaCha20-Poly1305

What seal and open run once fewer than 320 bytes are left (`sealTail`,
`openTail`, `Rind.Aarch64.ChaCha20Poly1305Named`): the 64- and 16-byte
blocks, each loaded, XORed with its row of the key stream, stored in place,
and, in seal, hashed. The key stream's rows wait in `v0` to `v19`
(`ksRegs`), and the loops move them down as they use them. The partial
block and `finish` follow in `Rind.Aarch64.ChaCha20Poly1305Partial`.
-/

namespace rind.aarch64.chacha20poly1305asm

/-! ## Bytes -/

/-- Equal lengths and equal little-endian numbers make equal byte lists. -/
theorem bytes_ext {l l' : List (BitVec 8)} (hl : l.length = l'.length) (h : leNum l = leNum l') : l = l' := by
  have e := Nat.ofDigits_inj_of_len_eq (b := 256) (by norm_num) (L1 := l.map BitVec.toNat)
    (L2 := l'.map BitVec.toNat) (by simp [hl])
    (by simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact x.isLt)
    (by simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact x.isLt) h
  exact (List.map_injective_iff.mpr (fun a b h => BitVec.eq_of_toNat_eq h)) e

theorem leNum_toLEBytes {w : Nat} (v : BitVec w) : leNum v.toLEBytes = v.toNat :=
  rind.spec.ofDigits_toLEBytes v

theorem toLEBytes_length' {n : Nat} (v : BitVec (8 * n)) : v.toLEBytes.length = n := by
  rw [BitVec.toLEBytes_length]; omega

/-- `n` bytes of memory, as a value's little-endian bytes. -/
theorem read_toLEBytes (m : Mem) (a : Addr) (n : Nat) : (m.read a n).toLEBytes = bytesAt m a n :=
  bytes_ext (by rw [toLEBytes_length', bytesAt_length]) (by rw [leNum_toLEBytes, read_toNat])

/-- Byte `i` of a value's little-endian bytes. -/
theorem getElem_toLEBytes' {n : Nat} (v : BitVec (8 * n)) (i : Nat) (hi : i < v.toLEBytes.length) :
    v.toLEBytes[i] = v.extractLsb' (8 * i) 8 := by
  have hl := toLEBytes_length' v
  apply BitVec.eq_of_getElem_eq
  intro k hk
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ hi hk (by omega), BitVec.getElem_extractLsb',
    BitVec.getLsbD_eq_getElem (by omega)]

theorem toLEBytes_xor {w : Nat} (x y : BitVec w) :
    (x ^^^ y).toLEBytes = List.zipWith (· ^^^ ·) x.toLEBytes y.toLEBytes := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  apply BitVec.eq_of_getElem_eq
  intro j hj
  simp only [List.getElem_zipWith, BitVec.getElem_xor]
  have hi : i < x.toLEBytes.length := by simp at h1 ⊢; omega
  have hi' : i < y.toLEBytes.length := by simp at h1 ⊢; omega
  by_cases hw : 8 * i + j < w
  · rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ h1 hj hw, BitVec.getElem_toLEBytes_eq_getElem _ _ _ hi hj hw,
      BitVec.getElem_toLEBytes_eq_getElem _ _ _ hi' hj hw, BitVec.getElem_xor]
  · rw [BitVec.getElem_toLEBytes_eq_false _ _ _ h1 hj (by omega), BitVec.getElem_toLEBytes_eq_false _ _ _ hi hj (by omega),
      BitVec.getElem_toLEBytes_eq_false _ _ _ hi' hj (by omega)]
    rfl

/-! ## Memory -/

theorem inRegions_rw {rd wr : List Region} {a : Addr} {n : Nat} (h : InRegions wr a n) :
    InRegions (rd ++ wr) a n := by
  obtain ⟨r, hr, hc⟩ := h
  exact ⟨r, List.mem_append_right _ hr, hc⟩

theorem toNat_sub_add (x b : Addr) (L : Nat) (hL : L < 2 ^ 64) :
    (x - (b + BitVec.ofNat 64 L)).toNat =
      if L ≤ (x - b).toNat then (x - b).toNat - L else (x - b).toNat + 2 ^ 64 - L := by
  split <;> bv_omega

theorem add16 (b : Addr) (j : Nat) : b + BitVec.ofNat 64 j + 16 = b + BitVec.ofNat 64 (j + 16) := by
  bv_omega

/-- `M` holds `out` from `buf` on, and what `Mb` held elsewhere. -/
def MemOut (M Mb : Mem) (buf : Addr) (out : List (BitVec 8)) : Prop :=
  ∀ x, M x = out[(x - buf).toNat]?.getD (Mb x)

/-- A store just past `out` extends it. -/
theorem memOut_write {M Mb : Mem} {buf : Addr} {out : List (BitVec 8)} (h : MemOut M Mb buf out) (L n : Nat)
    (hL : out.length = L) (v : BitVec (8 * n)) (hl : L + n < 2 ^ 64) :
    MemOut (M.write (buf + BitVec.ofNat 64 L) n v) Mb buf (out ++ v.toLEBytes) := by
  intro x
  have hx := (x - buf).isLt
  have e := toNat_sub_add x buf L (by omega)
  have hv := toLEBytes_length' v
  simp only [Mem.write]
  by_cases h1 : (x - buf).toNat < L
  · have c : ¬ (x - (buf + BitVec.ofNat 64 L)).toNat < n := by rw [e, ite_eq_right (by omega)]; omega
    rw [ite_eq_right c, h x, List.getElem?_append_left (by omega)]
  · have e' : (x - (buf + BitVec.ofNat 64 L)).toNat = (x - buf).toNat - L := by
      rw [e, ite_eq_left (by omega)]
    by_cases h2 : (x - buf).toNat < L + n
    · rw [ite_eq_left (by omega), e', List.getElem?_append_right (by omega),
        List.getElem?_eq_getElem (by rw [hv]; omega), Option.getD_some, getElem_toLEBytes', hL]
    · rw [ite_eq_right (by omega), h x, List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by simp only [List.length_append, hv]; omega)]

/-- Memory from `off` on, which the output has not reached, is as it was. -/
theorem memOut_read {M Mb : Mem} {buf : Addr} {out : List (BitVec 8)} (h : MemOut M Mb buf out) (off n : Nat)
    (ho : out.length ≤ off) (hn : off + n < 2 ^ 64) :
    M.read (buf + BitVec.ofNat 64 off) n = Mb.read (buf + BitVec.ofNat 64 off) n :=
  read_congr _ _ _ _ fun k hk => by
    rw [h, add_ofNat, add_sub_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      List.getElem?_eq_none (by omega), Option.getD_none]

/-! ## The hash step on a vector register -/

/-- `v`'s halves to `(x11, x12)`. -/
def umov2 (v : VReg) : List Ins := [.vg (.umov .x .x11 v 0), .vg (.umov .x .x12 v 1)]

/-- The block in `v` hashed. -/
def umovStep (v : VReg) : List Ins := umov2 v ++ (polyAdd ++ polyMul)

theorem umov2_ok (s : S) (v : VReg) :
    ∃ s', execBlock I (umov2 v) s = some (s', []) ∧ s'.vg.gpr .x11 = (s.vg.v v).extractLsb' 0 64 ∧
      s'.vg.gpr .x12 = (s.vg.v v).extractLsb' 64 64 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [] [.x11, .x12] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    a64_run [umov2]
    rfl
  · rfl
  · a64_out

/-- The registers Poly1305's step changes. -/
abbrev polyRegs : List Reg := [.x8, .x9, .x10, .x11, .x12, .x13, .x14]

theorem umovStep_ok (s : S) (v : VReg) (r0 r1 : BitVec 64) (hr0 : r0.toNat < 2 ^ 60) (hr1 : r1.toNat < 2 ^ 60)
    (h15 : s.vg.gpr .x15 = 1#64) (h16 : s.vg.gpr .x16 = r0) (h17 : s.vg.gpr .x17 = r1) (a : Nat)
    (hlt : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) < 5 * 2 ^ 128)
    (ha : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) % p = a % p) :
    ∃ s', execBlock I (umovStep v) s = some (s', []) ∧
      limbs (s'.vg.gpr .x8) (s'.vg.gpr .x9) (s'.vg.gpr .x10) < 5 * 2 ^ 128 ∧
      limbs (s'.vg.gpr .x8) (s'.vg.gpr .x9) (s'.vg.gpr .x10) % p =
        (a + (s.vg.v v).toNat + 2 ^ 128) * (r0.toNat + 2 ^ 64 * r1.toNat) % p ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [] polyRegs := by
  obtain ⟨s₁, x₁, a11, a12, m₁, f₁⟩ := umov2_ok s v
  have g : ∀ r ∈ [Reg.x8, .x9, .x10], s₁.vg.gpr r = s.vg.gpr r := by
    intro r hr; exact f₁.gpr r (by simp at hr; rcases hr with rfl | rfl | rfl <;> decide)
  obtain ⟨s₂, x₂, lt₂, acc₂, m₂, f₂⟩ := step_ok s₁ r0 r1 hr0 hr1 ((f₁.gpr _ (by decide)).trans h15)
    ((f₁.gpr _ (by decide)).trans h16) ((f₁.gpr _ (by decide)).trans h17) a (s.vg.v v).toNat
    (by rw [g _ (by simp), g _ (by simp), g _ (by simp)]; exact hlt)
    (by rw [g _ (by simp), g _ (by simp), g _ (by simp)]; exact ha)
    (by rw [a11, a12]; exact halves_toNat _)
  have x := execBlock_append_of x₁ x₂
  rw [List.append_nil] at x
  exact ⟨s₂, x, lt₂, acc₂, by rw [m₂, m₁], (f₁.mono (by simp) (by decide)).trans f₂⟩

/-! ## Loops with traces left existential -/

theorem loop_ex {body : Prog I} {c : Rind.AArch64.Cond} (Inv : Nat → S → Prop) (R : Nat → Prop)
    (go : Nat → Bool) (d : Nat)
    (hstep : ∀ j s, Inv j s → R j → ∃ t s', Exec I body s t s' ∧ I.eval c s' = some (go j) ∧
      Inv (j + d) s') :
    ∀ m j s, Inv j s → (∀ i ≤ m, R (j + d * i)) → (∀ i < m, go (j + d * i) = true) →
      go (j + d * m) = false → ∃ t s', Exec I (.loop body c) s t s' ∧ Inv (j + d * (m + 1)) s' := by
  intro m
  induction m with
  | zero =>
    intro j s hI hR _ hg
    obtain ⟨t, s', hx, hc, hI'⟩ := hstep j s hI (by simpa using hR 0 (by omega))
    refine ⟨_, s', Exec.loopExit hx ?_, by simpa using hI'⟩
    rw [hc]; simpa using hg
  | succ m ih =>
    intro j s hI hR hgo hg
    obtain ⟨t, s₁, hx, hc, hI₁⟩ := hstep j s hI (by simpa using hR 0 (by omega))
    obtain ⟨t', s', hx', hI'⟩ := ih (j + d) s₁ hI₁
      (fun i hi => by
        have := hR (i + 1) (by omega); rwa [show j + d * (i + 1) = j + d + d * i by ring] at this)
      (fun i hi => by
        have := hgo (i + 1) (by omega); rwa [show j + d * (i + 1) = j + d + d * i by ring] at this)
      (by rwa [show j + d * (m + 1) = j + d + d * m by ring] at hg)
    refine ⟨_, s', Exec.loopNext hx (by rw [hc]; simpa using hgo 0 (by omega)) hx', ?_⟩
    rwa [show j + d * (m + 1 + 1) = j + d + d * (m + 1) by ring]

/-! ## What the tails are given -/

/-- The tails' inputs: the `len` bytes at `buf` in memory `Mb`, before any
output, which seal and open overwrite in place; the key stream `ks` from
the buffer's first byte on; `r`'s two words; and the accumulator `a` over
the AAD. -/
structure Tc where
  Mb : Mem
  buf : Addr
  len : Nat
  ks : List (BitVec 8)
  r0 : BitVec 64
  r1 : BitVec 64
  a : Nat

/-- The input. -/
abbrev Tc.msg (c : Tc) : List (BitVec 8) := bytesAt c.Mb c.buf c.len

/-- The output: the input XOR the key stream. -/
abbrev Tc.out (c : Tc) : List (BitVec 8) := List.zipWith (· ^^^ ·) c.msg c.ks

/-- `r`. -/
abbrev Tc.r (c : Tc) : Nat := c.r0.toNat + 2 ^ 64 * c.r1.toNat

/-- `s0` holds `c`'s keys: 1 in `x15` and `r` in `(x16, x17)`, each word
below `2^60` as clamping leaves them; the buffer is writable if not empty,
and shorter than `2^62` bytes and the key stream; and the accumulator is
below `p`. -/
structure Tc.Ok (c : Tc) (s0 : S) : Prop where
  x15 : s0.vg.gpr .x15 = 1#64
  x16 : s0.vg.gpr .x16 = c.r0
  x17 : s0.vg.gpr .x17 = c.r1
  hr0 : c.r0.toNat < 2 ^ 60
  hr1 : c.r1.toNat < 2 ^ 60
  len : c.len < 2 ^ 62
  ks : c.len ≤ c.ks.length
  a : c.a < p
  buf : c.len ≠ 0 → InRegions s0.vg.wr c.buf c.len

theorem Tc.Ok.region {c : Tc} {s0 : S} (ok : c.Ok s0) (k m : Nat) (hk : k + m ≤ c.len) (hm : 0 < m) :
    InRegions s0.vg.wr (c.buf + BitVec.ofNat 64 k) m :=
  InRegions.sub (ok.buf (by omega)) k m hk

theorem Tc.out_length (c : Tc) (h : c.len ≤ c.ks.length) : c.out.length = c.len := by
  simp only [Tc.out, Tc.msg, List.length_zipWith, bytesAt_length]; omega

/-- 16 bytes of output: 16 bytes of input XOR the key stream. -/
theorem out_chunk (c : Tc) (j : Nat) (hj : j + 16 ≤ c.len) (v : BitVec 128)
    (hv : v.toLEBytes = (c.ks.drop j).take 16) :
    (c.Mb.read (c.buf + BitVec.ofNat 64 j) 16 ^^^ v).toLEBytes = (c.out.drop j).take 16 := by
  rw [toLEBytes_xor, read_toLEBytes c.Mb (c.buf + BitVec.ofNat 64 j) 16, hv, List.drop_zipWith,
    List.take_zipWith, bytesAt_drop _ _ (by omega), bytesAt_take _ _ (by omega)]

/-- The general registers the tails change. -/
abbrev tailG : List Reg := [.x0, .x1, .x2, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14]

/-- The vector registers the tails change. -/
abbrev tailV : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17,
   .v18, .v19, .v20, .v21, .v22, .v23]

/-- `c`'s keys, through a frame that keeps them. -/
theorem Tc.Ok.keys {c : Tc} {s0 s : S} (ok : c.Ok s0) {vs gs} (f : Frame s0 s vs gs)
    (h15 : Reg.x15 ∉ gs) (h16 : Reg.x16 ∉ gs) (h17 : Reg.x17 ∉ gs) :
    s.vg.gpr .x15 = 1#64 ∧ s.vg.gpr .x16 = c.r0 ∧ s.vg.gpr .x17 = c.r1 :=
  ⟨(f.gpr _ h15).trans ok.x15, (f.gpr _ h16).trans ok.x16, (f.gpr _ h17).trans ok.x17⟩

/-- The accumulator in `s`, below `5 · 2^128`, is modulo `p` RFC 8439's from
`c.a` over `x`'s first `n` bytes. -/
structure Hashed (c : Tc) (x : List (BitVec 8)) (n : Nat) (s : S) : Prop where
  lt : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) < 5 * 2 ^ 128
  acc : limbs (s.vg.gpr .x8) (s.vg.gpr .x9) (s.vg.gpr .x10) % p = padBlocks c.r c.a (x.take n)

theorem Hashed.frame {c : Tc} {x : List (BitVec 8)} {n : Nat} {s s' : S} (h : Hashed c x n s) {vs gs}
    (f : Frame s s' vs gs) (h8 : Reg.x8 ∉ gs) (h9 : Reg.x9 ∉ gs) (h10 : Reg.x10 ∉ gs) : Hashed c x n s' := by
  obtain ⟨lt, acc⟩ := h
  exact ⟨by rw [f.gpr _ h8, f.gpr _ h9, f.gpr _ h10]; exact lt, by rw [f.gpr _ h8, f.gpr _ h9, f.gpr _ h10]; exact acc⟩

theorem padBlocks_take_add16 (r a j : Nat) (x : List (BitVec 8)) (hj : j % 16 = 0) (h : j + 16 ≤ x.length) :
    padBlocks r a (x.take (j + 16)) = (padBlocks r a (x.take j) + leNum ((x.drop j).take 16) + 2 ^ 128) * r % p := by
  have := padBlocks_take_succ r a (j / 16) x (by omega)
  rwa [show 16 * (j / 16 + 1) = j + 16 by omega, show 16 * (j / 16) = j by omega] at this

/-- `umovStep v` hashes the 16 bytes of `x` from `j` on, which `v` holds. -/
theorem hashChunk (c : Tc) (s0 s : S) (ok : c.Ok s0) {vs gs} (f : Frame s0 s vs gs)
    (h15 : Reg.x15 ∉ gs) (h16 : Reg.x16 ∉ gs) (h17 : Reg.x17 ∉ gs) (v : VReg) (x : List (BitVec 8)) (j : Nat)
    (hj : j % 16 = 0) (hx : j + 16 ≤ x.length) (h : Hashed c x j s)
    (hv : (s.vg.v v).toLEBytes = (x.drop j).take 16) :
    ∃ s', execBlock I (umovStep v) s = some (s', []) ∧ Hashed c x (j + 16) s' ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [] polyRegs := by
  obtain ⟨k15, k16, k17⟩ := ok.keys f h15 h16 h17
  have hpad : padBlocks c.r c.a (x.take j) < p := padBlocks_lt _ _ _ _ le_rfl ok.a
  obtain ⟨s', x', lt', acc', m', f'⟩ := umovStep_ok s v c.r0 c.r1 ok.hr0 ok.hr1 k15 k16 k17
    (padBlocks c.r c.a (x.take j)) h.lt (by rw [h.acc, Nat.mod_eq_of_lt hpad])
  refine ⟨s', x', ⟨lt', ?_⟩, m', f'⟩
  rw [acc', padBlocks_take_add16 _ _ _ _ hj hx, ← hv, leNum_toLEBytes]

/-! ## The key stream -/

/-- The key stream's 16-byte rows, in the order the tails use them: block
`i`'s row `k` in `v<5 k + i>`. -/
abbrev ksRegs : List VReg :=
  [.v0, .v5, .v10, .v15, .v1, .v6, .v11, .v16, .v2, .v7, .v12, .v17, .v3, .v8, .v13, .v18, .v4, .v9,
   .v14, .v19]

/-- `g` holds the key stream from byte `j` on, a row of `ksRegs` for each
16 bytes before `len`. -/
def KS (ks : List (BitVec 8)) (g : VG.AArch64.State) (j len : Nat) : Prop :=
  ∀ q, j + 16 * q < len → (g.v ksRegs[q]!).toLEBytes = (ks.drop (j + 16 * q)).take 16

theorem KS.row {ks : List (BitVec 8)} {g : VG.AArch64.State} {j len : Nat} (h : KS ks g j len) (q : Nat)
    (r : VReg) (hr : ksRegs[q]! = r) (i : Nat) (hi : i = j + 16 * q) (hl : i < len) :
    (g.v r).toLEBytes = (ks.drop i).take 16 := by
  subst hr hi; exact h q hl

theorem ksRegs_lt (q : Nat) (hq : q < 20) : ksRegs[q]! ∉ ([.v20, .v21, .v22, .v23] : List VReg) := by
  interval_cases q <;> decide

/-! ## Seal's whole blocks -/

/-- Seal after `j` bytes: `x0` and `x1` at the next, `x2` the bytes left,
the output's first `j` bytes stored and hashed, and the key stream from byte
`j` on in `ksRegs`, at most 320 bytes of it. -/
structure SInv (c : Tc) (s0 : S) (j : Nat) (s : S) : Prop where
  x0 : s.vg.gpr .x0 = c.buf + BitVec.ofNat 64 j
  x1 : s.vg.gpr .x1 = c.buf + BitVec.ofNat 64 j
  x2 : s.vg.gpr .x2 = BitVec.ofNat 64 (c.len - j)
  le : j ≤ c.len
  room : c.len ≤ j + 320
  d16 : j % 16 = 0
  mem : MemOut s.vg.mem c.Mb c.buf (c.out.take j)
  ks : KS c.ks s.vg j c.len
  frame : Frame s0 s tailV tailG
  hashed : Hashed c c.out j s

/-- One block loaded from `x1` and XORed with the key stream's row in `v0`. -/
def xorLoad1 : List Ins := [.ld1 1 .b16 .v20 .x1 true, vop (.logic .eor .v20 .v20 .v0)]

theorem xorLoad1_ok (s : S) (h : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 16) :
    ∃ s' t, execBlock I xorLoad1 s = some (s', t) ∧
      s'.vg.v .v20 = s.vg.mem.read (s.vg.gpr .x1) 16 ^^^ s.vg.v .v0 ∧
      s'.vg.gpr .x1 = s.vg.gpr .x1 + 16#64 ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' [.v20] [.x1] := by
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [xorLoad1, vop, Rind.AArch64.ldVecs, Rind.AArch64.advance, VReg.succ, Nat.reduceLeDiff,
      eq_self_iff_true, ite_true]
    rfl
  · a64_out

/-- The block stored at `x0`, `x2` counted down, the next rows moved down, and `x2` compared with 16. -/
def post16 : List Ins :=
  [.st1 1 .b16 .v20 .x0 true,
   .vg (.subImm .x .x2 .x2 16),
   vop (.mov .v0 .v5),
   vop (.mov .v5 .v10),
   vop (.mov .v10 .v15),
   .cmpImm .x2 16]

theorem post16_ok (s : S) (h : InRegions s.vg.wr (s.vg.gpr .x0) 16)
    (h2 : (s.vg.gpr .x2 - 16#64).toNat < 2 ^ 63) :
    ∃ s' t, execBlock I post16 s = some (s', t) ∧
      s'.vg.mem = s.vg.mem.write (s.vg.gpr .x0) 16 (s.vg.v .v20) ∧
      s'.vg.gpr .x0 = s.vg.gpr .x0 + 16#64 ∧ s'.vg.gpr .x2 = s.vg.gpr .x2 - 16#64 ∧
      SubFlags s'.vg (s.vg.gpr .x2 - 16#64) 16 ∧
      s'.vg.v .v0 = s.vg.v .v5 ∧ s'.vg.v .v5 = s.vg.v .v10 ∧ s'.vg.v .v10 = s.vg.v .v15 ∧
      Frame s s' [.v0, .v5, .v10] [.x0, .x2] := by
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [post16, vop, Rind.AArch64.stVecs, Rind.AArch64.advance, VReg.succ, Nat.reduceLeDiff,
      eq_self_iff_true, ite_true]
    rfl
  · refine ⟨?_, ?_, ?_, subFlags_flagsAdd _ _ _ (by norm_num) h2, ?_⟩
    all_goals a64_out

theorem sealTail16_eq : sealTail16 = xorLoad1 ++ umovStep .v20 ++ post16 := rfl

theorem take_len (c : Tc) (ok : c.len ≤ c.ks.length) (j : Nat) (hj : j ≤ c.len) : (c.out.take j).length = j := by
  rw [List.length_take, c.out_length ok]; omega

/-- One iteration of seal's 16-byte loop. -/
theorem seal16_step (c : Tc) (s0 : S) (ok : c.Ok s0) (j : Nat) (s : S) (inv : SInv c s0 j s)
    (hj : j + 16 ≤ c.len) (hj' : c.len < j + 64) :
    ∃ t s', Exec I (.block sealTail16) s t s' ∧
      I.eval (.flags .ge) s' = some (decide (j + 16 + 16 ≤ c.len)) ∧ SInv c s0 (j + 16) s' := by
  obtain ⟨hx0, hx1, hx2, hle, hroom, hd, hmem, hks, fr, hh⟩ := inv
  have hl := ok.len
  have hol := c.out_length ok.ks
  obtain ⟨s₁, t₁, x₁, a20, a1, m₁, f₁⟩ := xorLoad1_ok s
    (by rw [hx1, fr.wr]; exact inRegions_rw (ok.region j 16 hj (by norm_num)))
  rw [hx1, memOut_read hmem j 16 (by rw [take_len c ok.ks j hle]) (by omega)] at a20
  have hv : (s₁.vg.v .v20).toLEBytes = (c.out.drop j).take 16 := by
    rw [a20]; exact out_chunk c j hj _ (hks.row 0 .v0 rfl j (by omega) (by omega))
  have fr₁ : Frame s0 s₁ tailV tailG := fr.trans (f₁.mono (by decide) (by decide))
  obtain ⟨s₂, x₂, hh₂, m₂, f₂⟩ := hashChunk c s0 s₁ ok fr₁ (by decide) (by decide) (by decide) .v20 c.out j hd
    (by rw [hol]; exact hj) (hh.frame f₁ (by decide) (by decide) (by decide)) hv
  have fr₂ : Frame s0 s₂ tailV tailG := fr₁.trans (f₂.mono (by simp) (by decide))
  have e0 : s₂.vg.gpr .x0 = c.buf + BitVec.ofNat 64 j := by
    rw [f₂.gpr _ (by decide), f₁.gpr _ (by decide), hx0]
  have e2 : s₂.vg.gpr .x2 = BitVec.ofNat 64 (c.len - j) := by
    rw [f₂.gpr _ (by decide), f₁.gpr _ (by decide), hx2]
  have hsub : BitVec.ofNat 64 (c.len - j) - 16#64 = BitVec.ofNat 64 (c.len - (j + 16)) := by
    rw [ofNat_sub _ _ (by omega) (by omega)]
    all_goals exact congrArg _ (by omega)
  obtain ⟨s₃, t₃, x₃, m₃, a0, a2, fl₃, e0', e5', e10', f₃⟩ := post16_ok s₂
    (by rw [e0, fr₂.wr]; exact ok.region j 16 hj (by norm_num))
    (by rw [e2, hsub, BitVec.toNat_ofNat]; omega)
  rw [e2, hsub] at fl₃ a2
  have key : ∀ q < 3, s₃.vg.v ksRegs[q]! = s.vg.v ksRegs[q + 1]! := by
    intro q hq
    interval_cases q
    · show s₃.vg.v .v0 = s.vg.v .v5
      rw [e0', f₂.v _ (by simp), f₁.v _ (by decide)]
    · show s₃.vg.v .v5 = s.vg.v .v10
      rw [e5', f₂.v _ (by simp), f₁.v _ (by decide)]
    · show s₃.vg.v .v10 = s.vg.v .v15
      rw [e10', f₂.v _ (by simp), f₁.v _ (by decide)]
  refine ⟨t₁ ++ [] ++ t₃, s₃, Exec.block ?_, ?_, ?_⟩
  · rw [sealTail16_eq]; exact execBlock_append_of (execBlock_append_of x₁ x₂) x₃
  · show some (CondCode.holds s₃.vg .ge) = _
    rw [fl₃.ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases h : j + 16 + 16 ≤ c.len <;> simp [h] <;> omega
  · refine ⟨?_, ?_, a2, by omega, by omega, by omega, ?_, ?_, fr₂.trans (f₃.mono (by decide) (by decide)),
      hh₂.frame f₃ (by decide) (by decide) (by decide)⟩
    · rw [a0, e0, add_ofNat]
    · rw [f₃.gpr _ (by decide), f₂.gpr _ (by decide), a1, hx1, add_ofNat]
    · have w := memOut_write hmem j 16 (take_len c ok.ks j hle) (s₂.vg.v .v20) (by omega)
      rw [f₂.v _ (by simp), hv, ← List.take_add] at w
      rw [m₃, e0, m₂, m₁, f₂.v _ (by simp)]
      exact w
    · intro q hq
      rw [key q (by omega), show j + 16 + 16 * q = j + 16 * (q + 1) by ring]
      exact hks (q + 1) (by omega)

/-- Seal's 16-byte loop, skipped for fewer than 16 bytes, from fewer than 64. -/
theorem seal16_ok (c : Tc) (s0 s : S) (ok : c.Ok s0) (j : Nat) (inv : SInv c s0 j s) (hj : c.len < j + 64)
    (hfl : SubFlags s.vg (s.vg.gpr .x2) 16) :
    ∃ t s', Exec I (.ite (.flags .lt) (.block []) (.loop (.block sealTail16) (.flags .ge))) s t s' ∧
      SInv c s0 (j + 16 * ((c.len - j) / 16)) s' := by
  have hl := ok.len
  have hle := inv.le
  have hlt : I.eval (.flags .lt) s = some (decide (c.len - j < 16)) := by
    show some (CondCode.holds s.vg .lt) = _
    rw [hfl.lt, inv.x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : c.len - j < 16
  · refine ⟨_, s, Exec.iteT (by rw [hlt]; simp [h]) (Exec.block rfl), ?_⟩
    rw [Nat.div_eq_of_lt h, Nat.mul_zero, Nat.add_zero]; exact inv
  · obtain ⟨t, s', x, inv'⟩ := loop_ex (SInv c s0) (fun j' => j' + 16 ≤ c.len ∧ c.len < j' + 64)
      (fun j' => decide (j' + 16 + 16 ≤ c.len)) 16
      (fun j' s' inv' hR => seal16_step c s0 ok j' s' inv' hR.1 hR.2)
      ((c.len - j) / 16 - 1) j s inv (fun i hi => ⟨by omega, by omega⟩)
      (fun i hi => by simp only [decide_eq_true_eq]; omega) (by simp only [decide_eq_false_iff_not]; omega)
    refine ⟨_, s', Exec.iteF (by rw [hlt]; simp [h]) x, ?_⟩
    rwa [show (c.len - j) / 16 - 1 + 1 = (c.len - j) / 16 by omega] at inv'

/-- Four blocks loaded from `x1` and XORed with block 0's rows of the key stream. -/
def xorLoad4 : List Ins :=
  [.ld1 4 .b16 .v20 .x1 true,
   vop (.logic .eor .v20 .v20 .v0),
   vop (.logic .eor .v21 .v21 .v5),
   vop (.logic .eor .v22 .v22 .v10),
   vop (.logic .eor .v23 .v23 .v15)]

theorem xorLoad4_ok (s : S)
    (h0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1) 16)
    (h1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1 + 16) 16)
    (h2 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1 + 16 + 16) 16)
    (h3 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x1 + 16 + 16 + 16) 16) :
    ∃ s' t, execBlock I xorLoad4 s = some (s', t) ∧
      s'.vg.v .v20 = s.vg.mem.read (s.vg.gpr .x1) 16 ^^^ s.vg.v .v0 ∧
      s'.vg.v .v21 = s.vg.mem.read (s.vg.gpr .x1 + 16) 16 ^^^ s.vg.v .v5 ∧
      s'.vg.v .v22 = s.vg.mem.read (s.vg.gpr .x1 + 16 + 16) 16 ^^^ s.vg.v .v10 ∧
      s'.vg.v .v23 = s.vg.mem.read (s.vg.gpr .x1 + 16 + 16 + 16) 16 ^^^ s.vg.v .v15 ∧
      s'.vg.gpr .x1 = s.vg.gpr .x1 + 64#64 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.v20, .v21, .v22, .v23] [.x1] := by
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [xorLoad4, vop, Rind.AArch64.ldVecs, Rind.AArch64.advance, VReg.succ, Nat.reduceLeDiff,
      eq_self_iff_true, ite_true]
    rfl
  · a64_out

/-- Four blocks stored at `x0`, `x2` counted down, the next blocks' rows
moved down, and `x2` compared with 64. -/
def post64 : List Ins :=
  [.st1 4 .b16 .v20 .x0 true,
   .vg (.subImm .x .x2 .x2 64),
   vop (.mov .v0 .v1), vop (.mov .v5 .v6), vop (.mov .v10 .v11), vop (.mov .v15 .v16),
   vop (.mov .v1 .v2), vop (.mov .v6 .v7), vop (.mov .v11 .v12), vop (.mov .v16 .v17),
   vop (.mov .v2 .v3), vop (.mov .v7 .v8), vop (.mov .v12 .v13), vop (.mov .v17 .v18),
   vop (.mov .v3 .v4), vop (.mov .v8 .v9), vop (.mov .v13 .v14), vop (.mov .v18 .v19),
   .cmpImm .x2 64]

theorem post64_ok (s : S)
    (h0 : InRegions s.vg.wr (s.vg.gpr .x0) 16) (h1 : InRegions s.vg.wr (s.vg.gpr .x0 + 16) 16)
    (h2 : InRegions s.vg.wr (s.vg.gpr .x0 + 16 + 16) 16)
    (h3 : InRegions s.vg.wr (s.vg.gpr .x0 + 16 + 16 + 16) 16)
    (hx2 : (s.vg.gpr .x2 - 64#64).toNat < 2 ^ 63) :
    ∃ s' t, execBlock I post64 s = some (s', t) ∧
      s'.vg.mem = (((s.vg.mem.write (s.vg.gpr .x0) 16 (s.vg.v .v20)).write (s.vg.gpr .x0 + 16) 16
        (s.vg.v .v21)).write (s.vg.gpr .x0 + 16 + 16) 16 (s.vg.v .v22)).write
          (s.vg.gpr .x0 + 16 + 16 + 16) 16 (s.vg.v .v23) ∧
      s'.vg.gpr .x0 = s.vg.gpr .x0 + 64#64 ∧ s'.vg.gpr .x2 = s.vg.gpr .x2 - 64#64 ∧
      SubFlags s'.vg (s.vg.gpr .x2 - 64#64) 64 ∧
      (∀ q < 16, s'.vg.v ksRegs[q]! = s.vg.v ksRegs[q + 4]!) ∧
      Frame s s' [.v0, .v1, .v2, .v3, .v5, .v6, .v7, .v8, .v10, .v11, .v12, .v13, .v15, .v16, .v17, .v18]
        [.x0, .x2] := by
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [post64, vop, Rind.AArch64.stVecs, Rind.AArch64.advance, VReg.succ, Nat.reduceLeDiff,
      eq_self_iff_true, ite_true]
    rfl
  · refine ⟨?_, ?_, ?_, subFlags_flagsAdd _ _ _ (by norm_num) hx2, ?_, ?_⟩
    · a64_out
    · a64_out
    · a64_out
    · intro q hq
      interval_cases q <;>
        simp only [ksRegs, Nat.reduceAdd, List.getElem!_cons_succ, List.getElem!_cons_zero] <;> a64_read
    · a64_out

theorem sealTail64_eq :
    sealTail64 = xorLoad4 ++ umovStep .v20 ++ umovStep .v21 ++ umovStep .v22 ++ umovStep .v23 ++ post64 := rfl

/-- One iteration of seal's 64-byte loop. -/
theorem seal64_step (c : Tc) (s0 : S) (ok : c.Ok s0) (j : Nat) (s : S) (inv : SInv c s0 j s)
    (hj : j + 64 ≤ c.len) :
    ∃ t s', Exec I (.block sealTail64) s t s' ∧
      I.eval (.flags .ge) s' = some (decide (j + 64 + 64 ≤ c.len)) ∧ SInv c s0 (j + 64) s' := by
  obtain ⟨hx0, hx1, hx2, hle, hroom, hd, hmem, hks, fr, hh⟩ := inv
  have hl := ok.len
  have hol := c.out_length ok.ks
  have hlen := take_len c ok.ks
  have rg : ∀ k, k + 16 ≤ c.len → InRegions s.vg.wr (c.buf + BitVec.ofNat 64 k) 16 := fun k hk => by
    rw [fr.wr]; exact ok.region k 16 hk (by norm_num)
  obtain ⟨s₁, t₁, x₁, a20, a21, a22, a23, a1, m₁, f₁⟩ := xorLoad4_ok s
    (by rw [hx1]; exact inRegions_rw (rg j (by omega)))
    (by rw [hx1, add16]; exact inRegions_rw (rg _ (by omega)))
    (by rw [hx1, add16, add16]; exact inRegions_rw (rg _ (by omega)))
    (by rw [hx1, add16, add16, add16]; exact inRegions_rw (rg _ (by omega)))
  rw [hx1, memOut_read hmem j 16 (by rw [hlen j hle]) (by omega)] at a20
  rw [hx1, add16, memOut_read hmem _ 16 (by rw [hlen j hle]; omega) (by omega)] at a21
  rw [hx1, add16, add16, memOut_read hmem _ 16 (by rw [hlen j hle]; omega) (by omega)] at a22
  rw [hx1, add16, add16, add16, memOut_read hmem _ 16 (by rw [hlen j hle]; omega) (by omega)] at a23
  have hv20 : (s₁.vg.v .v20).toLEBytes = (c.out.drop j).take 16 := by
    rw [a20]; exact out_chunk c j (by omega) _ (hks.row 0 .v0 rfl j (by omega) (by omega))
  have hv21 : (s₁.vg.v .v21).toLEBytes = (c.out.drop (j + 16)).take 16 := by
    rw [a21]; exact out_chunk c _ (by omega) _ (hks.row 1 .v5 rfl _ (by omega) (by omega))
  have hv22 : (s₁.vg.v .v22).toLEBytes = (c.out.drop (j + 16 + 16)).take 16 := by
    rw [a22]; exact out_chunk c _ (by omega) _ (hks.row 2 .v10 rfl _ (by omega) (by omega))
  have hv23 : (s₁.vg.v .v23).toLEBytes = (c.out.drop (j + 16 + 16 + 16)).take 16 := by
    rw [a23]; exact out_chunk c _ (by omega) _ (hks.row 3 .v15 rfl _ (by omega) (by omega))
  have fr₁ : Frame s0 s₁ tailV tailG := fr.trans (f₁.mono (by decide) (by decide))
  obtain ⟨s₂, x₂, hh₂, m₂, f₂⟩ := hashChunk c s0 s₁ ok fr₁ (by decide) (by decide) (by decide) .v20 c.out j hd
    (by omega) (hh.frame f₁ (by decide) (by decide) (by decide)) hv20
  have fr₂ : Frame s0 s₂ tailV tailG := fr₁.trans (f₂.mono (by simp) (by decide))
  obtain ⟨s₃, x₃, hh₃, m₃, f₃⟩ := hashChunk c s0 s₂ ok fr₂ (by decide) (by decide) (by decide) .v21 c.out
    (j + 16) (by omega) (by omega) hh₂ (by rw [f₂.v _ (by simp)]; exact hv21)
  have fr₃ : Frame s0 s₃ tailV tailG := fr₂.trans (f₃.mono (by simp) (by decide))
  obtain ⟨s₄, x₄, hh₄, m₄, f₄⟩ := hashChunk c s0 s₃ ok fr₃ (by decide) (by decide) (by decide) .v22 c.out
    (j + 16 + 16) (by omega) (by omega) hh₃ (by rw [f₃.v _ (by simp), f₂.v _ (by simp)]; exact hv22)
  have fr₄ : Frame s0 s₄ tailV tailG := fr₃.trans (f₄.mono (by simp) (by decide))
  obtain ⟨s₅, x₅, hh₅, m₅, f₅⟩ := hashChunk c s0 s₄ ok fr₄ (by decide) (by decide) (by decide) .v23 c.out
    (j + 16 + 16 + 16) (by omega) (by omega) hh₄
    (by rw [f₄.v _ (by simp), f₃.v _ (by simp), f₂.v _ (by simp)]; exact hv23)
  have fr₅ : Frame s0 s₅ tailV tailG := fr₄.trans (f₅.mono (by simp) (by decide))
  have vk : ∀ r, s₅.vg.v r = s₁.vg.v r := fun r => by
    rw [f₅.v _ (by simp), f₄.v _ (by simp), f₃.v _ (by simp), f₂.v _ (by simp)]
  have g5 : ∀ r, r ∉ polyRegs → r ≠ .x1 → s₅.vg.gpr r = s.vg.gpr r := fun r h h1 => by
    rw [f₅.gpr r h, f₄.gpr r h, f₃.gpr r h, f₂.gpr r h, f₁.gpr r (by simp [h1])]
  have e0 : s₅.vg.gpr .x0 = c.buf + BitVec.ofNat 64 j := by rw [g5 _ (by decide) (by decide), hx0]
  have e2 : s₅.vg.gpr .x2 = BitVec.ofNat 64 (c.len - j) := by rw [g5 _ (by decide) (by decide), hx2]
  have hsub : BitVec.ofNat 64 (c.len - j) - 64#64 = BitVec.ofNat 64 (c.len - (j + 64)) := by
    rw [ofNat_sub _ _ (by omega) (by omega)]
    all_goals exact congrArg _ (by omega)
  have wg : ∀ k, k + 16 ≤ c.len → InRegions s₅.vg.wr (c.buf + BitVec.ofNat 64 k) 16 := fun k hk => by
    rw [fr₅.wr]; exact ok.region k 16 hk (by norm_num)
  obtain ⟨s₆, t₆, x₆, m₆, a0, a2, fl₆, sh, f₆⟩ := post64_ok s₅
    (by rw [e0]; exact wg j (by omega))
    (by rw [e0, add16]; exact wg _ (by omega))
    (by rw [e0, add16, add16]; exact wg _ (by omega))
    (by rw [e0, add16, add16, add16]; exact wg _ (by omega))
    (by rw [e2, hsub, BitVec.toNat_ofNat]; omega)
  rw [e2, hsub] at fl₆ a2
  rw [e0, add16, add16, add16, vk, vk, vk, vk, m₅, m₄, m₃, m₂, m₁] at m₆
  have w1 := memOut_write hmem j 16 (hlen j hle) (s₁.vg.v .v20) (by omega)
  rw [hv20, ← List.take_add] at w1
  have w2 := memOut_write w1 (j + 16) 16 (hlen _ (by omega)) (s₁.vg.v .v21) (by omega)
  rw [hv21, ← List.take_add] at w2
  have w3 := memOut_write w2 (j + 16 + 16) 16 (hlen _ (by omega)) (s₁.vg.v .v22) (by omega)
  rw [hv22, ← List.take_add] at w3
  have w4 := memOut_write w3 (j + 16 + 16 + 16) 16 (hlen _ (by omega)) (s₁.vg.v .v23) (by omega)
  rw [hv23, ← List.take_add] at w4
  have e64 : j + 64 = j + 16 + 16 + 16 + 16 := by ring
  refine ⟨t₁ ++ [] ++ [] ++ [] ++ [] ++ t₆, s₆, Exec.block ?_, ?_, ?_⟩
  · rw [sealTail64_eq]
    exact execBlock_append_of (execBlock_append_of (execBlock_append_of (execBlock_append_of
      (execBlock_append_of x₁ x₂) x₃) x₄) x₅) x₆
  · show some (CondCode.holds s₆.vg .ge) = _
    rw [fl₆.ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases h : j + 64 + 64 ≤ c.len <;> simp [h] <;> omega
  · refine ⟨?_, ?_, a2, by omega, by omega, by omega, ?_, ?_, fr₅.trans (f₆.mono (by decide) (by decide)), ?_⟩
    · rw [a0, e0, add_ofNat]
    · rw [f₆.gpr _ (by decide), f₅.gpr _ (by decide), f₄.gpr _ (by decide), f₃.gpr _ (by decide),
        f₂.gpr _ (by decide), a1, hx1, add_ofNat]
    · rw [m₆, e64]; exact w4
    · intro q hq
      have hq16 : q < 16 := by omega
      rw [sh q hq16, vk, f₁.v _ (ksRegs_lt (q + 4) (by omega)),
        show j + 64 + 16 * q = j + 16 * (q + 4) by ring]
      exact hks (q + 4) (by omega)
    · rw [e64]; exact hh₅.frame f₆ (by decide) (by decide) (by decide)

/-- Seal's 64-byte loop, skipped for fewer than 64 bytes. -/
theorem seal64_ok (c : Tc) (s0 s : S) (ok : c.Ok s0) (j : Nat) (inv : SInv c s0 j s)
    (hfl : SubFlags s.vg (s.vg.gpr .x2) 64) :
    ∃ t s', Exec I (.ite (.flags .lt) (.block []) (.loop (.block sealTail64) (.flags .ge))) s t s' ∧
      SInv c s0 (j + 64 * ((c.len - j) / 64)) s' := by
  have hl := ok.len
  have hle := inv.le
  have hlt : I.eval (.flags .lt) s = some (decide (c.len - j < 64)) := by
    show some (CondCode.holds s.vg .lt) = _
    rw [hfl.lt, inv.x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases h : c.len - j < 64
  · refine ⟨_, s, Exec.iteT (by rw [hlt]; simp [h]) (Exec.block rfl), ?_⟩
    rw [Nat.div_eq_of_lt h, Nat.mul_zero, Nat.add_zero]; exact inv
  · obtain ⟨t, s', x, inv'⟩ := loop_ex (SInv c s0) (fun j' => j' + 64 ≤ c.len)
      (fun j' => decide (j' + 64 + 64 ≤ c.len)) 64
      (fun j' s' inv' hR => seal64_step c s0 ok j' s' inv' hR)
      ((c.len - j) / 64 - 1) j s inv (fun i hi => by omega)
      (fun i hi => by simp only [decide_eq_true_eq]; omega) (by simp only [decide_eq_false_iff_not]; omega)
    refine ⟨_, s', Exec.iteF (by rw [hlt]; simp [h]) x, ?_⟩
    rwa [show (c.len - j) / 64 - 1 + 1 = (c.len - j) / 64 by omega] at inv'

end rind.aarch64.chacha20poly1305asm
