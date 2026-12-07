module
public import Rind.Aarch64.ChaCha20Poly1305OpenMain
public import Rind.Aarch64.ChaCha20Poly1305Seal
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305 rind.spec
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# rind's copy of aws-lc's NEON ChaCha20-Poly1305 open, proven

`open_correct`: the program `RindIsa/AArch64/ChaCha20Poly1305.lean` gives as
`openProg`, which `admin/prove lean` checks is the machine code of rind's
naked function `low::aarch64::chacha20poly1305::chacha20_poly1305_open` as
rind's Linux release build emits it, run in rind's extension of VG's AArch64
model from a state seal's `Pre` holds of, terminates in one `OpenPost`
relates it to: the ciphertext, opened in place, becomes RFC 8439's
plaintext and the data block's first 16 bytes the tag over the AAD and the
ciphertext, from the key, nonce, AAD, and ciphertext the state held; memory
but the buffer, the tag, and the 64 bytes below the stack pointer is
unchanged; and the registers AAPCS64 makes the callee keep are as they
were, with `x29`. Its trace depends only on the arguments, the stack
pointer, and the constants' address (`open_constant_time`), and some state
meets `Pre`.

Open hashes each byte of its input before it overwrites it. The proof runs
the prologue (`prologue_ok`), then the 128-byte path (`openShort_ok`: two
blocks and the one-time key, the AAD, the first 64 bytes if there are as
many, and the rest's whole blocks hashed) or the long one (`openLong_ok`:
the one-time key, the AAD, then the main loop, `openLoop_ok`), to the
tail's start, and the tail (`openTail_ok`, `finished`).
-/

namespace rind.aarch64.chacha20poly1305asm

/-! ## The tail's start, moved -/

theorem Ready.move {s s₁ s₂ : S} (hy : Ready s s₁) {vs gs} (f : Frame s₁ s₂ vs gs) (kk : Keys (tcOf s) s₂)
    (h27 : VReg.v27 ∉ vs) (h31 : VReg.v31 ∉ vs) (h5 : Reg.x5 ∉ gs) (hp : ∀ r ∈ preserved, r ∉ gs) :
    Ready s s₂ :=
  ⟨hy.ok.move kk f.wr, by rw [f.v _ h27]; exact hy.v27, by rw [f.v _ h31]; exact hy.v31,
    by rw [f.gpr _ h5]; exact hy.x5, fun r hr => by rw [f.gpr r (hp r hr)]; exact hy.gpr r hr,
    by rw [f.sp]; exact hy.sp, by rw [f.others]; exact hy.others, by rw [f.x29]; exact hy.x29⟩

/-- `x3` at `x1`. -/
theorem movX3_ok (s : S) :
    ∃ s', execBlock I [.movReg .x3 .x1] s = some (s', []) ∧ s'.vg.gpr .x3 = s.vg.gpr .x1 ∧
      s'.vg.mem = s.vg.mem ∧ s'.vg.v = s.vg.v ∧ Frame s s' [] [.x3] := by
  apply ex_of_eq
  · rw [execBlock_acc]; a64_run [and_self]; rfl
  · rfl
  · a64_out'

/-- 16 bytes of the input. -/
theorem msg_chunk (c : Tc) (j : Nat) (hj : j + 16 ≤ c.len) :
    (c.Mb.read (c.buf + BitVec.ofNat 64 j) 16).toLEBytes = (c.msg.drop j).take 16 := by
  rw [read_toLEBytes, Tc.msg, bytesAt_drop _ _ (by omega), bytesAt_take _ _ (by omega)]

/-! ## The 128-byte path -/

/-- The 128-byte path's first 64 bytes: loaded, hashed, XORed with the first block, and stored, and the
second block's rows moved to the first's. -/
def store64 : List Ins :=
  load4 ++ (umovStep .v20 ++ (umovStep .v21 ++ (umovStep .v22 ++ (umovStep .v23 ++ eorStore))))

set_option maxHeartbeats 1000000 in
theorem store64_ok (s s₈ : S) (h : Pre s) (hy : Ready s s₈) (hc : 64 ≤ (s.vg.gpr .x2).toNat)
    (hx0 : s₈.vg.gpr .x0 = s.vg.gpr .x0) (hx1 : s₈.vg.gpr .x1 = s.vg.gpr .x0)
    (hx2 : s₈.vg.gpr .x2 = s.vg.gpr .x2) (hm : s₈.vg.mem = mbOf s) (hh : Hashed (tcOf s) (tcOf s).msg 0 s₈)
    (hA : Rows s₈ .v0 .v5 .v10 .v15 (keyBlock (bump (xOf s) 1)))
    (hB : Rows s₈ .v1 .v6 .v11 .v16 (keyBlock (bump (xOf s) 2))) :
    ∃ t s₉, execBlock I store64 s₈ = some (s₉, t) ∧
      s₉.vg.gpr .x0 = (tcOf s).buf + BitVec.ofNat 64 64 ∧ s₉.vg.gpr .x1 = (tcOf s).buf + BitVec.ofNat 64 64 ∧
      s₉.vg.gpr .x2 = BitVec.ofNat 64 ((s.vg.gpr .x2).toNat - 64) ∧
      MemOut s₉.vg.mem (tcOf s).Mb (tcOf s).buf ((tcOf s).out.take 64) ∧
      Hashed (tcOf s) (tcOf s).msg 64 s₉ ∧ Rows s₉ .v0 .v5 .v10 .v15 (keyBlock (bump (xOf s) 2)) ∧
      Frame s₈ s₉ [.v0, .v5, .v10, .v15, .v20, .v21, .v22, .v23] (.x0 :: .x1 :: .x2 :: polyRegs) := by
  have hxl : (xOf s).length = 16 := dataState_length _ _
  have hl := h.len
  have ok := hy.ok
  have hkl := ok.ks
  have hlen := take_len (tcOf s) hkl
  have hc' : (tcOf s).len = (s.vg.gpr .x2).toNat := rfl
  have hb : 0 < nOf s := by unfold nOf; omega
  set y := keyBlock (bump (xOf s) 1) with hy'
  have rg : ∀ k, k + 16 ≤ (tcOf s).len → InRegions s₈.vg.wr ((tcOf s).buf + BitVec.ofNat 64 k) 16 :=
    fun k hk => ok.region k 16 hk (by norm_num)
  have hx0' : s₈.vg.gpr .x0 = (tcOf s).buf + BitVec.ofNat 64 0 := by rw [add_ofNat_zero]; exact hx0
  have hx1' : s₈.vg.gpr .x1 = (tcOf s).buf + BitVec.ofNat 64 0 := by rw [add_ofNat_zero]; exact hx1
  have hm0 : MemOut s₈.vg.mem (tcOf s).Mb (tcOf s).buf ((tcOf s).out.take 0) := memOut0 s s₈ hm
  -- the loads
  obtain ⟨s₉, t₉, x₉, a20, a21, a22, a23, a1, m₉, f₉⟩ := load4_ok s₈
    (by rw [hx1']; exact inRegions_rw (rg 0 (by omega)))
    (by rw [hx1', add16]; exact inRegions_rw (rg _ (by omega)))
    (by rw [hx1', add16, add16]; exact inRegions_rw (rg _ (by omega)))
    (by rw [hx1', add16, add16, add16]; exact inRegions_rw (rg _ (by omega)))
  rw [hx1', memOut_read hm0 0 16 (by rw [hlen 0 (by omega)]) (by omega)] at a20
  rw [hx1', add16, memOut_read hm0 _ 16 (by rw [hlen 0 (by omega)]; omega) (by omega)] at a21
  rw [hx1', add16, add16, memOut_read hm0 _ 16 (by rw [hlen 0 (by omega)]; omega) (by omega)] at a22
  rw [hx1', add16, add16, add16, memOut_read hm0 _ 16 (by rw [hlen 0 (by omega)]; omega) (by omega)] at a23
  -- the hashes
  obtain ⟨s₁₀, x₁₀, hh₁₀, m₁₀, f₁₀⟩ := hashChunk (tcOf s) s₈ s₉ ok f₉ (by decide) (by decide) (by decide) .v20
    (tcOf s).msg 0 (by norm_num) (by rw [bytesAt_length]; omega) (hh.frame f₉ (by decide) (by decide) (by decide))
    (by rw [a20]; exact msg_chunk _ 0 (by omega))
  have fr₁₀ : Frame s₈ s₁₀ [.v20, .v21, .v22, .v23] (.x1 :: polyRegs) :=
    (f₉.mono (fun _ h => h) (by decide)).trans (f₁₀.mono (by simp) (by decide))
  obtain ⟨s₁₁, x₁₁, hh₁₁, m₁₁, f₁₁⟩ := hashChunk (tcOf s) s₈ s₁₀ ok fr₁₀ (by decide) (by decide) (by decide) .v21
    (tcOf s).msg (0 + 16) (by norm_num) (by rw [bytesAt_length]; omega) hh₁₀
    (by rw [f₁₀.v _ (by simp), a21]; exact msg_chunk _ _ (by omega))
  have fr₁₁ : Frame s₈ s₁₁ [.v20, .v21, .v22, .v23] (.x1 :: polyRegs) := fr₁₀.trans (f₁₁.mono (by simp) (by decide))
  obtain ⟨s₁₂, x₁₂, hh₁₂, m₁₂, f₁₂⟩ := hashChunk (tcOf s) s₈ s₁₁ ok fr₁₁ (by decide) (by decide) (by decide) .v22
    (tcOf s).msg (0 + 16 + 16) (by norm_num) (by rw [bytesAt_length]; omega) hh₁₁
    (by rw [f₁₁.v _ (by simp), f₁₀.v _ (by simp), a22]; exact msg_chunk _ _ (by omega))
  have fr₁₂ : Frame s₈ s₁₂ [.v20, .v21, .v22, .v23] (.x1 :: polyRegs) := fr₁₁.trans (f₁₂.mono (by simp) (by decide))
  obtain ⟨s₁₃, x₁₃, hh₁₃, m₁₃, f₁₃⟩ := hashChunk (tcOf s) s₈ s₁₂ ok fr₁₂ (by decide) (by decide) (by decide) .v23
    (tcOf s).msg (0 + 16 + 16 + 16) (by norm_num) (by rw [bytesAt_length]; omega) hh₁₂
    (by rw [f₁₂.v _ (by simp), f₁₁.v _ (by simp), f₁₀.v _ (by simp), a23]; exact msg_chunk _ _ (by omega))
  have fr₁₃ : Frame s₈ s₁₃ [.v20, .v21, .v22, .v23] (.x1 :: polyRegs) := fr₁₂.trans (f₁₃.mono (by simp) (by decide))
  have vk : ∀ r, s₁₃.vg.v r = s₉.vg.v r := fun r => by
    rw [f₁₃.v _ (by simp), f₁₂.v _ (by simp), f₁₁.v _ (by simp), f₁₀.v _ (by simp)]
  have mk : s₁₃.vg.mem = s₈.vg.mem := by rw [m₁₃, m₁₂, m₁₁, m₁₀, m₉]
  have e0 : s₁₃.vg.gpr .x0 = (tcOf s).buf + BitVec.ofNat 64 0 := by rw [fr₁₃.gpr _ (by decide), hx0']
  -- the stores
  have wg : ∀ k, k + 16 ≤ (tcOf s).len → InRegions s₁₃.vg.wr ((tcOf s).buf + BitVec.ofNat 64 k) 16 :=
    fun k hk => by rw [fr₁₃.wr]; exact rg k hk
  obtain ⟨s₁₄, t₁₄, x₁₄, m₁₄, a0, a2, b0, b5, b10, b15, f₁₄⟩ := eorStore_ok s₁₃
    (by rw [e0]; exact wg 0 (by omega)) (by rw [e0, add16]; exact wg _ (by omega))
    (by rw [e0, add16, add16]; exact wg _ (by omega)) (by rw [e0, add16, add16, add16]; exact wg _ (by omega))
  obtain ⟨r0, r1, r2, r3⟩ := hA
  have k0 : (row y 0).toLEBytes = ((tcOf s).ks.drop 0).take 16 :=
    (ksOf_chunk (xOf s) hxl (nOf s) 0 0 hb (by norm_num)).symm
  have k1 : (row y 1).toLEBytes = ((tcOf s).ks.drop (0 + 16)).take 16 :=
    (ksOf_chunk (xOf s) hxl (nOf s) 0 1 hb (by norm_num)).symm
  have k2 : (row y 2).toLEBytes = ((tcOf s).ks.drop (0 + 16 + 16)).take 16 :=
    (ksOf_chunk (xOf s) hxl (nOf s) 0 2 hb (by norm_num)).symm
  have k3 : (row y 3).toLEBytes = ((tcOf s).ks.drop (0 + 16 + 16 + 16)).take 16 :=
    (ksOf_chunk (xOf s) hxl (nOf s) 0 3 hb (by norm_num)).symm
  have o0 := out_chunk (tcOf s) 0 (by omega) _ k0
  have o1 := out_chunk (tcOf s) (0 + 16) (by omega) _ k1
  have o2 := out_chunk (tcOf s) (0 + 16 + 16) (by omega) _ k2
  have o3 := out_chunk (tcOf s) (0 + 16 + 16 + 16) (by omega) _ k3
  have vk' : ∀ r, r ∉ [VReg.v20, .v21, .v22, .v23] → s₁₃.vg.v r = s₈.vg.v r := fun r hr => by
    rw [vk, f₉.v _ hr]
  rw [e0, add16, add16, add16, vk .v20, vk .v21, vk .v22, vk .v23, a20, a21, a22, a23, vk' .v0 (by decide),
    vk' .v5 (by decide), vk' .v10 (by decide), vk' .v15 (by decide), r0, r1, r2, r3, mk] at m₁₄
  have w1 := memOut_write hm0 0 16 (hlen 0 (by omega))
    ((tcOf s).Mb.read ((tcOf s).buf + BitVec.ofNat 64 0) 16 ^^^ row y 0) (by omega)
  rw [o0, ← List.take_add] at w1
  have w2 := memOut_write w1 (0 + 16) 16 (hlen _ (by omega))
    ((tcOf s).Mb.read ((tcOf s).buf + BitVec.ofNat 64 (0 + 16)) 16 ^^^ row y 1) (by omega)
  rw [o1, ← List.take_add] at w2
  have w3 := memOut_write w2 (0 + 16 + 16) 16 (hlen _ (by omega))
    ((tcOf s).Mb.read ((tcOf s).buf + BitVec.ofNat 64 (0 + 16 + 16)) 16 ^^^ row y 2) (by omega)
  rw [o2, ← List.take_add] at w3
  have w4 := memOut_write w3 (0 + 16 + 16 + 16) 16 (hlen _ (by omega))
    ((tcOf s).Mb.read ((tcOf s).buf + BitVec.ofNat 64 (0 + 16 + 16 + 16)) 16 ^^^ row y 3) (by omega)
  rw [o3, ← List.take_add] at w4
  obtain ⟨c0, c1, c2, c3⟩ := hB
  refine ⟨_, s₁₄, execBlock_append_of x₉ (execBlock_append_of x₁₀ (execBlock_append_of x₁₁
      (execBlock_append_of x₁₂ (execBlock_append_of x₁₃ x₁₄)))), ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_⟩, (fr₁₃.mono (by decide) (by decide)).trans (f₁₄.mono (by decide) (by decide))⟩
  · rw [a0, e0, add_ofNat_zero]
  · rw [f₁₄.gpr _ (by decide), f₁₃.gpr _ (by decide), f₁₂.gpr _ (by decide), f₁₁.gpr _ (by decide),
      f₁₀.gpr _ (by decide), a1, hx1', add_ofNat_zero]
  · rw [a2, fr₁₃.gpr _ (by decide), hx2]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [m₁₄]; exact w4
  · exact hh₁₃.frame f₁₄ (by decide) (by decide) (by decide)
  · rw [b0, fr₁₃.v _ (by decide), c0]
  · rw [b5, fr₁₃.v _ (by decide), c1]
  · rw [b10, fr₁₃.v _ (by decide), c2]
  · rw [b15, fr₁₃.v _ (by decide), c3]

/-- The 128-byte path after its first 64 bytes, if it had them: `x4` the whole blocks left, `x3` at the
input's next byte, and those blocks hashed. -/
def shortRest : Prog I :=
  seqs [.block [.vg (.lsr .x .x4 .x2 4), .movReg .x3 .x1],
    .ite (.vg (.zero .x .x4)) (.block [])
      (.loop (.block (polyBlock ++ [.vg (.subImm .x .x4 .x4 1)])) (.vg (.nonzero .x .x4)))]

set_option maxHeartbeats 1000000 in
theorem shortRest_ok (s s₈ : S) (h : Pre s) (hy : Ready s s₈) (j : Nat) (hd : j % 16 = 0)
    (hjl : j ≤ (s.vg.gpr .x2).toNat) (hroom : (s.vg.gpr .x2).toNat ≤ j + 64)
    (hx0 : s₈.vg.gpr .x0 = (tcOf s).buf + BitVec.ofNat 64 j)
    (hx1 : s₈.vg.gpr .x1 = (tcOf s).buf + BitVec.ofNat 64 j)
    (hx2 : s₈.vg.gpr .x2 = BitVec.ofNat 64 ((s.vg.gpr .x2).toNat - j))
    (hm : MemOut s₈.vg.mem (tcOf s).Mb (tcOf s).buf ((tcOf s).out.take j))
    (hh : Hashed (tcOf s) (tcOf s).msg j s₈) (hks : KS (tcOf s).ks s₈.vg j (tcOf s).len) :
    ∃ t s0, Exec I shortRest s₈ t s0 ∧ Ready s s0 ∧ OInv (tcOf s) s0 j s0 := by
  have hl := h.len
  have ok := hy.ok
  have hc' : (tcOf s).len = (s.vg.gpr .x2).toNat := rfl
  obtain ⟨s₉, x₉, a4, a3, m₉, v₉, f₉⟩ := lsrMov_ok s₈
  rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at a4
  set n := ((s.vg.gpr .x2).toNat - j) / 16 with hn
  let P : Nat → S → Prop := fun _ _ => True
  have hP : VStable P := fun _ _ _ _ _ => trivial
  have ts : TS (tcOf s) (tcOf s).msg j (tcOf s).len P 0 j s₉ :=
    ⟨trivial, hh.frame f₉ (by decide) (by decide) (by decide), by rw [a3, hx1], hd, le_rfl,
      src_of (tcOf s) s₈ ok s₉.vg j hjl (by rw [m₉]; exact hm) f₉.wr,
      ok.keys0.frame f₉ (by decide) (by decide) (by decide)⟩
  obtain ⟨t₁₀, s₁₀, x₁₀, ts₁₀, m₁₀, f₁₀⟩ : ∃ t s₁₀, Exec I (.ite (.vg (.zero .x .x4)) (.block [])
      (.loop (.block (polyBlock ++ [.vg (.subImm .x .x4 .x4 1)])) (.vg (.nonzero .x .x4)))) s₉ t s₁₀ ∧
      TS (tcOf s) (tcOf s).msg j (tcOf s).len P 0 (j + 16 * n) s₁₀ ∧ s₁₀.vg.mem = s₉.vg.mem ∧
      Frame s₉ s₁₀ [] (.x3 :: .x4 :: polyRegs) := by
    by_cases h0 : n = 0
    · refine ⟨_, s₉, Exec.iteT (by rw [zero4 s₉ n (by omega) a4, decide_eq_true h0]) (Exec.block rfl), ?_, rfl,
        Frame.refl _ _ _⟩
      rw [h0, Nat.mul_zero, Nat.add_zero]; exact ts
    · obtain ⟨t, s₁₀, x, ts', m, f⟩ := hashLoop_ok ok hP n (by omega) (by omega) 0 j s₉ ts a4 (by omega)
      exact ⟨_, s₁₀, Exec.iteF (by rw [zero4 s₉ n (by omega) a4, decide_eq_false h0]) x, ts', m, f⟩
  have F : Frame s₈ s₁₀ [] (.x3 :: .x4 :: polyRegs) := (f₉.mono (by simp) (by decide)).trans f₁₀
  refine ⟨_, s₁₀, Exec.seq (Exec.block x₉) x₁₀,
    hy.move F ts₁₀.keys (by simp) (by simp) (by decide) (by decide),
    ⟨(F.gpr _ (by decide)).trans hx0, (F.gpr _ (by decide)).trans hx1, (F.gpr _ (by decide)).trans hx2, hjl,
      hroom, hd, by rw [m₁₀, m₉]; exact hm, fun q hq => by rw [F.v _ (by simp)]; exact hks q hq,
      Frame.refl _ _ _, ?_⟩⟩
  have e : 16 * ((tcOf s).len / 16) = j + 16 * n := by omega
  rw [e]; exact ts₁₀.hashed

/-- The 128-byte path: two blocks of key stream and the one-time key, the AAD, the first 64 bytes if there
are as many, and the rest's whole blocks hashed. -/
def openShort : Prog I :=
  seqs [.block setup128, .loop (.block (doubleRound3 ++ [.subsImm .x6 .x6 1])) (.flags .hi), .block final128,
    adBlocks, adTail, .block [.cmpImm .x2 64], .ite (.flags .lt) (.block []) (.block store64), shortRest]

set_option maxHeartbeats 1000000 in
theorem openShort_ok (s s₂ : S) (h : Pre s) (ld : Loaded s s₂) (hle : (s.vg.gpr .x2).toNat ≤ 128) :
    ∃ t s0, Exec I openShort s₂ t s0 ∧ Ready s s0 ∧ ∃ j, OInv (tcOf s) s0 j s0 := by
  have hxl : (xOf s).length = 16 := dataState_length _ _
  have hl := h.len
  obtain ⟨_, s₃, _, s₄, _, s₅, _, s₆, _, s₇, e₃, e₄, e₅, e₆, e₇, sh⟩ := shortKey_ok s s₂ h ld
  obtain ⟨s₈, x₈, fl₈, m₈, f₈⟩ := cmpX2_ok s₇ 64 (by norm_num) (by rw [sh.x2]; omega)
  have hy₈ : Ready s s₈ := sh.ready.move f₈ (sh.ready.ok.keys0.frame f₈ (by simp) (by simp) (by simp))
    (by simp) (by simp) (by simp) (by simp)
  have hlt₈ : I.eval (.flags .lt) s₈ = some (decide ((s.vg.gpr .x2).toNat < 64)) := by
    show some (CondCode.holds s₈.vg .lt) = _
    rw [fl₈.lt, sh.x2]
  have e0₈ : s₈.vg.gpr .x0 = s.vg.gpr .x0 := by rw [f₈.gpr _ (by simp), sh.x0]
  have e1₈ : s₈.vg.gpr .x1 = s.vg.gpr .x0 := by rw [f₈.gpr _ (by simp), sh.x1]
  have e2₈ : s₈.vg.gpr .x2 = s.vg.gpr .x2 := by rw [f₈.gpr _ (by simp), sh.x2]
  have A₈ : Rows s₈ .v0 .v5 .v10 .v15 (keyBlock (bump (xOf s) 1)) :=
    sh.A.frame f₈ (by simp) (by simp) (by simp) (by simp)
  have B₈ : Rows s₈ .v1 .v6 .v11 .v16 (keyBlock (bump (xOf s) 2)) :=
    sh.B.frame f₈ (by simp) (by simp) (by simp) (by simp)
  have hh₈ : Hashed (tcOf s) (tcOf s).msg 0 s₈ := (sh.hashed _).frame f₈ (by simp) (by simp) (by simp)
  have hm₈ : s₈.vg.mem = mbOf s := by rw [m₈, sh.mem]
  -- the first 64 bytes, if any
  obtain ⟨t₉, s₉, j, x₉, hd, hjl, hroom, hy₉, a0, a1, a2, hm₉, hh₉, hks₉⟩ : ∃ t s₉ j,
      Exec I (.ite (.flags .lt) (.block []) (.block store64)) s₈ t s₉ ∧ j % 16 = 0 ∧
      j ≤ (s.vg.gpr .x2).toNat ∧ (s.vg.gpr .x2).toNat ≤ j + 64 ∧ Ready s s₉ ∧
      s₉.vg.gpr .x0 = (tcOf s).buf + BitVec.ofNat 64 j ∧ s₉.vg.gpr .x1 = (tcOf s).buf + BitVec.ofNat 64 j ∧
      s₉.vg.gpr .x2 = BitVec.ofNat 64 ((s.vg.gpr .x2).toNat - j) ∧
      MemOut s₉.vg.mem (tcOf s).Mb (tcOf s).buf ((tcOf s).out.take j) ∧
      Hashed (tcOf s) (tcOf s).msg j s₉ ∧ KS (tcOf s).ks s₉.vg j (tcOf s).len := by
    by_cases hc : (s.vg.gpr .x2).toNat < 64
    · refine ⟨_, s₈, 0, Exec.iteT (by rw [hlt₈, decide_eq_true hc]) (Exec.block rfl), by norm_num, by omega,
        by omega, hy₈, by rw [add_ofNat_zero]; exact e0₈, by rw [add_ofNat_zero]; exact e1₈, ?_,
        memOut0 s s₈ hm₈, hh₈, ?_⟩
      · rw [Nat.sub_zero, e2₈]; show _ = BitVec.ofNat 64 (s.vg.gpr .x2).toNat; simp
      · have := KS_rows (xOf s) hxl s₈ (nOf s) 0 2 (tcOf s).len (by unfold nOf; omega) (by norm_num)
          (by show (s.vg.gpr .x2).toNat ≤ 64 * (0 + 2); omega) fun i hi => by
            interval_cases i
            · exact A₈
            · exact B₈
        rwa [Nat.mul_zero] at this
    · obtain ⟨t, s₉, x, a0, a1, a2, hm, hh, rows, f⟩ := store64_ok s s₈ h hy₈ (by omega) e0₈ e1₈ e2₈ hm₈ hh₈ A₈ B₈
      refine ⟨_, s₉, 64, Exec.iteF (by rw [hlt₈, decide_eq_false hc]) (Exec.block x), by norm_num, by omega,
        by omega, hy₈.move f (hy₈.ok.keys0.frame f (by decide) (by decide) (by decide)) (by decide) (by decide)
          (by decide) (by decide), a0, a1, a2, hm, hh, ?_⟩
      have := KS_rows (xOf s) hxl s₉ (nOf s) 1 1 (tcOf s).len (by unfold nOf; omega) (by norm_num)
        (by show (s.vg.gpr .x2).toNat ≤ 64 * (1 + 1); omega) fun i hi => by
          interval_cases i
          exact rows
      rwa [Nat.mul_one] at this
  obtain ⟨t₁₀, s0, x₁₀, hy, inv⟩ := shortRest_ok s s₉ h hy₉ j hd hjl hroom a0 a1 a2 hm₉ hh₉ hks₉
  exact ⟨_, s0, Exec.seq e₃ (Exec.seq e₄ (Exec.seq e₅ (Exec.seq e₆ (Exec.seq e₇ (Exec.seq (Exec.block x₈)
    (Exec.seq x₉ x₁₀)))))), hy, j, inv⟩

/-! ## The long path -/

/-- The first block and the one-time key, the AAD, then the main loop. -/
def openLong : Prog I :=
  seqs [.block openInit, .loop (.block (doubleRound1 ++ [.subsImm .x6 .x6 1])) (.flags .hi), .block openKey,
    adBlocks, adTail, .block [.movReg .x3 .x1], .loop openBody (.flags .ge)]

set_option maxHeartbeats 1000000 in
theorem openLong_ok (s s₂ : S) (h : Pre s) (ld : Loaded s s₂) :
    ∃ t s0, Exec I openLong s₂ t s0 ∧ Ready s s0 ∧ ∃ j, OInv (tcOf s) s0 j s0 := by
  have hxl : (xOf s).length = 16 := dataState_length _ _
  have hl := h.len
  have rd₂ : s₂.vg.rd = s.vg.rd := congrArg (fun o => o.2.1) ld.others
  have wr₂ : s₂.vg.wr = s.vg.wr := congrArg (fun o => o.2.2.1) ld.others
  have sy₂ : s₂.vg.syms = s.vg.syms := congrArg (fun o => o.2.2.2.2) ld.others
  have hK : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms constsName) 64 := by
    rw [h.rd]; exact ⟨constsR s, by simp, by simp [constsR, Region.Contains]⟩
  have hA : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x5) 48 := by
    rw [h.wr]; exact ⟨dataR s, by simp, by simp [dataR, Region.Contains]⟩
  -- the first block, and the one-time key
  obtain ⟨s₃, x₃, A₃, x6₃, m₃, f₃⟩ := openInit_ok s₂ (xOf s) ld.rows
  obtain ⟨t₄, s₄, x₄, A₄, -, m₄, f₄⟩ := rounds1_ok s₃ (xOf s) hxl A₃
    (by rw [f₃.v _ (by decide)]; exact ld.v26) x6₃
  have rows₄ : Rows s₄ .v24 .v28 .v29 .v30 (xOf s) :=
    (ld.rows.frame f₃ (by decide) (by decide) (by decide) (by decide)).frame f₄ (by decide) (by decide)
      (by decide) (by decide)
  have x4₄ : s₄.vg.gpr .x4 = s.vg.gpr .x4 := by
    rw [f₄.gpr _ (by decide), f₃.gpr _ (by decide), ld.gpr _ (by decide)]
  obtain ⟨s₅, x₅, x16₅, x17₅, v27₅, fl₅, m₅, f₅⟩ := openKey_ok s₄ (xOf s) hxl rows₄
    (by rw [f₄.v _ (by decide), f₃.v _ (by decide)]; exact ld.v27) A₄ (by rw [x4₄]; have := h.adLen; omega)
  have F₅ : Frame s₂ s₅ pathV headG :=
    (f₃.mono (by decide) (by decide)).trans ((f₄.mono (by decide) (by decide)).trans
      (f₅.mono (by decide) (by decide)))
  have g₅ : ∀ r, r ∉ headG → r ∉ ([.x8, .x9, .x10, .x11, .x15] : List Reg) → s₅.vg.gpr r = s.vg.gpr r :=
    fun r h1 h2 => (F₅.gpr r h1).trans (ld.gpr r h2)
  have k15 : s₅.vg.gpr .x15 = 1#64 := (F₅.gpr _ (by decide)).trans ld.x15
  have m₅' : s₅.vg.mem = mbOf s := m₅.trans (m₄.trans (m₃.trans ld.mem))
  -- the AAD
  obtain ⟨s₆, s₇, e₆, e₇, d⟩ := ad_start s s₅ h m₅' k15 x16₅ x17₅ (g₅ _ (by decide) (by decide))
    (by rw [f₅.gpr _ (by decide)]; exact x4₄)
    (by rw [F₅.gpr _ (by decide)]; exact ld.x8) (by rw [F₅.gpr _ (by decide)]; exact ld.x9)
    (by rw [F₅.gpr _ (by decide)]; exact ld.x10) (by rw [x4₄] at fl₅; exact fl₅) (F₅.rd.trans rd₂)
    (F₅.wr.trans wr₂)
  have F₇ : Frame s₂ s₇ pathV pathG := (F₅.mono (by decide) (by decide)).trans (d.frame.mono (by decide) (by decide))
  have k16 : s₇.vg.gpr .x16 = r0Of s := (d.frame.gpr _ (by decide)).trans x16₅
  have k17 : s₇.vg.gpr .x17 = r1Of s := (d.frame.gpr _ (by decide)).trans x17₅
  have x5₇ : s₇.vg.gpr .x5 = s.vg.gpr .x5 := by
    rw [d.frame.gpr _ (by decide), f₅.gpr _ (by decide), f₄.gpr _ (by decide), f₃.gpr _ (by decide),
      ld.gpr _ (by decide)]
  -- `x3` at the input
  obtain ⟨s₈, x₈, a3₈, m₈, v₈, f₈⟩ := movX3_ok s₇
  have F₈ : Frame s₂ s₈ pathV pathG := F₇.trans (f₈.mono (by simp) (by decide))
  have g₈ : ∀ r, r ∉ pathG → r ∉ ([.x8, .x9, .x10, .x11, .x15] : List Reg) → s₈.vg.gpr r = s.vg.gpr r :=
    fun r h1 h2 => (F₈.gpr r h1).trans (ld.gpr r h2)
  have ok₈ := tc_ok s s₈ h ((F₈.gpr _ (by decide)).trans ld.x15) ((f₈.gpr _ (by decide)).trans k16)
    ((f₈.gpr _ (by decide)).trans k17) (F₈.wr.trans wr₂)
  -- the main loop
  let l : LCtx := ⟨tcOf s, xOf s, nOf s, s.vg.syms constsName, s.vg.gpr .x5⟩
  have lok : l.Ok s₈ :=
    { tc := ok₈
      hx := hxl
      ks := rfl
      N := by show (s.vg.gpr .x2).toNat + 320 ≤ 64 * nOf s; unfold nOf; omega
      consts := h.consts'
      data := rfl
      dK := fun k hk => Region.Disjoint.far (h.buf (constsR s) (by simp)) k hk (by norm_num [constsR])
      dA := fun k hk => Region.Disjoint.far (h.buf (dataR s) (by simp)) k hk (by norm_num [dataR])
      hr := headRegions_of _ _ _ (by rw [F₈.rd, F₈.wr, rd₂, wr₂]; exact hK) (by rw [F₈.rd, F₈.wr, rd₂, wr₂]; exact hA)
      syms := congrFun (F₈.syms.trans sy₂) constsName }
  have inv : OM l s₈ 0 s₈ :=
    { x0 := by rw [Nat.mul_zero, add_ofNat_zero]; exact g₈ _ (by decide) (by decide)
      x1 := by rw [Nat.mul_zero, add_ofNat_zero, g₈ _ (by decide) (by decide), h.x1]; rfl
      x2 := by
        rw [Nat.mul_zero, Nat.sub_zero, g₈ _ (by decide) (by decide)]
        show _ = BitVec.ofNat 64 (s.vg.gpr .x2).toNat; simp
      x3 := by rw [Nat.mul_zero, add_ofNat_zero, a3₈, F₇.gpr _ (by decide), ld.gpr _ (by decide), h.x1]; rfl
      le := by omega
      x5 := (f₈.gpr _ (by decide)).trans x5₇
      hashed := by rw [Nat.mul_zero]; exact (hashed0 s s₅ s₇ _ d).frame f₈ (by decide) (by decide) (by decide)
      mem := by rw [Nat.mul_zero]; exact memOut0 s s₈ (m₈.trans d.mem)
      rows := ((rows₄.frame f₅ (by decide) (by decide) (by decide) (by decide)).frame d.frame (by decide)
        (by decide) (by decide) (by decide)).frame f₈ (by simp) (by simp) (by simp) (by simp)
      v25 := by
        rw [f₈.v _ (by simp), d.frame.v _ (by decide), f₅.v _ (by decide), f₄.v _ (by decide),
          f₃.v _ (by decide), ld.v25]
        rfl
      v26 := by rw [F₈.v _ (by decide)]; exact ld.v26
      keys := ok₈.keys0
      frame := Frame.refl _ _ _ }
  obtain ⟨t₉, s₉, e₉, j, inv₉, kk₉, x5₉, f₉⟩ := openLoop_ok l s₈ lok s₈ inv
  refine ⟨_, s₉, Exec.seq (Exec.block x₃) (Exec.seq x₄ (Exec.seq (Exec.block x₅) (Exec.seq e₆
      (Exec.seq e₇ (Exec.seq (Exec.block x₈) e₉))))),
    ⟨ok₈.move kk₉ f₉.wr, ?_, ?_, x5₉, fun r hr => ?_, f₉.sp.trans (F₈.sp.trans ld.sp),
      f₉.others.trans (F₈.others.trans ld.others), f₉.x29.trans (F₈.x29.trans ld.x29)⟩, j, inv₉⟩
  · rw [f₉.v _ (by decide), f₈.v _ (by simp), d.frame.v _ (by decide)]; exact v27₅
  · rw [f₉.v _ (by decide), F₈.v _ (by decide)]; exact ld.v31
  · rw [f₉.gpr r (by revert r hr; decide)]
    exact g₈ r (by revert r hr; decide) (by revert r hr; decide)

/-! ## The routine -/

/-- What open ensures: the buffer RFC 8439's ChaCha20 of the ciphertext it held, the plaintext, and the
data block's first 16 bytes the tag over the AAD and that ciphertext. -/
def OpenPost (s s' : S) : Prop := Finished s s' (msgIn s)

theorem open_tail (s s0 : S) (h : Pre s) (hy : Ready s s0) (j : Nat) (inv : OInv (tcOf s) s0 j s0) :
    ∃ t s', Exec I openTail s0 t s' ∧ OpenPost s s' := by
  obtain ⟨t, s', e, d⟩ := openTail_ok (tcOf s) s0 s0 hy.ok (h.fin hy.sp hy.x5 hy.others) j inv
  have f := finished s s0 s' h hy (tcOf s).msg (bytesAt_length _ _ _) d
  rw [h.msg] at f
  exact ⟨t, s', e, f⟩

set_option maxRecDepth 100000 in
theorem openNamed_eq :
    openNamed = seqs [.block (saveD ++ loadAll), .ite (.flags .le) openShort openLong, openTail] := rfl

theorem open_ok (s : S) (h : Pre s) : ∃ t s', Exec I openProg s t s' ∧ OpenPost s s' := by
  obtain ⟨t₁, s₂, e₁, ld⟩ := prologue_ok s h
  have hle : I.eval (.flags .le) s₂ = some (decide ((s.vg.gpr .x2).toNat ≤ 128)) := by
    show some (CondCode.holds s₂.vg .le) = _
    rw [ld.flags.le]
  have hT : ∃ t s0, Exec I (.ite (.flags .le) openShort openLong) s₂ t s0 ∧ Ready s s0 ∧
      ∃ j, OInv (tcOf s) s0 j s0 := by
    by_cases hc : (s.vg.gpr .x2).toNat ≤ 128
    · obtain ⟨t, s0, e, r⟩ := openShort_ok s s₂ h ld hc
      exact ⟨_, s0, Exec.iteT (by rw [hle, decide_eq_true hc]) e, r⟩
    · obtain ⟨t, s0, e, r⟩ := openLong_ok s s₂ h ld
      exact ⟨_, s0, Exec.iteF (by rw [hle, decide_eq_false hc]) e, r⟩
  obtain ⟨t₂, s0, e₂, r, j, inv⟩ := hT
  obtain ⟨t₃, s', e₃, post⟩ := open_tail s s0 h r j inv
  rw [openProg_eq, openNamed_eq]
  exact ⟨_, s', Exec.seq e₁ (Exec.seq e₂ e₃), post⟩

theorem open_constant_time' : ConstantTime Rind.AArch64.isa Pre Pub openProg :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ hp e₁ e₂ => open_constant_time s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial hp e₁ e₂

/-- The routine computes RFC 8439's ChaCha20 of the ciphertext in place and the tag over the AAD and the
ciphertext, keeping what AAPCS64 and its contract require; its trace depends only on its arguments, the
stack pointer, and the constants' address; and some state meets its precondition. -/
theorem open_correct :
    (∀ s, Pre s → ∃ t s', Exec Rind.AArch64.isa openProg s t s' ∧ OpenPost s s') ∧
      ConstantTime Rind.AArch64.isa Pre Pub openProg ∧ ∃ s, Pre s :=
  ⟨open_ok, open_constant_time', _, sealPre_witness⟩

end rind.aarch64.chacha20poly1305asm

/-- info: 'rind.aarch64.chacha20poly1305asm.open_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.chacha20poly1305asm.open_correct
