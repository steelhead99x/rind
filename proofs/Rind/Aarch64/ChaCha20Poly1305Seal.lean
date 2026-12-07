module
public import Rind.Aarch64.ChaCha20Poly1305SealLoop
public import Rind.Aarch64.ChaCha20Poly1305Asm
public import VerifiedGarbage.TCB.AArch64.Target
@[expose] public section

open VG VG.AArch64 rind.aarch64.asm rind.spec.poly1305 Rind.AArch64.ChaCha20Poly1305 rind.spec
open VG.Spec.Poly1305 (bytesAt)

set_option linter.unusedSimpArgs false

/-!
# rind's copy of aws-lc's NEON ChaCha20-Poly1305 seal, proven

`seal_correct`: the program `RindIsa/AArch64/ChaCha20Poly1305.lean` gives as
`sealProg`, which `admin/prove lean` checks is the machine code of rind's
naked function `low::aarch64::chacha20poly1305::chacha20_poly1305_seal` as
rind's Linux release build emits it, run in rind's extension of VG's AArch64
model from a state `Pre` holds of, terminates in one `SealPost` relates
it to: the message, sealed in place, becomes RFC 8439's ciphertext and the
data block's first 16 bytes its tag, from the key, nonce, AAD, and message
the state held; memory but the message, the tag, and the 64 bytes below the
stack pointer is unchanged; and the registers AAPCS64 makes the callee keep,
the stack pointer and the return address in `x30` among them, are as they
were, with `x29`. Its trace depends only on the arguments, the stack
pointer, and the constants' address (`seal_constant_time`), and some state
meets `Pre`.

The proof runs the prologue (`prologue_ok`), then the 128-byte path
(`short_ok`: two blocks and the one-time key, then the AAD) or the long one
(`long_ok`: four blocks and the one-time key, the AAD, then the main loop,
`sealMain_ok`), to the tail's start, which `Ready` states, and the tail
(`sealTail_ok`, `post_of_done`).
-/

namespace rind.aarch64.chacha20poly1305asm

local notation "W" => ofVWords

/-! ## Regions -/

theorem contains_sub {r : Region} {a : Addr} {n : Nat} (h : r.Contains a n) (k m : Nat) (hk : k + m ≤ n) :
    r.Contains (a + BitVec.ofNat 64 k) m := by
  unfold Region.Contains at *
  have : ((a + BitVec.ofNat 64 k) - r.base).toNat ≤ (a - r.base).toNat + k := by bv_omega
  omega

/-- Byte `k` of `r₂` is past all of `r₁`. -/
theorem Region.Disjoint.far {r₁ r₂ : Region} (h : r₁.Disjoint r₂) (k : Nat) (hk : k < r₂.len)
    (hl : r₂.len ≤ 2 ^ 64) : r₁.len ≤ (r₂.base + BitVec.ofNat 64 k - r₁.base).toNat := by
  refine Nat.le_of_not_lt fun hc => h (r₂.base + BitVec.ofNat 64 k) (by simp only [Region.Contains]; omega) ?_
  simp only [Region.Contains, add_sub_left, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem disjoint_symm {r₁ r₂ : Region} (h : r₁.Disjoint r₂) : r₂.Disjoint r₁ := fun a h₂ h₁ => h a h₁ h₂

theorem not_contains {r : Region} {a : Addr} (h : ¬ r.Contains a 1) : r.len ≤ (a - r.base).toNat := by
  simp only [Region.Contains] at h; omega

/-- The message, sealed in place: `x2` bytes at `x0`. -/
def bufR (s : S) : Region := ⟨s.vg.gpr .x0, (s.vg.gpr .x2).toNat⟩
/-- The AAD: `x4` bytes at `x3`. -/
def adR (s : S) : Region := ⟨s.vg.gpr .x3, (s.vg.gpr .x4).toNat⟩
/-- The data block at `x5`: the key, the counter, and the nonce. -/
def dataR (s : S) : Region := ⟨s.vg.gpr .x5, 48⟩
/-- The data block's first 16 bytes, which the tag overwrites. -/
def tagR (s : S) : Region := ⟨s.vg.gpr .x5, 16⟩
/-- The constants. -/
def constsR (s : S) : Region := ⟨s.vg.syms constsName, 64⟩
/-- The 64 bytes below the stack pointer the routine saves `d8` to `d15` to. -/
def frameR (s : S) : Region := ⟨s.vg.sp - 64#64, 64⟩

/-! ## The contract -/

/-- The key, at the data block's start. -/
def keyIn (s : S) : List (BitVec 8) := bytesAt s.vg.mem (s.vg.gpr .x5) 32
/-- The nonce, after the key and the 32-bit counter. -/
def nonceIn (s : S) : List (BitVec 8) := bytesAt s.vg.mem (s.vg.gpr .x5 + 36#64) 12
/-- The AAD. -/
def aadIn (s : S) : List (BitVec 8) := bytesAt s.vg.mem (s.vg.gpr .x3) (s.vg.gpr .x4).toNat
/-- The message, or for open the ciphertext. -/
def msgIn (s : S) : List (BitVec 8) := bytesAt s.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat

/-- The theorem's hypotheses: the output is the input (rind seals in place);
the message is shorter than `2^62` bytes and the AAD than `2^63`; the data
block's counter is zero, as `Data::new` leaves it; the stack pointer is
16-byte aligned; the routine may read the AAD and the constants, and read
and write the message, the data block, and the frame; the frame overlaps
none of the others, nor the message the data block or the constants; and
the constants are at their symbol. The AAD may overlap the message or the
data block, since the routine reads it before it writes either. -/
structure Pre (s : S) : Prop where
  x1 : s.vg.gpr .x1 = s.vg.gpr .x0
  len : (s.vg.gpr .x2).toNat < 2 ^ 62
  adLen : (s.vg.gpr .x4).toNat < 2 ^ 63
  ctr : s.vg.mem.read (s.vg.gpr .x5 + 32#64) 4 = 0
  sp : s.vg.sp.toNat % 16 = 0
  rd : s.vg.rd = [adR s, constsR s]
  wr : s.vg.wr = [bufR s, dataR s, frameR s]
  frame : ∀ r ∈ [bufR s, adR s, dataR s, constsR s], r.Disjoint (frameR s)
  buf : ∀ r ∈ [dataR s, constsR s], (bufR s).Disjoint r
  consts : ConstsAt s.vg.mem (s.vg.syms constsName)

/-- What the routine ensures: the message becomes RFC 8439's ciphertext and
the data block's first 16 bytes its tag; memory but the message, the tag,
and the frame is unchanged; and the registers AAPCS64 makes the callee save,
the stack pointer and the return address in `x30` among them, are as they
were, with `x29`. -/
structure SealPost (s s' : S) : Prop where
  ct : (bytesAt s'.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat, bytesAt s'.vg.mem (s.vg.gpr .x5) 16) =
    chacha20poly1305.seal (keyIn s) (nonceIn s) (aadIn s) (msgIn s)
  mem : ∀ a, ¬ (bufR s).Contains a 1 → ¬ (tagR s).Contains a 1 → ¬ (frameR s).Contains a 1 →
    s'.vg.mem a = s.vg.mem a
  abi : VG.AArch64.abiPreserved s.vg s'.vg
  x29 : s'.x29 = s.x29

/-! ## What the routine works on -/

/-- Memory once the prologue saves `d8` to `d15`. -/
def mbOf (s : S) : Mem := saved s.vg.mem (s.vg.sp - 64#64) s.vg.v

/-- The state the blocks start from. -/
def xOf (s : S) : List chacha20.Word := dataState (mbOf s) (s.vg.gpr .x5)

/-- `r`'s low word. -/
def r0Of (s : S) : BitVec 64 := (row (keyBlock (xOf s)) 0 &&& clampW).extractLsb' 0 64
/-- `r`'s high word. -/
def r1Of (s : S) : BitVec 64 := (row (keyBlock (xOf s)) 0 &&& clampW).extractLsb' 64 64

/-- The AAD's hash. -/
def ctxOf (s : S) : Ctx := ⟨mbOf s, s.vg.gpr .x3, (s.vg.gpr .x4).toNat, r0Of s, r1Of s, 0⟩

/-- Blocks of key stream enough for the message and the main loop's last five. -/
def nOf (s : S) : Nat := (s.vg.gpr .x2).toNat / 64 + 6

/-- The tails' inputs. -/
def tcOf (s : S) : Tc :=
  ⟨mbOf s, s.vg.gpr .x0, (s.vg.gpr .x2).toNat, ksOf (xOf s) (nOf s), r0Of s, r1Of s,
    padBlocks (ctxOf s).r 0 (ctxOf s).x⟩

theorem Pre.mb {s : S} (_ : Pre s) {a : Addr} (ha : ¬ (frameR s).Contains a 1) : mbOf s a = s.vg.mem a :=
  saved_other _ _ _ _ (not_contains ha)

theorem Pre.agree {s : S} (h : Pre s) {r : Region} (hr : r ∈ [bufR s, adR s, dataR s, constsR s])
    {a : Addr} {n : Nat} (hn : r.Contains a n) : Agree (mbOf s) s.vg.mem a n :=
  fun k hk => h.mb fun hf => h.frame r hr _ (contains_sub hn k 1 (by omega)) hf

theorem Pre.consts' {s : S} (h : Pre s) : ConstsAt (mbOf s) (s.vg.syms constsName) := by
  unfold ConstsAt
  rw [bytesAt_agree (h.agree (r := constsR s) (by simp) (by simp [constsR, Region.Contains]))]
  exact h.consts

theorem Pre.fin {s s0 : S} (h : Pre s) (sp : s0.vg.sp = s.vg.sp - 64#64)
    (x5 : s0.vg.gpr .x5 = s.vg.gpr .x5) (o : others s0.vg = others s.vg) : FinOk s0 := by
  have rd : s0.vg.rd = s.vg.rd := congrArg (fun o => o.2.1) o
  have wr : s0.vg.wr = s.vg.wr := congrArg (fun o => o.2.2.1) o
  refine ⟨?_, ?_, ?_, fun k hk => ?_⟩
  · rw [sp]; have := h.sp; bv_omega
  · rw [wr, x5, h.wr]; exact ⟨dataR s, by simp, by simp [dataR, Region.Contains]⟩
  · rw [rd, wr, sp, h.wr]; exact ⟨frameR s, by simp, by simp [frameR, Region.Contains]⟩
  · rw [sp, x5]
    have := Region.Disjoint.far (h.frame (dataR s) (by simp)) k hk (by norm_num [frameR])
    simp only [dataR, frameR] at this
    omega

/-! ## The prologue -/

/-- What the prologue leaves: the constants and the data block's words in
rows, the counters' increments, the rotation table, the clamp mask, the
lengths, the accumulator zero, and the flags of the length against 128. -/
structure Loaded (s s₂ : S) : Prop where
  rows : Rows s₂ .v24 .v28 .v29 .v30 (xOf s)
  v25 : s₂.vg.v .v25 = W 1 2 3 4
  v26 : s₂.vg.v .v26 = rot8Tbl
  v27 : s₂.vg.v .v27 = clampW
  v31 : (s₂.vg.v .v31).toNat = (s.vg.gpr .x4).toNat + 2 ^ 64 * (s.vg.gpr .x2).toNat
  x11 : s₂.vg.gpr .x11 = s.vg.syms constsName
  x15 : s₂.vg.gpr .x15 = 1#64
  x8 : s₂.vg.gpr .x8 = 0#64
  x9 : s₂.vg.gpr .x9 = 0#64
  x10 : s₂.vg.gpr .x10 = 0#64
  flags : SubFlags s₂.vg (s.vg.gpr .x2) 128
  mem : s₂.vg.mem = mbOf s
  gpr : ∀ r, r ∉ [.x8, .x9, .x10, .x11, .x15] → s₂.vg.gpr r = s.vg.gpr r
  sp : s₂.vg.sp = s.vg.sp - 64#64
  others : others s₂.vg = others s.vg
  x29 : s₂.x29 = s.x29

theorem prologue_ok (s : S) (h : Pre s) : ∃ t s₂, Exec I (.block (saveD ++ loadAll)) s t s₂ ∧ Loaded s s₂ := by
  have hfr : InRegions s.vg.wr (s.vg.sp - 64#64) 64 := by
    rw [h.wr]; exact ⟨frameR s, by simp, by simp [frameR, Region.Contains]⟩
  obtain ⟨s₁, t₁, e₁, m₁, sp₁, g₁, -, o₁, z₁⟩ := save_ok s h.sp (by have := h.sp; bv_omega) hfr
  have rd₁ : s₁.vg.rd = s.vg.rd := congrArg (fun o => o.2.1) o₁
  have wr₁ : s₁.vg.wr = s.vg.wr := congrArg (fun o => o.2.2.1) o₁
  have sy₁ : s₁.vg.syms = s.vg.syms := congrArg (fun o => o.2.2.2.2) o₁
  obtain ⟨s₂, t₂, e₂, rows, v25, v26, v27, v31, x11, x15, x8, x9, x10, fl, m₂, f₂⟩ :=
    loadAll_ok s₁ (xOf s) (by rw [m₁, g₁]; rfl) (by rw [m₁, sy₁]; exact h.consts')
      (by rw [rd₁, wr₁, sy₁, h.rd]; exact ⟨constsR s, by simp, by simp [constsR, Region.Contains]⟩)
      (by rw [rd₁, wr₁, g₁, h.wr]; exact ⟨dataR s, by simp, by simp [dataR, Region.Contains]⟩)
      (by rw [g₁]; have := h.len; omega)
  rw [g₁] at v31 fl
  rw [sy₁] at x11
  exact ⟨t₁ ++ t₂, s₂, Exec.block (execBlock_append_of e₁ e₂),
    ⟨rows, v25, v26, v27, v31, x11, x15, x8, x9, x10, fl, m₂.trans m₁,
      fun r hr => (f₂.gpr r hr).trans (congrFun g₁ r), f₂.sp.trans sp₁, f₂.others.trans o₁, f₂.x29.trans z₁⟩⟩

/-! ## The tail's start -/

/-- The tail's start: the tails' inputs hold; `s` in `v27`; the lengths in
`v31`; and the stack pointer 64 bytes down, but for that the registers
AAPCS64 makes the callee save as they were. -/
structure Ready (s s0 : S) : Prop where
  ok : (tcOf s).Ok s0
  v27 : s0.vg.v .v27 = row (keyBlock (xOf s)) 1
  v31 : (s0.vg.v .v31).toNat = (s.vg.gpr .x4).toNat + 2 ^ 64 * (s.vg.gpr .x2).toNat
  x5 : s0.vg.gpr .x5 = s.vg.gpr .x5
  gpr : ∀ r ∈ preserved, s0.vg.gpr r = s.vg.gpr r
  sp : s0.vg.sp = s.vg.sp - 64#64
  others : others s0.vg = others s.vg
  x29 : s0.x29 = s.x29

theorem bytesAt_write16 (m : Mem) (a : Addr) (v : BitVec 128) : bytesAt (m.write a 16 v) a 16 = v.toLEBytes := by
  have h := memOut_write (M := m) (Mb := m) (buf := a) (out := []) (fun x => by simp) 0 16 rfl v (by norm_num)
  rw [List.nil_append, add_ofNat_zero] at h
  have hl : v.toLEBytes.length = 16 := by simp [BitVec.toLEBytes_length]
  have := h.bytes 0 16 (by rw [hl]) (by rw [hl]; norm_num)
  rw [add_ofNat_zero, List.drop_zero, List.take_of_length_le (by rw [hl])] at this
  exact this

theorem low_setWidth (x : BitVec 128) : ((x.setWidth 64).setWidth 128).extractLsb' 0 64 = x.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have : i < 128 := by omega
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, this]

/-- The state the blocks start from is RFC 8439's of the key, counter zero, and the nonce. -/
theorem Pre.xOf_eq {s : S} (h : Pre s) : xOf s = stateOf (keyIn s) 0 (nonceIn s) := by
  rw [xOf, dataState_eq]
  congr 1
  · exact bytesAt_agree (h.agree (r := dataR s) (by simp) (by simp [dataR, Region.Contains]))
  · rw [read_congr s.vg.mem (mbOf s) _ 4
      (h.agree (r := dataR s) (by simp) (by simp [dataR, Region.Contains, add_sub_left]))]
    exact h.ctr
  · exact bytesAt_agree (h.agree (r := dataR s) (by simp) (by simp [dataR, Region.Contains, add_sub_left]))

/-- The input, as the routine sees it. -/
theorem Pre.msg {s : S} (h : Pre s) : (tcOf s).msg = msgIn s :=
  bytesAt_agree (h.agree (r := bufR s) (by simp) (by simp [bufR, tcOf, Region.Contains]))

/-- The output the tails leave is RFC 8439's ChaCha20 of the input from block 1. -/
theorem Pre.out {s : S} (h : Pre s) : (tcOf s).out = chacha20.encrypt (keyIn s) 1 (nonceIn s) (msgIn s) := by
  have hk : (keyIn s).length = 32 := bytesAt_length _ _ _
  have hn : (nonceIn s).length = 12 := bytesAt_length _ _ _
  show List.zipWith (· ^^^ ·) (tcOf s).msg (ksOf (xOf s) (nOf s)) = _
  rw [h.msg, h.xOf_eq, ksOf_encrypt _ _ _ _ hk hn (nOf s) (by rw [msgIn, bytesAt_length, nOf]; omega),
    show (0 : chacha20.Word) + 1 = 1 by decide]

/-- What both routines leave: the output RFC 8439's ChaCha20 of the input,
the tag over the AAD and `x` at `x5`, memory but the buffer, the tag, and
the frame as it was, and the registers AAPCS64 makes the callee save. -/
structure Finished (s s' : S) (x : List (BitVec 8)) : Prop where
  out : bytesAt s'.vg.mem (s.vg.gpr .x0) (s.vg.gpr .x2).toNat = chacha20.encrypt (keyIn s) 1 (nonceIn s) (msgIn s)
  tag : bytesAt s'.vg.mem (s.vg.gpr .x5) 16 =
    poly1305.mac (chacha20poly1305.otk (keyIn s) (nonceIn s)) (chacha20poly1305.macData (aadIn s) x)
  mem : ∀ a, ¬ (bufR s).Contains a 1 → ¬ (tagR s).Contains a 1 → ¬ (frameR s).Contains a 1 →
    s'.vg.mem a = s.vg.mem a
  abi : VG.AArch64.abiPreserved s.vg s'.vg
  x29 : s'.x29 = s.x29

/-- What a tail leaves, the tag over `x`, is `Finished`. -/
theorem finished (s s0 s' : S) (h : Pre s) (hy : Ready s s0) (x : List (BitVec 8))
    (hxl : x.length = (s.vg.gpr .x2).toNat) (d : TailDone (tcOf s) x s0 s') : Finished s s' x := by
  obtain ⟨M, hM, hm', hR⟩ := d.out
  have hl := h.len
  have hol : (tcOf s).out.length = (s.vg.gpr .x2).toNat := (tcOf s).out_length hy.ok.ks
  -- the buffer is clear of the data block and the frame
  have dBD : ∀ k < (s.vg.gpr .x2).toNat, 16 ≤ (s.vg.gpr .x0 + BitVec.ofNat 64 k - s.vg.gpr .x5).toNat :=
    fun k hk => by
      have := Region.Disjoint.far (disjoint_symm (h.buf (dataR s) (by simp))) k hk (by simp only [bufR]; omega)
      simp only [dataR, bufR] at this
      omega
  have dBF : ∀ k < 64, (s.vg.gpr .x2).toNat ≤ (s.vg.sp - 64#64 + BitVec.ofNat 64 k - s.vg.gpr .x0).toNat :=
    fun k hk => Region.Disjoint.far (h.frame (bufR s) (by simp)) k hk (by norm_num [frameR])
  -- past the output, `M` holds what the prologue left
  have hMb : ∀ a, (s.vg.gpr .x2).toNat ≤ (a - s.vg.gpr .x0).toNat → M a = mbOf s a := fun a ha => by
    have e := hM a
    rwa [List.getElem?_eq_none (by rw [hol]; exact ha), Option.getD_none] at e
  have hxl' : (xOf s).length = 16 := dataState_length _ _
  have hkl : (keyBlock (xOf s)).length = 16 := keyBlock_length _ hxl'
  have haad : bytesAt (mbOf s) (s.vg.gpr .x3) (s.vg.gpr .x4).toNat = aadIn s :=
    bytesAt_agree (h.agree (r := adR s) (by simp) (by simp [adR, Region.Contains]))
  have hkb : ((keyBlock (xOf s)).flatMap BitVec.toLEBytes).take 32 = chacha20poly1305.otk (keyIn s) (nonceIn s) := by
    rw [h.xOf_eq, block_stateOf]; rfl
  have hr : (tcOf s).r = clamp (leNum ((chacha20poly1305.otk (keyIn s) (nonceIn s)).take 16)) := by
    rw [← hkb, ← otk_r _ hkl]; rfl
  have hs : (row (keyBlock (xOf s)) 1).toNat = leNum ((chacha20poly1305.otk (keyIn s) (nonceIn s)).drop 16) := by
    rw [← hkb]; exact otk_s _ hkl
  have ha : (tcOf s).a = padBlocks (tcOf s).r 0 (aadIn s) := by rw [← haad]; rfl
  have hmac := mac_macData (chacha20poly1305.otk (keyIn s) (nonceIn s)) (aadIn s) x
    (by rw [aadIn, bytesAt_length]; omega) (by rw [hxl]; omega)
  refine ⟨?_, ?_, fun a hb ht hf => ?_, ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩, d.x29.trans hy.x29⟩
  · have := hM.bytes 0 (s.vg.gpr .x2).toNat (Nat.le_of_eq (by rw [hol, Nat.zero_add])) (by rw [hol]; omega)
    rw [add_ofNat_zero, List.drop_zero, List.take_of_length_le hol.le, h.out] at this
    rw [hm', ← this]
    exact bytesAt_agree fun k hk => write_other _ _ _ _ _ (by rw [hy.x5]; exact dBD k hk)
  · rw [hm', hy.x5, bytesAt_write16, hmac, hy.v31, hy.v27, hs, ha, ← hr, aadIn, bytesAt_length, hxl]
  · have hta : 16 ≤ (a - s.vg.gpr .x5).toNat := not_contains ht
    rw [hm', hy.x5, write_other _ _ _ _ _ hta, hMb a (not_contains hb), h.mb hf]
  · rw [d.gpr r (by revert r hr; decide), hy.gpr r hr]
  · rw [d.sp, hy.sp, BitVec.sub_add_cancel]
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 8, frameRegs[j]! = r := by
      simp only [preservedV, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨3, by omega, rfl⟩,
        ⟨4, by omega, rfl⟩, ⟨5, by omega, rfl⟩, ⟨6, by omega, rfl⟩, ⟨7, by omega, rfl⟩]
    rw [hR j hj, hy.sp, read_congr (mbOf s) M _ 8 fun k hk => by
        rw [add_ofNat]; exact hMb _ (dBF _ (by omega)),
      mbOf, saved_read _ _ _ j hj, low_setWidth]

theorem seal_tail (s s0 : S) (h : Pre s) (hy : Ready s s0) (j : Nat) (inv : SInv (tcOf s) s0 j s0) :
    ∃ t s', Exec I sealTail s0 t s' ∧ SealPost s s' := by
  obtain ⟨t, s', e, d⟩ := sealTail_ok (tcOf s) s0 s0 hy.ok (h.fin hy.sp hy.x5 hy.others) j inv
  have f := finished s s0 s' h hy _ ((tcOf s).out_length hy.ok.ks) d
  refine ⟨t, s', e, ?_, f.mem, f.abi, f.x29⟩
  rw [f.out, f.tag, h.out]
  rfl

/-! ## The one-time key and the AAD -/

/-- The AAD's hash starts from the one-time key's `r`, with the accumulator zero. -/
theorem ad_start (s s₅ : S) (h : Pre s) (mem : s₅.vg.mem = mbOf s) (x15 : s₅.vg.gpr .x15 = 1#64)
    (x16 : s₅.vg.gpr .x16 = r0Of s) (x17 : s₅.vg.gpr .x17 = r1Of s) (x3 : s₅.vg.gpr .x3 = s.vg.gpr .x3)
    (x4 : s₅.vg.gpr .x4 = s.vg.gpr .x4) (x8 : s₅.vg.gpr .x8 = 0#64) (x9 : s₅.vg.gpr .x9 = 0#64)
    (x10 : s₅.vg.gpr .x10 = 0#64) (fl : SubFlags s₅.vg (s.vg.gpr .x4) 16) (rd : s₅.vg.rd = s.vg.rd)
    (wr : s₅.vg.wr = s.vg.wr) :
    ∃ s₆ s₇, Exec I adBlocks s₅ (blocksTrace (s.vg.gpr .x3) (s.vg.gpr .x4).toNat) s₆ ∧
      Exec I adTail s₆ (tailTrace (s.vg.gpr .x3) (s.vg.gpr .x4).toNat) s₇ ∧ Done (ctxOf s) s₅ s₇ := by
  have ok : (ctxOf s).Ok s₅ :=
    ⟨mem, x15, x16, x17, lo_lt _, hi_lt _, h.adLen, by show 0 < p; unfold p; norm_num, fun _ => by
      rw [rd, wr, h.rd]; exact ⟨adR s, by simp, by simp [adR, ctxOf, Region.Contains]⟩⟩
  have inv : BInv (ctxOf s) s₅ 0 s₅ :=
    ⟨by rw [Nat.mul_zero, add_ofNat_zero]; exact x3,
     by rw [Nat.mul_zero, Nat.sub_zero, x4]; show _ = BitVec.ofNat 64 (s.vg.gpr .x4).toNat; simp,
     by omega, by rw [x4]; exact fl, mem, Frame.refl _ _ _, by rw [x8, x9, x10]; simp [limbs],
     by rw [x8, x9, x10]; simp [limbs, ctxOf]⟩
  exact ad_ok (ctxOf s) s₅ s₅ ok inv

/-- What the AAD leaves: the tails' inputs, with nothing stored or hashed. -/
theorem tc_ok (s s₇ : S) (h : Pre s) (k15 : s₇.vg.gpr .x15 = 1#64) (k16 : s₇.vg.gpr .x16 = r0Of s)
    (k17 : s₇.vg.gpr .x17 = r1Of s) (wr : s₇.vg.wr = s.vg.wr) : (tcOf s).Ok s₇ :=
  ⟨k15, k16, k17, lo_lt _, hi_lt _, h.len,
    by show (s.vg.gpr .x2).toNat ≤ (ksOf (xOf s) (nOf s)).length
       rw [length_ksOf (xOf s) (dataState_length _ _), nOf]; omega,
    padBlocks_lt _ _ _ _ le_rfl (by unfold p; norm_num),
    fun _ => by rw [wr, h.wr]; exact ⟨bufR s, by simp, by simp [bufR, tcOf, Region.Contains]⟩⟩

theorem hashed0 (s s₅ s₇ : S) (y : List (BitVec 8)) (d : Done (ctxOf s) s₅ s₇) : Hashed (tcOf s) y 0 s₇ :=
  ⟨d.lt, by rw [d.acc, List.take_zero, padBlocks_nil]; rfl⟩

theorem memOut0 (s s₇ : S) (hm : s₇.vg.mem = mbOf s) : MemOut s₇.vg.mem (tcOf s).Mb (tcOf s).buf ((tcOf s).out.take 0) :=
  fun y => by rw [List.take_zero, hm]; simp [tcOf]

/-! ## The 128-byte path -/

/-- Two blocks of key stream and the one-time key, then the AAD. -/
def sealShort : Prog I :=
  seqs [.block setup128, .loop (.block (doubleRound3 ++ [.subsImm .x6 .x6 1])) (.flags .hi), .block final128,
    adBlocks, adTail]

/-- The vector registers the paths to the tail's start change. -/
abbrev pathV : List VReg :=
  [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13, .v14, .v15, .v16, .v17, .v18,
   .v19, .v20, .v21, .v22, .v23, .v25, .v27, .v30]

/-- The general registers the paths to the one-time key change. -/
abbrev headG : List Reg := [.x5, .x6, .x11, .x16, .x17]

/-- The general registers the paths to the AAD's end change. -/
abbrev pathG : List Reg :=
  [.x3, .x4, .x5, .x6, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x16, .x17]

/-- What the 128-byte paths leave after the AAD: the tail's start, the two
blocks of key stream in rows, the arguments, and nothing stored or hashed
but the AAD. -/
structure Short (s s₇ : S) : Prop where
  ready : Ready s s₇
  A : Rows s₇ .v0 .v5 .v10 .v15 (keyBlock (bump (xOf s) 1))
  B : Rows s₇ .v1 .v6 .v11 .v16 (keyBlock (bump (xOf s) 2))
  x0 : s₇.vg.gpr .x0 = s.vg.gpr .x0
  x1 : s₇.vg.gpr .x1 = s.vg.gpr .x0
  x2 : s₇.vg.gpr .x2 = s.vg.gpr .x2
  mem : s₇.vg.mem = mbOf s
  hashed : ∀ y, Hashed (tcOf s) y 0 s₇
  v26 : s₇.vg.v .v26 = rot8Tbl

/-- Both programs' 128-byte paths up to the AAD's end. -/
theorem shortKey_ok (s s₂ : S) (h : Pre s) (ld : Loaded s s₂) :
    ∃ t₃ s₃ t₄ s₄ t₅ s₅ t₆ s₆ t₇ s₇, Exec I (.block setup128) s₂ t₃ s₃ ∧
      Exec I (.loop (.block (doubleRound3 ++ [.subsImm .x6 .x6 1])) (.flags .hi)) s₃ t₄ s₄ ∧
      Exec I (.block final128) s₄ t₅ s₅ ∧ Exec I adBlocks s₅ t₆ s₆ ∧ Exec I adTail s₆ t₇ s₇ ∧ Short s s₇ := by
  have hxl : (xOf s).length = 16 := dataState_length _ _
  have rd₂ : s₂.vg.rd = s.vg.rd := congrArg (fun o => o.2.1) ld.others
  have wr₂ : s₂.vg.wr = s.vg.wr := congrArg (fun o => o.2.2.1) ld.others
  obtain ⟨s₃, e₃, A₃, B₃, C₃, v25₃, x6₃, m₃, f₃⟩ := setup128_ok s₂ (xOf s) hxl ld.rows
  obtain ⟨t₄, s₄, e₄, A₄, B₄, C₄, -, m₄, f₄⟩ := rounds3_ok s₃ (bump (xOf s) 1) (bump (xOf s) 2) (xOf s)
    (by rw [bump_length, hxl]) (by rw [bump_length, hxl]) hxl A₃ B₃ C₃
    (by rw [f₃.v _ (by decide)]; exact ld.v26) x6₃
  have rows₄ : Rows s₄ .v24 .v28 .v29 .v30 (xOf s) :=
    (ld.rows.frame f₃ (by decide) (by decide) (by decide) (by decide)).frame f₄ (by decide) (by decide)
      (by decide) (by decide)
  have F₄ : Frame s₂ s₄ pathV headG := (f₃.mono (by decide) (by decide)).trans (f₄.mono (by decide) (by decide))
  have x4₄ : s₄.vg.gpr .x4 = s.vg.gpr .x4 := by rw [F₄.gpr _ (by decide), ld.gpr _ (by decide)]
  obtain ⟨s₅, e₅, A₅, B₅, x16₅, x17₅, v27₅, fl₅, m₅, f₅⟩ := final128_ok s₄ (xOf s) hxl rows₄
    (by rw [f₄.v _ (by decide)]; exact v25₃) (by rw [f₄.v _ (by decide), f₃.v _ (by decide)]; exact ld.v27)
    A₄ B₄ C₄ (by rw [x4₄]; have := h.adLen; omega)
  have F₅ : Frame s₂ s₅ pathV headG := F₄.trans (f₅.mono (by decide) (by decide))
  have g₅ : ∀ r, r ∉ headG → r ∉ ([.x8, .x9, .x10, .x11, .x15] : List Reg) → s₅.vg.gpr r = s.vg.gpr r :=
    fun r h1 h2 => (F₅.gpr r h1).trans (ld.gpr r h2)
  have k15 : s₅.vg.gpr .x15 = 1#64 := (F₅.gpr _ (by decide)).trans ld.x15
  obtain ⟨s₆, s₇, e₆, e₇, d⟩ := ad_start s s₅ h (m₅.trans (m₄.trans (m₃.trans ld.mem))) k15 x16₅ x17₅
    (g₅ _ (by decide) (by decide)) (by rw [f₅.gpr _ (by decide)]; exact x4₄)
    (by rw [F₅.gpr _ (by decide)]; exact ld.x8) (by rw [F₅.gpr _ (by decide)]; exact ld.x9)
    (by rw [F₅.gpr _ (by decide)]; exact ld.x10) (by rw [x4₄] at fl₅; exact fl₅) (F₅.rd.trans rd₂)
    (F₅.wr.trans wr₂)
  have F₇ : Frame s₂ s₇ pathV pathG :=
    (F₅.mono (by decide) (by decide)).trans (d.frame.mono (by decide) (by decide))
  have g₇ : ∀ r, r ∉ pathG → r ∉ ([.x8, .x9, .x10, .x11, .x15] : List Reg) → s₇.vg.gpr r = s.vg.gpr r :=
    fun r h1 h2 => (F₇.gpr r h1).trans (ld.gpr r h2)
  have k16 : s₇.vg.gpr .x16 = r0Of s := (d.frame.gpr _ (by decide)).trans x16₅
  have k17 : s₇.vg.gpr .x17 = r1Of s := (d.frame.gpr _ (by decide)).trans x17₅
  have x5₇ : s₇.vg.gpr .x5 = s.vg.gpr .x5 := by
    rw [d.frame.gpr _ (by decide), f₅.gpr _ (by decide), f₄.gpr _ (by decide), f₃.gpr _ (by decide),
      ld.gpr _ (by decide)]
  have ok₇ := tc_ok s s₇ h ((d.frame.gpr _ (by decide)).trans k15) k16 k17 (F₇.wr.trans wr₂)
  refine ⟨_, s₃, _, s₄, _, s₅, _, s₆, _, s₇, Exec.block e₃, e₄, Exec.block e₅, e₆, e₇,
    ⟨⟨ok₇, (d.frame.v _ (by decide)).trans v27₅, ?_, x5₇, fun r hr => g₇ r ?_ ?_,
      F₇.sp.trans ld.sp, F₇.others.trans ld.others, F₇.x29.trans ld.x29⟩,
    A₅.frame d.frame (by decide) (by decide) (by decide) (by decide),
    B₅.frame d.frame (by decide) (by decide) (by decide) (by decide),
    g₇ _ (by decide) (by decide), by rw [g₇ _ (by decide) (by decide), h.x1], g₇ _ (by decide) (by decide),
    d.mem, fun y => hashed0 s s₅ s₇ y d, by rw [F₇.v _ (by decide)]; exact ld.v26⟩⟩
  · rw [F₇.v _ (by decide)]; exact ld.v31
  · revert r hr; decide
  · revert r hr; decide

theorem short_ok (s s₂ : S) (h : Pre s) (ld : Loaded s s₂) (hle : (s.vg.gpr .x2).toNat ≤ 128) :
    ∃ t s0, Exec I sealShort s₂ t s0 ∧ Ready s s0 ∧ ∃ j, SInv (tcOf s) s0 j s0 := by
  have hxl : (xOf s).length = 16 := dataState_length _ _
  have hl := h.len
  obtain ⟨_, s₃, _, s₄, _, s₅, _, s₆, _, s₇, e₃, e₄, e₅, e₆, e₇, sh⟩ := shortKey_ok s s₂ h ld
  have ks₇ : KS (tcOf s).ks s₇.vg 0 (tcOf s).len := by
    have := KS_rows (xOf s) hxl s₇ (nOf s) 0 2 (tcOf s).len (by unfold nOf; omega) (by norm_num)
      (by show (s.vg.gpr .x2).toNat ≤ 64 * (0 + 2); omega) fun i hi => by
        interval_cases i
        · exact sh.A
        · exact sh.B
    rwa [Nat.mul_zero] at this
  have inv : SInv (tcOf s) s₇ 0 s₇ :=
    ⟨by rw [add_ofNat_zero]; exact sh.x0, by rw [add_ofNat_zero]; exact sh.x1,
     by rw [Nat.sub_zero, sh.x2]; show _ = BitVec.ofNat 64 (s.vg.gpr .x2).toNat; simp,
     Nat.zero_le _, by show (s.vg.gpr .x2).toNat ≤ 0 + 320; omega, rfl, memOut0 s s₇ sh.mem, ks₇,
     Frame.refl _ _ _, sh.hashed _⟩
  exact ⟨_, s₇, Exec.seq e₃ (Exec.seq e₄ (Exec.seq e₅ (Exec.seq e₆ e₇))), sh.ready, 0, inv⟩

/-! ## The long path -/

/-- Four blocks of key stream and the one-time key, the AAD, then the main loop. -/
def sealLong : Prog I :=
  seqs [.block initHead, .loop (.block (roundA ++ roundB ++ [.subsImm .x6 .x6 1])) (.flags .hi),
    .block finalInit, adBlocks, adTail, .block [.movReg .x3 .x0, .cmpImm .x2 256],
    .ite (.flags .le) (.block []) (seqs [.block enc256, .loop sealBody (.flags .gt)])]

theorem long_ok (s s₂ : S) (h : Pre s) (ld : Loaded s s₂) :
    ∃ t s0, Exec I sealLong s₂ t s0 ∧ Ready s s0 ∧ ∃ j, SInv (tcOf s) s0 j s0 := by
  have hxl : (xOf s).length = 16 := dataState_length _ _
  have hl := h.len
  have bl : ∀ j, (bump (xOf s) j).length = 16 := fun j => by rw [bump_length, hxl]
  have rd₂ : s₂.vg.rd = s.vg.rd := congrArg (fun o => o.2.1) ld.others
  have wr₂ : s₂.vg.wr = s.vg.wr := congrArg (fun o => o.2.2.1) ld.others
  have sy₂ : s₂.vg.syms = s.vg.syms := congrArg (fun o => o.2.2.2.2) ld.others
  have x5₂ : s₂.vg.gpr .x5 = s.vg.gpr .x5 := ld.gpr _ (by decide)
  have hK : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.syms constsName) 64 := by
    rw [h.rd]; exact ⟨constsR s, by simp, by simp [constsR, Region.Contains]⟩
  have hA : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x5) 48 := by
    rw [h.wr]; exact ⟨dataR s, by simp, by simp [dataR, Region.Contains]⟩
  obtain ⟨s₃, t₃, e₃, V₃, E₃, x6₃, x5₃, m₃, f₃⟩ := initHead_ok s₂ (xOf s) hxl
    (by rw [ld.mem, ld.x11, x5₂]; exact words_of _ _ _ h.consts')
    (by rw [ld.x11, x5₂]; exact headRegions_of _ _ _ (by rw [rd₂, wr₂]; exact hK) (by rw [rd₂, wr₂]; exact hA))
    ld.rows ld.v25
  obtain ⟨t₄, s₄, e₄, V₄, E₄, -, m₄, f₄⟩ := rounds5_ok s₃ (bump (xOf s) 1) (bump (xOf s) 2) (bump (xOf s) 3)
    (bump (xOf s) 4) (xOf s) (bl 1) (bl 2) (bl 3) (bl 4) hxl V₃ E₃
    (by rw [f₃.v _ (by decide)]; exact ld.v26) x6₃
  have rows₄ : Rows s₄ .v24 .v28 .v29 .v30 (xOf s) :=
    (ld.rows.frame f₃ (by decide) (by decide) (by decide) (by decide)).frame f₄ (by decide) (by decide)
      (by decide) (by decide)
  have F₄ : Frame s₂ s₄ pathV headG := (f₃.mono (by decide) (by decide)).trans (f₄.mono (by decide) (by decide))
  have x4₄ : s₄.vg.gpr .x4 = s.vg.gpr .x4 := by rw [F₄.gpr _ (by decide), ld.gpr _ (by decide)]
  obtain ⟨s₅, e₅, A₅, B₅, C₅, D₅, v25₅, x16₅, x17₅, v27₅, fl₅, m₅, f₅⟩ := finalInit_ok s₄ (xOf s) hxl rows₄
    (by rw [f₄.v _ (by decide), f₃.v _ (by decide)]; exact ld.v25)
    (by rw [f₄.v _ (by decide), f₃.v _ (by decide)]; exact ld.v27) V₄ E₄
    (by rw [x4₄]; have := h.adLen; omega)
  have F₅ : Frame s₂ s₅ pathV headG := F₄.trans (f₅.mono (by decide) (by decide))
  have g₅ : ∀ r, r ∉ headG → r ∉ ([.x8, .x9, .x10, .x11, .x15] : List Reg) → s₅.vg.gpr r = s.vg.gpr r :=
    fun r h1 h2 => (F₅.gpr r h1).trans (ld.gpr r h2)
  have k15 : s₅.vg.gpr .x15 = 1#64 := (F₅.gpr _ (by decide)).trans ld.x15
  have m₅' : s₅.vg.mem = mbOf s := m₅.trans (m₄.trans (m₃.trans ld.mem))
  obtain ⟨s₆, s₇, e₆, e₇, d⟩ := ad_start s s₅ h m₅' k15 x16₅ x17₅
    (by rw [f₅.gpr _ (by decide), f₄.gpr _ (by decide), f₃.gpr _ (by decide)]; exact ld.gpr _ (by decide))
    (by rw [f₅.gpr _ (by decide)]; exact x4₄)
    (by rw [F₅.gpr _ (by decide)]; exact ld.x8) (by rw [F₅.gpr _ (by decide)]; exact ld.x9)
    (by rw [F₅.gpr _ (by decide)]; exact ld.x10) (by rw [x4₄] at fl₅; exact fl₅) (F₅.rd.trans rd₂)
    (F₅.wr.trans wr₂)
  have F₇ : Frame s₂ s₇ pathV pathG := (F₅.mono (by decide) (by decide)).trans (d.frame.mono (by decide) (by decide))
  have g₇ : ∀ r, r ∉ pathG → r ∉ ([.x8, .x9, .x10, .x11, .x15] : List Reg) → s₇.vg.gpr r = s.vg.gpr r :=
    fun r h1 h2 => (F₇.gpr r h1).trans (ld.gpr r h2)
  have k16 : s₇.vg.gpr .x16 = r0Of s := (d.frame.gpr _ (by decide)).trans x16₅
  have k17 : s₇.vg.gpr .x17 = r1Of s := (d.frame.gpr _ (by decide)).trans x17₅
  have x5₇ : s₇.vg.gpr .x5 = s.vg.gpr .x5 := by
    rw [d.frame.gpr _ (by decide), f₅.gpr _ (by decide), f₄.gpr _ (by decide), x5₃, x5₂]
  have ok₇ := tc_ok s s₇ h ((d.frame.gpr _ (by decide)).trans k15) k16 k17 (F₇.wr.trans wr₂)
  -- the main loop's context
  let l : LCtx := ⟨tcOf s, xOf s, nOf s, s.vg.syms constsName, s.vg.gpr .x5⟩
  have lok : l.Ok s₇ :=
    { tc := ok₇
      hx := hxl
      ks := rfl
      N := by show (s.vg.gpr .x2).toNat + 320 ≤ 64 * nOf s; unfold nOf; omega
      consts := h.consts'
      data := rfl
      dK := fun k hk => Region.Disjoint.far (h.buf (constsR s) (by simp)) k hk (by norm_num [constsR])
      dA := fun k hk => Region.Disjoint.far (h.buf (dataR s) (by simp)) k hk (by norm_num [dataR])
      hr := headRegions_of _ _ _ (by rw [F₇.rd, F₇.wr, rd₂, wr₂]; exact hK) (by rw [F₇.rd, F₇.wr, rd₂, wr₂]; exact hA)
      syms := congrFun (F₇.syms.trans sy₂) constsName }
  have sp : SP l s₇ s₇ :=
    { x0 := g₇ _ (by decide) (by decide)
      x1 := by rw [g₇ _ (by decide) (by decide), h.x1]; rfl
      x2 := by rw [g₇ _ (by decide) (by decide)]; show _ = BitVec.ofNat 64 (s.vg.gpr .x2).toNat; simp
      x5 := x5₇
      hashed := hashed0 s s₅ s₇ _ d
      mem := d.mem
      ks := fun i hi => by
        interval_cases i
        · exact A₅.frame d.frame (by decide) (by decide) (by decide) (by decide)
        · exact B₅.frame d.frame (by decide) (by decide) (by decide) (by decide)
        · exact C₅.frame d.frame (by decide) (by decide) (by decide) (by decide)
        · exact D₅.frame d.frame (by decide) (by decide) (by decide) (by decide)
      rows := (rows₄.frame f₅ (by decide) (by decide) (by decide) (by decide)).frame d.frame (by decide)
        (by decide) (by decide) (by decide)
      v25 := by rw [d.frame.v _ (by decide), v25₅]; rfl
      v26 := by rw [F₇.v _ (by decide)]; exact ld.v26
      keys := ok₇.keys0
      frame := Frame.refl _ _ _ }
  obtain ⟨t₈, s₈, e₈, j, inv₈, kk₈, x5₈, f₈⟩ := sealMain_ok l s₇ lok s₇ sp
  refine ⟨_, s₈, Exec.seq (Exec.block e₃) (Exec.seq e₄ (Exec.seq (Exec.block e₅) (Exec.seq e₆
      (Exec.seq e₇ e₈)))),
    ⟨ok₇.move kk₈ f₈.wr, ?_, ?_, x5₈, fun r hr => ?_, f₈.sp.trans (F₇.sp.trans ld.sp),
    f₈.others.trans (F₇.others.trans ld.others), f₈.x29.trans (F₇.x29.trans ld.x29)⟩, j, inv₈⟩
  · rw [f₈.v _ (by decide), d.frame.v _ (by decide)]; exact v27₅
  · rw [f₈.v _ (by decide), F₇.v _ (by decide)]; exact ld.v31
  · rw [f₈.gpr r (by revert r hr; decide)]
    exact g₇ r (by revert r hr; decide) (by revert r hr; decide)

/-! ## The routine -/

theorem sealNamed_eq :
    sealNamed = seqs [.block (saveD ++ loadAll), .ite (.flags .le) sealShort sealLong, sealTail] := rfl

theorem seal_ok (s : S) (h : Pre s) : ∃ t s', Exec I sealProg s t s' ∧ SealPost s s' := by
  obtain ⟨t₁, s₂, e₁, ld⟩ := prologue_ok s h
  have hle : I.eval (.flags .le) s₂ = some (decide ((s.vg.gpr .x2).toNat ≤ 128)) := by
    show some (CondCode.holds s₂.vg .le) = _
    rw [ld.flags.le]
  have hT : ∃ t s0, Exec I (.ite (.flags .le) sealShort sealLong) s₂ t s0 ∧ Ready s s0 ∧
      ∃ j, SInv (tcOf s) s0 j s0 := by
    by_cases hc : (s.vg.gpr .x2).toNat ≤ 128
    · obtain ⟨t, s0, e, r⟩ := short_ok s s₂ h ld hc
      exact ⟨_, s0, Exec.iteT (by rw [hle, decide_eq_true hc]) e, r⟩
    · obtain ⟨t, s0, e, r⟩ := long_ok s s₂ h ld
      exact ⟨_, s0, Exec.iteF (by rw [hle, decide_eq_false hc]) e, r⟩
  obtain ⟨t₂, s0, e₂, r, j, inv⟩ := hT
  obtain ⟨t₃, s', e₃, post⟩ := seal_tail s s0 h r j inv
  rw [sealProg_eq, sealNamed_eq]
  exact ⟨_, s', Exec.seq e₁ (Exec.seq e₂ e₃), post⟩

/-! ## The precondition holds of some state -/

/-- Memory holding the constants at `k`, and zeros elsewhere. -/
def constsMem (k : Addr) : Mem := fun a =>
  if (a - k).toNat < 64 then (consts.flatMap BitVec.toLEBytes)[(a - k).toNat]! else 0

theorem constsAt_constsMem (k : Addr) : ConstsAt (constsMem k) k := by
  unfold ConstsAt
  have hc : (consts.flatMap BitVec.toLEBytes).length = 64 := by rw [vg.length_flatMap_toLEBytes]; rfl
  apply List.ext_getElem (by rw [bytesAt_length, hc])
  intro i h1 h2
  rw [bytesAt_length] at h1
  simp only [bytesAt, List.getElem_map, List.getElem_range, constsMem, add_sub_left, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [h1, ↓reduceIte]
  exact getElem!_lt' _ _ h2

/-- A state the precondition holds of: a one-byte message at 256, a one-byte
AAD at 384, the data block at 512, the constants at 1024, and the stack
pointer at 4096. -/
def sealWitness : S where
  vg := { gpr := fun r => if r = .x0 ∨ r = .x1 then 256 else if r = .x3 then 384 else if r = .x5 then 512
            else if r = .x2 ∨ r = .x4 then 1 else 0,
          sp := 4096, mem := constsMem 1024, rd := [⟨384, 1⟩, ⟨1024, 64⟩],
          wr := [⟨256, 1⟩, ⟨512, 48⟩, ⟨4032, 64⟩], syms := fun _ => 1024 }
  x29 := 0

theorem sealPre_witness : Pre sealWitness := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, rfl, rfl, ?_, ?_, constsAt_constsMem _⟩
  · intro r hr a h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp only [bufR, adR, dataR, constsR, frameR, sealWitness, Region.Contains] at h₁ h₂ <;>
      simp at h₁ h₂ <;> bv_omega
  · intro r hr a h₁ h₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      simp only [bufR, dataR, constsR, sealWitness, Region.Contains] at h₁ h₂ <;>
      simp at h₁ h₂ <;> bv_omega

theorem seal_constant_time' : ConstantTime Rind.AArch64.isa Pre Pub sealProg :=
  fun s₁ s₂ t₁ t₂ s₁' s₂' _ _ hp e₁ e₂ => seal_constant_time s₁ s₂ t₁ t₂ s₁' s₂' trivial trivial hp e₁ e₂

/-- The routine computes RFC 8439's seal of the message in place, keeping
what AAPCS64 and its contract require; its trace depends only on its
arguments, the stack pointer, and the constants' address; and some state
meets its precondition. -/
theorem seal_correct :
    (∀ s, Pre s → ∃ t s', Exec Rind.AArch64.isa sealProg s t s' ∧ SealPost s s') ∧
      ConstantTime Rind.AArch64.isa Pre Pub sealProg ∧ ∃ s, Pre s :=
  ⟨seal_ok, seal_constant_time', _, sealPre_witness⟩

end rind.aarch64.chacha20poly1305asm

/-- info: 'rind.aarch64.chacha20poly1305asm.seal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.chacha20poly1305asm.seal_correct
