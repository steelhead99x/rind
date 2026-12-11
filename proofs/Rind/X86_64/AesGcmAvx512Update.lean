module
public import Rind.X86_64.AesGcmAvx512Main
public import Rind.X86_64.AesGcmAvx2Update
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512
open Rind.X86_64.AesGcmAvx512
open rind.vale rind.simd
open rind.x86_64.aesgcmavx2asm (roundAddr inRegions_sub inRegions_wr Apart off_disjoint inRegions_push
  inRegions_push_rd frame_lose lastAddr roundAddr_zero ctrOf InBuf readW_writeW_apart)

/-!
# The AVX-512 update kernels

From the call, the entry block saves `r12` and loads the accumulator, the
counter lanes, and the outer round keys; the bulk phase ciphers and hashes
every whole 256 bytes, the remainder the rest, the last block zero-padded
for GHASH; and the epilogue stores the accumulator and restores `r12`. The
buffer's bytes end as their GCTR output from the counter block at `r8`, and
the accumulator after it as GHASH over the buffer's blocks from its old
value.
-/

namespace rind.x86_64.aesgcmavx512asm

/-! ## Joining the bulk phase and the remainder -/

/-- GCTR changes only the buffer. -/
theorem cipherMem_frame (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat) (M : Mem)
    (buf : Addr) (len : Nat) : InBuf M buf len (cipherMem alg kw icb j M buf len) := by
  intro x hx
  have h := hx _ (List.mem_singleton_self _)
  simp only [Region.Contains] at h
  simp only [cipherMem]
  rw [ite_eq_right (show ¬ (x - buf).toNat < len by omega)]

/-- The bulk phase's whole vectors and the remainder's GCTR output after
them are GCTR over the whole buffer. -/
theorem cipherMem_bulk (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem) (buf : Addr)
    (len T : Nat) (hT : 256 * T ≤ len) (hl : len < 2 ^ 64) :
    cipherMem alg kw icb (16 * T) (writeVectors mem₀ buf (fullOut alg kw icb 0 mem₀ buf) (4 * T))
      (buf + BitVec.ofNat 64 (256 * T)) (len - 256 * T) = cipherMem alg kw icb 0 mem₀ buf len := by
  funext x
  obtain ⟨o, ho, hx⟩ : ∃ o, o < 2 ^ 64 ∧ x = buf + BitVec.ofNat 64 o :=
    ⟨(x - buf).toNat, BitVec.isLt _, by bv_omega⟩
  subst hx
  have hW : writeVectors mem₀ buf (fullOut alg kw icb 0 mem₀ buf) (4 * T) (buf + BitVec.ofNat 64 o) =
      if o < 64 * (4 * T) then (fullOut alg kw icb 0 mem₀ buf (o / 64)).extractLsb' (8 * (o % 64)) 8
      else mem₀ (buf + BitVec.ofNat 64 o) := by
    rw [writeVectors_apply _ _ _ _ (by omega), VG.Mem.sub_ofNat_toNat _ ho]
  simp only [cipherMem, VG.Mem.sub_ofNat_toNat _ ho]
  by_cases h₁ : o < 256 * T
  · have hd : ¬ (buf + BitVec.ofNat 64 o - (buf + BitVec.ofNat 64 (256 * T))).toNat < len - 256 * T := by
      bv_omega
    rw [ite_eq_right hd, hW, ite_eq_left (by omega), ite_eq_left (by omega), fullOut,
      extract_ofLanes128 _ _ (by omega), byte_xor, byte_lane128 _ _ _ (by omega), extract_readW _ _ _ _ (by omega),
      addr_add, BitVec.xor_comm, show 64 * (o / 64) + (16 * (o % 64 / 16) + o % 64 % 16) = o by omega,
      show 0 + 4 * (o / 64) + o % 64 / 16 = 0 + o / 16 by omega, show o % 64 % 16 = o % 16 by omega]
  by_cases h₂ : o < len
  · have hd : (buf + BitVec.ofNat 64 o - (buf + BitVec.ofNat 64 (256 * T))).toNat = o - 256 * T := by bv_omega
    rw [hd, ite_eq_left (by omega), ite_eq_left h₂, hW, ite_eq_right (by omega),
      show 16 * T + (o - 256 * T) / 16 = 0 + o / 16 by omega, show (o - 256 * T) % 16 = o % 16 by omega]
  · have hd : ¬ (buf + BitVec.ofNat 64 o - (buf + BitVec.ofNat 64 (256 * T))).toNat < len - 256 * T := by
      bv_omega
    rw [ite_eq_right hd, ite_eq_right h₂, hW, ite_eq_right (by omega)]

/-- What GHASH reads past the bulk phase's vectors is what it reads of the whole buffer. -/
theorem ctMem_bulk (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem)
    (buf : Addr) (len T : Nat) (hT : 256 * T ≤ len) (hl : len < 2 ^ 64) (y : Nat) (hy : 256 * T ≤ y)
    (hy' : y < 2 ^ 64) :
    ctMem ENC alg kw icb (16 * T) (writeVectors mem₀ buf (fullOut alg kw icb 0 mem₀ buf) (4 * T))
      (buf + BitVec.ofNat 64 (256 * T)) (len - 256 * T) (buf + BitVec.ofNat 64 y) =
      ctMem ENC alg kw icb 0 mem₀ buf len (buf + BitVec.ofNat 64 y) := by
  cases ENC
  · simp only [ctMem, Bool.false_eq_true, ite_false]
    rw [writeVectors_apply _ _ _ _ (by omega), VG.Mem.sub_ofNat_toNat _ hy', ite_eq_right (by omega)]
  · simp only [ctMem, ite_true, cipherMem_bulk alg kw icb mem₀ buf len T hT hl]

/-- The remainder's zero-padded blocks are the whole buffer's after the bulk phase's. -/
theorem padBlock_bulk (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem)
    (buf : Addr) (len T : Nat) (hT : 256 * T ≤ len) (hl : len + 16 ≤ 2 ^ 64) (k : Nat)
    (hk : 16 * k < len - 256 * T) :
    padBlock (ctMem ENC alg kw icb (16 * T) (writeVectors mem₀ buf (fullOut alg kw icb 0 mem₀ buf) (4 * T))
        (buf + BitVec.ofNat 64 (256 * T)) (len - 256 * T)) (buf + BitVec.ofNat 64 (256 * T)) (len - 256 * T) k =
      padBlock (ctMem ENC alg kw icb 0 mem₀ buf len) buf len (16 * T + k) := by
  apply eq_of_byte_eq
  intro b hb
  rw [byte_padBlock _ _ _ _ _ hb (by omega), byte_padBlock _ _ _ _ _ hb (by omega), addr_add,
    show 256 * T + (16 * k + b) = 16 * (16 * T + k) + b by ring]
  by_cases hc : 16 * (16 * T + k) + b < len
  · rw [ite_eq_left (show 16 * k + b < len - 256 * T by omega), ite_eq_left hc,
      ctMem_bulk ENC alg kw icb mem₀ buf len T hT (by omega) _ (by omega) (by omega)]
  · rw [ite_eq_right (show ¬ 16 * k + b < len - 256 * T by omega), ite_eq_right hc]

theorem byte_inBlk (mem₀ : Mem) (buf : Addr) (n b : Nat) (hb : b < 16) :
    rind.vale.byte (inBlk mem₀ buf n) b = mem₀ (buf + BitVec.ofNat 64 (16 * n + b)) := by
  rw [inBlk, byte_lane128 _ _ _ hb, extract_readW _ _ _ _ (by omega), addr_add,
    show 64 * (n / 4) + (16 * (n % 4) + b) = 16 * n + b by omega]

/-- A whole block GHASH absorbs in the bulk phase is the buffer's zero-padded block. -/
theorem hashBlk_pad (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (mem₀ : Mem)
    (buf : Addr) (len n : Nat) (hn : 16 * n + 16 ≤ len) (hl : len < 2 ^ 64) :
    hashBlk ENC alg kw icb mem₀ buf n =
      reverseBytesQuad32 (padBlock (ctMem ENC alg kw icb 0 mem₀ buf len) buf len n) := by
  rw [hashBlk]
  refine congrArg reverseBytesQuad32 (eq_of_byte_eq fun b hb => ?_)
  rw [byte_padBlock _ _ _ _ _ hb (by omega), ite_eq_left (show 16 * n + b < len by omega)]
  cases ENC
  · simp only [ctMem, Bool.false_eq_true, ite_false]
    exact byte_inBlk _ _ _ _ hb
  · show rind.vale.byte (outBlk alg kw icb mem₀ buf n) b =
      cipherMem alg kw icb 0 mem₀ buf len (buf + BitVec.ofNat 64 (16 * n + b))
    simp only [cipherMem]
    rw [outBlk, byte_xor, byte_inBlk _ _ _ _ hb, VG.Mem.sub_ofNat_toNat _ (show 16 * n + b < 2 ^ 64 by omega),
      ite_eq_left (show 16 * n + b < len by omega), BitVec.xor_comm, show 0 + (16 * n + b) / 16 = n by omega,
      show (16 * n + b) % 16 = b by omega]

/-- GHASH over the bulk phase's blocks and then the remainder's is GHASH
over the whole buffer's blocks, the last zero-padded. -/
theorem ghash_bulk (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb h c : Quad32) (mem₀ : Mem)
    (buf : Addr) (len T : Nat) (hT : 256 * T ≤ len) (hl : len + 16 ≤ 2 ^ 64) :
    ghashPoly (toPoly h)
        (ghashPoly (toPoly h) (toPoly c)
          ((List.range (16 * T)).map fun n => toPoly (hashBlk ENC alg kw icb mem₀ buf n)))
        ((List.range ((len - 256 * T + 15) / 16)).map fun k =>
          toPoly (reverseBytesQuad32 (padBlock (ctMem ENC alg kw icb (16 * T)
            (writeVectors mem₀ buf (fullOut alg kw icb 0 mem₀ buf) (4 * T)) (buf + BitVec.ofNat 64 (256 * T))
            (len - 256 * T)) (buf + BitVec.ofNat 64 (256 * T)) (len - 256 * T) k))) =
      ghashPoly (toPoly h) (toPoly c) ((List.range ((len + 15) / 16)).map fun k =>
        toPoly (reverseBytesQuad32 (padBlock (ctMem ENC alg kw icb 0 mem₀ buf len) buf len k))) := by
  rw [← ghashPoly_append, show (len + 15) / 16 = 16 * T + (len - 256 * T + 15) / 16 by omega, List.range_add,
    List.map_append, List.map_map]
  refine congrArg (ghashPoly _ _) (congrArg₂ (· ++ ·) (List.map_congr_left fun n hn => ?_)
    (List.map_congr_left fun k hk => ?_))
  · rw [List.mem_range] at hn
    rw [hashBlk_pad ENC alg kw icb mem₀ buf len n (by omega) (by omega)]
  · rw [List.mem_range] at hk
    simp only [Function.comp_apply]
    rw [padBlock_bulk ENC alg kw icb mem₀ buf len T hT hl k (by omega)]

/-- Below the buffer's length the remainder starts after the bulk phase's
whole batches, with what the entry block and the bulk phase leave. -/
theorem rest_in (ENC : Bool) {s₀ s : S} {buf base : Addr} {len : Nat} {alg : Algorithm} {kw : List (BitVec 32)}
    {icb h : Quad32} (E : Entry s₀ buf len base alg kw icb h) (B : Bulk ENC s₀ buf len alg kw icb h s) :
    RestIn s (buf + BitVec.ofNat 64 (256 * (len / 256))) (len - 256 * (len / 256)) base alg kw icb
      (16 * (len / 256)) h := by
  have hlen := E.len_lt
  have mread (o w : Nat) (ho : len ≤ o) (hw : 0 < w / 8) (hb : o + w / 8 ≤ 2 ^ 64) :
      s.vg.mem.readW (buf + BitVec.ofNat 64 o) w = s₀.vg.mem.readW (buf + BitVec.ofNat 64 o) w := by
    rw [B.mem, readW_writeVectors _ _ _ _ _ _ (by omega) hw hb]
  have g9 : s.vg.gpr .r9 = s₀.vg.gpr .r9 := B.gpr _ (by decide)
  obtain ⟨o9, h9, hl9, hb9⟩ := E.tableOff
  exact
    { small := by omega
      rdi := B.rdi
      rsi := B.rsi
      rdx := B.rdx
      rcx := by rw [B.gpr _ (by decide)]; exact E.rcx
      r11 := by rw [B.gpr _ (by decide)]; exact E.r11
      keyRegion := fun k h₁ h₂ => by rw [B.rd, B.wr]; exact E.keyRegion k h₁ h₂
      keyAt := fun k h₁ h₂ => by
        obtain ⟨o, ho, hl, hb⟩ := E.keyOff k h₁ h₂
        rw [ho, mread o 128 hl (by decide) hb, ← ho]
        exact E.keyAt k h₁ h₂
      keyOff := fun k h₁ h₂ => by
        obtain ⟨o, ho, hl, hb⟩ := E.keyOff k h₁ h₂
        exact ⟨o - 256 * (len / 256), by
          rw [ho, addr_add, show 256 * (len / 256) + (o - 256 * (len / 256)) = o by omega], by omega, by omega⟩
      region := by rw [B.wr]; exact inRegions_sub E.region (by omega)
      table := by rw [B.rd, B.wr, g9]; exact E.table
      tableOff := ⟨o9 - 256 * (len / 256), by
        rw [g9, h9, addr_add, show 256 * (len / 256) + (o9 - 256 * (len / 256)) = o9 by omega], by omega, by omega⟩
      powers := fun b hb => by
        rw [g9, h9, addr_add, mread _ 128 (by omega) (by decide) (by omega), ← addr_add, ← h9]
        exact E.powers b hb
      mask := fun i hi => by rw [B.consts r8 (by decide) i]; exact E.mask i hi
      poly := fun i hi => by rw [B.consts r31 (by decide) i]; exact E.poly i hi
      inc := fun i hi => by rw [B.consts _ (by decide) i]; exact E.inc i hi
      key0 := fun i hi => by rw [B.consts _ (by decide) i]; exact E.key0 i hi
      keyN := fun i hi => by rw [B.consts r14 (by decide) i]; exact E.keyN i hi
      ctr := B.ctr
      acc := B.acc₁ }

/-! ## The call -/

/-- What the AVX-512 update kernels need at the call: the `len` bytes at
`buf`; the key's length in bytes in `rsi`; the key schedule at `rcx`; the
counter block at `r8` and the accumulator after it; the table at `r9` with
the sixteen powers of `h`; and the stack. The key schedule's inner rounds,
the table, the accumulator, and the stack slot lie past the buffer, and the
slot apart from all the kernel reads. -/
structure Call (s : S) (buf : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32)) (h : Quad32)
    (n : Nat) (tail : List Region) : Prop where
  rdi : s.vg.gpr .rdi = buf
  rsi : s.vg.gpr .rsi = BitVec.ofNat 64 (4 * nk alg)
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 len
  stack : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: tail
  sp : 8 ≤ (s.vg.gpr .rsp).toNat
  lo : s.lo.toNat ≤ (s.vg.gpr .rsp - 8).toNat
  region : InRegions s.vg.wr buf len
  keyRegion : ∀ k ≤ nr alg, InRegions (s.vg.rd ++ s.vg.wr) (roundAddr (s.vg.gpr .rcx) k) 16
  keyAt : ∀ k ≤ nr alg, s.vg.mem.readW (roundAddr (s.vg.gpr .rcx) k) 128 = (keyToRoundKeys alg kw)[k]!
  ctrRegion : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) 16
  xiRegion : InRegions s.vg.wr (s.vg.gpr .r8 + 16) 16
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r9) 256
  powers : ∀ b < 16, s.vg.mem.readW (s.vg.gpr .r9 + BitVec.ofNat 64 (16 * b)) 128 = pz h (16 - b)
  keyOff : ∀ k, 1 ≤ k → k < nr alg →
    ∃ o, roundAddr (s.vg.gpr .rcx) k = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 16 ≤ 2 ^ 64
  tableOff : ∃ o, s.vg.gpr .r9 = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 256 ≤ 2 ^ 64
  xiOff : ∃ o, s.vg.gpr .r8 + 16 = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 16 ≤ 2 ^ 64
  slotOff : ∃ o, s.vg.gpr .rsp - 8 = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 8 ≤ 2 ^ 64
  slotKey : ∀ k ≤ nr alg, Apart (s.vg.gpr .rsp - 8) 8 (roundAddr (s.vg.gpr .rcx) k) 16
  slotTable : Apart (s.vg.gpr .rsp - 8) 8 (s.vg.gpr .r9) 256
  slotCtr : Apart (s.vg.gpr .rsp - 8) 8 (s.vg.gpr .r8) 32

theorem Call.len_lt {s : S} {buf : Addr} {len : Nat} {alg : Algorithm} {kw : List (BitVec 32)} {h : Quad32}
    {n : Nat} {tail : List Region} (C : Call s buf len alg kw h n tail) : len + 256 ≤ 2 ^ 64 := by
  obtain ⟨o, -, hl, hb⟩ := C.tableOff
  omega

set_option maxHeartbeats 800000 in
/-- The entry block, from the call, leaves what the bulk phase needs. -/
theorem entry (s : S) {buf : Addr} {len : Nat} {alg : Algorithm} {kw : List (BitVec 32)} {h : Quad32} {n : Nat}
    {tail : List Region} (C : Call s buf len alg kw h n tail) :
    ∃ s₁ t, execBlock I EncUpdate.begin s = some (s₁, t) ∧
      Entry s₁ buf len (s.vg.gpr .rcx) alg kw (ctrOf s) h ∧
      s₁.vg.gpr .rsp = s.vg.gpr .rsp - 8 ∧ s₁.vg.gpr .r12 = s.vg.gpr .r8 + 16 ∧
      (∀ r, r ∉ [Reg.rsp, .r12, .r10, .rsi, .r11] → s₁.vg.gpr r = s.vg.gpr r) ∧
      s₁.vg.wr = ⟨s.vg.gpr .rsp - 8, n + 8⟩ :: tail ∧ s₁.vg.rd = s.vg.rd ∧ s₁.lo = s.lo ∧
      s₁.vg.mxcsr = s.vg.mxcsr ∧ s₁.vg.mem = s.vg.mem.writeW (s.vg.gpr .rsp - 8) (s.vg.gpr .r12) ∧
      s₁.vg.vz r10 0 = reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8 + 16) 128) := by
  have hlen := C.len_lt
  obtain ⟨a, xa, asp, ag, awr, ard, alo, amx, amem, -⟩ := vaes_update.save_r12 s n tail C.stack C.sp C.lo
  have regs (x : Addr) (c : Nat) (hx : InRegions (s.vg.rd ++ s.vg.wr) x c) :
      InRegions (a.vg.rd ++ a.vg.wr) x c := by
    rw [ard, awr]
    rw [C.stack] at hx
    exact inRegions_push_rd hx
  have mread (x : Addr) (w : Nat) (hx : Apart (s.vg.gpr .rsp - 8) 8 x (w / 8)) :
      a.vg.mem.readW x w = s.vg.mem.readW x w := by
    rw [amem]
    exact readW_writeW_disj _ _ _ _ _ hx
  have a8 : a.vg.gpr .r8 = s.vg.gpr .r8 := ag .r8 (by decide)
  have acx : a.vg.gpr .rcx = s.vg.gpr .rcx := ag .rcx (by decide)
  have asi : a.vg.gpr .rsi = s.vg.gpr .rsi := ag .rsi (by decide)
  have adx : a.vg.gpr .rdx = s.vg.gpr .rdx := ag .rdx (by decide)
  have last : a.vg.gpr .rcx + a.vg.gpr .rsi * 4 + 96 = roundAddr (s.vg.gpr .rcx) (nr alg) := by
    rw [acx, asi, C.rsi, lastAddr]
  have k0 := C.keyAt 0 (Nat.zero_le _)
  have r0 := C.keyRegion 0 (Nat.zero_le _)
  have sk0 := C.slotKey 0 (Nat.zero_le _)
  rw [roundAddr_zero] at k0 r0 sk0
  obtain ⟨b, tb, xb, bm, brd, bwr, bmx, blo, b12, b10, bsi, b11, bg, bx, bx', bl, bcf, -⟩ :=
    setup true a (by rw [a8]; exact regs _ _ (inRegions_wr C.xiRegion)) (by rw [a8]; exact regs _ _ C.ctrRegion)
      (by rw [acx]; exact regs _ _ r0) (by rw [last]; exact regs _ _ (C.keyRegion _ le_rfl))
  have g (r : Reg) (hr : r ∉ [Reg.rsp, .r12, .r10, .rsi, .r11]) : b.vg.gpr r = s.vg.gpr r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [bg r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2, ag r hr.1]
  have b9 : b.vg.gpr .r9 = s.vg.gpr .r9 := g .r9 (by decide)
  have exec : execBlock I EncUpdate.begin s = some (b, [.addr (s.vg.gpr .rsp - 8)] ++ tb) := by
    rw [show EncUpdate.begin = [.push .r12] ++ EncUpdate.begin.drop 1 from rfl]
    exact execBlock_app xa xb
  refine ⟨b, _, exec,
    { len_lt := by omega
      rdi := by rw [g .rdi (by decide), C.rdi]
      rsi := by rw [bsi, ag .rdi (by decide), C.rdi]
      rdx := by rw [g .rdx (by decide), C.rdx]
      rcx := g .rcx (by decide)
      keyLen := by rw [b10, asi, C.rsi]
      r11 := by rw [b11, last]
      keyRegion := fun k h₁ h₂ => by rw [brd, bwr]; exact regs _ _ (C.keyRegion k (by omega))
      keyOff := C.keyOff
      keyAt := fun k h₁ h₂ => by
        rw [bm, mread _ _ (C.slotKey k (by omega))]
        exact C.keyAt k (by omega)
      region := by
        rw [bwr, awr]
        have hr := C.region
        rw [C.stack] at hr
        exact inRegions_push hr
      table := by rw [brd, bwr, b9]; exact regs _ _ C.table
      tableOff := by rw [b9]; exact C.tableOff
      powers := fun j hj => by
        rw [b9, bm, mread _ _ (C.slotTable.sub (16 * j) 16 (by decide) (by omega))]
        exact C.powers j hj
      mask := fun i hi => (bl i hi).1
      poly := fun i hi => (bl i hi).2.1
      inc := fun i hi => (bl i hi).2.2.1
      key0 := fun i hi => by
        refine (bl i hi).2.2.2.2.1.trans ?_
        rw [acx, mread _ _ sk0, k0]
      keyN := fun i hi => by
        refine (bl i hi).2.2.2.2.2.trans ?_
        rw [last, mread _ _ (C.slotKey _ le_rfl)]
        exact C.keyAt _ le_rfl
      ctr := fun i hi => by
        refine (bl i hi).2.2.2.1.trans ?_
        rw [a8, mread _ _ (C.slotCtr.shrink 16 (by decide))]
        rfl
      acc := bx'
      below := by
        change b.vg.cf = _
        rw [bcf, adx, C.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] },
    by rw [bg .rsp (by decide) (by decide) (by decide) (by decide), asp],
    by rw [b12, a8], g, by rw [bwr, awr], by rw [brd, ard], by rw [blo, alo], by rw [bmx, amx],
    by rw [bm, amem], by
      refine bx.trans ?_
      rw [a8, mread _ _ (C.slotCtr.sub 16 16 (by decide) (by decide))]⟩

/-! ## The whole kernels -/

/-- What either AVX-512 update kernel leaves, from the call state `s`: each
of the buffer's bytes XORed with GCTR's keystream from the counter block at
`r8`; the accumulator after it holding GHASH over the buffer's blocks, the
last zero-padded, from its old value; the rest of memory but the stack slot
unchanged; and the registers other than the pointers, lengths, and scratch,
the regions, and the stack bound kept. -/
structure Updated (ENC : Bool) (s : S) (buf : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (h : Quad32) (out : S) : Prop where
  gpr : ∀ r, r ∉ [Reg.rdi, .rsi, .rdx, .r8, .rax, .r10, .r11] → out.vg.gpr r = s.vg.gpr r
  rd : out.vg.rd = s.vg.rd
  wr : out.vg.wr = s.vg.wr
  lo : out.lo = s.lo
  mxcsr : out.vg.mxcsr = s.vg.mxcsr
  bytes : ∀ k < len, out.vg.mem (buf + BitVec.ofNat 64 k) = s.vg.mem (buf + BitVec.ofNat 64 k) ^^^
    rind.vale.byte (aesEncrypt alg kw (reverseBytesQuad32 (inc32 (ctrOf s) (k / 16)))) (k % 16)
  acc : toPoly (reverseBytesQuad32 (out.vg.mem.readW (s.vg.gpr .r8 + 16) 128)) =
    ghashPoly (toPoly h) (toPoly (reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8 + 16) 128)))
      ((List.range ((len + 15) / 16)).map fun k =>
        toPoly (reverseBytesQuad32 (padBlock (ctMem ENC alg kw (ctrOf s) 0 s.vg.mem buf len) buf len k)))
  frame : VG.Frame [⟨buf, len⟩, ⟨s.vg.gpr .r8 + 16, 16⟩, ⟨s.vg.gpr .rsp - 8, 8⟩] s.vg.mem out.vg.mem

theorem shape (ENC : Bool) :
    (if ENC then encUpdate else decUpdate) =
      seqs [.block EncUpdate.begin, if ENC then encBulk else decBulk,
        .seq (.block EncUpdate.cryptLoop4xDone) (.seq (restBody ENC) (.block EncUpdate.store))] := by
  cases ENC <;> rfl

theorem store_eq (ENC : Bool) : vaes_update.storeBlock true ENC = EncUpdate.store := by
  cases ENC <;> rfl

theorem bulk (ENC : Bool) (s : S) {buf base : Addr} {len : Nat} {alg : Algorithm} {kw : List (BitVec 32)}
    {icb h : Quad32} (E : Entry s buf len base alg kw icb h) :
    ∃ out tr, Exec I (if ENC then encBulk else decBulk) s tr out ∧ Bulk ENC s buf len alg kw icb h out := by
  cases ENC
  · exact dec_bulk s E
  · exact enc_bulk s E

/-- GHASH's zero-padded blocks read only the buffer. -/
theorem padBlock_congr (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat)
    {M M' : Mem} (buf : Addr) (len k : Nat) (hM : ∀ x, (x - buf).toNat < len → M x = M' x) :
    padBlock (ctMem ENC alg kw icb j M buf len) buf len k = padBlock (ctMem ENC alg kw icb j M' buf len) buf len k := by
  unfold padBlock
  congr 1
  funext x
  by_cases hx : (x - buf).toNat < len
  · rw [ite_eq_left hx, ite_eq_left hx]
    cases ENC
    · exact hM x hx
    · simp only [ctMem, ite_true, cipherMem, ite_eq_left hx, hM x hx]
  · rw [ite_eq_right hx, ite_eq_right hx]

set_option maxHeartbeats 1600000 in
/-- Either AVX-512 update kernel ciphers the buffer in place from the
counter block at `r8` and hashes it into the accumulator after it. -/
theorem update (ENC : Bool) (s : S) (buf : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (h : Quad32) (n : Nat) (tail : List Region) (C : Call s buf len alg kw h n tail) :
    ∃ tr out, Exec I (if ENC then encUpdate else decUpdate) s tr out ∧ Updated ENC s buf len alg kw h out := by
  have hlen := C.len_lt
  obtain ⟨s₁, t₁, x₁, E, sp₁, r12₁, g₁, wr₁, rd₁, lo₁, mx₁, m₁, a₁⟩ := entry s C
  obtain ⟨s₂, t₂, x₂, B⟩ := bulk ENC s₁ E
  obtain ⟨s₃, t₃, x₃, g₃, rd₃, wr₃, mx₃, lo₃, mask₃, mem₃, acc₃⟩ := rest ENC s₂ _ _ _ alg kw _ _ h (rest_in ENC E B)
  obtain ⟨oslot, hslot, hsl, hsb⟩ := C.slotOff
  obtain ⟨oxi, hxi, hxl, hxb⟩ := C.xiOff
  have keep₃ (r : Reg) (hr : r ∉ [Reg.rdi, .rsi, .rdx, .r8, .rax]) : s₃.vg.gpr r = s₁.vg.gpr r := by
    rw [g₃ r hr, B.gpr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)]
  have sp₃ : s₃.vg.gpr .rsp = s.vg.gpr .rsp - 8 := by rw [keep₃ .rsp (by decide), sp₁]
  have r12₃ : s₃.vg.gpr .r12 = s.vg.gpr .r8 + 16 := by rw [keep₃ .r12 (by decide), r12₁]
  have wr₃' : s₃.vg.wr = ⟨s₃.vg.gpr .rsp, n + 8⟩ :: tail := by rw [wr₃, B.wr, wr₁, sp₃]
  have xiApart : Apart (s.vg.gpr .rsp - 8) 8 (s.vg.gpr .r8 + 16) 16 :=
    C.slotCtr.sub 16 16 (by decide) (by decide)
  have M3 : s₃.vg.mem = cipherMem alg kw (ctrOf s) 0 s₁.vg.mem buf len := by
    rw [mem₃, B.mem, cipherMem_bulk _ _ _ _ _ _ _ (by omega) (by omega)]
  have f₃ : InBuf s₁.vg.mem buf len s₃.vg.mem := by rw [M3]; exact cipherMem_frame _ _ _ _ _ _ _
  obtain ⟨s₄, t₄, x₄, sp₄, r12₄, g₄, wr₄, rd₄, lo₄, mx₄, m₄⟩ :=
    vaes_update.store_update true ENC s₃ n tail (s.vg.gpr .r12)
      (by show s₃.vg.lane .xmm8 0 = _; rw [mask₃]; rfl) wr₃'
      (by rw [sp₃]; have := C.sp; bv_omega)
      (by
        rw [wr₃, B.wr, wr₁, r12₃]
        have hx := C.xiRegion
        rw [C.stack] at hx
        exact inRegions_push hx)
      (by rw [sp₃, r12₃]; exact xiApart.symm)
      (by
        rw [sp₃, hslot, f₃.readW oslot 64 hsl (by omega) (by omega), ← hslot, m₁]
        exact readW_writeW_self _ _ _)
  have xr : ∃ t, Exec I (.seq (.block EncUpdate.cryptLoop4xDone) (.seq (restBody ENC) (.block EncUpdate.store)))
      s₂ t s₄ := by
    cases x₃ with
    | seq a b => exact ⟨_, Exec.seq a (Exec.seq b (Exec.block (by rw [← store_eq ENC]; exact x₄)))⟩
  obtain ⟨t₅, xr⟩ := xr
  obtain ⟨t, xall⟩ : ∃ t, Exec I (if ENC then encUpdate else decUpdate) s t s₄ := by
    rw [shape ENC]
    exact ⟨_, Exec.seq (Exec.block x₁) (Exec.seq x₂ xr)⟩
  refine ⟨t, s₄, xall, ?_⟩
  -- The buffer's bytes are the same in the call's memory and after the push.
  have inb (x : Addr) (hx : (x - buf).toNat < len) : s₁.vg.mem x = s.vg.mem x := by
    rw [m₁]
    refine VG.Frame.writeW (VG.Frame.refl [⟨s.vg.gpr .rsp - 8, 8⟩] s.vg.mem) (List.mem_singleton_self _) _
      (by simp [Region.Contains]) x fun r hr hc => ?_
    rw [List.mem_singleton.mp hr, hslot] at hc
    simp only [Region.Contains] at hc
    bv_omega
  have m4 : s₄.vg.mem = lose (s₃.vg.mem.writeW (s.vg.gpr .r8 + 16) (reverseBytesQuad32 (s₃.vg.lane .xmm10 0)))
      (s.vg.gpr .rsp - 8) 8 s₃.vg.unknowns := by
    rw [m₄, r12₃, sp₃]
    rfl
  have lose₄ : VG.Frame [⟨s.vg.gpr .rsp - 8, 8⟩]
      (s₃.vg.mem.writeW (s.vg.gpr .r8 + 16) (reverseBytesQuad32 (s₃.vg.lane .xmm10 0))) s₄.vg.mem := by
    rw [m4]; exact frame_lose (VG.Frame.refl _ _) (List.mem_singleton_self _) _
  refine
    { gpr := fun r hr => ?_
      rd := by rw [rd₄, rd₃, B.rd, rd₁]
      wr := by rw [wr₄, sp₃, BitVec.sub_add_cancel, C.stack]
      lo := by rw [lo₄, lo₃, B.lo, lo₁]
      mxcsr := by rw [mx₄, mx₃, B.mxcsr, mx₁]
      bytes := fun k hk => ?_
      acc := ?_
      frame := ?_ }
  · by_cases hsp : r = .rsp
    · subst hsp; rw [sp₄, sp₃, BitVec.sub_add_cancel]
    by_cases h12 : r = .r12
    · subst h12; exact r12₄
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g₄ r hsp h12, keep₃ r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1]),
      g₁ r (by simp [hsp, h12, hr.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2])]
  · have ho : (buf + BitVec.ofNat 64 k - buf).toNat = k := VG.Mem.sub_ofNat_toNat _ (by omega)
    rw [lose₄ _ fun r hr hc => by
        rw [List.mem_singleton.mp hr, hslot] at hc
        simp only [Region.Contains] at hc
        bv_omega]
    rw [show s₃.vg.mem.writeW (s.vg.gpr .r8 + 16) (reverseBytesQuad32 (s₃.vg.lane .xmm10 0))
        (buf + BitVec.ofNat 64 k) = s₃.vg.mem (buf + BitVec.ofNat 64 k) from
      VG.Frame.writeW (VG.Frame.refl [⟨s.vg.gpr .r8 + 16, 16⟩] s₃.vg.mem) (List.mem_singleton_self _) _
        (by simp [Region.Contains]) _ fun r hr hc => by
          rw [List.mem_singleton.mp hr, hxi] at hc
          simp only [Region.Contains] at hc
          bv_omega]
    rw [M3]
    simp only [cipherMem]
    rw [ho, ite_eq_left hk, inb _ (by rw [ho]; exact hk), Nat.zero_add]
  · have hx : s₄.vg.mem.readW (s.vg.gpr .r8 + 16) 128 = reverseBytesQuad32 (s₃.vg.lane .xmm10 0) := by
      rw [VG.Frame.readW lose₄ (r := ⟨s.vg.gpr .r8 + 16, 16⟩) (a := s.vg.gpr .r8 + 16) (w := 128)
          (by simp [Region.Contains])
          (fun r hr => by rw [List.mem_singleton.mp hr]; exact xiApart.disjoint) (by decide)]
      exact Mem.readW_writeW_self _ _ 16 _ (by decide)
    have l3 : s₃.vg.lane .xmm10 0 = s₃.vg.vz r10 0 := rfl
    have l2 : s₂.vg.lane .xmm10 0 = s₂.vg.vz r10 0 := rfl
    rw [hx, reverseBytesQuad32_involutive, acc₃, l2, B.acc, a₁, B.mem,
      ghash_bulk ENC alg kw (ctrOf s) h _ s₁.vg.mem buf len (len / 256) (by omega) (by omega)]
    refine congrArg (ghashPoly (toPoly h) (toPoly (reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8 + 16) 128))))
      (List.map_congr_left fun k _ => ?_)
    rw [padBlock_congr ENC alg kw (ctrOf s) 0 buf len k inb]
  · have f₁ : VG.Frame [⟨buf, len⟩, ⟨s.vg.gpr .r8 + 16, 16⟩, ⟨s.vg.gpr .rsp - 8, 8⟩] s.vg.mem s₁.vg.mem := by
      rw [m₁]
      exact (VG.Frame.refl _ _).writeW (r := ⟨s.vg.gpr .rsp - 8, 8⟩) (by simp) _ (by simp [Region.Contains])
    have f₃' := f₁.trans (VG.Frame.mono f₃ (by simp))
    have f₄ := f₃'.writeW (r := ⟨s.vg.gpr .r8 + 16, 16⟩) (b := s.vg.gpr .r8 + 16) (by simp)
      (reverseBytesQuad32 (s₃.vg.lane .xmm10 0)) (by simp [Region.Contains])
    rw [m4]
    exact frame_lose f₄ (by simp) _

end rind.x86_64.aesgcmavx512asm

/--
info: 'rind.x86_64.aesgcmavx512asm.update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx512asm.update
