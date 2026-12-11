module
public import Rind.X86_64.AesGcmAvx2Rest
public import Rind.X86_64.VaesUpdateAbi
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.vale
open Rind.X86_64.AesGcmAvx2

/-!
# The AVX2 update kernels

From the call, the entry block saves `r12` and loads the accumulator, the
counter pair, and the outer round keys; the bulk phase and the remainder
cipher and hash every block; and the epilogue stores the accumulator and
restores `r12`. The buffer's blocks end as their GCTR output from the
counter block at `r8`, and the accumulator after it as GHASH over every
block from its old value.
-/

namespace rind.x86_64.aesgcmavx2asm

local notation "P" => Polynomial (ZMod 2)

/-! ## Regions -/

/-- `n` bytes at `a` and `m` bytes at `b` do not overlap. -/
def Apart (a : Addr) (n : Nat) (b : Addr) (m : Nat) : Prop := n ≤ (b - a).toNat ∧ m ≤ (a - b).toNat

theorem Apart.symm {a b : Addr} {n m : Nat} (h : Apart a n b m) : Apart b m a n := ⟨h.2, h.1⟩

theorem Apart.sub {a b : Addr} {n m : Nat} (h : Apart a n b m) (j k : Nat) (hk : 0 < k) (hjk : j + k ≤ m) :
    Apart a n (b + BitVec.ofNat 64 j) k := by
  unfold Apart at *
  bv_omega

theorem Apart.shrink {a b : Addr} {n m : Nat} (h : Apart a n b m) (k : Nat) (hk : k ≤ m) : Apart a n b k :=
  ⟨h.1, by have := h.2; omega⟩

theorem Apart.disjoint {a b : Addr} {n m : Nat} (h : Apart a n b m) : Region.Disjoint ⟨b, m⟩ ⟨a, n⟩ := by
  intro x h₁ h₂
  unfold Apart at h
  simp only [Region.Contains] at h₁ h₂
  bv_omega

theorem off_disjoint (buf : Addr) (p c o d : Nat) (h : p + c ≤ o) (hd : o + d ≤ 2 ^ 64) :
    Region.Disjoint ⟨buf + BitVec.ofNat 64 p, c⟩ ⟨buf + BitVec.ofNat 64 o, d⟩ := by
  intro x h₁ h₂
  simp only [Region.Contains] at h₁ h₂
  bv_omega

theorem contains_push {sp a : Addr} {k c : Nat} (h : Region.Contains ⟨sp, k⟩ a c) :
    Region.Contains ⟨sp - 8, k + 8⟩ a c := by
  simp only [Region.Contains] at h ⊢
  bv_omega

/-- The push grows the stack region down over the slot. -/
theorem inRegions_push {sp a : Addr} {k c : Nat} {tail : List Region} (h : InRegions (⟨sp, k⟩ :: tail) a c) :
    InRegions (⟨sp - 8, k + 8⟩ :: tail) a c := by
  obtain ⟨r, hr, hc⟩ := h
  rcases List.mem_cons.mp hr with rfl | hr
  · exact ⟨_, List.mem_cons_self .., contains_push hc⟩
  · exact ⟨r, List.mem_cons_of_mem _ hr, hc⟩

theorem inRegions_push_rd {rd : List Region} {sp a : Addr} {k c : Nat} {tail : List Region}
    (h : InRegions (rd ++ ⟨sp, k⟩ :: tail) a c) : InRegions (rd ++ ⟨sp - 8, k + 8⟩ :: tail) a c := by
  obtain ⟨r, hr, hc⟩ := h
  rcases List.mem_append.mp hr with hr | hr
  · exact ⟨r, List.mem_append_left _ hr, hc⟩
  · obtain ⟨r', hr', hc'⟩ := inRegions_push ⟨r, hr, hc⟩
    exact ⟨r', List.mem_append_right _ hr', hc'⟩

theorem InBuf.readW {mem₀ mem : Mem} {buf : Addr} {len : Nat} (hf : InBuf mem₀ buf len mem) (o w : Nat)
    (ho : len ≤ o) (hw : o + w / 8 ≤ 2 ^ 64) (hn : w / 8 < 2 ^ 64) :
    mem.readW (buf + BitVec.ofNat 64 o) w = mem₀.readW (buf + BitVec.ofNat 64 o) w := by
  refine VG.Frame.readW hf (r := ⟨buf + BitVec.ofNat 64 o, w / 8⟩) ?_ ?_ hn
  · simp only [Region.Contains, BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, le_refl]
  · intro r hr x h₁ h₂
    rw [List.mem_singleton.mp hr] at h₂
    simp only [Region.Contains] at h₁ h₂
    bv_omega

theorem frame_lose {rs : List Region} {m m' : Mem} (hf : VG.Frame rs m m') {a : Addr} {n : Nat}
    (hr : (⟨a, n⟩ : Region) ∈ rs) (u : Nat → BitVec 64) : VG.Frame rs m (lose m' a n u) := by
  intro x hx
  have hd : ¬ (x - a).toNat < n := fun h => hx _ hr (by simp only [Region.Contains]; omega)
  simp only [lose, hd, ite_false]
  exact hf x hx

/-! ## The call -/

/-- The last round key's address, as the entry block computes it from the
key's length in bytes. -/
theorem lastAddr (base : Addr) (alg : Algorithm) :
    base + BitVec.ofNat 64 (4 * nk alg) * 4 + 96 = roundAddr base (nr alg) := by
  rw [roundAddr, BitVec.add_assoc]
  cases alg <;> exact congrArg (base + ·) (by decide)

theorem roundAddr_zero (base : Addr) : roundAddr base 0 = base := by
  rw [roundAddr, Nat.mul_zero]
  exact BitVec.add_zero base

theorem sub127 (len : Nat) (hl : len < 2 ^ 64) : (BitVec.ofNat 64 len - 127 == 0) = decide (len = 127) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro e
    bv_omega
  · rintro rfl
    rfl

/-- The bulk phase's Karatsuba halves from the table's power and word blocks. -/
theorem halves_of (g : G) (h : Quad32)
    (powers : ∀ j < 8, g.mem.readW (g.gpr .r9 + BitVec.ofNat 64 (16 * j)) 128 = pw h (8 - j))
    (kara : ∀ k < 4, g.mem.readW (g.gpr .r9 + BitVec.ofNat 64 (128 + 16 * k)) 128 =
      kv (pw h (8 - karaBlock (2 * k))) (pw h (8 - karaBlock (2 * k + 1)))) :
    ∀ i < 2, ∀ k < 4,
      let p := pairLane g .r9 (bulkOffset k) i
      (if k < 2 then
        if k = 0 then lo (pairLane g .r9 128 i) else hi (pairLane g .r9 128 i)
      else
        if k = 2 then lo (pairLane g .r9 160 i) else hi (pairLane g .r9 160 i)) = hi p ^^^ lo p := by
  intro i hi2 k hk p
  have e128 : pairLane g .r9 128 i = kv (pw h (8 - karaBlock (2 * i))) (pw h (8 - karaBlock (2 * i + 1))) := by
    rw [pairLane_at g .r9 (g.gpr .r9) 128 128 rfl i hi2 rfl]
    exact kara i (by omega)
  have e160 : pairLane g .r9 160 i =
      kv (pw h (8 - karaBlock (2 * (2 + i)))) (pw h (8 - karaBlock (2 * (2 + i) + 1))) := by
    rw [pairLane_at g .r9 (g.gpr .r9) 160 160 rfl i hi2 rfl, show 160 + 16 * i = 128 + 16 * (2 + i) by ring]
    exact kara (2 + i) (by omega)
  have ep : p = pw h (8 - (2 * k + i)) := by
    change pairLane g .r9 (bulkOffset k) i = _
    rw [show bulkOffset k = ((32 * k : Nat) : Int) by simp [bulkOffset],
      pairLane_at g .r9 (g.gpr .r9) _ (32 * k) rfl i hi2 rfl, show 32 * k + 16 * i = 16 * (2 * k + i) by ring]
    exact powers _ (by omega)
  rw [ep, e128, e160]
  interval_cases i <;> interval_cases k <;>
    simp only [lo_kv, hi_kv, karaBlock, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.lt_irrefl,
      Nat.reduceLT, Nat.reduceEqDiff, ite_true, ite_false, BitVec.xor_comm]

/-- What the AVX2 update kernels need at the call: the `len` bytes at `buf`,
a whole number of blocks; the key's length in bytes in `rsi`; the key
schedule at `rcx`; the counter block at `r8` and the accumulator after it;
the table at `r9` with the powers of `h` and their Karatsuba words; and the
stack. The key schedule's inner rounds, the table, the accumulator, and the
stack slot lie outside the buffer, and the slot apart from all the kernel
reads. -/
structure Call (s : S) (buf : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32)) (h : Quad32)
    (n : Nat) (tail : List Region) : Prop where
  len_lt : len < 2 ^ 64
  whole : len % 16 = 0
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
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r9) 192
  powers : ∀ j < 8, s.vg.mem.readW (s.vg.gpr .r9 + BitVec.ofNat 64 (16 * j)) 128 = pw h (8 - j)
  kara : ∀ k < 4, s.vg.mem.readW (s.vg.gpr .r9 + BitVec.ofNat 64 (128 + 16 * k)) 128 =
    kv (pw h (8 - karaBlock (2 * k))) (pw h (8 - karaBlock (2 * k + 1)))
  keyOff : ∀ k, 1 ≤ k → k < nr alg →
    ∃ o, roundAddr (s.vg.gpr .rcx) k = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 16 ≤ 2 ^ 64
  tableOff : ∃ o, s.vg.gpr .r9 = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 192 ≤ 2 ^ 64
  xiOff : ∃ o, s.vg.gpr .r8 + 16 = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 16 ≤ 2 ^ 64
  slotOff : ∃ o, s.vg.gpr .rsp - 8 = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 8 ≤ 2 ^ 64
  slotKey : ∀ k ≤ nr alg, Apart (s.vg.gpr .rsp - 8) 8 (roundAddr (s.vg.gpr .rcx) k) 16
  slotTable : Apart (s.vg.gpr .rsp - 8) 8 (s.vg.gpr .r9) 192
  slotCtr : Apart (s.vg.gpr .rsp - 8) 8 (s.vg.gpr .r8) 32

/-- The counter block the kernels start from, in arithmetic byte order. -/
def ctrOf (s : S) : Quad32 := reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8) 128)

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
      s₁.vg.lane .xmm1 0 = reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8 + 16) 128) := by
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
  obtain ⟨b, tb, xb, bm, brd, bwr, bmx, blo, b12, b10, bsi, b11, bg, bx1, bx1', bl, bcf, bzf⟩ :=
    setup a (by rw [a8]; exact regs _ _ (inRegions_wr C.xiRegion)) (by rw [a8]; exact regs _ _ C.ctrRegion)
      (by rw [acx]; exact regs _ _ r0) (by rw [last]; exact regs _ _ (C.keyRegion _ le_rfl))
  have g (r : Reg) (hr : r ∉ [Reg.rsp, .r12, .r10, .rsi, .r11]) : b.vg.gpr r = s.vg.gpr r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [bg r hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2, ag r hr.1]
  have b9 : b.vg.gpr .r9 = s.vg.gpr .r9 := g .r9 (by decide)
  have tab (o : Nat) (ho : o + 16 ≤ 192) :
      b.vg.mem.readW (b.vg.gpr .r9 + BitVec.ofNat 64 o) 128 =
        s.vg.mem.readW (s.vg.gpr .r9 + BitVec.ofNat 64 o) 128 := by
    rw [b9, bm, mread _ _ (C.slotTable.sub o 16 (by decide) ho)]
  have exec : execBlock I EncUpdate.begin s = some (b, [.addr (s.vg.gpr .rsp - 8)] ++ tb) := by
    rw [show EncUpdate.begin = [.push .r12] ++ EncUpdate.begin.drop 1 from rfl]
    exact execBlock_app xa xb
  refine ⟨b, _, exec,
    { len_lt := C.len_lt
      rdi := by rw [g .rdi (by decide), C.rdi]
      rsi := by rw [bsi, ag .rdi (by decide), C.rdi]
      rdx := by rw [g .rdx (by decide), C.rdx]
      rcx := g .rcx (by decide)
      r10 := by rw [b10, asi, C.rsi]
      r11 := by rw [b11, last]
      keyRegion := fun k h₁ h₂ => by rw [brd, bwr]; exact regs _ _ (C.keyRegion k (by omega))
      keyOff := C.keyOff
      keyAt := fun k h₁ h₂ => by
        rw [bm, mread _ _ (C.slotKey k (by omega))]
        exact C.keyAt k (by omega)
      keyFirst := fun i hi => by rw [(bl i hi).2.1, acx, mread _ _ sk0, k0]
      keyLast := fun i hi => by
        rw [(bl i hi).2.2.1, last, mread _ _ (C.slotKey _ le_rfl)]
        exact C.keyAt _ le_rfl
      mask := fun i hi => (bl i hi).1
      ctr := fun i hi => by rw [(bl i hi).2.2.2, a8, mread _ _ (C.slotCtr.shrink 16 (by decide))]; rfl
      acc₁ := bx1'
      region := by
        rw [bwr, awr]
        have hr := C.region
        rw [C.stack] at hr
        exact inRegions_push hr
      table := by rw [brd, bwr, b9]; exact regs _ _ C.table
      tableOff := by rw [b9]; exact C.tableOff
      halves := halves_of b.vg h
        (fun j hj => by rw [tab _ (by omega)]; exact C.powers j hj)
        (fun k hk => by rw [tab _ (by omega)]; exact C.kara k hk)
      powers := fun j hj => by rw [tab _ (by omega)]; exact C.powers j hj
      below := by
        change b.vg.cf.bind (fun c => b.vg.zf.map fun z => c || z) = _
        rw [bcf, bzf, adx, C.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt C.len_lt,
          sub127 len C.len_lt]
        simp only [Option.bind_some, Option.map_some]
        congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega },
    by rw [bg .rsp (by decide) (by decide) (by decide) (by decide), asp],
    by rw [b12, a8], g, by rw [bwr, awr], by rw [brd, ard], by rw [blo, alo], by rw [bmx, amx],
    by rw [bm, amem], by rw [bx1, a8, mread _ _ (C.slotCtr.sub 16 16 (by decide) (by decide))]⟩

/-! ## The whole kernels -/

/-- What either AVX2 update kernel leaves, from the call state `s`: the
buffer's blocks hold their GCTR output from the counter block at `r8`; the
accumulator after it holds GHASH over every block from its old value; the
rest of memory but the stack slot is unchanged; and the registers other than
the pointers, lengths, and scratch, the regions, and the stack bound are
kept. -/
structure Updated (ENC : Bool) (s : S) (buf : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (h : Quad32) (out : S) : Prop where
  gpr : ∀ r, r ∉ [Reg.rdi, .rsi, .rdx, .r8, .rax, .r10, .r11] → out.vg.gpr r = s.vg.gpr r
  rd : out.vg.rd = s.vg.rd
  wr : out.vg.wr = s.vg.wr
  lo : out.lo = s.lo
  mxcsr : out.vg.mxcsr = s.vg.mxcsr
  blocks : Blocks out.vg.mem buf (outBlock alg kw (ctrOf s) s.vg.mem buf) (len / 16)
  acc : toPoly (reverseBytesQuad32 (out.vg.mem.readW (s.vg.gpr .r8 + 16) 128)) =
    ghashPoly (toPoly h) (toPoly (reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8 + 16) 128)))
      ((List.range (len / 16)).map fun k => toPoly (hashBlock ENC alg kw (ctrOf s) s.vg.mem buf k))
  frame : VG.Frame [⟨buf, len⟩, ⟨s.vg.gpr .r8 + 16, 16⟩, ⟨s.vg.gpr .rsp - 8, 8⟩] s.vg.mem out.vg.mem

theorem shape (ENC : Bool) :
    (if ENC then encUpdate else decUpdate) =
      seqs [.block EncUpdate.begin, if ENC then encBulk else decBulk,
        .seq (.block EncUpdate.cryptLoop4xDone) (.seq (restBody ENC) (.block EncUpdate.store))] := by
  cases ENC <;> rfl

theorem store_eq (ENC : Bool) : vaes_update.storeBlock false ENC = EncUpdate.store := by
  cases ENC <;> rfl

set_option maxHeartbeats 1600000 in
/-- Either AVX2 update kernel ciphers the buffer in place from the counter
block at `r8` and hashes it into the accumulator after it. -/
theorem update (ENC : Bool) (s : S) (buf : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (h : Quad32) (n : Nat) (tail : List Region) (C : Call s buf len alg kw h n tail) :
    ∃ tr out, Exec I (if ENC then encUpdate else decUpdate) s tr out ∧ Updated ENC s buf len alg kw h out := by
  have hlen := C.len_lt
  obtain ⟨s₁, t₁, x₁, E, sp₁, r12₁, g₁, wr₁, rd₁, lo₁, mx₁, m₁, a₁⟩ := entry s C
  obtain ⟨s₂, t₂, x₂, B⟩ := bulk ENC s₁ buf (s.vg.gpr .rcx) len alg kw (ctrOf s) h E
  obtain ⟨s₃, t₃, x₃, St, acc⟩ := rest ENC s₁ s₂ buf (s.vg.gpr .rcx) len alg kw (ctrOf s) h E B C.whole
  obtain ⟨oslot, hslot, hsl, hsb⟩ := C.slotOff
  obtain ⟨oxi, hxi, hxl, hxb⟩ := C.xiOff
  have sp₃ : s₃.vg.gpr .rsp = s.vg.gpr .rsp - 8 := by rw [St.gpr .rsp (by decide), sp₁]
  have r12₃ : s₃.vg.gpr .r12 = s.vg.gpr .r8 + 16 := by rw [St.gpr .r12 (by decide), r12₁]
  have wr₃ : s₃.vg.wr = ⟨s₃.vg.gpr .rsp, n + 8⟩ :: tail := by rw [St.wr, wr₁, sp₃]
  have xiApart : Apart (s.vg.gpr .rsp - 8) 8 (s.vg.gpr .r8 + 16) 16 :=
    C.slotCtr.sub 16 16 (by decide) (by decide)
  obtain ⟨s₄, t₄, x₄, sp₄, r12₄, g₄, wr₄, rd₄, lo₄, mx₄, m₄⟩ :=
    vaes_update.store_update false ENC s₃ n tail (s.vg.gpr .r12)
      (by change s₃.vg.lane .xmm0 0 = _; rw [St.mask, E.mask 0 (by decide)]; rfl) wr₃
      (by rw [sp₃]; have := C.sp; bv_omega)
      (by
        rw [St.wr, wr₁, r12₃]
        have hx := C.xiRegion
        rw [C.stack] at hx
        exact inRegions_push hx)
      (by rw [sp₃, r12₃]; exact xiApart.symm)
      (by
        rw [sp₃, hslot, St.inBuf.readW oslot 64 hsl (by omega) (by omega), ← hslot, m₁]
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
  -- memory, from the call's `M₀` through the push's `M₁` and the remainder's `M₃`
  have inb (k : Nat) (hk : k < len / 16) : inBlock s₁.vg.mem buf k = inBlock s.vg.mem buf k := by
    rw [inBlock_eq, inBlock_eq, m₁, hslot,
      readW_writeW_apart _ _ _ _ _ _ (.inr (by omega)) (by decide) (by decide) (by omega) (by omega)]
  have m4 : s₄.vg.mem = lose (s₃.vg.mem.writeW (s.vg.gpr .r8 + 16) (reverseBytesQuad32 (s₃.vg.lane .xmm1 0)))
      (s.vg.gpr .rsp - 8) 8 s₃.vg.unknowns := by
    rw [m₄, r12₃, sp₃]
    rfl
  have lose₄ : VG.Frame [⟨s.vg.gpr .rsp - 8, 8⟩]
      (s₃.vg.mem.writeW (s.vg.gpr .r8 + 16) (reverseBytesQuad32 (s₃.vg.lane .xmm1 0))) s₄.vg.mem := by
    rw [m4]; exact frame_lose (VG.Frame.refl _ _) (List.mem_singleton_self _) _
  refine
    { gpr := fun r hr => ?_
      rd := by rw [rd₄, St.rd, rd₁]
      wr := by rw [wr₄, sp₃, BitVec.sub_add_cancel, C.stack]
      lo := by rw [lo₄, St.lo, lo₁]
      mxcsr := by rw [mx₄, St.mxcsr, mx₁]
      blocks := fun k hk => ?_
      acc := ?_
      frame := ?_ }
  · by_cases hsp : r = .rsp
    · subst hsp; rw [sp₄, sp₃, BitVec.sub_add_cancel]
    by_cases h12 : r = .r12
    · subst h12; exact r12₄
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g₄ r hsp h12, St.gpr r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1]),
      g₁ r (by simp [hsp, h12, hr.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2])]
  · have hb := St.blocks k hk
    rw [VG.Frame.readW lose₄ (r := ⟨buf + BitVec.ofNat 64 (16 * k), 16⟩) (a := buf + BitVec.ofNat 64 (16 * k))
        (w := 128) (by simp [Region.Contains])
        (fun r hr => by
          rw [List.mem_singleton.mp hr, hslot]
          exact off_disjoint buf _ _ _ _ (by omega) hsb) (by decide),
      hxi, readW_writeW_apart _ _ _ _ _ _ (.inr (by omega)) (by decide) (by decide) (by omega) (by omega), hb]
    simp only [outBlock, inb k hk]
  · have hx : s₄.vg.mem.readW (s.vg.gpr .r8 + 16) 128 = reverseBytesQuad32 (s₃.vg.lane .xmm1 0) := by
      rw [VG.Frame.readW lose₄ (r := ⟨s.vg.gpr .r8 + 16, 16⟩) (a := s.vg.gpr .r8 + 16) (w := 128)
          (by simp [Region.Contains])
          (fun r hr => by rw [List.mem_singleton.mp hr]; exact xiApart.disjoint) (by decide)]
      exact Mem.readW_writeW_self _ _ 16 _ (by decide)
    rw [hx, reverseBytesQuad32_involutive, acc, a₁]
    refine congrArg (ghashPoly (toPoly h) (toPoly (reverseBytesQuad32 (s.vg.mem.readW (s.vg.gpr .r8 + 16) 128))))
      (List.map_congr_left fun k hk => ?_)
    rw [List.mem_range] at hk
    simp only [hashBlock, outBlock, inb k hk]
  · have f₁ : VG.Frame [⟨buf, len⟩, ⟨s.vg.gpr .r8 + 16, 16⟩, ⟨s.vg.gpr .rsp - 8, 8⟩] s.vg.mem s₁.vg.mem := by
      rw [m₁]
      exact (VG.Frame.refl _ _).writeW (r := ⟨s.vg.gpr .rsp - 8, 8⟩) (by simp) _ (by simp [Region.Contains])
    have f₃ := f₁.trans (VG.Frame.mono St.inBuf (by simp))
    have f₄ := f₃.writeW (r := ⟨s.vg.gpr .r8 + 16, 16⟩) (b := s.vg.gpr .r8 + 16) (by simp)
      (reverseBytesQuad32 (s₃.vg.lane .xmm1 0)) (by simp [Region.Contains])
    rw [m4]
    exact frame_lose f₄ (by simp) _

end rind.x86_64.aesgcmavx2asm

/--
info: 'rind.x86_64.aesgcmavx2asm.update' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx2asm.update
