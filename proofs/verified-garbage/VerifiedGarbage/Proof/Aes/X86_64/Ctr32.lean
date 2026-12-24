module

public import VerifiedGarbage.Proof.Framework.X86_64.Abi
public import VerifiedGarbage.Proof.Framework.X86_64.StraightY
public import VerifiedGarbage.Proof.Aes.Bitsliced
public import VerifiedGarbage.Spec.Aes.Contract
public import VerifiedGarbage.Proof.Aes.Blocks
public import VerifiedGarbage.Proof.Aes.X86_64.AesNi.Rounds
public import VerifiedGarbage.Spec.Gcm.Contract
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Framework.Bswap
import VerifiedGarbage.Proof.Framework.X86_64.Sse
import VerifiedGarbage.Proof.Framework.Interleave
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Omega
meta import VerifiedGarbage.Proof.Framework.X86_64.Abi
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.Exec
meta import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
meta import VerifiedGarbage.Spec.Gcm.Contract

/-!
# Bitsliced AES counter mode on x86-64: the whole function

`vg_aes_ctr32` and its out-of-place form `vg_aes_ctr32_to`, by one proof: the
source is at `rcx` and the output at `r11`, the same in place. The batches'
loop (`loop_ok`) starts from round keys in slices (`Ready`) and leaves them,
so the keyed functions of AES-CMAC use it too.
-/

@[expose] public section

namespace VG.Proof.Aes

open Spec.Gcm

open VG.X86_64 in
/-- X86-64 contract for `vg_aes_ctr32(schedule: *const [u8; 240], rounds: usize,
counter: *mut [u8; 16], data: *mut [u8; 16], n: usize, scratch: *mut [u64;
256])`: XORs the AES counter-mode keystream from the counter block at `counter`
into the `n` blocks at `data`, and advances the counter block by `n`.

The code may read `schedule` (240 bytes) and read and write `counter` (16
bytes), `data` (`16 n` bytes) and `scratch` (2048 bytes, whose contents on
exit are unspecified). These may not overlap each other, nor the return
address on the stack, and `data` may not wrap around the end of the address
space. `rounds` is 10, 12 or 14. The pointers, `rounds` and `n` are public;
the key schedule, the counter block and the data are secret. -/
def ctr32X86_64 : Contract X86_64.isa where
  pre s :=
    let sched : Region := ⟨s.gpr .rdi, 240⟩
    let counter : Region := ⟨s.gpr .rdx, 16⟩
    let data : Region := ⟨s.gpr .rcx, 16 * (s.gpr .r8).toNat⟩
    let scratch : Region := ⟨s.gpr .r9, 2048⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [sched] ∧ s.wr = [counter, data, scratch] ∧
    sched.Disjoint counter ∧ sched.Disjoint data ∧ sched.Disjoint scratch ∧
    counter.Disjoint data ∧ counter.Disjoint scratch ∧ data.Disjoint scratch ∧
    ret.Disjoint counter ∧ ret.Disjoint data ∧ ret.Disjoint scratch ∧
    (s.gpr .rcx).toNat + 16 * (s.gpr .r8).toNat ≤ 2 ^ 64 ∧
    ((s.gpr .rsi).toNat = 10 ∨ (s.gpr .rsi).toNat = 12 ∨ (s.gpr .rsi).toNat = 14)
  post s s' :=
    let ciph := aesWith (s.gpr .rsi).toNat
      (Spec.Aes.bytesAt s.mem (s.gpr .rdi) (16 * ((s.gpr .rsi).toNat + 1)))
    blocksAt s'.mem (s.gpr .rcx) (s.gpr .r8).toNat =
        ctr32 ciph (blockAt s.mem (s.gpr .rdx)) (blocksAt s.mem (s.gpr .rcx) (s.gpr .r8).toNat) ∧
      blockAt s'.mem (s.gpr .rdx) = Nat.repeat inc32 (s.gpr .r8).toNat (blockAt s.mem (s.gpr .rdx))
  pub s₁ s₂ :=
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
    s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .r8 = s₂.gpr .r8 ∧ s₁.gpr .r9 = s₂.gpr .r9 ∧
    s₁.gpr .rsp = s₂.gpr .rsp

open VG.X86_64 in
/-- `ctr32X86_64` with only the scratch buffer the bitsliced implementation
needs, 1480 bytes (it uses the first 1376). A caller of that implementation
alone sets aside a smaller buffer. -/
def ctr32X86_64S : Contract X86_64.isa :=
  { ctr32X86_64 with
    pre := fun s =>
      let sched : Region := ⟨s.gpr .rdi, 240⟩
      let counter : Region := ⟨s.gpr .rdx, 16⟩
      let data : Region := ⟨s.gpr .rcx, 16 * (s.gpr .r8).toNat⟩
      let scratch : Region := ⟨s.gpr .r9, 1480⟩
      let ret : Region := ⟨s.gpr .rsp, 8⟩
      s.rd = [sched] ∧ s.wr = [counter, data, scratch] ∧
      sched.Disjoint counter ∧ sched.Disjoint data ∧ sched.Disjoint scratch ∧
      counter.Disjoint data ∧ counter.Disjoint scratch ∧ data.Disjoint scratch ∧
      ret.Disjoint counter ∧ ret.Disjoint data ∧ ret.Disjoint scratch ∧
      (s.gpr .rcx).toNat + 16 * (s.gpr .r8).toNat ≤ 2 ^ 64 ∧
      ((s.gpr .rsi).toNat = 10 ∨ (s.gpr .rsi).toNat = 12 ∨ (s.gpr .rsi).toNat = 14) }

open VG.X86_64 in
/-- X86-64 contract for `vg_aes_expand_key(key: *const u8, key_len: usize,
schedule: *mut [u8; 240], scratch: *mut [u64; 64])`: writes the key schedule of
the `key_len`-byte key at `key` to `schedule`.

The code may read `key` (`key_len` bytes) and read and write `schedule`
(240 bytes) and `scratch` (512 bytes, whose contents on exit are
unspecified). These may not overlap each other, and the writable ones may not
overlap the return address on the stack. `key_len` is 16, 24 or 32. The
pointers and `key_len` are public; the key is secret. -/
def expandKeyX86_64 : Contract X86_64.isa where
  pre s :=
    let key : Region := ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩
    let sched : Region := ⟨s.gpr .rdx, 240⟩
    let scratch : Region := ⟨s.gpr .rcx, 512⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    s.rd = [key] ∧ s.wr = [sched, scratch] ∧
    key.Disjoint sched ∧ key.Disjoint scratch ∧ sched.Disjoint scratch ∧
    ret.Disjoint sched ∧ ret.Disjoint scratch ∧
    ((s.gpr .rsi).toNat = 16 ∨ (s.gpr .rsi).toNat = 24 ∨ (s.gpr .rsi).toNat = 32)
  post s s' :=
    Spec.Aes.bytesAt s'.mem (s.gpr .rdx) (16 * (Spec.Aes.rounds ((s.gpr .rsi).toNat / 4) + 1)) =
      Spec.Aes.expandKey (Spec.Aes.bytesAt s.mem (s.gpr .rdi) (s.gpr .rsi).toNat)
  pub s₁ s₂ :=
    s₁.gpr .rdi = s₂.gpr .rdi ∧ s₁.gpr .rsi = s₂.gpr .rsi ∧ s₁.gpr .rdx = s₂.gpr .rdx ∧
      s₁.gpr .rcx = s₂.gpr .rcx ∧ s₁.gpr .rsp = s₂.gpr .rsp

end VG.Proof.Aes

section

/-! # Counter blocks, and the keystream XORed into the data -/

namespace VG.Proof.Aes.X86_64.Sse

open VG VG.X86_64 VG.X86_64.RegUpd VG.Bitslice VG.Proof.Aes
open VG.Spec.Gcm (blockAt inc32 toBytes Block)

theorem rep_add {α : Type} (f : α → α) (a : α) (i : Nat) :
    ∀ k, Nat.repeat f k (Nat.repeat f i a) = Nat.repeat f (i + k) a
  | 0 => rfl
  | k + 1 => congrArg f (rep_add f a i k)

/-! ## The counter's word -/

theorem bswap32_bit (v : BitVec 32) {k j : Nat} (hk : k < 4) (hj : j < 8) :
    (bswap32 v).getLsbD (8 * k + j) = v.getLsbD (8 * (3 - k) + j) := by
  rw [show bswap32 v = byteRev32 v from rfl, byteRev32_getLsbD _ (by omega), show (8 * k + j) / 8 = k by omega,
    show (8 * k + j) % 8 = j by omega]

/-- The last word of the counter block at `p`, as a number. -/
theorem icb_lo (m : Mem) (p : Addr) :
    bswap32 (m.readW (p + BitVec.ofNat 64 12) 32) = (blockAt m p).extractLsb' 0 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  rw [show t = 8 * (t / 8) + t % 8 by omega, bswap32_bit _ (by omega) (by omega), BitVec.getLsbD_extractLsb', Nat.zero_add,
    decide_eq_true (by omega), Bool.true_and, show 8 * (t / 8) + t % 8 = 8 * (15 - (15 - t / 8)) + t % 8 by omega,
    blockAt_bit _ _ (by omega) (by omega), Mem.readW, BitVec.getLsbD_setWidth, decide_eq_true (by omega), Bool.true_and,
    getLsbD_read _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
    show 12 + (8 * (3 - t / 8) + t % 8) / 8 = 15 - t / 8 by omega, show (8 * (3 - t / 8) + t % 8) % 8 = t % 8 by omega]

theorem writeW32_byte (m : Mem) (a : Addr) (v : BitVec 32) {n : Nat} (hn : n < 4) :
    (m.writeW a v) (a + BitVec.ofNat 64 n) = v.extractLsb' (8 * n) 8 := by
  rw [Mem.writeW, Mem.write, Offset.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
  simp

/-- The bytes of a block with the word `bswap (bswap w₀ + i)` in its last four:
the counter block `i` on. -/
theorem ctr_bytes {m m' : Mem} {p q : Addr} {i : Nat}
    (h1 : ∀ k < 12, m' (q + BitVec.ofNat 64 k) = m (p + BitVec.ofNat 64 k))
    (h2 : ∀ k < 4, m' (q + BitVec.ofNat 64 (12 + k)) =
      (bswap32 (bswap32 (m.readW (p + BitVec.ofNat 64 12) 32) + BitVec.ofNat 32 i)).extractLsb' (8 * k) 8) {k : Nat} (hk : k < 16) :
    m' (q + BitVec.ofNat 64 k) = (toBytes (Nat.repeat inc32 i (blockAt m p))).getD k 0 := by
  rw [ctrBlock_byte _ _ hk]
  split
  · rename_i h; rw [h1 k h, toBytes_blockAt _ _ hk]
  · rename_i h
    have := h2 (k - 12) (by omega)
    rw [show 12 + (k - 12) = k by omega] at this
    rw [this, icb_lo]
    refine byte_ext fun j hj => ?_
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', bswap32_bit _ (by omega) hj]
    simp only [hj, decide_true, Bool.true_and]
    congr 1; omega

theorem ctr_block {m m' : Mem} {p q : Addr} {i : Nat}
    (h : ∀ k < 16, m' (q + BitVec.ofNat 64 k) = (toBytes (Nat.repeat inc32 i (blockAt m p))).getD k 0) :
    blockAt m' q = Nat.repeat inc32 i (blockAt m p) :=
  block_ext fun k hk => by rw [toBytes_blockAt _ _ hk, h k hk]

/-! ## The counter blocks of a batch -/

/-- The bytes of counter block `i` in the buffer at `q`, from the counter block at `p`. -/
def CtrAt (m₀ m : Mem) (p q : Addr) (i : Nat) : Prop :=
  ∀ k < 16, m (q + BitVec.ofNat 64 k) = (toBytes (Nat.repeat inc32 i (blockAt m₀ p))).getD k 0

/-- Where the source may be: at the output, or apart from it. -/
def Mode (X D : Addr) (n : Nat) : Prop := X = D ∨ Region.Disjoint ⟨X, 16 * n⟩ ⟨D, 16 * n⟩

end VG.Proof.Aes.X86_64.Sse

end

namespace VG.Proof.Aes.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.Aes.X86_64 VG.Proof.Aes VG.Proof.Aes.X86_64.Sse
open VG.Spec.Gcm (blockAt inc32 toBytes Block)

/-! ## The counter block's bytes -/

/-- The counter, as `bswap32` gives it. -/
theorem icb_lo (m : Mem) (ctr : Addr) :
    bswap32 (m.readW (ctr + BitVec.ofNat 64 12) 32) = (Spec.Gcm.blockAt m ctr).extractLsb' 0 32 := Sse.icb_lo m ctr

theorem writeW_apply {m : Mem} {a x : Addr} {w : Nat} (v : BitVec w) :
    m.writeW a v x = if (x - a).toNat < w / 8 then
      (v.setWidth (8 * (w / 8))).extractLsb' (8 * (x - a).toNat) 8 else m x := rfl

theorem ctr_after {m m' : Mem} {ctr : Addr} {n : Nat}
    (h : ∀ k < 16, m' (ctr + BitVec.ofNat 64 k) = if k < 12 then m (ctr + BitVec.ofNat 64 k)
      else (bswap32 (bswap32 (m.readW (ctr + BitVec.ofNat 64 12) 32) +
        (BitVec.ofNat 64 n).setWidth 32)).extractLsb' (8 * (k - 12)) 8) :
    Spec.Gcm.blockAt m' ctr = Nat.repeat Spec.Gcm.inc32 n (Spec.Gcm.blockAt m ctr) := by
  refine block_ext fun k hk => ?_
  rw [toBytes_blockAt _ _ hk, h k hk, ctrBlock_byte _ _ hk]
  split
  · rw [toBytes_blockAt _ _ hk]
  · rw [Sse.icb_lo, show (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n by
      apply BitVec.eq_of_toNat_eq; simp]
    refine byte_ext fun j hj => ?_
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', bswap32_bit _ (by omega) hj]
    simp only [hj, decide_true, Bool.true_and]
    congr 1; omega

/-! ## The loop over batches -/

/-- The registers the loop writes are not these. -/
abbrev CKept (x : Reg) : Prop :=
  x ≠ .rax ∧ x ≠ .rcx ∧ x ≠ .rdi ∧ x ≠ .r8 ∧ x ≠ .r10 ∧ x ≠ .r11

/-- Block `i` of the keystream. -/
def ksBlock (nr : Nat) (w : List Byte) (icb : Block) (i : Nat) : Spec.Aes.State :=
  Spec.Aes.cipher nr w (ctrState icb i)

/-- Block `i` of the output. -/
def outBlock (nr : Nat) (w : List Byte) (icb : Block) (m₀ : Mem) (X : Addr) (i : Nat) : Spec.Aes.State :=
  Vector.ofFn fun x => (ksBlock nr w icb i).getD x 0 ^^^ m₀ (X + BitVec.ofNat 64 (16 * i + x))

/-- The arguments of a run over `n` blocks from `X` to `D`, with the counter block at `C`. -/
structure LP (b C X D : Addr) (n nr : Nat) (s₀ : State) : Prop where
  n16 : 16 * n < 2 ^ 64
  inD : ⟨D, 16 * n⟩ ∈ s₀.wr
  inX : ⟨X, 16 * n⟩ ∈ s₀.rd ++ s₀.wr
  inC : ⟨C, 16⟩ ∈ s₀.wr
  dDS : Region.Disjoint ⟨D, 16 * n⟩ ⟨b, 1480⟩
  dXS : Region.Disjoint ⟨X, 16 * n⟩ ⟨b, 1480⟩
  dCS : Region.Disjoint ⟨C, 16⟩ ⟨b, 1480⟩
  dCD : Region.Disjoint ⟨C, 16⟩ ⟨D, 16 * n⟩
  dCX : Region.Disjoint ⟨C, 16⟩ ⟨X, 16 * n⟩
  mode : Mode X D n
  rsi : s₀.gpr .rsi = BitVec.ofNat 64 nr
  rdx : s₀.gpr .rdx = C
  r9 : s₀.gpr .r9 = b

/-- What the loop writes. -/
abbrev lR (b C D : Addr) (n : Nat) : List Region := [⟨D, 16 * n⟩, ⟨C, 16⟩, ⟨b, 1480⟩]

variable {s₀ : State} {b C X D : Addr} {n nr : Nat} {w : List Byte} {icb : Block}

theorem blockAt_frame {m m' : Mem} {rs : List Region} (hf : Frame rs m m') (hd : ∀ r ∈ rs, Region.Disjoint ⟨C, 16⟩ r) :
    blockAt m' C = blockAt m C :=
  block_ext fun k hk => by
    rw [toBytes_blockAt _ _ hk, toBytes_blockAt _ _ hk]
    exact hf.bytes (R := ⟨C, 16⟩) hd (show (16 : Nat) ≤ 2 ^ 64 by decide) hk

/-- The output: the data in place, `r11` out of place. -/
def dOut (to : Bool) (s : State) : Addr := if to then s.gpr .r11 else s.gpr .rcx

/-- What both contracts give: the source (`rcx`) and the output (`dOut`), the
same in place, disjoint out of place, and the other buffers. -/
structure CPre (to : Bool) (s₀ : State) : Prop where
  hwC : (⟨s₀.gpr .rdx, 16⟩ : Region) ∈ s₀.wr
  hwD : (⟨dOut to s₀, 16 * (s₀.gpr .r8).toNat⟩ : Region) ∈ s₀.wr
  hwS : (⟨s₀.gpr .r9, 2048⟩ : Region) ∈ s₀.wr ∨ (⟨s₀.gpr .r9, 1480⟩ : Region) ∈ s₀.wr
  hrS : (⟨s₀.gpr .rdi, 240⟩ : Region) ∈ s₀.rd
  hsrc : (⟨s₀.gpr .rcx, 16 * (s₀.gpr .r8).toNat⟩ : Region) ∈ s₀.rd ++ s₀.wr
  dSS : Region.Disjoint ⟨s₀.gpr .rdi, 240⟩ ⟨s₀.gpr .r9, 1480⟩
  dCS : Region.Disjoint ⟨s₀.gpr .rdx, 16⟩ ⟨s₀.gpr .r9, 1480⟩
  dCD : Region.Disjoint ⟨s₀.gpr .rdx, 16⟩ ⟨dOut to s₀, 16 * (s₀.gpr .r8).toNat⟩
  dCX : Region.Disjoint ⟨s₀.gpr .rdx, 16⟩ ⟨s₀.gpr .rcx, 16 * (s₀.gpr .r8).toNat⟩
  dDS : Region.Disjoint ⟨dOut to s₀, 16 * (s₀.gpr .r8).toNat⟩ ⟨s₀.gpr .r9, 1480⟩
  dXS : Region.Disjoint ⟨s₀.gpr .rcx, 16 * (s₀.gpr .r8).toNat⟩ ⟨s₀.gpr .r9, 1480⟩
  dRC : Region.Disjoint ⟨s₀.gpr .rsp, 8⟩ ⟨s₀.gpr .rdx, 16⟩
  dRD : Region.Disjoint ⟨s₀.gpr .rsp, 8⟩ ⟨dOut to s₀, 16 * (s₀.gpr .r8).toNat⟩
  dRS : Region.Disjoint ⟨s₀.gpr .rsp, 8⟩ ⟨s₀.gpr .r9, 1480⟩
  mode : Mode (s₀.gpr .rcx) (dOut to s₀) (s₀.gpr .r8).toNat
  hR : (s₀.gpr .rsi).toNat = 10 ∨ (s₀.gpr .rsi).toNat = 12 ∨ (s₀.gpr .rsi).toNat = 14

/-- `16 n` bytes disjoint from a 16-byte region fit in the address space. -/
theorem n16_of_disj {C X : Addr} {n : Nat} (h : Region.Disjoint ⟨C, 16⟩ ⟨X, 16 * n⟩) : 16 * n < 2 ^ 64 := by
  refine Nat.lt_of_not_le fun hc => h C (by simp [Region.Contains]) ?_
  simp only [Region.Contains]
  have := (C - X).isLt
  omega

/-- What is disjoint from the scratch buffer is disjoint from its first 1480 bytes. -/
theorem scr_pre {r : Region} {b : Addr} (h : r.Disjoint ⟨b, 2048⟩) : r.Disjoint ⟨b, 1480⟩ :=
  h.sub_right (Region.sub_prefix (by decide))

theorem CPre.of {s₀ : State} (hp : Proof.Aes.ctr32X86_64.pre s₀) : CPre false s₀ := by
  obtain ⟨hrd, hwr, dSC, dSD, dSS, dCD, dCS, dDS, dRC, dRD, dRS, -, hR⟩ := hp
  exact
  { hwC := by rw [hwr]; simp, hwD := by rw [hwr]; simp [dOut]
    hwS := .inl (by rw [hwr]; simp)
    hrS := by rw [hrd]; simp, hsrc := by rw [hwr]; simp, dSS := scr_pre dSS, dCS := scr_pre dCS
    dCD, dCX := dCD, dDS := scr_pre dDS, dXS := scr_pre dDS, dRC, dRD, dRS := scr_pre dRS
    mode := .inl rfl, hR }

theorem CPre.ofS {s₀ : State} (hp : Proof.Aes.ctr32X86_64S.pre s₀) : CPre false s₀ := by
  obtain ⟨hrd, hwr, dSC, dSD, dSS, dCD, dCS, dDS, dRC, dRD, dRS, -, hR⟩ := hp
  exact
  { hwC := by rw [hwr]; simp, hwD := by rw [hwr]; simp [dOut]
    hwS := .inr (by rw [hwr]; simp)
    hrS := by rw [hrd]; simp, hsrc := by rw [hwr]; simp, dSS, dCS
    dCD, dCX := dCD, dDS, dXS := dDS, dRC, dRD, dRS
    mode := .inl rfl, hR }

theorem CPre.ofTo {s₀ : State} (hp : AesNi.ctr32ToX86_64.pre s₀) : CPre true s₀ := by
  obtain ⟨hrd, hwr, dSC, dSD, dSS, dCX, dCD, dCS, dXD, dXS, dDS, dRC, dRD, dRS, -, -, hR⟩ := hp
  exact { hwC := by rw [hwr]; simp, hwD := by rw [hwr]; simp [dOut]
          hwS := .inl (by rw [hwr]; simp)
          hrS := by rw [hrd]; simp, hsrc := by rw [hrd]; simp, dSS := scr_pre dSS
          dCS := scr_pre dCS, dCD, dCX, dDS := scr_pre dDS
          dXS := scr_pre dXS, dRC, dRD, dRS := scr_pre dRS, mode := dXD, hR }

/-- What the code ensures, in place or out of place. -/
def CPost (to : Bool) (s₀ s' : State) : Prop :=
  Spec.Gcm.blocksAt s'.mem (dOut to s₀) (s₀.gpr .r8).toNat =
      Spec.Gcm.ctr32 (Spec.Gcm.aesWith (s₀.gpr .rsi).toNat
        (Spec.Aes.bytesAt s₀.mem (s₀.gpr .rdi) (16 * ((s₀.gpr .rsi).toNat + 1))))
        (Spec.Gcm.blockAt s₀.mem (s₀.gpr .rdx)) (Spec.Gcm.blocksAt s₀.mem (s₀.gpr .rcx) (s₀.gpr .r8).toNat) ∧
    Spec.Gcm.blockAt s'.mem (s₀.gpr .rdx) =
      Nat.repeat Spec.Gcm.inc32 (s₀.gpr .r8).toNat (Spec.Gcm.blockAt s₀.mem (s₀.gpr .rdx))

/-- The entry: the output's pointer in `r11`, and whether there are blocks. -/
theorem entry_ok (to : Bool) (s : State) :
    WP isa (.block ((if to then [] else [.mov .r11 (.reg .rcx)]) ++ ([.alu .test .r8 (.reg .r8)] : List Instr))) s fun s' =>
      s'.gpr .r11 = dOut to s ∧ (∀ x, x ≠ .r11 → s'.gpr x = s.gpr x) ∧ s'.mem = s.mem ∧ s'.rd = s.rd ∧ s'.wr = s.wr ∧
      s'.zf = some (s.gpr .r8 == 0) := by
  apply WP.of_runBlock
  cases to
  · simp only [Bool.false_eq_true, ite_false, List.cons_append, List.nil_append, runBlock_cons, runStep_some, runBlock_nil, isa,
      reduceExec, execAlu, readSrc, Option.map_some, Option.bind_some, gpr_setReg, reduceCtorEq, BitVec.and_self,
      Option.some.injEq, exists_eq_left', gpr_arithFlags, zf_arithFlags]
    exact ⟨rfl, fun x hx => by simp only [hx, ite_false], rfl, rfl, rfl, trivial⟩
  · simp only [ite_true, List.nil_append, runBlock_cons, runStep_some, runBlock_nil, isa,
      reduceExec, execAlu, readSrc, Option.bind_some, BitVec.and_self,
      Option.some.injEq, exists_eq_left', gpr_arithFlags, zf_arithFlags]
    exact ⟨rfl, fun x _ => trivial, rfl, rfl, rfl, trivial⟩

/-- `CPre`'s facts for the loop, in a state with the same arguments. -/
theorem CPre.lp {to : Bool} {s₀ : State} (hp : CPre to s₀) :
    LP (s₀.gpr .r9) (s₀.gpr .rdx) (s₀.gpr .rcx) (dOut to s₀) (s₀.gpr .r8).toNat (s₀.gpr .rsi).toNat s₀ :=
  ⟨n16_of_disj hp.dCD, hp.hwD, hp.hsrc, hp.hwC, hp.dDS, hp.dXS, hp.dCS, hp.dCD, hp.dCX, hp.mode, by simp, rfl, rfl⟩

end VG.Proof.Aes.X86_64
