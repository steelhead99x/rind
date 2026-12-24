module
public import Rind.X86_64.Asm
public import Rind.X86_64.Taint
public import Rind.X86_64.AesModesSpec
public import Rind.X86_64.VaesRound
public import Rind.ValeBytes
public import RindIsa.X86_64.AesHwCbc
import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

/-!
# The serial AES-CBC encryption loop of aws-lc's `aes_hw_cbc_encrypt`

`encLoop_run` is the HOL Light lemma `ENC_LOOP`
(`proofs/hol-light/x86_64/aes_hw_cbc_encrypt.ml`) for `encLoop`
(`RindIsa/X86_64/AesHwCbc.lean`), bytes `0x30` to `0x70` of the function,
in rind's model of x86_64. Entered with `rdi = rsi = buf` holding the `n ≥ 1`
blocks `inp`, `rdx = 16 n - 16`, `rcx = r11 = key` holding the `r + 2` round
keys `ks`, `eax = r10d = r`, and the chaining value `iv` in `xmm2`, it
leaves block `i` of `buf` the CBC ciphertext `cbcEnc ks iv inp i` (SP
800-38A §6.2: `C_i = CIPH_K(P_i ⊕ C_{i-1})`, `C_{-1} = iv`) of HOL Light's
`aes_hw_encrypt` (`aesHwEncrypt`, `Rind/X86_64/AesModesSpec.lean`, which
the axiom `hw_encrypt_generated` states its result in), `xmm2` the last
ciphertext block, and `rdx = -16`. It changes only `rax`, `rcx`, `rdx`,
`rsi`, `rdi`, the flags, `xmm0`–`xmm3`, and the `16 n` bytes of `buf`, whose
blocks it reads each just before writing it, so the routine runs in place.
The entry facts are what the function's prologue establishes; the HOL Light
proof of the whole function (`ENC_CORE`) still stands, so this proves the
loop again rather than retiring that proof.

`encLoop_constant_time`: its branches and addresses depend only on `rdi`,
`rsi`, `rdx`, `rcx`, `r11`, `rax`, and `r10`, so not on the key, the data, or
the chaining value. The HOL Light proofs state no leakage.
-/

open VG VG.X86_64 Rind.X86_64.AesHwCbc rind.x86_64.taint rind.x86_64.asm rind.vale

set_option linter.unusedSimpArgs false

namespace rind.x86_64.aeshwcbc

/-! ## The specification -/

/-- The chaining value before block `i`. -/
def chain (ks : List Quad32) (iv : Quad32) (inp : Nat → Quad32) : Nat → Quad32
  | 0 => iv
  | i + 1 => cbcEnc ks iv inp i

/-! ## Addresses -/

/-- Block `i` of a buffer, or round key `i` of a schedule, at `p`. -/
def blockAt (p : Addr) (i : Nat) : Addr := p + BitVec.ofNat 64 (16 * i)

theorem blockAt_succ (p : Addr) (i : Nat) : blockAt p i + 16 = blockAt p (i + 1) := by
  simp only [blockAt, BitVec.add_assoc, Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
  rfl

theorem blockAt_zero (p : Addr) : blockAt p 0 = p := by simp [blockAt]

section
variable (g : VG.X86_64.State) (b : Reg)
theorem ea_at0 : g.ea (at_ b 0) = g.gpr b := by simp [at_, VG.X86_64.State.ea]
theorem ea_at16 : g.ea (at_ b 16) = g.gpr b + 16 := by simp [at_, VG.X86_64.State.ea]
theorem ea_at32 : g.ea (at_ b 32) = g.gpr b + 32 := by simp [at_, VG.X86_64.State.ea]
end

/-! ## Folded updates -/

section
variable (s : VG.X86_64.State) (d : XReg) (v : BitVec 128)
@[simp] theorem gpr_setXmm : (s.setXmm d v).gpr = s.gpr := rfl
@[simp] theorem mem_setXmm : (s.setXmm d v).mem = s.mem := rfl
@[simp] theorem rd_setXmm : (s.setXmm d v).rd = s.rd := rfl
@[simp] theorem wr_setXmm : (s.setXmm d v).wr = s.wr := rfl
@[simp] theorem cf_setXmm : (s.setXmm d v).cf = s.cf := rfl
@[simp] theorem zf_setXmm : (s.setXmm d v).zf = s.zf := rfl
@[simp] theorem others_setXmm : others (s.setXmm d v) = others s := rfl
@[simp] theorem xmm_setXmm (r : XReg) : (s.setXmm d v).xmm r = if r = d then v else s.xmm r := rfl
end

section
variable (s : VG.X86_64.State) (a : Addr) (v : BitVec 128)
theorem load128_of (h : InRegions (s.rd ++ s.wr) a 16) : s.load128 a = some (s.mem.readW a 128) := by
  simp [VG.X86_64.State.load128, h]
theorem store128_of (h : InRegions s.wr a 16) :
    s.store128 a v = some (setMem s (s.mem.writeW a v)) := by
  simp [VG.X86_64.State.store128, h, setMem]
end

@[simp] theorem xmm_setReg32 (s : VG.X86_64.State) (d : Reg) (v : BitVec 32) :
    (s.setReg32 d v).xmm = s.xmm := rfl

/-- A middle round of `AESENC` is Vale's `eval_round`. -/
theorem aesenc_eq (x k : Quad32) : XBinOp.eval .aesenc x k = evalRound x k := by
  rw [rind.x86_64.vaes.aesenc_eq, evalRound, subBytes_shiftRows]

/-- The last round of `AESENCLAST`, as `aesHwEncrypt` ends. -/
theorem aesenclast_eq (x k : Quad32) : XBinOp.eval .aesenclast x k = shiftRows (subBytes x) ^^^ k := by
  rw [rind.x86_64.vaes.aesenclast_eq, subBytes_shiftRows]

/-! ## The blocks -/

/-- What a block leaves of the state: the general registers but `gs`, the
SSE registers but `xs`, and the rest but memory and the flags. -/
structure Keeps (s t : S) (gs : List Reg) (xs : List XReg) : Prop where
  gpr : ∀ r, r ∉ gs → t.vg.gpr r = s.vg.gpr r
  xmm : ∀ x, x ∉ xs → t.vg.xmm x = s.vg.xmm x
  others : others t.vg = others s.vg
  wr : t.vg.wr = s.vg.wr
  lo : t.lo = s.lo
  k : t.k = s.k

theorem Keeps.refl (s : S) (gs : List Reg) (xs : List XReg) : Keeps s s gs xs :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Keeps.trans {s₁ s₂ s₃ : S} {gs : List Reg} {xs : List XReg} (h₁ : Keeps s₁ s₂ gs xs)
    (h₂ : Keeps s₂ s₃ gs xs) : Keeps s₁ s₃ gs xs :=
  ⟨fun r hr => (h₂.gpr r hr).trans (h₁.gpr r hr), fun x hx => (h₂.xmm x hx).trans (h₁.xmm x hx),
    h₂.others.trans h₁.others, h₂.wr.trans h₁.wr, h₂.lo.trans h₁.lo, h₂.k.trans h₁.k⟩

theorem Keeps.mono {s t : S} {gs gs' : List Reg} {xs xs' : List XReg} (h : Keeps s t gs xs)
    (hg : ∀ r ∈ gs, r ∈ gs') (hx : ∀ x ∈ xs, x ∈ xs') : Keeps s t gs' xs' :=
  ⟨fun r hr => h.gpr r fun h' => hr (hg r h'), fun x hx' => h.xmm x fun h' => hx' (hx x h'),
    h.others, h.wr, h.lo, h.k⟩

theorem Keeps.rd {s t : S} {gs : List Reg} {xs : List XReg} (h : Keeps s t gs xs) : t.vg.rd = s.vg.rd :=
  congrArg (fun x => x.2.2.2.2.2.1) h.others

/-- The registers the loop changes. -/
abbrev loopRegs : List Reg := [.rax, .rcx, .rdx, .rsi, .rdi]

/-- The SSE registers the loop changes. -/
abbrev loopXmms : List XReg := [.xmm0, .xmm1, .xmm2, .xmm3]

set_option hygiene false in
/-- Run a block of the loop one instruction at a time. -/
macro "cbc_run " "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
    simp only [$xs,*, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs,
      srcAddrs, VG.X86_64.exec, execAlu, readSrc, readSrc32, XOp.exec, VG.X86_64.State.setReg32,
      Option.map_some, Option.bind_some, ea_at0, ea_at16, ea_at32, gpr_setReg, mem_setReg, rd_setReg, wr_setReg,
      cf_setReg, gpr_arithFlags, mem_arithFlags, rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags,
      rd_setFlags, wr_setFlags, gpr_setMem, mem_setMem, rd_setMem, wr_setMem, gpr_setXmm, mem_setXmm,
      rd_setXmm, wr_setXmm, xmm_setXmm, xmm_setReg, reduceCtorEq, ↓reduceIte, List.map_nil, List.map_cons,
      List.append_nil, List.nil_append, List.cons_append])

/-- `round`: an `AESENC` round with the key in `xmm1`, the count in `eax`
down by one, and the round key at `rcx` into `xmm1`. -/
theorem round_step (t : S) (a : Addr) (hrcx : t.vg.gpr .rcx = a)
    (hin : InRegions (t.vg.rd ++ t.vg.wr) a 16) :
    ∃ u, execBlock I round t = some (u, [.addr a]) ∧
      u.vg.xmm .xmm2 = evalRound (t.vg.xmm .xmm2) (t.vg.xmm .xmm1) ∧
      u.vg.xmm .xmm1 = t.vg.mem.readW a 128 ∧
      u.vg.gpr .rcx = a + 16 ∧
      u.vg.gpr .rax = ((t.vg.gpr .rax).setWidth 32 - 1).setWidth 64 ∧
      u.vg.zf = some ((t.vg.gpr .rax).setWidth 32 - 1 == 0) ∧
      u.vg.mem = t.vg.mem ∧ Keeps t u [.rax, .rcx] [.xmm1, .xmm2] := by
  apply ex_of_eq
  · rw [execBlock_acc]
    cbc_run [Rind.X86_64.AesHwCbc.round, hrcx, VG.X86_64.State.load128, hin]
    rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, fun x hx => ?_, rfl, rfl, rfl, rfl⟩⟩
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at *
    all_goals simp_all [aesenc_eq, arithFlags]

/-- `head`: load the block at `rdi` and round keys 0 and 1 at `rcx`, XOR
the block with round key 0 and into `xmm2`, and step `rdi` a block and
`rcx` two. -/
theorem head_step (t : S) (b k : Addr) (hrdi : t.vg.gpr .rdi = b) (hrcx : t.vg.gpr .rcx = k)
    (hb : InRegions (t.vg.rd ++ t.vg.wr) b 16) (hk0 : InRegions (t.vg.rd ++ t.vg.wr) k 16)
    (hk1 : InRegions (t.vg.rd ++ t.vg.wr) (k + 16) 16) :
    ∃ u, execBlock I head t = some (u, [.addr b, .addr k, .addr (k + 16)]) ∧
      u.vg.xmm .xmm2 = t.vg.xmm .xmm2 ^^^ (t.vg.mem.readW b 128 ^^^ t.vg.mem.readW k 128) ∧
      u.vg.xmm .xmm1 = t.vg.mem.readW (k + 16) 128 ∧
      u.vg.gpr .rdi = b + 16 ∧ u.vg.gpr .rcx = k + 32 ∧
      u.vg.mem = t.vg.mem ∧ u.vg.cf = t.vg.cf ∧ Keeps t u [.rcx, .rdi] loopXmms := by
  apply ex_of_eq
  · rw [execBlock_acc]
    cbc_run [head, hrdi, hrcx, VG.X86_64.State.load128, hb, hk0, hk1]
    rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, fun x hx => ?_, rfl, rfl, rfl, rfl⟩⟩
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at *
    all_goals simp_all [XBinOp.eval]

/-- `store`: the last round with the key in `xmm1`, `eax` from `r10d`, `rcx`
from `r11`, `xmm2` to the block at `rsi`, `rsi` a block on, and `rdx` down
by 16. -/
theorem store_step (t : S) (b : Addr) (hrsi : t.vg.gpr .rsi = b) (hb : InRegions t.vg.wr b 16) :
    let c := shiftRows (subBytes (t.vg.xmm .xmm2)) ^^^ t.vg.xmm .xmm1
    ∃ u, execBlock I store t = some (u, [.addr b]) ∧
      u.vg.xmm .xmm2 = c ∧
      u.vg.gpr .rax = ((t.vg.gpr .r10).setWidth 32).setWidth 64 ∧
      u.vg.gpr .rcx = t.vg.gpr .r11 ∧ u.vg.gpr .rsi = b + 16 ∧
      u.vg.gpr .rdx = t.vg.gpr .rdx - 16 ∧
      u.vg.cf = some (decide ((t.vg.gpr .rdx).toNat < 16)) ∧
      u.vg.mem = t.vg.mem.writeW b c ∧ Keeps t u [.rax, .rcx, .rdx, .rsi] [.xmm2] := by
  intro c
  apply ex_of_eq
  · rw [execBlock_acc]
    cbc_run [store, hrsi, aesenclast_eq, VG.X86_64.State.store128, hb]
    rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨fun r hr => ?_, fun x hx => ?_, rfl, rfl, rfl, rfl⟩⟩
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at *
    all_goals simp_all [arithFlags, c]

/-! ## The rounds -/

/-- Round keys `1` to `j` of `ks` on `x`. -/
def partial_ (ks : List Quad32) (x : Quad32) (j : Nat) : Quad32 := ((ks.drop 1).take j).foldl evalRound x

theorem partial_succ (ks : List Quad32) (x : Quad32) {j : Nat} (hj : j + 1 < ks.length) :
    partial_ ks x (j + 1) = evalRound (partial_ ks x j) ks[j + 1]! := by
  simp only [partial_, List.take_add_one, List.foldl_append]
  rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
  simp [Nat.add_comm 1 j, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show j + 1 < ks.length by omega)]

/-- The key schedule at `key`, readable, in the state `t`. -/
structure Keys (t : S) (key : Addr) (ks : List Quad32) : Prop where
  read : ∀ j < ks.length, InRegions (t.vg.rd ++ t.vg.wr) (blockAt key j) 16
  val : ∀ j < ks.length, t.vg.mem.readW (blockAt key j) 128 = ks[j]!

theorem Keys.of_keeps {s t : S} {key : Addr} {ks : List Quad32} {gs : List Reg} {xs : List XReg}
    (h : Keys s key ks) (hk : Keeps s t gs xs) (hm : t.vg.mem = s.vg.mem) : Keys t key ks :=
  ⟨fun j hj => by rw [hk.rd, hk.wr]; exact h.read j hj, fun j hj => by rw [hm]; exact h.val j hj⟩

/-- The rounds' progress after `j` of them, from `t₀` with `x` in `xmm2`. -/
structure RInv (t₀ : S) (key : Addr) (ks : List Quad32) (x : Quad32) (r j : Nat) (t : S) : Prop where
  rax : t.vg.gpr .rax = BitVec.ofNat 64 (r - j)
  rcx : t.vg.gpr .rcx = blockAt key (j + 2)
  x1 : t.vg.xmm .xmm1 = ks[j + 1]!
  x2 : t.vg.xmm .xmm2 = partial_ ks x j
  mem : t.vg.mem = t₀.vg.mem
  keeps : Keeps t₀ t [.rax, .rcx] [.xmm1, .xmm2]

/-- The rounds' trace: round key `j + 2` loaded in round `j`. -/
def roundTrace (key : Addr) (j : Nat) : List Leak := [.addr (blockAt key (j + 2))]

theorem rounds_iteration (t₀ : S) (key : Addr) (ks : List Quad32) (x : Quad32) (r : Nat)
    (hks : ks.length = r + 2) (hr : r < 2 ^ 32) (keys : Keys t₀ key ks)
    (j : Nat) (t : S) (inv : RInv t₀ key ks x r j t) (hj : j < r) :
    ∃ u, Exec I (.block round) t (roundTrace key j) u ∧
      I.eval (.vg .ne) u = some (decide (j + 1 < r)) ∧ RInv t₀ key ks x r (j + 1) u := by
  have kt := keys.of_keeps inv.keeps inv.mem
  obtain ⟨u, e, x2, x1, rcx, rax, zf, mem, keeps⟩ :=
    round_step t (blockAt key (j + 2)) inv.rcx (kt.read _ (by omega))
  have cnt : (t.vg.gpr .rax).setWidth 32 - 1 = BitVec.ofNat 32 (r - (j + 1)) := by
    rw [inv.rax]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, show (1 : BitVec 32).toNat = 1 by decide, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  refine ⟨u, .block e, ?_, ⟨?_, ?_, ?_, ?_, ?_, inv.keeps.trans keeps⟩⟩
  · change (u.vg.zf.map fun z => !z) = _
    rw [zf, cnt]
    simp only [Option.map_some, Option.some.injEq]
    have : (BitVec.ofNat 32 (r - (j + 1)) == 0) = decide (r - (j + 1) = 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
        show (0 : BitVec 32).toNat = 0 by decide, Nat.mod_eq_of_lt (by omega)]
    rw [this]
    by_cases h : j + 1 < r <;> simp [h] <;> omega
  · rw [rax, cnt]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [rcx, blockAt_succ]
  · rw [x1, kt.val _ (by omega)]
  · rw [x2, inv.x2, inv.x1, partial_succ ks x (by omega)]
  · rw [mem, inv.mem]

/-- The `r` rounds from round key 1 in `xmm1`, `rcx` at round key 2, and
`eax = r`. -/
theorem rounds_run (t : S) (key : Addr) (ks : List Quad32) (r : Nat) (hks : ks.length = r + 2)
    (hr0 : 0 < r) (hr : r < 2 ^ 32) (keys : Keys t key ks)
    (hrax : t.vg.gpr .rax = BitVec.ofNat 64 r) (hrcx : t.vg.gpr .rcx = blockAt key 2)
    (hx1 : t.vg.xmm .xmm1 = ks[1]!) :
    ∃ u, Exec I rounds t (loopTrace (roundTrace key) 1 0 (r - 1)) u ∧
      RInv t key ks (t.vg.xmm .xmm2) r r u := by
  have := loop_ok (RInv t key ks (t.vg.xmm .xmm2) r) (· < r) (fun j => decide (j + 1 < r))
    (roundTrace key) 1 (rounds_iteration t key ks _ r hks hr keys) (r - 1) 0 t
    ⟨by simpa using hrax, by simpa using hrcx, by simpa using hx1, by simp [partial_], rfl,
      Keeps.refl _ _ _⟩
    (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  simpa [rounds, show r - 1 + 1 = r by omega] using this

/-- `aesHwEncrypt` as the loop computes it: round key 0 XORed in, the
rounds `partial_` gives, and the last round with round key `r + 1`. -/
theorem aesHwEncrypt_eq (ks : List Quad32) (r : Nat) (hks : ks.length = r + 2) (b : Quad32) :
    aesHwEncrypt ks b = shiftRows (subBytes (partial_ ks (b ^^^ ks[0]!) r)) ^^^ ks[r + 1]! := by
  have htl : ks.tail.dropLast = (ks.drop 1).take r := by
    rw [List.dropLast_eq_take, ← List.drop_one]
    simp [hks]
  have hhd : ks.head! = ks[0]! := by
    cases ks with
    | nil => simp at hks
    | cons a l => rfl
  have hlast : ks.getLast! = ks[r + 1]! := by
    rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, hks]
    simp [List.getElem!_eq_getElem?_getD]
  rw [aesHwEncrypt, htl, hhd, hlast, partial_]

/-! ## The loop -/

/-- The loop's state before block `i`. -/
structure EInv (s : S) (key buf : Addr) (ks : List Quad32) (r n : Nat) (iv : Quad32) (inp : Nat → Quad32)
    (i : Nat) (t : S) : Prop where
  rdi : t.vg.gpr .rdi = blockAt buf i
  rsi : t.vg.gpr .rsi = blockAt buf i
  rdx : t.vg.gpr .rdx = BitVec.ofNat 64 (16 * n) - BitVec.ofNat 64 (16 * (i + 1))
  rcx : t.vg.gpr .rcx = key
  r11 : t.vg.gpr .r11 = key
  rax : t.vg.gpr .rax = BitVec.ofNat 64 r
  r10 : t.vg.gpr .r10 = BitVec.ofNat 64 r
  x2 : t.vg.xmm .xmm2 = chain ks iv inp i
  done : ∀ j < i, t.vg.mem.readW (blockAt buf j) 128 = cbcEnc ks iv inp j
  todo : ∀ j < n, i ≤ j → t.vg.mem.readW (blockAt buf j) 128 = inp j
  outside : ∀ a, Mem.Sep a 1 buf (16 * n) → t.vg.mem a = s.vg.mem a
  keeps : Keeps s t loopRegs loopXmms

/-- The trace of block `i`. -/
def blockTrace (key buf : Addr) (r i : Nat) : List Leak :=
  [.addr (blockAt buf i), .addr key, .addr (key + 16)] ++ loopTrace (roundTrace key) 1 0 (r - 1) ++
    [.addr (blockAt buf i)]

/-- Distinct blocks of a buffer that does not wrap are apart. -/
theorem blocks_sep (buf : Addr) {n i j : Nat} (hn : 16 * n < 2 ^ 64) (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    Mem.Sep (blockAt buf j) 16 (blockAt buf i) 16 := by
  intro x hx hx'
  simp only [blockAt] at hx hx'
  bv_omega

/-- A block of the buffer is apart from a byte outside it. -/
theorem outside_sep (buf a : Addr) {n i : Nat} (hn : 16 * n < 2 ^ 64) (hi : i < n)
    (ha : Mem.Sep a 1 buf (16 * n)) : Mem.Sep a 1 (blockAt buf i) 16 := by
  intro x hx hx'
  apply ha x hx
  simp only [blockAt] at hx'
  bv_omega

/-- Round keys apart from the buffer. -/
def KeysApart (key buf : Addr) (r n : Nat) : Prop := ∀ k < r + 2, ∀ x, (x - blockAt key k).toNat < 16 → Mem.Sep x 1 buf (16 * n)

theorem readW_outside {m m' : Mem} {p : Addr} (h : ∀ x, (x - p).toNat < 16 → m' x = m x) :
    m'.readW p 128 = m.readW p 128 := by
  simp only [Mem.readW]
  congr 1
  exact Mem.read_congr fun i hi => h _ (by rw [Mem.sub_ofNat_toNat p (by omega)]; exact hi)

theorem block_iteration (s : S) (key buf : Addr) (ks : List Quad32) (r n : Nat) (iv : Quad32)
    (inp : Nat → Quad32) (hks : ks.length = r + 2) (hr0 : 0 < r) (hr : r < 2 ^ 32) (hn : 16 * n < 2 ^ 64)
    (keys : Keys s key ks) (apart : KeysApart key buf r n)
    (hbuf : ∀ i < n, InRegions s.vg.wr (blockAt buf i) 16)
    (i : Nat) (t : S) (inv : EInv s key buf ks r n iv inp i t) (hi : i < n) :
    ∃ u, Exec I block t (blockTrace key buf r i) u ∧
      I.eval (.vg .ae) u = some (decide (i + 1 < n)) ∧ EInv s key buf ks r n iv inp (i + 1) u := by
  -- The key schedule is intact: the loop writes only the buffer.
  have keyt : Keys t key ks := by
    refine ⟨fun j hj => by rw [inv.keeps.rd, inv.keeps.wr]; exact keys.read j hj, fun j hj => ?_⟩
    rw [← keys.val j hj]
    exact readW_outside fun x hx => inv.outside x (apart j (by omega) x hx)
  have k0 := keyt.read 0 (by omega)
  have k1 := keyt.read 1 (by omega)
  rw [blockAt_zero] at k0
  have hk1 : blockAt key 1 = key + 16 := by simp [blockAt]
  rw [hk1] at k1
  have bt : InRegions t.vg.wr (blockAt buf i) 16 := by rw [inv.keeps.wr]; exact hbuf i hi
  have bt' : InRegions (t.vg.rd ++ t.vg.wr) (blockAt buf i) 16 :=
    by obtain ⟨reg, hreg, h⟩ := bt; exact ⟨reg, List.mem_append_right _ hreg, h⟩
  obtain ⟨u₁, e₁, h2, h1, hdi, hcx, hm₁, hcf₁, kp₁⟩ :=
    head_step t (blockAt buf i) key inv.rdi inv.rcx bt' k0 k1
  have keyu : Keys u₁ key ks := keyt.of_keeps kp₁ hm₁
  obtain ⟨u₂, e₂, ri⟩ := rounds_run u₁ key ks r hks hr0 hr keyu
    (by rw [kp₁.gpr _ (by decide), inv.rax]) (by rw [hcx]; simp [blockAt])
    (by rw [h1, ← hk1, keyt.val 1 (by omega)])
  have bu : InRegions u₂.vg.wr (blockAt buf i) 16 := by
    rw [ri.keeps.wr, kp₁.wr]; exact bt
  obtain ⟨u, e₃, c2, cax, ccx, csi, cdx, ccf, cm, kp₃⟩ :=
    store_step u₂ (blockAt buf i) (by rw [ri.keeps.gpr _ (by decide), kp₁.gpr _ (by decide), inv.rsi]) bu
  -- The ciphertext block.
  have hc : shiftRows (subBytes (u₂.vg.xmm .xmm2)) ^^^ u₂.vg.xmm .xmm1 = cbcEnc ks iv inp i := by
    have key0 := keyt.val 0 (by omega)
    rw [blockAt_zero] at key0
    rw [ri.x2, ri.x1, h2, inv.x2, inv.todo i hi (le_refl _), key0]
    have hx : chain ks iv inp i ^^^ (inp i ^^^ ks[0]!) = (inp i ^^^ chain ks iv inp i) ^^^ ks[0]! := by
      ac_rfl
    rw [hx, ← aesHwEncrypt_eq ks r hks]
    cases i <;> rfl
  have mem₂ : u₂.vg.mem = t.vg.mem := by rw [ri.mem, hm₁]
  have kp : Keeps t u loopRegs loopXmms :=
    (kp₁.mono (by decide) (fun _ h => h)).trans
      ((ri.keeps.mono (by decide) (by decide)).trans (kp₃.mono (by decide) (by decide)))
  have rdx₂ : u₂.vg.gpr .rdx = t.vg.gpr .rdx := by
    rw [ri.keeps.gpr _ (by decide), kp₁.gpr _ (by decide)]
  have run := Exec.seq (Exec.block e₁) (Exec.seq e₂ (Exec.block e₃))
  refine ⟨u, by simpa only [blockTrace, block, List.append_assoc] using run, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    inv.keeps.trans kp⟩⟩
  · change (u.vg.cf.map fun c => !c) = _
    rw [ccf, rdx₂, inv.rdx]
    simp only [Option.map_some, Option.some.injEq]
    have h16 : (BitVec.ofNat 64 (16 * n) - BitVec.ofNat 64 (16 * (i + 1))).toNat = 16 * n - 16 * (i + 1) := by
      rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega)]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h16]
    by_cases h : i + 1 < n <;> simp [h] <;> omega
  · rw [kp₃.gpr _ (by decide), ri.keeps.gpr _ (by decide), hdi, blockAt_succ]
  · rw [csi, blockAt_succ]
  · rw [cdx, rdx₂, inv.rdx, BitVec.sub_sub]
    congr 1
    rw [Nat.mul_add 16 (i + 1) 1, Nat.mul_one, BitVec.ofNat_add]
    rfl
  · rw [ccx, ri.keeps.gpr _ (by decide), kp₁.gpr _ (by decide), inv.r11]
  · rw [kp₃.gpr _ (by decide), ri.keeps.gpr _ (by decide), kp₁.gpr _ (by decide), inv.r11]
  · rw [cax, ri.keeps.gpr _ (by decide), kp₁.gpr _ (by decide), inv.r10]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [kp₃.gpr _ (by decide), ri.keeps.gpr _ (by decide), kp₁.gpr _ (by decide), inv.r10]
  · rw [c2, hc]; rfl
  · intro j hj
    rw [cm, mem₂, hc]
    by_cases hji : j = i
    · subst hji
      exact Mem.readW_writeW_self _ _ 16 _ (by decide)
    · rw [Mem.readW_writeW_sep (blocks_sep buf hn hi (show j < n by omega) (Ne.symm hji)) (by decide)]
      exact inv.done j (by omega)
  · intro j hj hij
    rw [cm, mem₂, Mem.readW_writeW_sep (blocks_sep buf hn hi hj (by omega)) (by decide)]
    exact inv.todo j hj (by omega)
  · intro a ha
    rw [cm, mem₂]
    have := outside_sep buf a hn hi ha
    rw [← inv.outside a ha]
    unfold Mem.writeW
    exact Mem.write_apply (this a (by simp))

/-- `ENC_LOOP`: the loop encrypts the `n` blocks at `buf` in place. -/
theorem encLoop_run (s : S) (key buf : Addr) (ks : List Quad32) (r n : Nat) (iv : Quad32)
    (inp : Nat → Quad32) (hr : r = 9 ∨ r = 11 ∨ r = 13) (hks : ks.length = r + 2) (hn0 : n ≠ 0)
    (hn : 16 * n < 2 ^ 64) (keys : Keys s key ks) (apart : KeysApart key buf r n)
    (hbuf : ∀ i < n, InRegions s.vg.wr (blockAt buf i) 16)
    (hinp : ∀ i < n, s.vg.mem.readW (blockAt buf i) 128 = inp i)
    (hrdi : s.vg.gpr .rdi = buf) (hrsi : s.vg.gpr .rsi = buf)
    (hrdx : s.vg.gpr .rdx = BitVec.ofNat 64 (16 * n) - 16)
    (hrcx : s.vg.gpr .rcx = key) (hr11 : s.vg.gpr .r11 = key)
    (hrax : s.vg.gpr .rax = BitVec.ofNat 64 r) (hr10 : s.vg.gpr .r10 = BitVec.ofNat 64 r)
    (hx2 : s.vg.xmm .xmm2 = iv) :
    ∃ t, Exec I encLoop s (loopTrace (blockTrace key buf r) 1 0 (n - 1)) t ∧
      t.vg.gpr .rdx = BitVec.ofNat 64 (2 ^ 64 - 16) ∧
      t.vg.xmm .xmm2 = cbcEnc ks iv inp (n - 1) ∧
      (∀ i < n, t.vg.mem.readW (blockAt buf i) 128 = cbcEnc ks iv inp i) ∧
      (∀ a, Mem.Sep a 1 buf (16 * n) → t.vg.mem a = s.vg.mem a) ∧
      Keeps s t loopRegs loopXmms := by
  have hr0 : 0 < r := by omega
  have hr32 : r < 2 ^ 32 := by omega
  obtain ⟨t, e, inv⟩ := loop_ok (EInv s key buf ks r n iv inp) (· < n) (fun i => decide (i + 1 < n))
    (blockTrace key buf r) 1 (block_iteration s key buf ks r n iv inp hks hr0 hr32 hn keys apart hbuf) (n - 1) 0 s
    ⟨by rw [hrdi, blockAt_zero], by rw [hrsi, blockAt_zero], by rw [hrdx]; rfl, hrcx, hr11, hrax, hr10,
      by rw [hx2]; rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj _ => hinp j hj,
      fun _ _ => rfl, Keeps.refl _ _ _⟩
    (fun i hi => by omega) (fun i hi => by simp; omega) (by simp; omega)
  have hn' : 0 + 1 * (n - 1 + 1) = n := by omega
  rw [hn'] at inv
  refine ⟨t, e, ?_, ?_, fun i hi => inv.done i hi, inv.outside, inv.keeps⟩
  · rw [inv.rdx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [inv.x2]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl

/-! ## Constant time -/

/-- `rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r10`, and `r11` public. -/
def encStart : Taint := entry [.rax, .rcx, .rdx, .rsi, .rdi, .r10, .r11]

/-- Two runs agree on the registers that drive the loop. -/
def EncPub (s t : Rind.X86_64.State) : Prop :=
  ∀ r ∈ [Reg.rax, .rcx, .rdx, .rsi, .rdi, .r10, .r11], s.vg.gpr r = t.vg.gpr r

theorem agree_of_encPub {s t : Rind.X86_64.State} (h : EncPub s t) : Agree [] encStart s t := by
  refine Agree.of_agreeV ⟨fun r hr => ?_, fun hf => absurd hf (by decide), fun hf => absurd hf (by decide),
    fun _ hn => (List.not_mem_nil hn).elim⟩ rfl
  cases r <;> first | exact absurd hr (by decide) | exact h _ (by decide)

theorem check_encLoop : (check [] encLoop encStart).isSome = true := by decide +kernel

/-- The loop's branches and addresses agree whatever the key, data, and
chaining value. -/
theorem encLoop_constant_time : ConstantTime Rind.X86_64.isa (fun _ => True) EncPub encLoop := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.mp check_encLoop
  exact fun s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ hp e₁ e₂ =>
    constantTime_of_check h s₁ s₂ t₁ t₂ s₁' s₂' p₁ p₂ (agree_of_encPub hp) e₁ e₂

end rind.x86_64.aeshwcbc

/-- info: 'rind.x86_64.aeshwcbc.encLoop_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aeshwcbc.encLoop_run

/-- info: 'rind.x86_64.aeshwcbc.encLoop_constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.aeshwcbc.encLoop_constant_time
