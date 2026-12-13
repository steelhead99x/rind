module
public import Rind.X86_64.AesGcmAvx512Full
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512
open Rind.X86_64.AesGcmAvx512
open rind.vale
open rind.simd
open rind.x86_64.aesgcmavx2asm (roundAddr readW_writeW_apart inRegions_wr inRegions_sub loop_run cmp_eq foldLane
  foldLane_xor)

/-!
# The AVX-512 kernels' remainder

After the main loop fewer than 256 bytes remain. Both kernels cipher and
hash whole 64-byte vectors, then mask the last partial one, and reduce the
four lanes' products, each block's under the power for the blocks left.
-/

namespace rind.x86_64.aesgcmavx512asm

theorem zlane_flags (s : G) (x : BitVec 64) (cf ofl : Bool) (v : XReg) (i : Nat) :
    (arithFlags s x cf ofl).zlane v i = s.zlane v i := rfl

/-! ## Memory and lanes as bytes -/

theorem byte_lane128 (x : BitVec 512) (i b : Nat) (hb : b < 16) :
    rind.vale.byte (lane128 x i) b = x.extractLsb' (8 * (16 * i + b)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [rind.vale.byte, lane128, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    show 8 * b + k < 128 by omega]
  congr 1
  omega

theorem extract_readW (mem : Mem) (a : Addr) (w q : Nat) (hq : 8 * q + 8 ≤ w) :
    (mem.readW a w).extractLsb' (8 * q) 8 = mem (a + BitVec.ofNat 64 q) := by
  rw [← VG.Mem.extractLsb'_read mem a (n := w / 8) (j := q) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [Mem.readW, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  simp only [show 8 * q + k < w by omega, decide_true, Bool.true_and]

theorem extract_ofLanes128 (f : Nat → BitVec 128) (q : Nat) (hq : q < 64) :
    (ofLanes128 f).extractLsb' (8 * q) 8 = rind.vale.byte (f (q / 16)) (q % 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', rind.vale.byte, getLsbD_ofLanes128, hk, decide_true, Bool.true_and]
  rw [show (8 * q + k) / 128 = q / 16 by omega, show (8 * q + k) % 128 = 8 * (q % 16) + k by omega]
  simp [show 8 * q + k < 512 by omega]

theorem lane128_readW (mem : Mem) (a : Addr) (i : Nat) (hi : i < 4) :
    lane128 (mem.readW a 512) i = mem.readW (a + BitVec.ofNat 64 (16 * i)) 128 := by
  apply eq_of_byte_eq
  intro b hb
  rw [byte_lane128 _ _ _ hb, extract_readW _ _ _ _ (by omega), rind.vale.byte, extract_readW _ _ _ _ (by omega),
    BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem extract_writeW512 (mem : Mem) (a x : Addr) (v : BitVec 512) :
    mem.writeW a v x = if (x - a).toNat < 64 then v.extractLsb' (8 * (x - a).toNat) 8 else mem x := by
  simp only [Mem.writeW, Mem.write]
  split
  · apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    simp only [show 8 * (x - a).toNat + k < 512 by omega, decide_true, Bool.true_and]
  · rfl

theorem writeVectors_apply (mem₀ : Mem) (buf : Addr) (f : Nat → BitVec 512) (t : Nat) (ht : 64 * t ≤ 2 ^ 64)
    (x : Addr) :
    writeVectors mem₀ buf f t x = if (x - buf).toNat < 64 * t then
      (f ((x - buf).toNat / 64)).extractLsb' (8 * ((x - buf).toNat % 64)) 8 else mem₀ x := by
  induction t with
  | zero => simp [writeVectors]
  | succ t ih =>
    rw [writeVectors, extract_writeW512]
    by_cases h : (x - buf).toNat < 64 * t
    · have : ¬ (x - (buf + BitVec.ofNat 64 (64 * t))).toNat < 64 := by bv_omega
      rw [ite_eq_right this, ih (by omega), ite_eq_left h, ite_eq_left (by omega)]
    · by_cases h' : (x - buf).toNat < 64 * (t + 1)
      · have e : (x - (buf + BitVec.ofNat 64 (64 * t))).toNat = (x - buf).toNat % 64 := by bv_omega
        rw [ite_eq_left (by omega), ite_eq_left h', e, show (x - buf).toNat / 64 = t by omega]
      · have : ¬ (x - (buf + BitVec.ofNat 64 (64 * t))).toNat < 64 := by bv_omega
        rw [ite_eq_right this, ih (by omega), ite_eq_right h, ite_eq_right h']

theorem addr_add (buf : Addr) (a b : Nat) :
    buf + BitVec.ofNat 64 a + BitVec.ofNat 64 b = buf + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- The `len` bytes at `buf` XORed with GCTR's keystream from the counter blocks `j` on. -/
def cipherMem (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat) (mem₀ : Mem) (buf : Addr)
    (len : Nat) : Mem := fun x =>
  if (x - buf).toNat < len then
    mem₀ x ^^^ rind.vale.byte (aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + (x - buf).toNat / 16))))
      ((x - buf).toNat % 16)
  else mem₀ x

/-- The memory GHASH reads: the output when encrypting, the input when decrypting. -/
def ctMem (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat) (mem₀ : Mem)
    (buf : Addr) (len : Nat) : Mem :=
  if ENC then cipherMem alg kw icb j mem₀ buf len else mem₀

/-- Block `k` of the `len` bytes at `buf`, zero-padded past them. -/
def padBlock (mem : Mem) (buf : Addr) (len k : Nat) : Quad32 :=
  Mem.readW (fun x => if (x - buf).toNat < len then mem x else 0) (buf + BitVec.ofNat 64 (16 * k)) 128

theorem byte_padBlock (mem : Mem) (buf : Addr) (len k b : Nat) (hb : b < 16) (hk : 16 * k + 16 ≤ 2 ^ 64) :
    rind.vale.byte (padBlock mem buf len k) b =
      if 16 * k + b < len then mem (buf + BitVec.ofNat 64 (16 * k + b)) else 0 := by
  rw [rind.vale.byte, padBlock, extract_readW _ _ _ _ (by omega), BitVec.add_assoc, BitVec.ofNat_add_ofNat,
    VG.Mem.sub_ofNat_toNat _ (by omega)]

/-- Byte `q` of a zero-padded vector read. -/
theorem extract_masked (mem : Mem) (a : Addr) (n q : Nat) (hq : q < 64) :
    (Mem.readW (fun x => if (x - a).toNat < n then mem x else 0) a 512).extractLsb' (8 * q) 8 =
      if q < n then mem (a + BitVec.ofNat 64 q) else 0 := by
  rw [extract_readW _ _ _ _ (by omega), VG.Mem.sub_ofNat_toNat _ (by omega)]

/-- A full tail vector's ciphertext lanes are the buffer's padded blocks. -/
theorem full_ct (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat) (mem₀ : Mem)
    (buf : Addr) (len u i : Nat) (hu : 64 * u + 64 ≤ len) (hl : len < 2 ^ 64) (hi : i < 4) :
    lane128 (fullCt ENC alg kw icb j mem₀ buf u) i = padBlock (ctMem ENC alg kw icb j mem₀ buf len) buf len (4 * u + i) := by
  apply eq_of_byte_eq; intro b hb
  rw [byte_padBlock _ _ _ _ _ hb (by omega), ite_eq_left (by omega)]
  have e : 64 * u + (16 * i + b) = 16 * (4 * u + i) + b := by omega
  cases ENC
  · simp only [fullCt, ctMem, Bool.false_eq_true, ite_false]
    rw [byte_lane128 _ _ _ hb, extract_readW _ _ _ _ (by omega), addr_add, e]
  · simp only [fullCt, fullOut, ctMem, ite_true, cipherMem]
    rw [lane128_ofLanes128 _ _ hi, byte_xor, byte_lane128 _ _ _ hb, extract_readW _ _ _ _ (by omega), addr_add, e,
      VG.Mem.sub_ofNat_toNat _ (by omega), ite_eq_left (by omega), show (16 * (4 * u + i) + b) / 16 = 4 * u + i by omega,
      show (16 * (4 * u + i) + b) % 16 = b by omega, BitVec.xor_comm, Nat.add_assoc]

/-- The powers a full tail vector reads, `r8` past the table's first `16 - m` for `m` blocks. -/
theorem full_pow (mem : Mem) (r9 : Addr) (h : Quad32) (m u i : Nat) (hm : m ≤ 16) (hk : 4 * u + i < m) (hi : i < 4)
    (powers : ∀ b < 16, mem.readW (r9 + BitVec.ofNat 64 (16 * b)) 128 = pz h (16 - b)) :
    lane128 (mem.readW (r9 + BitVec.ofNat 64 (256 - 16 * m) + BitVec.ofNat 64 (64 * u)) 512) i =
      pz h (m - (4 * u + i)) := by
  rw [lane128_readW _ _ _ hi, addr_add, addr_add,
    show 256 - 16 * m + (64 * u + 16 * i) = 16 * (16 - m + 4 * u + i) by omega, powers _ (by omega)]
  congr 1; omega

/-- The masked powers the last vector reads: those of its blocks, then zero. -/
theorem partial_pow (mem : Mem) (r9 : Addr) (h : Quad32) (m nf i : Nat) (hm : m ≤ 16) (hnf : 4 * nf < m)
    (hi : i < 4) (powers : ∀ b < 16, mem.readW (r9 + BitVec.ofNat 64 (16 * b)) 128 = pz h (16 - b)) :
    let t := r9 + BitVec.ofNat 64 (256 - 16 * m) + BitVec.ofNat 64 (64 * nf)
    lane128 (Mem.readW (fun x => if (x - t).toNat < 16 * (m - 4 * nf) then mem x else 0) t 512) i =
      if 4 * nf + i < m then pz h (m - (4 * nf + i)) else 0 := by
  intro t
  apply eq_of_byte_eq; intro b hb
  rw [byte_lane128 _ _ _ hb, extract_masked _ _ _ _ (by omega)]
  by_cases hk : 4 * nf + i < m
  · rw [ite_eq_left (by omega), ite_eq_left hk, show m - (4 * nf + i) = 16 - (16 - m + 4 * nf + i) by omega,
      ← powers (16 - m + 4 * nf + i) (by omega), rind.vale.byte, extract_readW _ _ _ _ (by omega)]
    simp only [t, addr_add]
    congr 3; omega
  · rw [ite_eq_right (by omega), ite_eq_right hk]
    simp [rind.vale.byte]

theorem extract_and_mask (v : BitVec 512) (n q : Nat) (hn : n ≤ 64) (hq : q < 64) :
    (v &&& Rind.X86_64.byteMask (bytePrefixMask n)).extractLsb' (8 * q) 8 =
      if q < n then v.extractLsb' (8 * q) 8 else 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  rw [partial_ciphertext_padding _ _ hn _ (by omega), show (8 * q + k) / 8 = q by omega]
  split
  · simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  · simp

/-- The last vector's ciphertext lanes, masked when encrypting, are the buffer's padded blocks. -/
theorem partial_ct (ENC : Bool) (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat) (mem₀ mem : Mem)
    (buf : Addr) (len nf i : Nat) (hp : 64 * nf ≤ len) (hlen : len < 64 * nf + 64) (hl : len + 64 < 2 ^ 64)
    (hi : i < 4)
    (hmem : ∀ q < 64, mem (buf + BitVec.ofNat 64 (64 * nf + q)) = mem₀ (buf + BitVec.ofNat 64 (64 * nf + q))) :
    let src := buf + BitVec.ofNat 64 (64 * nf)
    let input := Mem.readW (fun x => if (x - src).toNat < len - 64 * nf then mem x else 0) src 512
    let result := ofLanes128 fun i =>
      aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + 4 * nf + i))) ^^^ lane128 input i
    let ct := if ENC then result &&& Rind.X86_64.byteMask (bytePrefixMask (len - 64 * nf)) else input
    lane128 ct i = padBlock (ctMem ENC alg kw icb j mem₀ buf len) buf len (4 * nf + i) := by
  intro src input result ct
  apply eq_of_byte_eq; intro b hb
  rw [byte_padBlock _ _ _ _ _ hb (by omega), byte_lane128 _ _ _ hb]
  have e : 64 * nf + (16 * i + b) = 16 * (4 * nf + i) + b := by omega
  have hin : input.extractLsb' (8 * (16 * i + b)) 8 =
      if 16 * i + b < len - 64 * nf then mem₀ (buf + BitVec.ofNat 64 (16 * (4 * nf + i) + b)) else 0 := by
    simp only [input, extract_masked _ _ _ _ (show 16 * i + b < 64 by omega), src, addr_add]
    split
    · rw [hmem _ (by omega), e]
    · rfl
  cases ENC
  · simp only [ct, ctMem, Bool.false_eq_true, ite_false, hin]
    by_cases hq : 16 * i + b < len - 64 * nf
    · rw [ite_eq_left hq, ite_eq_left (by omega)]
    · rw [ite_eq_right hq, ite_eq_right (by omega)]
  · simp only [ct, ctMem, ite_true]
    rw [extract_and_mask _ _ _ (by omega) (by omega)]
    by_cases hq : 16 * i + b < len - 64 * nf
    · rw [ite_eq_left hq, ite_eq_left (by omega), extract_ofLanes128 _ _ (by omega),
        show (16 * i + b) / 16 = i by omega, show (16 * i + b) % 16 = b by omega, byte_xor,
        byte_lane128 _ _ _ hb, hin, ite_eq_left hq]
      simp only [cipherMem]
      rw [VG.Mem.sub_ofNat_toNat _ (by omega), ite_eq_left (by omega),
        show (16 * (4 * nf + i) + b) / 16 = 4 * nf + i by omega, show (16 * (4 * nf + i) + b) % 16 = b by omega,
        BitVec.xor_comm, Nat.add_assoc]
    · rw [ite_eq_right hq, ite_eq_right (by omega)]

/-- The full vectors' writes, then the masked last vector's store, leave
GCTR's output over the `len` bytes at `buf`. -/
theorem tail_mem (alg : Algorithm) (kw : List (BitVec 32)) (icb : Quad32) (j : Nat) (mem₀ : Mem) (buf : Addr)
    (len nf : Nat) (hnf : 64 * nf ≤ len) (hlen : len < 64 * nf + 64) (hl : len + 64 < 2 ^ 64) :
    let F := writeVectors mem₀ buf (fullOut alg kw icb j mem₀ buf) nf
    let dst := buf + BitVec.ofNat 64 (64 * nf)
    let input := Mem.readW (fun x => if (x - dst).toNat < len - 64 * nf then F x else 0) dst 512
    let result := ofLanes128 fun i =>
      aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + 4 * nf + i))) ^^^ lane128 input i
    (fun x => if (x - dst).toNat < len - 64 * nf then result.extractLsb' (8 * (x - dst).toNat) 8 else F x) =
      cipherMem alg kw icb j mem₀ buf len := by
  intro F dst input result
  funext x
  obtain ⟨o, ho, hx⟩ : ∃ o, o < 2 ^ 64 ∧ x = buf + BitVec.ofNat 64 o :=
    ⟨(x - buf).toNat, BitVec.isLt _, by bv_omega⟩
  subst hx
  have hF (y : Nat) (hy : 64 * nf ≤ y) (hy' : y < 2 ^ 64) : F (buf + BitVec.ofNat 64 y) = mem₀ (buf + BitVec.ofNat 64 y) := by
    simp only [F]
    rw [writeVectors_apply _ _ _ nf (by omega), VG.Mem.sub_ofNat_toNat _ hy', ite_eq_right (by omega)]
  simp only [cipherMem, VG.Mem.sub_ofNat_toNat _ ho]
  by_cases h₁ : o < 64 * nf
  · have hd : ¬ (buf + BitVec.ofNat 64 o - dst).toNat < len - 64 * nf := by simp only [dst]; bv_omega
    simp only [F]
    rw [ite_eq_right hd, ite_eq_left (by omega), writeVectors_apply _ _ _ nf (by omega), VG.Mem.sub_ofNat_toNat _ ho,
      ite_eq_left h₁, fullOut, extract_ofLanes128 _ _ (by omega), byte_xor, byte_lane128 _ _ _ (by omega),
      extract_readW _ _ _ _ (by omega), addr_add, BitVec.xor_comm,
      show 64 * (o / 64) + (16 * (o % 64 / 16) + o % 64 % 16) = o by omega,
      show j + 4 * (o / 64) + o % 64 / 16 = j + o / 16 by omega, show o % 64 % 16 = o % 16 by omega]
  by_cases h₂ : o < len
  · have hd : (buf + BitVec.ofNat 64 o - dst).toNat = o - 64 * nf := by simp only [dst]; bv_omega
    rw [hd, ite_eq_left (by omega), ite_eq_left h₂, extract_ofLanes128 _ _ (by omega), byte_xor,
      byte_lane128 _ _ _ (by omega), show 16 * ((o - 64 * nf) / 16) + (o - 64 * nf) % 16 = o - 64 * nf by omega]
    simp only [input, extract_masked _ _ _ _ (show o - 64 * nf < 64 by omega), ite_eq_left (show o - 64 * nf < len - 64 * nf by omega), dst, addr_add,
      show 64 * nf + (o - 64 * nf) = o by omega, hF o (by omega) ho]
    rw [BitVec.xor_comm, show j + 4 * nf + (o - 64 * nf) / 16 = j + o / 16 by omega,
      show (o - 64 * nf) % 16 = o % 16 by omega]
  · have hd : ¬ (buf + BitVec.ofNat 64 o - dst).toNat < len - 64 * nf := by simp only [dst]; bv_omega
    rw [ite_eq_right hd, ite_eq_right h₂, hF o (by omega) ho]

local notation "P" => Polynomial (ZMod 2)

theorem mul_pz (h x : Quad32) (k : Nat) (hk : 1 ≤ k) :
    toPoly (mulModel x (pz h k)) = gf128MulRev (toPoly x) (gPower (toPoly h) k) :=
  mul_data _ _ _ (small_gPower _ (small_toPoly h) k) (pz_spec h k hk)

/-- The products of `m` blocks `z`, the accumulator `acc` XORed into the
first, with the powers for `m` blocks are GHASH from `acc` over the blocks. -/
theorem tail_ghash (h acc : Quad32) (z : Nat → Quad32) (m : Nat) (hm : 1 ≤ m) :
    ((List.range m).map fun k => toPoly (mulModel (z k ^^^ (if k = 0 then acc else 0)) (pz h (m - k)))).sum =
      ghashPoly (toPoly h) (toPoly acc) ((List.range m).map fun k => toPoly (z k)) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [ghashPoly_eq _ _ _ (by simp), sumPow_range, List.length_map, List.length_range,
    List.range_succ_eq_map, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.map_map,
    List.map_map]
  simp only [Function.comp_def, ite_true, Nat.succ_ne_zero, ite_false, Nat.sub_zero]
  rw [mul_pz _ _ _ (by omega), toPoly_xor, mulRev_add_left]
  have x0 (y : Quad32) : y ^^^ 0 = y := by simp
  have rest : ((List.range m).map fun k => toPoly (mulModel (z k.succ ^^^ 0) (pz h (m + 1 - k.succ)))).sum =
      ((List.range m).map fun k => gf128MulRev (toPoly (z k.succ)) (gPower (toPoly h) (m + 1 - k.succ))).sum :=
    congrArg List.sum (List.map_congr_left fun k hk => by
      rw [x0]; exact mul_pz _ _ _ (by rw [List.mem_range] at hk; omega))
  rw [rest]
  ring


/-- XOR-folding terms is adding their polynomials. -/
theorem toPoly_foldl (f : Nat → Quad32) : ∀ (l : List Nat) (a : Quad32),
    toPoly (l.foldl (fun x u => x ^^^ f u) a) = toPoly a + (l.map fun u => toPoly (f u)).sum
  | [], a => by simp
  | u :: l, a => by
    rw [List.foldl_cons, toPoly_foldl f l, toPoly_xor, List.map_cons, List.sum_cons]
    ring

/-- Lane `i`'s terms over the vectors: the full ones', then the last's if it is partial. -/
theorem lane_terms (g : Nat → P) (m nf i : Nat) (hi : i < 4) (hnf : 4 * nf ≤ m) (hm : m ≤ 4 * nf + 4) :
    ((List.range ((m + 3) / 4)).map fun u => if 4 * u + i < m then g (4 * u + i) else 0).sum =
      ((List.range nf).map fun u => g (4 * u + i)).sum +
        if 4 * nf < m then (if 4 * nf + i < m then g (4 * nf + i) else 0) else 0 := by
  have hfull : ((List.range nf).map fun u => if 4 * u + i < m then g (4 * u + i) else 0) =
      (List.range nf).map fun u => g (4 * u + i) :=
    List.map_congr_left fun u hu => ite_eq_left (by rw [List.mem_range] at hu; omega)
  by_cases hp : 4 * nf < m
  · rw [show (m + 3) / 4 = nf + 1 by omega, List.range_succ, List.map_append, List.sum_append, hfull,
      ite_eq_left hp]
    simp
  · rw [show (m + 3) / 4 = nf by omega, hfull, ite_eq_right hp, add_zero]

theorem foldLane_zero : foldLane 0 0 0 = 0 := by
  have z := foldLane_xor 0 0 0 0 0 0
  simp only [BitVec.xor_self] at z
  exact z

/-! ## The remainder's control -/

/-- The power pointer for `len` bytes, past the table's start. -/
theorem select_offset (len : Nat) (h0 : 0 < len) (hl : len < 256) :
    (-BitVec.ofNat 64 len &&& -16#64) + 256#64 = BitVec.ofNat 64 (256 - 16 * ((len + 15) / 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, and_neg16, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_neg,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- `test rdx, rdx`: whether nothing remains. -/
theorem test_run (s : S) :
    ∃ out, execBlock I EncUpdate.cryptLoop4xDone s = some (out, []) ∧ Keeps s out ∧ out.k = s.k ∧
      out.vg.mem = s.vg.mem ∧ (∀ r i, out.vg.vz r i = s.vg.vz r i) ∧
      I.eval (.vg .e) out = some (s.vg.gpr .rdx == 0#64) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.cryptLoop4xDone, execAlu, readSrc, Option.bind_some]
    rfl
  · refine ⟨⟨rfl, by simp only [gpr_arithFlags], rfl, rfl, rfl⟩, rfl, rfl, fun _ _ => rfl, ?_⟩
    simp only [Rind.X86_64.eval, VG.X86_64.eval, arithFlags, State.setFlags, BitVec.and_self]
    rfl

theorem test_blocks : EncUpdate.vaesencLoopTailFullVec_2 = EncUpdate.cryptLoop4xDone ∧
    DecUpdate.vaesencLoopTailFullVec_2 = EncUpdate.cryptLoop4xDone ∧
    DecUpdate.cryptLoop4xDone = EncUpdate.cryptLoop4xDone := ⟨rfl, rfl, rfl⟩

/-- A nonempty remainder points `r8` at the powers for its blocks, clears
the three accumulators, and compares what remains with a vector. -/
theorem select_run (s : S) :
    ∃ out, execBlock I EncUpdate.cryptLoop4xDone_1 s = some (out, []) ∧
      out.vg.gpr .r8 = s.vg.gpr .r9 + (-s.vg.gpr .rdx &&& -16#64) + 256#64 ∧
      (∀ r ∉ [Reg.r8, .rax], out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.lo = s.lo ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.k = s.k ∧
      out.vg.cf = some (decide ((s.vg.gpr .rdx).toNat < 64)) ∧
      out.vg.zf = some (s.vg.gpr .rdx == 64) ∧
      (∀ r ∉ [r4, r5, r6], ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ i, out.vg.vz r4 i = 0 ∧ out.vg.vz r5 i = 0 ∧ out.vg.vz r6 i = 0 := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.cryptLoop4xDone_1, v, mi, readSrc, srcAddrs, execAlu, State.ea,
      gpr_setReg, vexec_gpr, gpr_arithFlags, reduceCtorEq, ite_false, ite_true]
    rfl
  · refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp only [gpr_setReg, vexec_gpr, gpr_arithFlags, reduceCtorEq, ite_false, ite_true, State.ea]
      have z : ∀ x : BitVec 64, (0 : BitVec 64) - x = -x := fun x => by bv_omega
      rw [BitVec.mul_one, z]
      rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h₈, hₐ⟩ := hr
      simp only [gpr_setReg, vexec_gpr, gpr_arithFlags, h₈, hₐ, ite_false]
    · simp only [arithFlags, State.setFlags]
      rfl
    · exact congrArg some (cmp_eq _ _)
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h₄, h₅, h₆⟩ := hr
      cases r with
      | lo x =>
        have : x ≠ .xmm4 := fun h => h₄ (by rw [h])
        have : x ≠ .xmm5 := fun h => h₅ (by rw [h])
        have : x ≠ .xmm6 := fun h => h₆ (by rw [h])
        simp (disch := reg_ne) only [State.vz, VOp.exec, VBinOp.sse, zlane_setV_ne, zlane_flags, zlane_setReg]
      | hi x => rfl
    · intro i
      simp (disch := reg_ne) only [State.vz, VOp.exec, VBinOp.sse, zlane_setV_ne, zlane_flags]
      simp only [eval_pxor, BitVec.xor_self, State.zlane, State.lane, State.setV, ite_true]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp

/-! ## The masked last vector -/

/-- The masked last vector of either kernel: its masks, counter lanes, and
rounds, then `partial_vector`. -/
def partialProg (ENC : Bool) : Prog I :=
  seqs [.block EncUpdate.partialVec, .loop (.block (roundBody false)) (.vg .ne),
    .block (if ENC then EncUpdate.vaesencLoopTailPartialvec_1 else DecUpdate.vaesencLoopTailPartialvec_1)]

theorem block_inv {l : List Ins} {s s' : S} {t : List Leak} (h : Exec I (.block l) s t s') :
    execBlock I l s = some (s', t) := by
  cases h with
  | block h => exact h

set_option maxHeartbeats 800000 in
/-- The masked last vector ciphers the `n` bytes at `rdi` from the counter
lanes into `rsi` and adds the GHASH products of the ciphertext, zero-padded,
with the powers at `r8` for its blocks. -/
theorem partial_run (ENC : Bool) (s : S) (icb : Quad32) (j : Nat) (base : Addr)
    (alg : Algorithm) (kw : List (BitVec 32)) (n : Nat) (hn : n < 64) (hdx : (s.vg.gpr .rdx).toNat = n)
    (hbase : s.vg.gpr .rcx = base) (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (hread : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (hkey : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!)
    (hm : ∀ i < 4, s.vg.vz r8 i = counterMask)
    (hc : ∀ i < 4, s.vg.vz (.lo .xmm12) i = inc32 icb (j + i))
    (hd : ∀ i < 4, s.vg.vz (.lo .xmm11) i = 0#96 ++ 4#32)
    (hk₀ : ∀ i < 4, s.vg.vz (.lo .xmm13) i = (keyToRoundKeys alg kw)[0]!)
    (hkf : ∀ i < 4, s.vg.vz r14 i = (keyToRoundKeys alg kw)[nr alg]!)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .rdi) n)
    (hw : InRegions s.vg.wr (s.vg.gpr .rsi) n)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r8) ((n + 15) / 16 * 16))
    (hsep : ∀ x, (x - s.vg.gpr .r8).toNat < (n + 15) / 16 * 16 → ¬ (x - s.vg.gpr .rsi).toNat < n) :
    let src := s.vg.gpr .rdi
    let dst := s.vg.gpr .rsi
    let tab := s.vg.gpr .r8
    let input := Mem.readW (fun x => if (x - src).toNat < n then s.vg.mem x else 0) src 512
    let result := ofLanes128 fun i =>
      aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + i))) ^^^ lane128 input i
    let mem := fun x => if (x - dst).toNat < n then result.extractLsb' (8 * (x - dst).toNat) 8 else s.vg.mem x
    let powers := Mem.readW (fun x => if (x - tab).toNat < (n + 15) / 16 * 16 then s.vg.mem x else 0) tab 512
    let ct := if ENC then result &&& Rind.X86_64.byteMask (bytePrefixMask n) else input
    ∃ out tr, Exec I (partialProg ENC) s tr out ∧
      (∀ r ∉ [Reg.rax, .rdx], out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧
      out.lo = s.lo ∧
      (∀ r ∉ [r0, r1, .lo .xmm2, .lo .xmm3, r4, r5, r6, .lo .xmm7, .lo .xmm9, .lo .xmm12, r30], ∀ i < 4,
        out.vg.vz r i = s.vg.vz r i) ∧
      ∀ i < 4, reduceTail out.vg i = reduceTail s.vg i ^^^
        mulModel (reverseBytesQuad32 (lane128 ct i) ^^^ s.vg.vz r10 i) (lane128 powers i) := by
  intro src dst tab input result mem powers ct
  obtain ⟨a, xa, -, ak1, ak2, ma, rda, wra, loa, mxa, ga, va⟩ := partial_masks s (by omega)
  obtain ⟨mid, aes, -, mg, mmem, mrd, mwr, mframe, mlanes, -, mks⟩ :=
    tail_rounds false a icb j base alg kw (by rw [ga .rcx (by decide), hbase])
      (by rw [ga .r11 (by decide), hlast]) (by rw [rda, wra]; exact hread) (by rw [ma]; exact hkey)
      (fun i hi => (va r8 i).trans (hm i hi)) (fun i hi => (va _ i).trans (hc i hi))
      (fun i hi => (va _ i).trans (hd i hi)) (fun i hi => (va _ i).trans (hk₀ i hi))
      (fun i hi => (va _ i).trans (hkf i hi))
  simp only [tailRoundProgram, Bool.false_eq_true, ↓reduceIte] at aes
  obtain ⟨m₁, t₁, t₂, e₁, e₂⟩ := seq_inv aes
  have xm : execBlock I EncUpdate.partialVec s = some (m₁, [] ++ t₁) := by
    have h := execBlock_app xa (block_inv e₁)
    rwa [List.take_append_drop] at h
  have mk : mid.k = a.k := by
    have := mframe; simp only [roundFrame, Prod.mk.injEq] at this; exact this.2.1
  have mlo : mid.lo = a.lo := by
    have := mframe; simp only [roundFrame, Prod.mk.injEq] at this; exact this.1
  have mmx : mid.vg.mxcsr = a.vg.mxcsr := by
    have := mframe; simp only [roundFrame, Prod.mk.injEq] at this; exact this.2.2.1
  have gm (r : Reg) (h₁ : r ≠ .rax) (h₂ : r ≠ .rdx) : mid.vg.gpr r = s.vg.gpr r := by
    rw [mg r h₁, ga r (by simp [h₁, h₂])]
  have mz (r : Reg) (h₁ : r ≠ .rax) (h₂ : r ≠ .rdx) : mid.vg.ea (m r 0) = s.vg.gpr r := by
    rw [ea_zero, gm r h₁ h₂]
  have hframe (r : VReg) (hr0 : r ≠ r0) (hr9 : r ≠ .lo .xmm9) (hr12 : r ≠ .lo .xmm12) (i : Nat) :
      mid.vg.vz r i = s.vg.vz r i := by
    rw [← va r i]
    cases r with
    | lo x => exact mlanes x (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact
        ⟨fun h => hr0 (by rw [h]), fun h => hr9 (by rw [h]), fun h => hr12 (by rw [h])⟩) i
    | hi x => exact vz_hi_of_frame mframe x i
  have hpow : (n + 15) / 16 * 16 ≤ 64 := by omega
  obtain ⟨out, tr, hv, ko, kko, mo, fo, vo⟩ := partial_vector ENC mid n ((n + 15) / 16 * 16) (by omega) hpow
    (by rw [mk, ak1, hdx]) (by rw [mk, ak2, hdx])
    (by rw [mz .rdi (by decide) (by decide), mrd, mwr, rda, wra]; exact hr)
    (by rw [mz .rsi (by decide) (by decide), mwr, wra]; exact hw)
    (by rw [mz .r8 (by decide) (by decide), mrd, mwr, rda, wra]; exact hp)
    (fun i hi => (hframe r8 (by decide) (by decide) (by decide) i).trans (hm i hi))
  have minput : Mem.readW (fun x => if (x - mid.vg.ea (m .rdi 0)).toNat < n then mid.vg.mem x else 0)
      (mid.vg.ea (m .rdi 0)) 512 = input := by
    rw [mz .rdi (by decide) (by decide), mmem, ma]
  have hres : ofLanes128 (fun i => (subBytes (shiftRows (mid.vg.vz r0 i)) ^^^ mid.vg.vz r14 i) ^^^
      (Mem.readW (fun x => if (x - mid.vg.ea (m .rdi 0)).toNat < n then mid.vg.mem x else 0)
        (mid.vg.ea (m .rdi 0)) 512).extractLsb' (128 * i) 128) = result := by
    refine ofLanes128_ext _ _ fun i hi => ?_
    rw [show mid.vg.vz r0 i = mid.vg.zlane .xmm0 i from rfl, show mid.vg.vz r14 i = mid.vg.zlane .xmm14 i from rfl,
      mks i hi, minput]
    rfl
  have rt (i : Nat) : reduceTail mid.vg i = reduceTail s.vg i := by
    simp only [reduceTail, hframe r4 (by decide) (by decide) (by decide) i,
      hframe r5 (by decide) (by decide) (by decide) i, hframe r6 (by decide) (by decide) (by decide) i]
  have hpw : Mem.readW (fun x => if (x - tab).toNat < (n + 15) / 16 * 16 then mem x else 0) tab 512 = powers :=
    congrArg (Mem.readW · tab 512) (funext fun x => by
      by_cases h : (x - tab).toNat < (n + 15) / 16 * 16
      · simp only [h, ite_true, mem]
        exact ite_eq_right (hsep x h)
      · simp only [h, ite_false])
  rw [hres, minput, mz .r8 (by decide) (by decide), mz .rsi (by decide) (by decide), mmem, ma] at vo
  rw [hres, mz .rsi (by decide) (by decide), mmem, ma] at mo
  refine ⟨out, _, Exec.seq (Exec.block xm) (Exec.seq e₂ (Exec.block hv)), fun r hr => ?_, mo,
    by rw [ko.rd, mrd, rda], by rw [ko.wr, mwr, wra], by rw [ko.mxcsr, mmx, mxa], by rw [ko.lo, mlo, loa],
    fun r hr i hi => ?_, fun i hi => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [ko.gpr, gm r hr.1 hr.2]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₉, h₁₂, h₃₀⟩ := hr
    rw [fo r (by simp [h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₃₀]) i hi, hframe r h₀ h₉ h₁₂ i]
  · rw [vo i hi, rt, hframe r10 (by decide) (by decide) (by decide) i, hpw]

/-! ## The whole remainder -/

theorem FullPass.congr {ENC : Bool} {s₀ : S} {buf tab : Addr} {alg : Algorithm} {kw : List (BitVec 32)}
    {icb : Quad32} {j t : Nat} {s s' : S} (hs : FullPass ENC s₀ buf tab alg kw icb j t s) (k : Keeps s s')
    (hk : s'.k = s.k) (hm : s'.vg.mem = s.vg.mem) (hv : ∀ r i, s'.vg.vz r i = s.vg.vz r i) :
    FullPass ENC s₀ buf tab alg kw icb j t s' where
  rdi := by rw [k.gpr]; exact hs.rdi
  rsi := by rw [k.gpr]; exact hs.rsi
  r8 := by rw [k.gpr]; exact hs.r8
  rdx := by rw [k.gpr]; exact hs.rdx
  gpr r hr := by rw [k.gpr]; exact hs.gpr r hr
  mem := by rw [hm]; exact hs.mem
  rd := by rw [k.rd]; exact hs.rd
  wr := by rw [k.wr]; exact hs.wr
  mxcsr := by rw [k.mxcsr]; exact hs.mxcsr
  lo := by rw [k.lo]; exact hs.lo
  k := by rw [hk]; exact hs.k
  frame r hr i := by rw [hv]; exact hs.frame r hr i
  ctr i hi := by rw [hv]; exact hs.ctr i hi
  acc i := by rw [hv]; exact hs.acc i
  tail i hi := by simp only [reduceTail, hv]; exact hs.tail i hi

/-- What the remainder needs from the state after the main loop: the `len`
bytes left at `buf`, fewer than a 16-block batch; the key schedule at
`base`, its inner round keys outside them; the sixteen powers of `h` at
`r9`, outside them too; and the constant, counter, and accumulator lanes. -/
structure RestIn (s : S) (buf : Addr) (len : Nat) (base : Addr) (alg : Algorithm) (kw : List (BitVec 32))
    (icb : Quad32) (j : Nat) (h : Quad32) : Prop where
  small : len < 256
  rdi : s.vg.gpr .rdi = buf
  rsi : s.vg.gpr .rsi = buf
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 len
  rcx : s.vg.gpr .rcx = base
  r11 : s.vg.gpr .r11 = roundAddr base (nr alg)
  keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16
  keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!
  keyOff : ∀ k, 1 ≤ k → k < nr alg →
    ∃ o, roundAddr base k = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 16 ≤ 2 ^ 64
  region : InRegions s.vg.wr buf len
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r9) 256
  tableOff : ∃ o, s.vg.gpr .r9 = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 256 ≤ 2 ^ 64
  powers : ∀ b < 16, s.vg.mem.readW (s.vg.gpr .r9 + BitVec.ofNat 64 (16 * b)) 128 = pz h (16 - b)
  mask : ∀ i < 4, s.vg.vz r8 i = counterMask
  poly : ∀ i < 4, s.vg.vz r31 i = gfv
  inc : ∀ i < 4, s.vg.vz (.lo .xmm11) i = 0#96 ++ 4#32
  key0 : ∀ i < 4, s.vg.vz (.lo .xmm13) i = (keyToRoundKeys alg kw)[0]!
  keyN : ∀ i < 4, s.vg.vz r14 i = (keyToRoundKeys alg kw)[nr alg]!
  ctr : ∀ i < 4, s.vg.vz (.lo .xmm12) i = inc32 icb (j + i)
  acc : ∀ i, 1 ≤ i → i < 4 → s.vg.vz r10 i = 0

/-- Both kernels' full vectors, if a whole one remains, with the test of what is left. -/
def fullSection (ENC : Bool) : Prog I :=
  .ite (.vg .b) (.block []) (seqs [.loop (fullBody ENC) (.vg .ae), .block EncUpdate.cryptLoop4xDone])

/-- Both kernels' remainder after the main loop, if anything remains. -/
def restBody (ENC : Bool) : Prog I :=
  .ite (.vg .e) (.block [])
    (seqs [.block EncUpdate.cryptLoop4xDone_1, fullSection ENC, .ite (.vg .e) (.block []) (partialProg ENC),
      .block EncUpdate.reduction])

theorem sep_after (y : BitVec 64) (D pb p : Nat) (hD : p ≤ D) (hb : D + pb ≤ 2 ^ 64)
    (h : (y - BitVec.ofNat 64 D).toNat < pb) : ¬ y.toNat < p := by
  bv_omega

theorem sub_add' (x a b : BitVec 64) : x - (a + b) = x - a - b := by bv_omega

/-- The last vector's powers lie past its bytes. -/
theorem sep_partial (buf x : Addr) (len o9 m nf : Nat) (hlo : len ≤ o9) (ho : o9 + 256 ≤ 2 ^ 64) (hm : m ≤ 16)
    (hnf : 64 * nf ≤ len) (hmn : 64 * nf + (len - 64 * nf + 15) / 16 * 16 ≤ 16 * m)
    (hx : (x - (buf + BitVec.ofNat 64 (o9 + (256 - 16 * m + 64 * nf)))).toNat < (len - 64 * nf + 15) / 16 * 16) :
    ¬ (x - (buf + BitVec.ofNat 64 (64 * nf))).toNat < len - 64 * nf := by
  rw [show o9 + (256 - 16 * m + 64 * nf) = 64 * nf + (o9 + (256 - 16 * m)) by omega, ← BitVec.ofNat_add_ofNat,
    ← BitVec.add_assoc, sub_add'] at hx
  exact sep_after _ _ _ _ (by omega) (by omega) hx

set_option maxHeartbeats 1600000 in
/-- Either kernel's remainder, after the main loop, ciphers the `len`
bytes left and completes GHASH over their blocks, the last zero-padded. -/
theorem rest (ENC : Bool) (s : S) (buf base : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (icb : Quad32) (j : Nat) (h : Quad32) (R : RestIn s buf len base alg kw icb j h) :
    ∃ out tr, Exec I (.seq (.block EncUpdate.cryptLoop4xDone) (restBody ENC)) s tr out ∧
      (∀ r ∉ [Reg.rdi, .rsi, .rdx, .r8, .rax], out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧
      out.vg.lane .xmm8 0 = counterMask ∧
      out.vg.mem = cipherMem alg kw icb j s.vg.mem buf len ∧
      toPoly (out.vg.lane .xmm10 0) = ghashPoly (toPoly h) (toPoly (s.vg.lane .xmm10 0))
        ((List.range ((len + 15) / 16)).map fun k =>
          toPoly (reverseBytesQuad32 (padBlock (ctMem ENC alg kw icb j s.vg.mem buf len) buf len k))) := by
  have hl := R.small
  obtain ⟨a, xa, ka, kka, ma, va, ea⟩ := test_run s
  by_cases h0 : len = 0
  · subst h0
    have he : I.eval (.vg .e) a = some true := by rw [ea, R.rdx]; rfl
    refine ⟨a, _, Exec.seq (Exec.block xa) (Exec.iteT he (Exec.block rfl)), fun r _ => by rw [ka.gpr], ka.rd,
      ka.wr, ka.mxcsr, ka.lo, (va r8 0).trans (R.mask 0 (by decide)), ?_, ?_⟩
    · rw [ma]; funext x; simp [cipherMem]
    · simp only [Nat.zero_add, Nat.reduceDiv, List.range_zero, List.map_nil, ghashPoly_nil]
      exact congrArg toPoly (va r10 0)
  have hne : BitVec.ofNat 64 len ≠ 0#64 := by
    intro e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this
    omega
  have he : I.eval (.vg .e) a = some false := by rw [ea, R.rdx]; simp [hne]
  obtain ⟨c, xc, c8, cg, cm, crd, cwr, clo, cmx, ck, ccf, czf, cf, c0⟩ := select_run a
  obtain ⟨m, hm⟩ : ∃ m, m = (len + 15) / 16 := ⟨_, rfl⟩
  obtain ⟨nf, hnf⟩ : ∃ nf, nf = len / 64 := ⟨_, rfl⟩
  have gc (r : Reg) (hr : r ∉ [Reg.r8, .rax]) : c.vg.gpr r = s.vg.gpr r := by rw [cg r hr, ka.gpr]
  have vc (r : VReg) (hr : r ∉ [r4, r5, r6]) (i : Nat) : c.vg.vz r i = s.vg.vz r i := by rw [cf r hr i, va]
  have mc : c.vg.mem = s.vg.mem := by rw [cm, ma]
  have rdc : c.vg.rd = s.vg.rd := by rw [crd, ka.rd]
  have wrc : c.vg.wr = s.vg.wr := by rw [cwr, ka.wr]
  obtain ⟨o9, h9, ho9, ho9'⟩ := R.tableOff
  have hr8 : c.vg.gpr .r8 = s.vg.gpr .r9 + BitVec.ofNat 64 (256 - 16 * m) := by
    rw [c8, ka.gpr, R.rdx, BitVec.add_assoc, select_offset len (by omega) hl, hm]
  have cdx : (a.vg.gpr .rdx).toNat = len := by
    rw [ka.gpr, R.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hs₀ := full_start ENC c buf (c.vg.gpr .r8) alg kw icb j (by rw [gc .rdi (by decide), R.rdi])
    (by rw [gc .rsi (by decide), R.rsi]) rfl (fun i hi => by rw [vc _ (by decide), R.ctr i hi])
  obtain ⟨F, tF, xF, PF, eF⟩ : ∃ F tF, Exec I (fullSection ENC) c tF F ∧
      FullPass ENC c buf (c.vg.gpr .r8) alg kw icb j nf F ∧
      I.eval (.vg .e) F = some (decide (len - 64 * nf = 0)) := by
    by_cases hlt : len < 64
    · have hb : I.eval (.vg .b) c = some true := by
        change c.vg.cf = _; rw [ccf, cdx]; simp [hlt]
      refine ⟨c, _, Exec.iteT hb (Exec.block rfl), by rwa [show nf = 0 by omega], ?_⟩
      change c.vg.zf = _
      rw [czf, ka.gpr, R.rdx]
      have h64 : (BitVec.ofNat 64 len == (64 : BitVec 64)) = false := by
        rw [beq_eq_false_iff_ne]
        intro e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        simp at this
        omega
      rw [h64]
      simp only [Option.some.injEq]
      exact (decide_eq_false (by omega)).symm
    · have hb : I.eval (.vg .b) c = some false := by
        change c.vg.cf = _; rw [ccf, cdx]; simp [hlt]
      have C : FullCtx c buf (c.vg.gpr .r8) base alg kw nf :=
        { rcx := by rw [gc .rcx (by decide), R.rcx]
          r11 := by rw [gc .r11 (by decide), R.r11]
          keyRegion := fun k h₁ h₂ => by rw [rdc, wrc]; exact R.keyRegion k h₁ h₂
          keyAt := fun k h₁ h₂ => by rw [mc]; exact R.keyAt k h₁ h₂
          keyOff := fun k h₁ h₂ => by
            obtain ⟨o, e, h₃, h₄⟩ := R.keyOff k h₁ h₂
            exact ⟨o, e, by omega, h₄⟩
          tabOff := ⟨o9 + (256 - 16 * m), by rw [hr8, h9, addr_add], by omega, by omega⟩
          room := by omega
          vecs := fun u hu => by rw [wrc]; exact inRegions_sub R.region (by omega)
          tabs := fun u hu => by
            rw [rdc, wrc, hr8, addr_add]
            exact inRegions_sub R.table (by omega)
          mask := fun i hi => by rw [vc _ (by decide)]; exact R.mask i hi
          inc := fun i hi => by rw [vc _ (by decide)]; exact R.inc i hi
          key0 := fun i hi => by rw [vc _ (by decide)]; exact R.key0 i hi
          keyN := fun i hi => by rw [vc _ (by decide)]; exact R.keyN i hi }
      obtain ⟨F', tF', xF', PF'⟩ := full_passes ENC C (by rw [gc .rdx (by decide), ← ka.gpr, cdx, hnf])
        (by omega) hs₀
      obtain ⟨F, xt, kt, kkt, mt, vt, et⟩ := test_run F'
      refine ⟨F, _, Exec.iteF hb (Exec.seq xF' (Exec.block xt)), PF'.congr kt kkt mt vt, ?_⟩
      rw [et, PF'.rdx, gc .rdx (by decide), R.rdx]
      simp only [Option.some.injEq]
      have e : BitVec.ofNat 64 len - BitVec.ofNat 64 (64 * nf) = BitVec.ofNat 64 (len - 64 * nf) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [e]
      by_cases hz : len - 64 * nf = 0
      · rw [hz]; rfl
      · rw [beq_eq_false_iff_ne.mpr, decide_eq_false hz]
        intro e'
        have := congrArg BitVec.toNat e'
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        simp at this
        omega
  have F8 : F.vg.gpr .r8 = s.vg.gpr .r9 + BitVec.ofNat 64 (256 - 16 * m) + BitVec.ofNat 64 (64 * nf) := by
    rw [PF.r8, hr8]
  have gF (r : Reg) (hr : r ∉ [Reg.r8, .rdi, .rsi, .rdx, .rax]) : F.vg.gpr r = s.vg.gpr r := by
    rw [PF.gpr r hr, gc r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; tauto)]
  have vF (r : VReg) (hr : r ∉ [r0, r1, .lo .xmm2, .lo .xmm3, r4, r5, r6, .lo .xmm7, .lo .xmm9, r10, .lo .xmm12, r30])
      (i : Nat) : F.vg.vz r i = s.vg.vz r i := by
    rw [PF.frame r hr i, vc r (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr ⊢; tauto)]
  have readF (o w : Nat) (ho : len ≤ o) (hw : 0 < w / 8) (ho' : o + w / 8 ≤ 2 ^ 64) :
      F.vg.mem.readW (buf + BitVec.ofNat 64 o) w = s.vg.mem.readW (buf + BitVec.ofNat 64 o) w := by
    rw [PF.mem, readW_writeVectors _ _ _ _ _ _ (by omega) hw ho', mc]
  let dst := buf + BitVec.ofNat 64 (64 * nf)
  let input := Mem.readW (fun x => if (x - dst).toNat < len - 64 * nf then F.vg.mem x else 0) dst 512
  let result := ofLanes128 fun i =>
    aesEncrypt alg kw (reverseBytesQuad32 (inc32 icb (j + 4 * nf + i))) ^^^ lane128 input i
  let tab' := s.vg.gpr .r9 + BitVec.ofNat 64 (256 - 16 * m) + BitVec.ofNat 64 (64 * nf)
  let powers := Mem.readW (fun x => if (x - tab').toNat < 16 * (m - 4 * nf) then F.vg.mem x else 0) tab' 512
  let ct := if ENC then result &&& Rind.X86_64.byteMask (bytePrefixMask (len - 64 * nf)) else input
  obtain ⟨Q, tQ, xQ, gQ, mQ, rdQ, wrQ, mxQ, loQ, vQ, rQ⟩ : ∃ Q tQ,
      Exec I (.ite (.vg .e) (.block []) (partialProg ENC)) F tQ Q ∧
      (∀ r ∉ [Reg.rax, .rdx], Q.vg.gpr r = F.vg.gpr r) ∧
      Q.vg.mem = (fun x => if (x - dst).toNat < len - 64 * nf then
        result.extractLsb' (8 * (x - dst).toNat) 8 else F.vg.mem x) ∧
      Q.vg.rd = F.vg.rd ∧ Q.vg.wr = F.vg.wr ∧ Q.vg.mxcsr = F.vg.mxcsr ∧ Q.lo = F.lo ∧
      (∀ i < 4, Q.vg.vz r8 i = F.vg.vz r8 i ∧ Q.vg.vz r31 i = F.vg.vz r31 i) ∧
      ∀ i < 4, reduceTail Q.vg i = reduceTail F.vg i ^^^ (if len - 64 * nf = 0 then 0 else
        mulModel (reverseBytesQuad32 (lane128 ct i) ^^^ F.vg.vz r10 i) (lane128 powers i)) := by
    by_cases hz : len - 64 * nf = 0
    · have hE : I.eval (.vg .e) F = some true := by rw [eF, decide_eq_true hz]
      refine ⟨F, _, Exec.iteT hE (Exec.block rfl), fun _ _ => rfl, ?_, rfl, rfl, rfl, rfl,
        fun _ _ => ⟨rfl, rfl⟩, fun i _ => ?_⟩
      · funext x; rw [hz]; exact (ite_eq_right (Nat.not_lt_zero _)).symm
      · rw [ite_eq_left hz]; simp
    have hE : I.eval (.vg .e) F = some false := by rw [eF, decide_eq_false hz]
    have hdF : (F.vg.gpr .rdx).toNat = len - 64 * nf := by
      rw [PF.rdx, gc .rdx (by decide), R.rdx, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    obtain ⟨Q, tQ, xQ, gQ, mQ, rdQ, wrQ, mxQ, loQ, fQ, rQ⟩ := partial_run ENC F icb (j + 4 * nf) base alg kw
      (len - 64 * nf) (by omega) hdF (by rw [gF .rcx (by decide), R.rcx]) (by rw [gF .r11 (by decide), R.r11])
      (fun k h₁ h₂ => by rw [PF.rd, PF.wr, rdc, wrc]; exact R.keyRegion k h₁ h₂)
      (fun k h₁ h₂ => by
        obtain ⟨o, e, h₃, h₄⟩ := R.keyOff k h₁ h₂
        rw [e, readF o 128 h₃ (by decide) h₄, ← e]
        exact R.keyAt k h₁ h₂)
      (fun i hi => by rw [vF _ (by decide)]; exact R.mask i hi) PF.ctr
      (fun i hi => by rw [vF _ (by decide)]; exact R.inc i hi)
      (fun i hi => by rw [vF _ (by decide)]; exact R.key0 i hi)
      (fun i hi => by rw [vF _ (by decide)]; exact R.keyN i hi)
      (by rw [PF.rd, PF.wr, PF.rdi, rdc, wrc]; exact inRegions_wr (inRegions_sub R.region (by omega)))
      (by rw [PF.wr, PF.rsi, wrc]; exact inRegions_sub R.region (by omega))
      (by
        rw [PF.rd, PF.wr, F8, rdc, wrc, addr_add]
        exact inRegions_sub R.table (by omega))
      (by
        intro x hx
        rw [F8, h9, addr_add, addr_add] at hx
        rw [PF.rsi]
        exact sep_partial buf x len o9 m nf (by omega) (by omega) (by omega) (by omega) (by omega) hx)
    refine ⟨Q, _, Exec.iteF hE xQ, gQ, ?_, rdQ, wrQ, mxQ, loQ, fun i hi => ⟨fQ r8 (by decide) i hi,
      fQ r31 (by decide) i hi⟩, fun i hi => ?_⟩
    · rw [mQ, PF.rsi, PF.rdi]
    · rw [rQ i hi, ite_eq_right hz, PF.rdi, F8, show (len - 64 * nf + 15) / 16 * 16 = 16 * (m - 4 * nf) by omega]
  have poly : ∀ i < 4, Q.vg.vz r31 i = gfv := fun i hi => by
    rw [(vQ i hi).2, vF _ (by decide)]; exact R.poly i hi
  obtain ⟨out, xr, -, kr, mr, lr8, lr⟩ := reduce_tail Q poly
  refine ⟨out, _, Exec.seq (Exec.block xa) (Exec.iteF he (Exec.seq (Exec.block xc)
    (Exec.seq xF (Exec.seq xQ (Exec.block xr))))), fun r hr => ?_, by rw [kr.rd, rdQ, PF.rd, rdc],
    by rw [kr.wr, wrQ, PF.wr, wrc], by rw [kr.mxcsr, mxQ, PF.mxcsr, cmx, ka.mxcsr],
    by rw [kr.lo, loQ, PF.lo, clo, ka.lo],
    lr8.trans ((vQ 0 (by decide)).1.trans ((vF r8 (by decide) 0).trans (R.mask 0 (by decide)))), ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨hdi, hsi, hdx, h8, hax⟩ := hr
    rw [kr.gpr, gQ r (by simp [hdx, hax]), gF r (by simp [h8, hdi, hsi, hdx, hax])]
  · rw [mr, mQ]
    simp only [result, input, dst]
    rw [PF.mem, mc]
    exact tail_mem alg kw icb j s.vg.mem buf len nf (by omega) (by omega) (by omega)
  -- GHASH over the blocks, from each lane's products
  obtain ⟨acc, hacc⟩ : ∃ acc, acc = s.vg.lane .xmm10 0 := ⟨_, rfl⟩
  rw [← hacc]
  obtain ⟨z, hz⟩ : ∃ z : Nat → Quad32, ∀ k,
      z k = reverseBytesQuad32 (padBlock (ctMem ENC alg kw icb j s.vg.mem buf len) buf len k) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Nat → Quad32, ∀ k, G k = mulModel (z k ^^^ (if k = 0 then acc else 0)) (pz h (m - k)) :=
    ⟨_, fun _ => rfl⟩
  have accAt (u i : Nat) (hi : i < 4) :
      (if u = 0 then c.vg.vz r10 i else 0) = if 4 * u + i = 0 then acc else 0 := by
    by_cases hu : u = 0
    · rw [ite_eq_left hu]
      by_cases hi0 : i = 0
      · rw [ite_eq_left (by omega), hacc, hi0, vc r10 (by decide) 0]; rfl
      · rw [ite_eq_right (by omega), vc r10 (by decide) i, R.acc i (by omega) hi]
    · rw [ite_eq_right hu, ite_eq_right (by omega)]
  have red0 (i : Nat) : reduceTail c.vg i = 0 := by
    simp only [reduceTail, (c0 i).1, (c0 i).2.1, (c0 i).2.2, foldLane_zero]
  have fullTermAt (u i : Nat) (hu : u < nf) (hi : i < 4) :
      fullTerm ENC alg kw icb j c.vg.mem buf (c.vg.gpr .r8) (c.vg.vz r10) u i = G (4 * u + i) := by
    rw [fullTerm, full_ct ENC alg kw icb j c.vg.mem buf len u i (by omega) (by omega) hi, hr8,
      full_pow c.vg.mem (s.vg.gpr .r9) h m u i (by omega) (by omega) hi (by rw [mc]; exact R.powers), accAt u i hi,
      mc, hG, hz]
  have partTermAt (i : Nat) (hi : i < 4) (hp : len - 64 * nf ≠ 0) :
      mulModel (reverseBytesQuad32 (lane128 ct i) ^^^ F.vg.vz r10 i) (lane128 powers i) =
        if 4 * nf + i < m then G (4 * nf + i) else 0 := by
    have powersF (b : Nat) (hb : b < 16) :
        F.vg.mem.readW (s.vg.gpr .r9 + BitVec.ofNat 64 (16 * b)) 128 = pz h (16 - b) := by
      rw [h9, addr_add, readF _ _ (by omega) (by decide) (by omega), ← addr_add, ← h9]
      exact R.powers b hb
    have hmem (q : Nat) (hq : q < 64) :
        F.vg.mem (buf + BitVec.ofNat 64 (64 * nf + q)) = s.vg.mem (buf + BitVec.ofNat 64 (64 * nf + q)) := by
      rw [PF.mem, writeVectors_apply _ _ _ nf (by omega), VG.Mem.sub_ofNat_toNat _ (by omega),
        ite_eq_right (by omega), mc]
    simp only [ct, powers, tab', result, input, dst]
    rw [partial_ct ENC alg kw icb j s.vg.mem F.vg.mem buf len nf i (by omega) (by omega) (by omega) hi hmem,
      partial_pow F.vg.mem (s.vg.gpr .r9) h m nf i (by omega) (by omega) hi powersF, PF.acc i, accAt nf i hi]
    by_cases hk : 4 * nf + i < m
    · rw [ite_eq_left hk, ite_eq_left hk, hG, hz]
    · rw [ite_eq_right hk, ite_eq_right hk, mulModel_zero]
  have laneAt (i : Nat) (hi : i < 4) : toPoly (reduceTail Q.vg i) =
      ((List.range nf).map fun u => toPoly (G (4 * u + i))).sum +
        if 4 * nf < m then (if 4 * nf + i < m then toPoly (G (4 * nf + i)) else 0) else 0 := by
    rw [rQ i hi, toPoly_xor, PF.tail i hi, toPoly_foldl, red0, toPoly_zero, zero_add]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · exact congrArg List.sum (List.map_congr_left fun u hu =>
        congrArg toPoly (fullTermAt u i (List.mem_range.1 hu) hi))
    · by_cases hp : len - 64 * nf = 0
      · rw [ite_eq_left hp, ite_eq_right (by omega), toPoly_zero]
      · rw [ite_eq_right hp, ite_eq_left (by omega), partTermAt i hi hp]
        split
        · rfl
        · exact toPoly_zero
  have tg := tail_ghash h acc z m (by omega)
  simp only [← hG] at tg
  simp only [← hz]
  rw [← hm, ← tg, ← grid m (by omega) (by omega) fun k => toPoly (G k)]
  have hgrid : ((List.range 4).map fun i => ((List.range ((m + 3) / 4)).map fun u =>
      if 4 * u + i < m then toPoly (G (4 * u + i)) else 0).sum) =
      (List.range 4).map fun i => ((List.range nf).map fun u => toPoly (G (4 * u + i))).sum +
        if 4 * nf < m then (if 4 * nf + i < m then toPoly (G (4 * nf + i)) else 0) else 0 :=
    List.map_congr_left fun i hi => lane_terms (fun k => toPoly (G k)) m nf i (List.mem_range.1 hi) (by omega)
      (by omega)
  rw [hgrid, lr, toPoly_xor, toPoly_xor, toPoly_xor, laneAt 0 (by decide), laneAt 1 (by decide),
    laneAt 2 (by decide), laneAt 3 (by decide)]
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    List.sum_cons, List.sum_nil, add_zero]
  ring

end rind.x86_64.aesgcmavx512asm

/--
info: 'rind.x86_64.aesgcmavx512asm.rest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms rind.x86_64.aesgcmavx512asm.rest
