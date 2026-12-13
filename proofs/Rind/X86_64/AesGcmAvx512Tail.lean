module
public import Rind.X86_64.GcmInitAvx512
public import Rind.X86_64.AesGcmAvx2Reduce
public import Rind.X86_64.GhashAvx512
public import Rind.X86_64.VaesRound
public import RindIsa.X86_64.AesGcmAvx512
public import VerifiedGarbage.Proof.Framework.Mem
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512
open Rind.X86_64.AesGcmAvx512
open rind.vale
open rind.simd
open rind.x86_64.aesgcmavx2asm (foldLane foldLane_xor)

namespace rind.x86_64.aesgcmavx512asm

/-- A mask with one bit set per byte of the unpadded prefix. -/
def bytePrefixMask (n : Nat) : BitVec 64 := BitVec.allOnes 64 >>> (64 - n)

private theorem bzhi_ones (n : BitVec 64) (hn : n.toNat ≤ 64) :
    (if n.toNat % 256 < 64 then BitVec.allOnes 64 &&& bytePrefixMask (n.toNat % 256)
      else BitVec.allOnes 64) = bytePrefixMask n.toNat := by
  rw [Nat.mod_eq_of_lt (by omega)]
  split
  · exact BitVec.allOnes_and
  · have he : n.toNat = 64 := by omega
    simp [bytePrefixMask, he]

/-- Masking with `-16` clears the low four bits. -/
theorem and_neg16 (x : BitVec 64) : x &&& (-16#64) = x >>> 4 <<< 4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h16 : (-16#64).getLsbD i = decide (4 ≤ i) := by interval_cases i <;> rfl
  rw [BitVec.getLsbD_and, h16, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : 4 ≤ i
  · simp [h, hi, show 4 + (i - 4) = i by omega]
  · simp [h]

private theorem round_bytes (n : BitVec 64) (hn : n.toNat < 64) :
    ((n + 15#64) &&& (-16#64)).toNat = (n.toNat + 15) / 16 * 16 := by
  rw [and_neg16, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add]
  have h15 : (15#64).toNat = 15 := rfl
  rw [h15, Nat.mod_eq_of_lt (by omega : n.toNat + 15 < 2 ^ 64),
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]

/-- Both update kernels compute the byte mask from the message length
and the table-load mask from that length rounded to a whole block. -/
theorem partial_masks (s : S) (hn : (s.vg.gpr .rdx).toNat < 64) :
    ∃ out, execBlock I (EncUpdate.partialVec.take 8) s = some (out, []) ∧
      execBlock I (DecUpdate.partialVec.take 8) s = some (out, []) ∧
      out.k .k1 = bytePrefixMask (s.vg.gpr .rdx).toNat ∧
      out.k .k2 = bytePrefixMask (((s.vg.gpr .rdx).toNat + 15) / 16 * 16) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.lo = s.lo ∧ out.vg.mxcsr = s.vg.mxcsr ∧ (∀ r ∉ [Reg.rax, .rdx], out.vg.gpr r = s.vg.gpr r) ∧
      ∀ r i, out.vg.vz r i = s.vg.vz r i := by
  have same : DecUpdate.partialVec.take 8 = EncUpdate.partialVec.take 8 := rfl
  rw [same]
  have hr := round_bytes (s.vg.gpr .rdx) hn
  have hrle : (((s.vg.gpr .rdx + 15#64) &&& (-16#64))).toNat ≤ 64 := by rw [hr]; omega
  have hones : BitVec.ofInt 64 (-1) = BitVec.allOnes 64 := by decide
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.partialVec, List.take_succ_cons, List.take_zero, execAlu, readSrc, Option.bind_some,
      gpr_setReg, gpr_arithFlags, State.setFlags, hones, ite_true, ite_false, reduceCtorEq]
    rfl
  · refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, ?_, fun _ _ => rfl⟩
    · exact bzhi_ones _ (by omega)
    · let n := (s.vg.gpr .rdx + 15#64) &&& (-16#64)
      change (if n.toNat % 256 < 64 then BitVec.allOnes 64 &&& bytePrefixMask (n.toNat % 256)
        else BitVec.allOnes 64) = _
      rw [bzhi_ones _ hrle]
      exact congrArg bytePrefixMask hr
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨ha, hd⟩ := hr
      simp only [gpr_setReg, gpr_arithFlags, ha, hd, ite_false]

private theorem prefix_mask_bit {n : Nat} (hn : n ≤ 64) (i : Nat) :
    (bytePrefixMask n).getLsbD i = decide (i < n) := by
  simp only [bytePrefixMask, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, decide_eq_decide]
  omega

private theorem bytes_on_prefix {n : Nat} (hn : n ≤ 64) :
    State.bOn (bytePrefixMask n) = List.range n := by
  rw [State.bOn, show List.range 64 = List.range n ++ List.range' n (64 - n) by
    rw [List.range_eq_range' (n := 64), List.range_eq_range' (n := n)]
    simpa [show n + (64 - n) = 64 by omega] using
      (List.range'_append_1 (s := 0) (m := n) (n := 64 - n)).symm]
  rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
  · intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_range'.mp hi
    simp [prefix_mask_bit hn]
  · intro i hi
    simp [prefix_mask_bit hn, List.mem_range.mp hi]

private theorem inRegions_byte {rs : List Region} {a : Addr} {n j : Nat}
    (h : InRegions rs a n) (hj : j < n) (hn : n ≤ 64) :
    InRegions rs (a + BitVec.ofNat 64 j) 1 := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, Region.Contains.byte h (by rw [Mem.sub_ofNat_toNat a (by omega)]; exact hj)⟩

/-- A masked load reads only the input prefix and zeroes all other bytes. -/
theorem load_partial (s : G) (a : Addr) (n : Nat) (hn : n ≤ 64) (hr : InRegions (s.rd ++ s.wr) a n) :
    s.loadMasked512B a (bytePrefixMask n) =
      some (Mem.readW (fun x => if (x - a).toNat < n then s.mem x else 0) a 512) := by
  unfold State.loadMasked512B
  rw [bytes_on_prefix hn, ite_eq_left (fun j hj => inRegions_byte hr (List.mem_range.mp hj) hn)]
  simp only [prefix_mask_bit hn, decide_eq_true_eq]

private theorem writePrefix (mem : Mem) (a x : Addr) (v : BitVec 512) (js : List Nat)
    (hj : ∀ j ∈ js, j < 64) :
    (js.foldl (fun m j => m.writeW (a + BitVec.ofNat 64 j) (v.extractLsb' (8 * j) 8)) mem) x =
      if (x - a).toNat ∈ js then v.extractLsb' (8 * (x - a).toNat) 8 else mem x := by
  induction js generalizing mem with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, ih _ (fun k hk => hj k (List.mem_cons_of_mem _ hk))]
    by_cases hx : (x - a).toNat ∈ js
    · simp only [hx, List.mem_cons, or_true, ite_true]
    have h64 := hj j (by simp)
    have he : (x - (a + BitVec.ofNat 64 j)).toNat < 1 ↔ (x - a).toNat = j := by
      constructor
      · intro h
        have h' : x = a + BitVec.ofNat 64 j := by bv_omega
        rw [h', Mem.sub_ofNat_toNat _ (by omega)]
      · intro h
        have h' : x - a = BitVec.ofNat 64 j := BitVec.eq_of_toNat_eq (by
          rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
        bv_omega
    simp only [hx, ite_false, List.mem_cons, or_false, Mem.writeW, Mem.write, he]
    split
    · rename_i h
      have hz : (x - (a + BitVec.ofNat 64 j)).toNat = 0 := by have := he.mpr h; omega
      simp only [h, hz, Nat.mul_zero, BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
    · rfl

/-- A masked store writes exactly the input prefix of the vector and
preserves every byte outside it, even if the address wraps. -/
theorem store_partial (s : G) (a : Addr) (n : Nat) (hn : n ≤ 64) (hw : InRegions s.wr a n)
    (v : BitVec 512) :
    s.storeMasked512B a (bytePrefixMask n) v =
      some { s with mem := fun x =>
        if (x - a).toNat < n then v.extractLsb' (8 * (x - a).toNat) 8 else s.mem x } := by
  unfold State.storeMasked512B
  rw [bytes_on_prefix hn, ite_eq_left (fun j hj => inRegions_byte hw (List.mem_range.mp hj) hn)]
  congr 2
  funext x
  simpa only [List.mem_range] using writePrefix s.mem a x v (List.range n) (by simp; omega)

set_option exponentiation.threshold 512 in
private theorem byteMask_bit (k : BitVec 64) (i : Nat) (hi : i < 512) :
    (Rind.X86_64.byteMask k).getLsbD i = k.getLsbD (i / 8) := by
  have shifted (j : Nat) : ((0xff : BitVec 512) <<< (8 * j)).getLsbD i = decide (i / 8 = j) := by
    rw [show (0xff : BitVec 512) = (BitVec.allOnes 8).setWidth 512 by decide]
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi,
      decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    omega
  have foldBits (js : List Nat) (a : BitVec 512) :
      (js.foldl (fun m j => if k.getLsbD j then m ||| (0xff : BitVec 512) <<< (8 * j) else m) a).getLsbD i =
        (a.getLsbD i || (k.getLsbD (i / 8) && decide (i / 8 ∈ js))) := by
    induction js generalizing a with
    | nil => simp
    | cons j js ih =>
      rw [List.foldl_cons, ih]
      by_cases hj : i / 8 = j
      · subst j
        cases hk : k.getLsbD (i / 8)
        · simp
        · rw [ite_eq_left rfl, BitVec.getLsbD_or, shifted]
          simp
      · cases hk : k.getLsbD j
        · simp [hj]
        · rw [ite_eq_left rfl, BitVec.getLsbD_or, shifted]
          simp [hj]
  unfold Rind.X86_64.byteMask
  rw [foldBits]
  simp only [show (0 : BitVec 512) = 0#512 by rfl, BitVec.getLsbD_zero, List.mem_range,
    show i / 8 < 64 by omega, decide_true, Bool.and_true, Bool.false_or]

/-- The encrypt tail's register mask zeroes the ciphertext bytes beyond the
message before GHASH consumes its partial block. -/
theorem partial_ciphertext_padding (v : BitVec 512) (n : Nat) (hn : n ≤ 64) (i : Nat) (hi : i < 512) :
    (v &&& Rind.X86_64.byteMask (bytePrefixMask n)).getLsbD i =
      if i / 8 < n then v.getLsbD i else false := by
  rw [BitVec.getLsbD_and, byteMask_bit _ _ hi, prefix_mask_bit hn]
  split <;> simp_all

abbrev r0 : VReg := .lo .xmm0
abbrev r1 : VReg := .lo .xmm1
abbrev r14 : VReg := .lo .xmm14

private theorem load_masked_run (s : S) (r : VReg) (m : MemOp) (input : BitVec 512)
    (h : s.vg.loadMasked512B (s.vg.ea m) (s.k .k1) = some input) :
    execBlock I [.vmovdqu8LoadZ r .k1 m] s =
      some ({ s with vg := Rind.X86_64.setZv s.vg r input }, [.addr (s.vg.ea m), .addr (s.k .k1)]) := by
  run_block [h]

private theorem store_masked_run (s : S) (r : VReg) (m : MemOp) (out : G)
    (h : s.vg.storeMasked512B (s.vg.ea m) (s.k .k1) (Rind.X86_64.zval s.vg r) = some out) :
    execBlock I [.vmovdqu8StoreK m .k1 r] s =
      some ({ s with vg := out }, [.addr (s.vg.ea m), .addr (s.k .k1)]) := by
  run_block [h]

theorem zval_setMem (s : G) (M : Mem) (r : VReg) :
    Rind.X86_64.zval (setMem s M) r = Rind.X86_64.zval s r := by cases r <;> rfl

theorem vz_set_ne (s : G) {r t : VReg} (h : r ≠ t) (a b c d : Quad32) (i : Nat) :
    (s.setVz t a b c d).vz r i = s.vz r i := by
  cases r <;> cases t
  all_goals
    simp_all [State.vz, State.setVz, State.zlaneH, State.setZH, State.zlane, State.setZ, State.lane]

theorem vz_set (s : G) (r : VReg) (a b c d : Quad32) (i : Nat) (hi : i < 4) :
    (s.setVz r a b c d).vz r i = [a, b, c, d][i] := by
  cases r <;> interval_cases i <;>
    simp [State.vz, State.setVz, State.zlaneH, State.setZH, ext_lo128, ext_hi128]

theorem vz_set0 (s : G) (r : VReg) (a b c d : Quad32) :
    (s.setVz r a b c d).vz r 0 = a := vz_set s r a b c d 0 (by decide)

theorem vz_set1 (s : G) (r : VReg) (a b c d : Quad32) :
    (s.setVz r a b c d).vz r 1 = b := vz_set s r a b c d 1 (by decide)

theorem vz_set2 (s : G) (r : VReg) (a b c d : Quad32) :
    (s.setVz r a b c d).vz r 2 = c := vz_set s r a b c d 2 (by decide)

theorem vz_set3 (s : G) (r : VReg) (a b c d : Quad32) :
    (s.setVz r a b c d).vz r 3 = d := vz_set s r a b c d 3 (by decide)

theorem last_round (s : S) :
    ∃ out, execBlock I [.zv (.bin .vaesenclast r0 r0 r14)] s = some (out, []) ∧
      Keeps s out ∧ out.k = s.k ∧ out.vg.mem = s.vg.mem ∧
      (∀ r ≠ r0, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ i < 4, out.vg.vz r0 i = subBytes (shiftRows (s.vg.vz r0 i)) ^^^ s.vg.vz r14 i := by
  let op := Rind.X86_64.ZVOp.bin .vaesenclast r0 r0 r14
  refine ⟨{ s with vg := op.exec s.vg }, rfl, ⟨rfl, zvexec_gpr _ _, zvexec_rd _ _, zvexec_wr _ _,
    zvexec_mxcsr _ _⟩, rfl, zvexec_mem _ _, fun r hr i => vz_set_ne _ hr _ _ _ _ i, ?_⟩
  intro i hi
  interval_cases i <;> simp only [op, Rind.X86_64.ZVOp.exec, vz_set0, vz_set1, vz_set2, vz_set3]
  all_goals exact vaes.aesenclast_eq _ _

private theorem read_xor (s : S) (input : BitVec 512)
    (rd : s.vg.loadMasked512B (s.vg.ea (m .rdi 0)) (s.k .k1) = some input) :
    ∃ out, execBlock I [.vmovdqu8LoadZ r1 .k1 (m .rdi 0), .zv (.bin .vpxord r0 r0 r1)] s =
        some (out, [.addr (s.vg.ea (m .rdi 0)), .addr (s.k .k1)]) ∧
      Keeps s out ∧ out.k = s.k ∧ out.vg.mem = s.vg.mem ∧ Rind.X86_64.zval out.vg r1 = input ∧
      (∀ r ≠ r0, r ≠ r1 → ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ i < 4, out.vg.vz r0 i = s.vg.vz r0 i ^^^ input.extractLsb' (128 * i) 128 := by
  let a := { s with vg := Rind.X86_64.setZv s.vg r1 input }
  let op := Rind.X86_64.ZVOp.bin .vpxord r0 r0 r1
  let out := { a with vg := op.exec a.vg }
  have ha : Keeps s a := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hb : Keeps a out := ⟨rfl, zvexec_gpr _ _, zvexec_rd _ _, zvexec_wr _ _, zvexec_mxcsr _ _⟩
  have run : execBlock I [.zv op] a = some (out, []) := rfl
  have preserved (i : Nat) : out.vg.vz r1 i = a.vg.vz r1 i := by
    exact vz_set_ne _ (show r1 ≠ r0 by decide) _ _ _ _ _
  refine ⟨out, execBlock_app (load_masked_run s r1 _ input rd) run, ha.trans hb, rfl,
    zvexec_mem a.vg op, ?_, ?_, ?_⟩
  · simp only [Rind.X86_64.zval, preserved, a, Rind.X86_64.setZv, vz_set0, vz_set1, vz_set2, vz_set3]
    exact rind.x86_64.ofLanes128_lane128 input
  · intro r h₀ h₁ i
    simp (disch := reg_ne) only [out, op, a, Rind.X86_64.ZVOp.exec, Rind.X86_64.setZv, vz_set_ne]
  · intro i hi
    interval_cases i <;> simp (disch := reg_ne) only [out, op, a, Rind.X86_64.ZVOp.exec,
      Rind.X86_64.setZv, vz_set0, vz_set1, vz_set2, vz_set3, vz_set_ne, zbin_pxord, eval_pxor]

private theorem write_result (s : S) (n : Nat) (hn : n ≤ 64) (hm : s.k .k1 = bytePrefixMask n)
    (hw : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) n) :
    let dst := s.vg.ea (m .rsi 0)
    ∃ out, execBlock I [.vmovdqu8StoreK (m .rsi 0) .k1 r0] s = some (out, [.addr dst, .addr (s.k .k1)]) ∧
      Keeps s out ∧ out.k = s.k ∧ (∀ r, Rind.X86_64.zval out.vg r = Rind.X86_64.zval s.vg r) ∧
      out.vg.mem = fun x => if (x - dst).toNat < n then
        (Rind.X86_64.zval s.vg r0).extractLsb' (8 * (x - dst).toNat) 8 else s.vg.mem x := by
  intro dst
  let out := setMem s.vg (fun x => if (x - dst).toNat < n then
    (Rind.X86_64.zval s.vg r0).extractLsb' (8 * (x - dst).toNat) 8 else s.vg.mem x)
  have write : s.vg.storeMasked512B dst (s.k .k1) (Rind.X86_64.zval s.vg r0) = some out := by
    rw [hm, store_partial _ _ n hn hw]
    rfl
  exact ⟨{ s with vg := out }, store_masked_run s r0 _ out write, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl,
    fun r => zval_setMem _ _ r, rfl⟩

/-- The common prefix of both partial-vector tails finishes the AES rounds,
XORs the input into the counter keystream, and stores only enabled bytes. -/
theorem partial_cipher (s : S) (n : Nat) (hn : n ≤ 64)
    (hm : s.k .k1 = bytePrefixMask n)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 0)) n)
    (hw : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) n) :
    let src := s.vg.ea (m .rdi 0)
    let dst := s.vg.ea (m .rsi 0)
    let input := Mem.readW (fun x => if (x - src).toNat < n then s.vg.mem x else 0) src 512
    let lane := fun i =>
      (subBytes (shiftRows (s.vg.vz r0 i)) ^^^ s.vg.vz r14 i) ^^^ input.extractLsb' (128 * i) 128
    let result := lane 3 ++ lane 2 ++ lane 1 ++ lane 0
    ∃ out, execBlock I (EncUpdate.vaesencLoopTailPartialvec_1.take 4) s =
        some (out, [.addr src, .addr (s.k .k1), .addr dst, .addr (s.k .k1)]) ∧
      execBlock I (DecUpdate.vaesencLoopTailPartialvec_1.take 4) s =
        some (out, [.addr src, .addr (s.k .k1), .addr dst, .addr (s.k .k1)]) ∧
      Keeps s out ∧ out.k = s.k ∧ Rind.X86_64.zval out.vg r0 = result ∧ Rind.X86_64.zval out.vg r1 = input ∧
      (out.vg.mem = fun x =>
        if (x - dst).toNat < n then result.extractLsb' (8 * (x - dst).toNat) 8 else s.vg.mem x) ∧
      ∀ r ≠ r0, r ≠ r1 → ∀ i < 4, out.vg.vz r i = s.vg.vz r i := by
  intro src dst input lane result
  obtain ⟨a, enc, ka, amask, amem, aframe, alane⟩ := last_round s
  have asrc : a.vg.ea (m .rdi 0) = src := by simp only [State.ea, ka.gpr, src]
  have read : a.vg.loadMasked512B (a.vg.ea (m .rdi 0)) (a.k .k1) = some input := by
    rw [amask, hm, load_partial _ _ n hn (by rw [ka.rd, ka.wr, asrc]; exact hr), asrc, amem]
  obtain ⟨b, xor, kb, bmask, bmem, source, bframe, blane⟩ := read_xor a input read
  have kab := ka.trans kb
  have bdst : b.vg.ea (m .rsi 0) = dst := by simp only [State.ea, kab.gpr, dst]
  have bout : Rind.X86_64.zval b.vg r0 = result := by
    simp only [Rind.X86_64.zval, blane 0 (by decide), blane 1 (by decide), blane 2 (by decide),
      blane 3 (by decide), alane 0 (by decide), alane 1 (by decide), alane 2 (by decide), alane 3 (by decide), result, lane]
  obtain ⟨out, save, kout, cmask, vec, mem⟩ := write_result b n hn (by rw [bmask, amask, hm])
    (by rw [kab.wr, bdst]; exact hw)
  have run := execBlock_app (execBlock_app enc xor) save
  rw [asrc, amask, bdst, bmask, amask] at run
  refine ⟨out, run, run, kab.trans kout, cmask.trans (bmask.trans amask),
    (vec _).trans bout, (vec _).trans source, ?_, ?_⟩
  · rw [mem, bdst, bout, bmem, amem]
  · intro r h₀ h₁ i hi
    have eq := congrArg (fun v => lane128 v i) (vec r)
    change lane128 (ofLanes128 (out.vg.vz r)) i = lane128 (ofLanes128 (b.vg.vz r)) i at eq
    rw [lane128_ofLanes128 _ _ hi, lane128_ofLanes128 _ _ hi] at eq
    exact eq.trans ((bframe r h₀ h₁ i).trans (aframe r h₀ i))

abbrev r4 : VReg := .lo .xmm4
abbrev r5 : VReg := .lo .xmm5
abbrev r6 : VReg := .lo .xmm6
abbrev r30 : VReg := .hi .xmm30
abbrev r31 : VReg := .hi .xmm31

def reduceTail (s : G) (i : Nat) : Quad32 := foldLane (s.vz r4 i) (s.vz r5 i) (s.vz r6 i)

/-- The instructions between the masked output store and the tail products. -/
def partialHashInputs (ENC : Bool) : List Ins :=
  if ENC then (EncUpdate.vaesencLoopTailPartialvec_1.drop 4).take 4
  else (DecUpdate.vaesencLoopTailPartialvec_1.drop 4).take 3

abbrev r8 : VReg := .lo .xmm8
abbrev r10 : VReg := .lo .xmm10

/-- The masked tail reads only the powers for live blocks. The encrypting
tail masks its ciphertext before hashing, and the decrypting tail reuses
the already-masked ciphertext load. Both carry the GHASH accumulator in. -/
theorem partial_hash_inputs (ENC : Bool) (s : S) (n : Nat) (hn : n ≤ 64)
    (hm : s.k .k2 = bytePrefixMask n)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 0)) n)
    (hb : ∀ i < 4, s.vg.vz r8 i = 0x000102030405060708090a0b0c0d0e0f#128) :
    let a := s.vg.ea (m .r8 0)
    let p := Mem.readW (fun x => if (x - a).toNat < n then s.vg.mem x else 0) a 512
    let ct := if ENC then Rind.X86_64.zval s.vg r0 &&& Rind.X86_64.byteMask (s.k .k1)
      else Rind.X86_64.zval s.vg r1
    ∃ out, execBlock I (partialHashInputs ENC) s = some (out, [.addr a, .addr (s.k .k2)]) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧ out.k = s.k ∧
      (∀ r ∉ [r0, r1, r30], ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ i < 4, out.vg.vz r0 i = reverseBytesQuad32 (ct.extractLsb' (128 * i) 128) ^^^ s.vg.vz r10 i ∧
        out.vg.vz r30 i = p.extractLsb' (128 * i) 128 := by
  intro a p ct
  let powered : S := { s with vg := Rind.X86_64.setZv s.vg r30 p }
  let masked : S := { powered with vg := Rind.X86_64.setZv powered.vg r1 ct }
  let inputs := if ENC then masked else powered
  let lane := fun i => reverseBytesQuad32 (ct.extractLsb' (128 * i) 128)
  let shuffled : S := { inputs with vg := inputs.vg.setVz r0 (lane 0) (lane 1) (lane 2) (lane 3) }
  let term := fun i => lane i ^^^ s.vg.vz r10 i
  let out : S := { shuffled with vg := shuffled.vg.setVz r0 (term 0) (term 1) (term 2) (term 3) }
  have load : s.vg.loadMasked512B a (s.k .k2) = some p := by
    rw [hm, load_partial _ _ _ hn hr]
  have hread : execBlock I [.vmovdqu8LoadZ r30 .k2 (m .r8 0)] s =
      some (powered, [.addr a, .addr (s.k .k2)]) := by
    run_block [show s.vg.ea (m .r8 0) = a from rfl, load]
    rfl
  have hmask : execBlock I (if ENC then [.vmovdqu8MovZ r1 r0 .k1] else []) powered =
      some (inputs, []) := by
    cases ENC
    · rfl
    · simp only [ite_true, inputs, masked, powered, ct]
      run_block
      congr 2
  have lane1 : ∀ i < 4, inputs.vg.vz r1 i = ct.extractLsb' (128 * i) 128 := by
    intro i hi
    cases ENC
    · change (Rind.X86_64.setZv s.vg r30 p).vz r1 i = lane128 (ofLanes128 (s.vg.vz r1)) i
      simp (disch := reg_ne) only [Rind.X86_64.setZv, vz_set_ne, lane128_ofLanes128 _ _ hi]
    · interval_cases i <;>
        simp only [inputs, masked, Rind.X86_64.setZv, ite_true, vz_set0, vz_set1, vz_set2, vz_set3]
  have keepLane (r : VReg) (h₁ : r ≠ r1) (h₃₀ : r ≠ r30) (i : Nat) :
      inputs.vg.vz r i = s.vg.vz r i := by
    cases ENC <;> simp (disch := reg_ne) only [inputs, masked, powered,
      Rind.X86_64.setZv, vz_set_ne, Bool.false_eq_true, ite_false, ite_true]
  have hshuf : execBlock I [.zv (.bin .vpshufb r0 r1 r8)] inputs = some (shuffled, []) := by
    have hb' (i : Nat) (hi : i < 4) : inputs.vg.vz r8 i = 0x000102030405060708090a0b0c0d0e0f#128 :=
      (keepLane r8 (by decide) (by decide) i).trans (hb i hi)
    have shuf (x : Quad32) :
        ZBinOp.vpshufb.sse.eval x 0x000102030405060708090a0b0c0d0e0f#128 = reverseBytesQuad32 x :=
      vaes.pshufb_bswap x
    run_block
    simp only [shuffled, Rind.X86_64.ZVOp.exec, hb' 0 (by decide), hb' 1 (by decide),
      hb' 2 (by decide), hb' 3 (by decide), shuf, lane1 0 (by decide), lane1 1 (by decide),
      lane1 2 (by decide), lane1 3 (by decide), lane]
  have hxor : execBlock I [.zv (.bin .vpxord r0 r0 r10)] shuffled = some (out, []) := by
    have before (i : Nat) : inputs.vg.vz r10 i = s.vg.vz r10 i := keepLane r10 (by decide) (by decide) i
    run_block
    simp (disch := reg_ne) only [out, shuffled, Rind.X86_64.ZVOp.exec, vz_set0, vz_set1, vz_set2,
      vz_set3, vz_set_ne, zbin_pxord, eval_pxor, before, term]
  have hcode : partialHashInputs ENC = (([.vmovdqu8LoadZ r30 .k2 (m .r8 0)] ++
      (if ENC then [.vmovdqu8MovZ r1 r0 .k1] else [])) ++
      [.zv (.bin .vpshufb r0 r1 r8)]) ++ [.zv (.bin .vpxord r0 r0 r10)] := by
    cases ENC <;> rfl
  rw [hcode]
  refine ⟨out, execBlock_app (execBlock_app (execBlock_app hread hmask) hshuf) hxor, ?_, ?_, ?_, ?_, ?_⟩
  · cases ENC <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases ENC <;> rfl
  · cases ENC <;> rfl
  · intro r hr i
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨_, _, _⟩ := hr
    cases ENC <;> simp (disch := reg_ne) only [out, shuffled, inputs, masked, powered,
      Rind.X86_64.setZv, vz_set_ne, Bool.false_eq_true, ite_false, ite_true]
  · intro i hi
    cases ENC <;> interval_cases i <;>
      simp (disch := reg_ne) only [out, shuffled, inputs, masked, powered, Rind.X86_64.setZv,
        vz_set_ne, vz_set0, vz_set1, vz_set2, vz_set3, term, lane, Nat.reduceMul,
        Bool.false_eq_true, ite_false, ite_true, and_self]

private theorem fold_tail_lanes (s : S) (poly : ∀ i < 4, s.vg.vz r31 i = gfv) :
    ∃ out, execBlock I (EncUpdate.reduction.take 6) s = some (out, []) ∧
      Keeps s out ∧ out.vg.mem = s.vg.mem ∧ out.vg.vz r8 0 = s.vg.vz r8 0 ∧
      ∀ i < 4, out.vg.vz r6 i = reduceTail s.vg i := by
  have reducePoly (x : Quad32) : pclmul gfv x 1 = rind.simd.clmul c64 (lo x) := by
    rw [pclmul_01, hi_gfv]
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.reduction, List.take_succ_cons, List.take_zero]
    rfl
  · refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [zvexec_gpr]
    · simp only [zvexec_rd]
    · simp only [zvexec_wr]
    · simp only [zvexec_mxcsr]
    · simp only [zvexec_mem]
    · simp (disch := reg_ne) only [Rind.X86_64.ZVOp.exec, vz_set_ne]
    · intro i hi
      interval_cases i <;>
        simp (disch := reg_ne) only [Rind.X86_64.ZVOp.exec, vz_set0, vz_set1, vz_set2, vz_set3, vz_set_ne,
          poly, reducePoly, shuf_4e, ternlog_96, reduceTail, foldLane]

private theorem horizontal_tail (s : S) : ∃ out,
    execBlock I (EncUpdate.reduction.drop 6) s = some (out, []) ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
    out.vg.lane .xmm8 0 = s.vg.lane .xmm8 0 ∧ out.vg.lane .xmm10 0 = s.vg.vz r6 0 ^^^ s.vg.vz r6 1 ^^^ s.vg.vz r6 2 ^^^ s.vg.vz r6 3 := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [EncUpdate.reduction, v, List.drop_succ_cons, List.drop_zero]
    rfl
  · refine ⟨by zkeeps, by simp only [vexec_mem, zexec_mem], by zlanes, ?_⟩
    zlanes [r6, zlane_0, show (1#8).toNat % 4 = 1 by decide, show (2#8).toNat % 4 = 2 by decide,
      show (3#8).toNat % 4 = 3 by decide]
    ac_rfl

/-- Both update kernels reduce the four lanes of accumulated tail products
and XOR them into the low 128 bits of `xmm10`. -/
theorem reduce_tail (s : S) (poly : ∀ i < 4, s.vg.vz r31 i = gfv) :
    ∃ out, execBlock I EncUpdate.reduction s = some (out, []) ∧
      execBlock I DecUpdate.reduction s = some (out, []) ∧ Keeps s out ∧ out.vg.mem = s.vg.mem ∧
      out.vg.lane .xmm8 0 = s.vg.lane .xmm8 0 ∧
      out.vg.lane .xmm10 0 = reduceTail s.vg 0 ^^^ reduceTail s.vg 1 ^^^ reduceTail s.vg 2 ^^^ reduceTail s.vg 3 := by
  obtain ⟨mid, h₁, k₁, m₁, mask₁, lanes₁⟩ := fold_tail_lanes s poly
  obtain ⟨out, h₂, k₂, m₂, mask₂, result⟩ := horizontal_tail mid
  have run := execBlock_app h₁ h₂
  rw [List.take_append_drop] at run
  refine ⟨out, run, run, k₁.trans k₂, m₂.trans m₁, mask₂.trans mask₁, ?_⟩
  rw [result, lanes₁ 0 (by decide), lanes₁ 1 (by decide), lanes₁ 2 (by decide), lanes₁ 3 (by decide)]

/-- The full and partial AVX-512 tail vectors accumulate the same four
schoolbook products after setting up their ciphertext and table lanes. -/
def tailProducts : List Ins := EncUpdate.vaesencLoopTailPartialvec_1.drop 8

theorem tail_product_blocks :
    tailProducts = DecUpdate.vaesencLoopTailPartialvec_1.drop 7 ∧
    tailProducts = (EncUpdate.vaesencLoopTailFullVec_1.drop 7).take 7 ∧
    tailProducts = (DecUpdate.vaesencLoopTailFullVec_1.drop 7).take 7 := ⟨rfl, rfl, rfl⟩

/-- Adding a ciphertext vector to the three unreduced accumulators adds
one GHASH product per lane under the corresponding table power. -/
theorem accumulate_tail (s : S) : ∃ out,
    execBlock I tailProducts s = some (out, []) ∧ Keeps s out ∧ out.k = s.k ∧ out.vg.mem = s.vg.mem ∧
    (∀ r ∉ [r1, .lo .xmm2, .lo .xmm3, r4, r5, r6, .lo .xmm7], ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
    ∀ i < 4, reduceTail out.vg i = reduceTail s.vg i ^^^ mulModel (s.vg.vz r0 i) (s.vg.vz r30 i) := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [tailProducts, EncUpdate.vaesencLoopTailPartialvec_1, List.drop_succ_cons, List.drop_zero]
    rfl
  · refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, ?_⟩
    · simp only [zvexec_gpr]
    · simp only [zvexec_rd]
    · simp only [zvexec_wr]
    · simp only [zvexec_mxcsr]
    · simp only [zvexec_mem]
    · intro r hr i
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨_, _, _, _, _, _, _⟩ := hr
      simp (disch := reg_ne) only [Rind.X86_64.ZVOp.exec, vz_set_ne]
    · intro i hLane
      have mul (a b : Quad32) : foldLane (rind.simd.clmul (lo a) (lo b))
          (rind.simd.clmul (hi a) (lo b) ^^^ rind.simd.clmul (lo a) (hi b))
          (rind.simd.clmul (hi a) (hi b)) = mulModel a b := lane_mul a b
      interval_cases i <;>
        simp (disch := reg_ne) only [Rind.X86_64.ZVOp.exec, reduceTail, vz_set0, vz_set1, vz_set2, vz_set3,
          vz_set_ne, pclmul_00, pclmul_01, pclmul_10, pclmul_11, zbin_pxord, eval_pxor, ternlog_96,
          BitVec.xor_assoc, foldLane_xor, mul]

/-- The masked tail finishes one vector, writes just the message prefix,
and accumulates the GHASH products of the padded ciphertext. -/
theorem partial_vector (ENC : Bool) (s : S) (n powBytes : Nat)
    (hn : n ≤ 64) (ht : powBytes ≤ 64)
    (h₁ : s.k .k1 = bytePrefixMask n) (h₂ : s.k .k2 = bytePrefixMask powBytes)
    (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .rdi 0)) n)
    (hw : InRegions s.vg.wr (s.vg.ea (m .rsi 0)) n)
    (hp : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r8 0)) powBytes)
    (hb : ∀ i < 4, s.vg.vz r8 i = 0x000102030405060708090a0b0c0d0e0f#128) :
    let src := s.vg.ea (m .rdi 0)
    let dst := s.vg.ea (m .rsi 0)
    let tab := s.vg.ea (m .r8 0)
    let input := Mem.readW (fun x => if (x - src).toNat < n then s.vg.mem x else 0) src 512
    let lane := fun i =>
      (subBytes (shiftRows (s.vg.vz r0 i)) ^^^ s.vg.vz r14 i) ^^^ input.extractLsb' (128 * i) 128
    let result := ofLanes128 lane
    let mem := fun x => if (x - dst).toNat < n then result.extractLsb' (8 * (x - dst).toNat) 8 else s.vg.mem x
    let powers := Mem.readW (fun x => if (x - tab).toNat < powBytes then mem x else 0) tab 512
    let ct := if ENC then result &&& Rind.X86_64.byteMask (bytePrefixMask n) else input
    ∃ out trace, execBlock I (if ENC then EncUpdate.vaesencLoopTailPartialvec_1
        else DecUpdate.vaesencLoopTailPartialvec_1) s = some (out, trace) ∧
      Keeps s out ∧ out.k = s.k ∧ out.vg.mem = mem ∧
      (∀ r ∉ [r0, r1, .lo .xmm2, .lo .xmm3, r4, r5, r6, .lo .xmm7, r30], ∀ i < 4, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ i < 4, reduceTail out.vg i = reduceTail s.vg i ^^^
        mulModel (reverseBytesQuad32 (lane128 ct i) ^^^ s.vg.vz r10 i) (lane128 powers i) := by
  intro src dst tab input lane result mem powers ct
  obtain ⟨data, enc, dec, kd, km, ciphered, loaded, md, fd⟩ := partial_cipher s n hn h₁ hr hw
  have addr : data.vg.ea (m .r8 0) = tab := by simp only [State.ea, kd.gpr, tab]
  have hb' (i : Nat) (hi : i < 4) := (fd r8 (by decide) (by decide) i hi).trans (hb i hi)
  obtain ⟨terms, ready, kt, mt, tk, ft, vt⟩ := partial_hash_inputs ENC data powBytes ht
    ((congrFun km .k2).trans h₂) (by rwa [kd.rd, kd.wr, addr]) hb'
  obtain ⟨out, done, ko, kko, mo, fo, vo⟩ := accumulate_tail terms
  have hrun : execBlock I ((if ENC then EncUpdate.vaesencLoopTailPartialvec_1.take 4
      else DecUpdate.vaesencLoopTailPartialvec_1.take 4)) s =
      some (data, [.addr src, .addr (s.k .k1), .addr dst, .addr (s.k .k1)]) := by
    cases ENC
    · exact dec
    · exact enc
  have blocks : (if ENC then EncUpdate.vaesencLoopTailPartialvec_1
      else DecUpdate.vaesencLoopTailPartialvec_1) =
      (if ENC then EncUpdate.vaesencLoopTailPartialvec_1.take 4 else DecUpdate.vaesencLoopTailPartialvec_1.take 4) ++
      (partialHashInputs ENC ++ tailProducts) := by cases ENC <;> rfl
  have cteq : (if ENC then Rind.X86_64.zval data.vg r0 &&& Rind.X86_64.byteMask (data.k .k1)
      else Rind.X86_64.zval data.vg r1) = ct := by
    rw [ciphered, loaded, congrFun km .k1, h₁]
    rfl
  refine ⟨out, _, blocks ▸ execBlock_app hrun (execBlock_app ready done), kd.trans (kt.trans ko),
    kko.trans (tk.trans km), mo.trans (mt.trans md), ?_, ?_⟩
  · intro r hr i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h30⟩ := hr
    rw [fo r (by simp [h1, h2, h3, h4, h5, h6, h7]) i, ft r (by simp [h0, h1, h30]) i, fd r h0 h1 i hi]
  · intro i hi
    have keepProducts : reduceTail data.vg i = reduceTail s.vg i := by
      simp only [reduceTail, fd r4 (by decide) (by decide) i hi, fd r5 (by decide) (by decide) i hi,
        fd r6 (by decide) (by decide) i hi]
    have keepTerms : reduceTail terms.vg i = reduceTail data.vg i := by
      simp only [reduceTail, ft r4 (by decide) i, ft r5 (by decide) i, ft r6 (by decide) i]
    rw [vo i hi, keepTerms, keepProducts, (vt i hi).1, (vt i hi).2, cteq, addr, md,
      fd r10 (by decide) (by decide) i hi]
    rfl

end rind.x86_64.aesgcmavx512asm
