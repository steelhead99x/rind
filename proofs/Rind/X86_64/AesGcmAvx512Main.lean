module
public import Rind.X86_64.AesGcmAvx512Passes
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.gcm_init_avx2 rind.x86_64.gcm_init_avx512
open Rind.X86_64.AesGcmAvx512
open rind.vale rind.simd
open rind.x86_64.aesgcmavx2asm (roundAddr round_at inRegions_sub inRegions_wr lag shiftRows_subBytes)

/-!
# The AVX-512 kernels' bulk phase

From the entry block's result, both kernels load the sixteen GHASH powers
and the nine round keys below the last into registers and cipher and hash
the buffer 256 bytes a pass, the encrypting kernel hashing each pass's
ciphertext on the next and its last after the loop, until fewer than 256
bytes remain.
-/

namespace rind.x86_64.aesgcmavx512asm

/-! ## Loads of the round keys and powers -/

/-- The broadcast of the 16 bytes at `r11 + d` into `r`. -/
def bcast : VReg → Int → Ins
  | .lo x, d => .vg (.vbroadcasti32x4 x (m .r11 d))
  | .hi x, d => .vg (.vbroadcasti32x4H x (m .r11 d))

/-- `r` broadcast from `k`. -/
def bset (g : G) (r : VReg) (k : Quad32) : G := g.setVz r k k k k

theorem bcast_run (s : S) (r : VReg) (d : Int) (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 d)) 16) :
    execBlock I [bcast r d] s =
      some ({ s with vg := bset s.vg r (s.vg.mem.readW (s.vg.ea (m .r11 d)) 128) }, [.addr (s.vg.ea (m .r11 d))]) := by
  have l : s.vg.load128 (s.vg.ea (m .r11 d)) = some (s.vg.mem.readW (s.vg.ea (m .r11 d)) 128) := by
    simp [State.load128, hr]
  cases r <;> run_block [bcast, l, bset, State.setVz]

/-- Broadcasts of the 16 bytes at `r11 + d` into `r`, for each `(r, d)`. -/
def bcasts (l : List (VReg × Int)) : List Ins := l.map fun p => bcast p.1 p.2

theorem vz_setVz_same (g : G) (r : VReg) (k : Quad32) (i : Nat) (hi : i < 4) : (g.setVz r k k k k).vz r i = k := by
  rw [vz_set _ _ _ _ _ _ i hi]
  interval_cases i <;> rfl

theorem bcasts_run (l : List (VReg × Int)) (hnd : (l.map Prod.fst).Nodup) (s : S)
    (hr : ∀ p ∈ l, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r11 p.2)) 16) :
    ∃ out tr, execBlock I (bcasts l) s = some (out, tr) ∧ Keeps s out ∧ out.k = s.k ∧
      out.vg.mem = s.vg.mem ∧ (∀ r ∉ l.map Prod.fst, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ p ∈ l, ∀ i < 4, out.vg.vz p.1 i = s.vg.mem.readW (s.vg.ea (m .r11 p.2)) 128 := by
  induction l generalizing s with
  | nil =>
    exact ⟨s, [], rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ _ => rfl,
      fun _ hp => absurd hp List.not_mem_nil⟩
  | cons p l ih =>
    obtain ⟨r, d⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hr0 := hr (r, d) List.mem_cons_self
    let k := s.vg.mem.readW (s.vg.ea (m .r11 d)) 128
    let a : S := { s with vg := bset s.vg r k }
    have ka : Keeps s a := by cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have ma : a.vg.mem = s.vg.mem := by cases r <;> rfl
    have ea (d' : Int) : a.vg.ea (m .r11 d') = s.vg.ea (m .r11 d') := by simp only [State.ea, ka.gpr]
    obtain ⟨out, tr, hx, ko, kko, mo, fo, lo⟩ := ih hnd.2 a
      (fun p hp => by rw [ka.rd, ka.wr, ea]; exact hr p (List.mem_cons_of_mem _ hp))
    refine ⟨out, _, execBlock_app (bcast_run s r d hr0) hx, ka.trans ko, kko, mo.trans ma, ?_, ?_⟩
    · intro r' hr' i
      simp only [List.map_cons, List.mem_cons, not_or] at hr'
      rw [fo r' hr'.2 i]
      exact vz_set_ne _ hr'.1 _ _ _ _ i
    · intro p hp i hi
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [fo r hnd.1 i]
        exact vz_setVz_same s.vg r _ i hi
      · rw [lo p hp i hi, ea, ma]

/-- 512-bit loads of the 64 bytes at `r9 + d` into `r`, for each `(r, d)`. -/
def zloads (l : List (VReg × Int)) : List Ins := l.map fun p => .vmovdqu8Load p.1 (m .r9 p.2)

theorem zload_run (s : S) (r : VReg) (d : Int) (hr : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 d)) 64) :
    execBlock I [.vmovdqu8Load r (m .r9 d)] s =
      some ({ s with vg := Rind.X86_64.setZv s.vg r (s.vg.mem.readW (s.vg.ea (m .r9 d)) 512) },
        [.addr (s.vg.ea (m .r9 d))]) := by
  have l : s.vg.load512 (s.vg.ea (m .r9 d)) = some (s.vg.mem.readW (s.vg.ea (m .r9 d)) 512) := by
    simp [State.load512, hr]
  run_block [l]

theorem zloads_run (l : List (VReg × Int)) (hnd : (l.map Prod.fst).Nodup) (s : S)
    (hr : ∀ p ∈ l, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.ea (m .r9 p.2)) 64) :
    ∃ out tr, execBlock I (zloads l) s = some (out, tr) ∧ Keeps s out ∧ out.k = s.k ∧
      out.vg.mem = s.vg.mem ∧ (∀ r ∉ l.map Prod.fst, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ p ∈ l, ∀ i < 4, out.vg.vz p.1 i = lane128 (s.vg.mem.readW (s.vg.ea (m .r9 p.2)) 512) i := by
  induction l generalizing s with
  | nil =>
    exact ⟨s, [], rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, fun _ _ _ => rfl,
      fun _ hp => absurd hp List.not_mem_nil⟩
  | cons p l ih =>
    obtain ⟨r, d⟩ := p
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hr0 := hr (r, d) List.mem_cons_self
    let v := s.vg.mem.readW (s.vg.ea (m .r9 d)) 512
    let a : S := { s with vg := Rind.X86_64.setZv s.vg r v }
    have ka : Keeps s a := by cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have ma : a.vg.mem = s.vg.mem := by cases r <;> rfl
    have ea (d' : Int) : a.vg.ea (m .r9 d') = s.vg.ea (m .r9 d') := by simp only [State.ea, ka.gpr]
    obtain ⟨out, tr, hx, ko, kko, mo, fo, lo⟩ := ih hnd.2 a
      (fun p hp => by rw [ka.rd, ka.wr, ea]; exact hr p (List.mem_cons_of_mem _ hp))
    refine ⟨out, _, execBlock_app (zload_run s r d hr0) hx, ka.trans ko, kko, mo.trans ma, ?_, ?_⟩
    · intro r' hr' i
      simp only [List.map_cons, List.mem_cons, not_or] at hr'
      rw [fo r' hr'.2 i]
      exact vz_set_ne _ hr'.1 _ _ _ _ i
    · intro p hp i hi
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [fo r hnd.1 i]
        simp only [a, Rind.X86_64.setZv, vz_set _ _ _ _ _ _ i hi]
        interval_cases i <;> rfl
      · rw [lo p hp i hi, ea, ma]

/-- The nine round keys below the last and their registers. -/
def keyPairs : List (VReg × Int) := (List.range 9).map fun q => (keyRegs.getD q r0, -(16 * ((9 - q : Nat) : Int)))

/-- The four vectors of powers and their registers. -/
def powPairs : List (VReg × Int) := (List.range 4).map fun q => (powRegs.getD q r0, vectorOffset q)

theorem enc_begin1 : EncUpdate.begin_1 = zloads powPairs ++ counterBatch ++ [.lea .rax (m .rcx 16)] := by
  decide

theorem dec_begin1 : DecUpdate.begin_1 = zloads powPairs ++ bcasts keyPairs := by decide

theorem enc_keys : EncUpdate.vaesencLoopFirst4Vecs_2 = bcasts keyPairs := by decide

/-- The kernels load the nine round keys below the last into `keyRegs`. -/
theorem load_keys (s : S) (base : Addr) (alg : Algorithm) (ks : List Quad32)
    (hlast : s.vg.gpr .r11 = roundAddr base (nr alg))
    (keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16)
    (keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = ks[k]!) :
    ∃ out tr, execBlock I (bcasts keyPairs) s = some (out, tr) ∧ Keeps s out ∧ out.k = s.k ∧
      out.vg.mem = s.vg.mem ∧ (∀ r ∉ keyRegs, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ q < 9, ∀ i < 4, out.vg.vz (keyRegs.getD q r0) i = ks[nr alg - 9 + q]! := by
  have hn : 10 ≤ nr alg ∧ nr alg ≤ 14 := by cases alg <;> decide
  have at_ (q : Nat) (hq : q < 9) :
      s.vg.ea (m .r11 (-(16 * ((9 - q : Nat) : Int)))) = roundAddr base (nr alg - 9 + q) := by
    have e : s.vg.ea (m .r11 (-(16 * ((9 - q : Nat) : Int)))) = roundAddr base (nr alg - (9 - q)) :=
      round_at s.vg base _ (9 - q) _ rfl (by omega) hn.2 hlast
    rw [e, show nr alg - (9 - q) = nr alg - 9 + q by omega]
  obtain ⟨out, tr, hx, ko, kk, mo, fo, lo⟩ := bcasts_run keyPairs (by decide) s (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hq
    dsimp only
    rw [at_ q hq]
    exact keyRegion _ (by omega) (by omega))
  refine ⟨out, tr, hx, ko, kk, mo, fun r hr i => fo r (by rwa [show keyPairs.map Prod.fst = keyRegs by decide]) i,
    fun q hq i hi => ?_⟩
  have e := lo (keyRegs.getD q r0, -(16 * ((9 - q : Nat) : Int)))
    (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩) i hi
  dsimp only at e
  rw [e, at_ q hq, keyAt _ (by omega) (by omega)]

/-- The kernels load the sixteen powers at `r9` into `powRegs`. -/
theorem load_powers (s : S) (table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r9) 256) :
    ∃ out tr, execBlock I (zloads powPairs) s = some (out, tr) ∧ Keeps s out ∧ out.k = s.k ∧
      out.vg.mem = s.vg.mem ∧ (∀ r ∉ powRegs, ∀ i, out.vg.vz r i = s.vg.vz r i) ∧
      ∀ k < 16, out.vg.vz (powRegs.getD (k / 4) r0) (k % 4) =
        s.vg.mem.readW (s.vg.gpr .r9 + BitVec.ofNat 64 (16 * k)) 128 := by
  have at_ (q : Nat) : s.vg.ea (m .r9 (vectorOffset q)) = s.vg.gpr .r9 + BitVec.ofNat 64 (0 + 64 * q) :=
    ea_vec _ _ _ _ _ (BitVec.add_zero _).symm
  obtain ⟨out, tr, hx, ko, kk, mo, fo, lo⟩ := zloads_run powPairs (by decide) s (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hq
    dsimp only
    rw [at_ q]
    exact inRegions_sub table (by omega))
  refine ⟨out, tr, hx, ko, kk, mo, fun r hr i => fo r (by rwa [show powPairs.map Prod.fst = powRegs by decide]) i,
    fun k hk => ?_⟩
  have e := lo (powRegs.getD (k / 4) r0, vectorOffset (k / 4))
    (List.mem_map.mpr ⟨k / 4, List.mem_range.mpr (by omega), rfl⟩) (k % 4) (by omega)
  dsimp only at e
  rw [e, at_, lane128_readW _ _ _ (by omega), addr_add, show 0 + 64 * (k / 4) + 16 * (k % 4) = 16 * k by omega]

theorem lea_rax (s : S) :
    ∃ out, execBlock I [.lea .rax (m .rcx 16)] s = some (out, []) ∧
      out.vg.gpr .rax = s.vg.gpr .rcx + 16#64 ∧ (∀ r ≠ .rax, out.vg.gpr r = s.vg.gpr r) ∧
      out.vg.mem = s.vg.mem ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      (∀ r i, out.vg.vz r i = s.vg.vz r i) ∧ out.vg.mxcsr = s.vg.mxcsr ∧ out.lo = s.lo ∧ out.k = s.k := by
  refine ⟨?_, ?_, ?_⟩
  pick_goal 2
  · run_block [m, State.ea, show BitVec.ofInt 64 16 = 16#64 from rfl, reduceCtorEq, ite_false]
    rfl
  · refine ⟨by simp only [gpr_setReg, ite_true], fun r h => by simp only [gpr_setReg, h, ite_false],
      rfl, rfl, rfl, fun r i => by cases r <;> rfl, rfl, rfl, rfl⟩

/-! ## The bulk phase -/

/-- What the entry block leaves for the bulk phase and the remainder: the
pointers and length, the key schedule outside the buffer with its first and
last keys broadcast, the table of sixteen powers outside it, the constant
lanes, the counter lanes from `icb`, and the accumulator in the first lane
of `xmm10`, its other lanes zero. -/
structure Entry (s : S) (buf : Addr) (len : Nat) (base : Addr) (alg : Algorithm) (kw : List (BitVec 32))
    (icb h : Quad32) : Prop where
  len_lt : len < 2 ^ 64
  rdi : s.vg.gpr .rdi = buf
  rsi : s.vg.gpr .rsi = buf
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 len
  rcx : s.vg.gpr .rcx = base
  keyLen : s.vg.gpr .r10 = BitVec.ofNat 64 (4 * nk alg)
  r11 : s.vg.gpr .r11 = roundAddr base (nr alg)
  keyRegion : ∀ k, 1 ≤ k → k < nr alg → InRegions (s.vg.rd ++ s.vg.wr) (roundAddr base k) 16
  keyOff : ∀ k, 1 ≤ k → k < nr alg →
    ∃ o, roundAddr base k = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 16 ≤ 2 ^ 64
  keyAt : ∀ k, 1 ≤ k → k < nr alg → s.vg.mem.readW (roundAddr base k) 128 = (keyToRoundKeys alg kw)[k]!
  region : InRegions s.vg.wr buf len
  table : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .r9) 256
  tableOff : ∃ o, s.vg.gpr .r9 = buf + BitVec.ofNat 64 o ∧ len ≤ o ∧ o + 256 ≤ 2 ^ 64
  powers : ∀ b < 16, s.vg.mem.readW (s.vg.gpr .r9 + BitVec.ofNat 64 (16 * b)) 128 = pz h (16 - b)
  mask : ∀ i < 4, s.vg.vz r8 i = counterMask
  poly : ∀ i < 4, s.vg.vz r31 i = gfv
  inc : ∀ i < 4, s.vg.vz (.lo .xmm11) i = 0#96 ++ 4#32
  key0 : ∀ i < 4, s.vg.vz (.lo .xmm13) i = (keyToRoundKeys alg kw)[0]!
  keyN : ∀ i < 4, s.vg.vz r14 i = (keyToRoundKeys alg kw)[nr alg]!
  ctr : ∀ i < 4, s.vg.vz (.lo .xmm12) i = inc32 icb i
  acc : ∀ i, 1 ≤ i → i < 4 → s.vg.vz r10 i = 0
  below : I.eval (.vg .b) s = some (decide (len < 256))

/-- The constant lanes the bulk phase keeps for the remainder. -/
def constRegs : List VReg := [r8, r31, .lo .xmm11, .lo .xmm13, r14]

theorem const_not_body : ∀ r ∈ constRegs, r ∉ bodyRegs := by decide
theorem const_not_key : ∀ r ∈ constRegs, r ∉ keyRegs := by decide
theorem const_not_pow : ∀ r ∈ constRegs, r ∉ powRegs := by decide
theorem const_not_ghash : ∀ r ∈ constRegs, r ∉ ghashRegs := by decide

theorem pow_not_key (q : Nat) (hq : q < 4) : powRegs.getD q r0 ∉ keyRegs := by
  interval_cases q <;> decide

/-- The state after the bulk phase from the entry state `s₀`: the buffer's
whole 256-byte batches hold their GCTR output and GHASH has absorbed them
all. -/
structure Bulk (ENC : Bool) (s₀ : S) (buf : Addr) (len : Nat) (alg : Algorithm) (kw : List (BitVec 32))
    (icb h : Quad32) (s : S) : Prop where
  rdi : s.vg.gpr .rdi = buf + BitVec.ofNat 64 (256 * (len / 256))
  rsi : s.vg.gpr .rsi = buf + BitVec.ofNat 64 (256 * (len / 256))
  rdx : s.vg.gpr .rdx = BitVec.ofNat 64 (len - 256 * (len / 256))
  gpr : ∀ r ∉ [Reg.rdi, .rsi, .rdx, .rax], s.vg.gpr r = s₀.vg.gpr r
  rd : s.vg.rd = s₀.vg.rd
  wr : s.vg.wr = s₀.vg.wr
  mxcsr : s.vg.mxcsr = s₀.vg.mxcsr
  lo : s.lo = s₀.lo
  consts : ∀ r ∈ constRegs, ∀ i, s.vg.vz r i = s₀.vg.vz r i
  ctr : ∀ i < 4, s.vg.vz (.lo .xmm12) i = inc32 icb (16 * (len / 256) + i)
  acc : toPoly (s.vg.vz r10 0) = ghashPoly (toPoly h) (toPoly (s₀.vg.vz r10 0))
    ((List.range (16 * (len / 256))).map fun n => toPoly (hashBlk ENC alg kw icb s₀.vg.mem buf n))
  acc₁ : ∀ i, 1 ≤ i → i < 4 → s.vg.vz r10 i = 0
  mem : s.vg.mem = writeVectors s₀.vg.mem buf (fullOut alg kw icb 0 s₀.vg.mem buf) (4 * (len / 256))

/-- Below 256 bytes the bulk phase does nothing. -/
theorem Bulk.short (ENC : Bool) {s : S} {buf base : Addr} {len : Nat} {alg : Algorithm} {kw : List (BitVec 32)}
    {icb h : Quad32} (E : Entry s buf len base alg kw icb h) (hl : len < 256) :
    Bulk ENC s buf len alg kw icb h s := by
  have h0 : len / 256 = 0 := by omega
  exact
    { rdi := by rw [h0, E.rdi]; exact (BitVec.add_zero buf).symm
      rsi := by rw [h0, E.rsi]; exact (BitVec.add_zero buf).symm
      rdx := by rw [h0, E.rdx]; rfl
      gpr := fun _ _ => rfl
      rd := rfl
      wr := rfl
      mxcsr := rfl
      lo := rfl
      consts := fun _ _ _ => rfl
      ctr := fun i hi => by rw [h0, E.ctr i hi, Nat.mul_zero, Nat.zero_add]
      acc := by rw [h0]; simp only [Nat.mul_zero, List.range_zero, List.map_nil, ghashPoly_nil]
      acc₁ := E.acc
      mem := by rw [h0]; rfl }

/-- The decrypting kernel's bulk phase. -/
def decBulk : Prog I :=
  .ite (.vg .b) (.block []) (seqs [.block DecUpdate.begin_1, .loop (mainBody false) (.vg .ae)])

theorem dec_bulk (s : S) {buf base : Addr} {len : Nat} {alg : Algorithm} {kw : List (BitVec 32)}
    {icb h : Quad32} (E : Entry s buf len base alg kw icb h) :
    ∃ out tr, Exec I decBulk s tr out ∧ Bulk false s buf len alg kw icb h out := by
  have hlen := E.len_lt
  by_cases hshort : len < 256
  · have hb : I.eval (.vg .b) s = some true := by rw [E.below]; simpa using hshort
    exact ⟨s, _, Exec.iteT hb (Exec.block rfl), Bulk.short false E hshort⟩
  have hb : I.eval (.vg .b) s = some false := by rw [E.below]; simpa using hshort
  obtain ⟨a, ta, xa, ka, -, ma, fa, pa⟩ := load_powers s E.table
  obtain ⟨c, tc, xc, kc, -, mc, fc, lc⟩ := load_keys a base alg (keyToRoundKeys alg kw)
    (by rw [ka.gpr]; exact E.r11) (fun k h₁ h₂ => by rw [ka.rd, ka.wr]; exact E.keyRegion k h₁ h₂)
    (fun k h₁ h₂ => by rw [ma]; exact E.keyAt k h₁ h₂)
  have xb : execBlock I DecUpdate.begin_1 s = some (c, ta ++ tc) := by
    rw [dec_begin1]; exact execBlock_app xa xc
  have vc (r : VReg) (h₁ : r ∉ powRegs) (h₂ : r ∉ keyRegs) (i : Nat) : c.vg.vz r i = s.vg.vz r i := by
    rw [fc r h₂ i, fa r h₁ i]
  have kc' : Keeps s c := ka.trans kc
  have C : MainCtx c s.vg.mem buf len base alg kw h :=
    { len_lt := hlen
      r10 := by rw [kc'.gpr]; exact E.keyLen
      r11 := by rw [kc'.gpr]; exact E.r11
      keyRegion := fun k h₁ h₂ => by rw [kc'.rd, kc'.wr]; exact E.keyRegion k h₁ h₂
      keyOff := E.keyOff
      keyAt := E.keyAt
      keys := lc
      key0 := fun i hi => by rw [vc _ (by decide) (by decide) i]; exact E.key0 i hi
      keyN := fun i hi => by rw [vc _ (by decide) (by decide) i]; exact E.keyN i hi
      mask := fun i hi => by rw [vc _ (by decide) (by decide) i]; exact E.mask i hi
      poly := fun i hi => by rw [vc _ (by decide) (by decide) i]; exact E.poly i hi
      inc := fun i hi => by rw [vc _ (by decide) (by decide) i]; exact E.inc i hi
      powers := fun k hk => by rw [fc _ (pow_not_key (k / 4) (by omega)) (k % 4), pa k hk, E.powers k hk]
      region := by rw [kc'.wr]; exact E.region }
  have P : MainPass false c s.vg.mem buf len alg kw icb h (s.vg.vz r10 0) 0 c :=
    { rdi := by rw [kc'.gpr, E.rdi]; exact (BitVec.add_zero buf).symm
      rsi := by rw [kc'.gpr, E.rsi]; exact (BitVec.add_zero buf).symm
      rdx := by rw [kc'.gpr, E.rdx]; rfl
      gpr := fun _ _ => rfl
      rd := rfl
      wr := rfl
      mxcsr := rfl
      lo := rfl
      frame := fun _ _ _ => rfl
      ctr := fun i hi => by rw [vc _ (by decide) (by decide) i, E.ctr i hi, Nat.mul_zero, Nat.zero_add]
      acc := by
        rw [vc _ (by decide) (by decide) 0]
        simp only [lag, Bool.false_eq_true, ite_false, Nat.sub_zero, Nat.mul_zero, List.range_zero,
          List.map_nil, ghashPoly_nil]
      acc₁ := fun i h₁ h₂ => by rw [vc _ (by decide) (by decide) i]; exact E.acc i h₁ h₂
      last := fun h => absurd h (by decide)
      mem := by rw [mc, ma]; rfl }
  obtain ⟨d, td, xd, Pd⟩ := main_passes false C 0 c P (by simp [lag]) (by omega)
  refine ⟨d, _, Exec.iteF hb (Exec.seq (Exec.block xb) xd), ?_⟩
  have pacc := Pd.acc
  simp only [lag, Bool.false_eq_true, ite_false, Nat.sub_zero] at pacc
  exact
    { rdi := Pd.rdi
      rsi := Pd.rsi
      rdx := Pd.rdx
      gpr := fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        rw [Pd.gpr r (by simp [hr.1, hr.2.1, hr.2.2.1]), kc'.gpr]
      rd := by rw [Pd.rd, kc'.rd]
      wr := by rw [Pd.wr, kc'.wr]
      mxcsr := by rw [Pd.mxcsr, kc'.mxcsr]
      lo := by rw [Pd.lo, kc'.lo]
      consts := fun r hr i => by
        rw [Pd.frame r (const_not_body r hr) i, vc r (const_not_pow r hr) (const_not_key r hr) i]
      ctr := Pd.ctr
      acc := pacc
      acc₁ := Pd.acc₁
      mem := Pd.mem }

/-! ## The encrypting kernel -/

/-- The encrypting kernel hashes its last pass's ciphertext after the loop. -/
theorem enc_last {s₀ d : S} {mem₀ : Mem} {buf : Addr} {len : Nat} {alg : Algorithm} {kw : List (BitVec 32)}
    {icb h c₀ : Quad32} {T : Nat} (hT : 1 ≤ T) (P : MainPass true s₀ mem₀ buf len alg kw icb h c₀ T d)
    (mask : ∀ i < 4, s₀.vg.vz r8 i = counterMask) (poly : ∀ i < 4, s₀.vg.vz r31 i = gfv)
    (powers : ∀ k < 16, s₀.vg.vz (powRegs.getD (k / 4) r0) (k % 4) = pz h (16 - k)) :
    ∃ out, execBlock I EncUpdate.ghashLastCiphertext4x d = some (out, []) ∧ Keeps d out ∧
      out.vg.mem = d.vg.mem ∧ (∀ r ∉ ghashRegs, ∀ i, out.vg.vz r i = d.vg.vz r i) ∧
      toPoly (out.vg.vz r10 0) = ghashPoly (toPoly h) (toPoly c₀)
        ((List.range (16 * T)).map fun n => toPoly (hashBlk true alg kw icb mem₀ buf n)) ∧
      ∀ i, 1 ≤ i → i < 4 → out.vg.vz r10 i = 0 := by
  obtain ⟨out, x, k, -, m, f, a₀, a₁⟩ := ghash_last d
    (fun i hi => by rw [P.frame r8 (by decide) i]; exact mask i hi)
    (fun i hi => by rw [P.frame r31 (by decide) i]; exact poly i hi)
  refine ⟨out, x, k, m, f, ?_, a₁⟩
  have pacc := P.acc
  simp only [lag, ite_true] at pacc
  rw [a₀, ghashSum_poly d.vg h _ rfl P.acc₁
      (fun k hk => by rw [P.frame _ (pow_regs (k / 4) (by omega)) (k % 4)]; exact powers k hk),
    pacc, ← ghashPoly_append, show 16 * T = 16 * (T - 1) + 16 by omega, List.range_add, List.map_append,
    List.map_map]
  refine congrArg (ghashPoly _ _) (congrArg (_ ++ ·) (List.map_congr_left fun k hk => ?_))
  rw [List.mem_range] at hk
  simp only [Function.comp_apply, hashBlk, ite_true]
  rw [data_reg (k / 4) (by omega), P.last rfl (k / 4) (by omega) (k % 4) (by omega), Nat.add_assoc,
    show 4 * (k / 4) + k % 4 = k by omega]

/-- The encrypting kernel's bulk phase. -/
def encBulk : Prog I :=
  .ite (.vg .b) (.block [])
    (seqs [.block EncUpdate.begin_1, .loop (.block EncUpdate.vaesencLoopFirst4Vecs) (.vg .ne),
      .block EncUpdate.vaesencLoopFirst4Vecs_1,
      .ite (.vg .b) (.block []) (seqs [.block EncUpdate.vaesencLoopFirst4Vecs_2, .loop (mainBody true) (.vg .ae)]),
      .block EncUpdate.ghashLastCiphertext4x])

theorem sub_gctr : (XReg.xmm9 :: roundRegs true ++ cipherRegs).map VReg.lo ⊆ bodyRegs := by decide

set_option maxHeartbeats 1600000 in
theorem enc_bulk (s : S) {buf base : Addr} {len : Nat} {alg : Algorithm} {kw : List (BitVec 32)}
    {icb h : Quad32} (E : Entry s buf len base alg kw icb h) :
    ∃ out tr, Exec I encBulk s tr out ∧ Bulk true s buf len alg kw icb h out := by
  have hlen := E.len_lt
  by_cases hshort : len < 256
  · have hb : I.eval (.vg .b) s = some true := by rw [E.below]; simpa using hshort
    exact ⟨s, _, Exec.iteT hb (Exec.block rfl), Bulk.short true E hshort⟩
  have hb : I.eval (.vg .b) s = some false := by rw [E.below]; simpa using hshort
  -- The powers, the first counter vectors, and the first round key's address.
  obtain ⟨a₁, t₁, x₁, k₁, -, m₁, f₁, p₁⟩ := load_powers s E.table
  obtain ⟨a₂, x₂, k₂, m₂, f₂, c₂, l₂⟩ := counter_run a₁ icb 0 (keyToRoundKeys alg kw)[0]!
    (fun i hi => by rw [f₁ _ (by decide) i]; exact E.mask i hi)
    (fun i hi => by rw [f₁ _ (by decide) i, Nat.zero_add]; exact E.ctr i hi)
    (fun i hi => by rw [f₁ _ (by decide) i]; exact E.inc i hi)
    (fun i hi => by rw [f₁ _ (by decide) i]; exact E.key0 i hi)
  obtain ⟨a, x₃, ax, ga, ma, rda, wra, va, mxa, loa, -⟩ := lea_rax a₂
  obtain ⟨tb, xbegin⟩ : ∃ tb, execBlock I EncUpdate.begin_1 s = some (a, tb) :=
    ⟨_, by rw [enc_begin1]; exact execBlock_app (execBlock_app x₁ x₂) x₃⟩
  have k12 := k₁.trans k₂
  have ga' (r : Reg) (hr : r ≠ .rax) : a.vg.gpr r = s.vg.gpr r := by rw [ga r hr, k12.gpr]
  have rda' : a.vg.rd = s.vg.rd := by rw [rda, k12.rd]
  have wra' : a.vg.wr = s.vg.wr := by rw [wra, k12.wr]
  have ma' : a.vg.mem = s.vg.mem := by rw [ma, m₂, m₁]
  have ea (r : Reg) (hr : r ≠ .rax) (hb : s.vg.gpr r = buf) (v : Nat) :
      a.vg.ea (m r (vectorOffset v)) = buf + BitVec.ofNat 64 (0 + 64 * v) :=
    ea_vec _ _ _ _ _ (by rw [ga' r hr, hb]; exact (BitVec.add_zero buf).symm)
  -- The first batch's rounds, last round, and stores.
  obtain ⟨b₁, tg, xg, gg, rdg, wrg, mxg, log, fg, lg, mg⟩ := first_bulk_gctr a base alg kw icb 0
    (by rw [ax, k12.gpr, E.rcx]; rfl) (by rw [ga' .r11 (by decide)]; exact E.r11)
    (fun k h₁ h₂ => by rw [rda', wra']; exact E.keyRegion k h₁ h₂)
    (fun k h₁ h₂ => by rw [ma']; exact E.keyAt k h₁ h₂)
    (fun i hi => by
      have e := (va r14 i).trans ((f₂ r14 (by decide) i).trans (f₁ r14 (by decide) i))
      rw [E.keyN i hi] at e
      exact e)
    (fun j hj i hi => (va _ i).trans (l₂ j hj i hi))
    (fun j hj => by
      rw [rda', wra', ea .rdi (by decide) E.rdi]
      exact inRegions_wr (inRegions_sub E.region (by omega)))
    (fun j hj => by
      rw [wra', ea .rsi (by decide) E.rsi]
      exact inRegions_sub E.region (by omega))
  obtain ⟨b, xadv, di, si, dx, gadv, madv, rdadv, wradv, mxadv, loadv, vadv, cb⟩ := first_bulk_advance b₁
  obtain ⟨mid, tl, t12, xl, x12⟩ := seq_inv xg
  have x12' : execBlock I (EncUpdate.vaesencLoopFirst4Vecs_1.take 12) mid = some (b₁, t12) := by
    cases x12 with
    | block h => exact h
  have xv1 : execBlock I EncUpdate.vaesencLoopFirst4Vecs_1 mid = some (b, t12 ++ []) := by
    rw [← List.take_append_drop 12 EncUpdate.vaesencLoopFirst4Vecs_1]
    exact execBlock_app x12' xadv
  -- What the first batch leaves.
  have gb (r : Reg) (hr : r ∉ [Reg.rdi, .rsi, .rdx, .rax]) : b.vg.gpr r = s.vg.gpr r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [gadv r (by simp [hr.1, hr.2.1, hr.2.2.1]), gg r hr.2.2.2, ga' r hr.2.2.2]
  have rdB : b.vg.rd = s.vg.rd := by rw [rdadv, rdg, rda']
  have wrB : b.vg.wr = s.vg.wr := by rw [wradv, wrg, wra']
  have mxB : b.vg.mxcsr = s.vg.mxcsr := by rw [mxadv, mxg, mxa, k12.mxcsr]
  have loB : b.lo = s.lo := by rw [loadv, log, loa, k12.lo]
  have rdiB : b.vg.gpr .rdi = buf + BitVec.ofNat 64 (256 * 1) := by
    rw [di, gg _ (by decide), ga' _ (by decide), E.rdi]
  have rsiB : b.vg.gpr .rsi = buf + BitVec.ofNat 64 (256 * 1) := by
    rw [si, gg _ (by decide), ga' _ (by decide), E.rsi]
  have rdxB : b.vg.gpr .rdx = BitVec.ofNat 64 (len - 256 * 1) := by
    rw [dx, gg _ (by decide), ga' _ (by decide), E.rdx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have vb1 (r : VReg) (h₁ : r ∉ [.lo .xmm0, .lo .xmm1, .lo .xmm2, .lo .xmm3, .lo .xmm12])
      (h₂ : r ∉ (XReg.xmm9 :: roundRegs true ++ cipherRegs).map .lo) (i : Nat) : b.vg.vz r i = a₁.vg.vz r i := by
    rw [vadv r i, fg r h₂ i, va r i, f₂ r h₁ i]
  have vB (r : VReg) (h₀ : r ∉ powRegs) (h₁ : r ∉ bodyRegs) (i : Nat) : b.vg.vz r i = s.vg.vz r i := by
    rw [vb1 r (fun h => h₁ (sub_counter h)) (fun h => h₁ (sub_gctr h)) i, f₁ r h₀ i]
  have accB (i : Nat) : b.vg.vz r10 i = s.vg.vz r10 i := by
    rw [vb1 r10 (by decide) (by decide) i, f₁ r10 (by decide) i]
  have powB (k : Nat) (hk : k < 16) : b.vg.vz (powRegs.getD (k / 4) r0) (k % 4) = pz h (16 - k) := by
    have hq : powRegs.getD (k / 4) r0 ∉ [.lo .xmm0, .lo .xmm1, .lo .xmm2, .lo .xmm3, .lo .xmm12] ∧
        powRegs.getD (k / 4) r0 ∉ (XReg.xmm9 :: roundRegs true ++ cipherRegs).map .lo := by
      have : k / 4 < 4 := by omega
      generalize k / 4 = q at this ⊢
      interval_cases q <;> decide
    rw [vb1 _ hq.1 hq.2, p₁ k hk, E.powers k hk]
  have ctrB (i : Nat) (hi : i < 4) : b.vg.vz (.lo .xmm12) i = inc32 icb (16 * 1 + i) := by
    rw [vadv _ i, fg _ (by decide) i, va _ i, c₂ i hi, show 0 + 16 + i = 16 * 1 + i by omega]
  have lastB (v : Nat) (hv : v < 4) (i : Nat) (hi : i < 4) :
      b.vg.vz (.lo cipherRegs[v]!) i = outBlk alg kw icb s.vg.mem buf (16 * (1 - 1) + 4 * v + i) := by
    have e := lg v hv i hi
    rw [ma', ea .rdi (by decide) E.rdi] at e
    rw [vadv _ i]
    refine e.trans ?_
    rw [outBlk, inBlk, show 16 * (1 - 1) + 4 * v + i = 4 * v + i by omega, show (4 * v + i) / 4 = v by omega,
      show (4 * v + i) % 4 = i by omega]
    simp only [Nat.zero_add]
    rfl
  have memB : b.vg.mem = writeVectors s.vg.mem buf (fullOut alg kw icb 0 s.vg.mem buf) (4 * 1) := by
    rw [madv, mg, outputVectors, show 4 * 1 = 4 * (0 + 1) from rfl, writeVectors_four]
    change List.foldl _ a.vg.mem (List.range 4) = List.foldl _ s.vg.mem (List.range 4)
    rw [ma']
    apply List.foldl_ext
    intro mm v hv
    have hv4 := List.mem_range.mp hv
    dsimp only
    refine congrArg₂ (fun x y => Mem.writeW mm x y) ?_ ?_
    · rw [ea_vec _ .rsi buf 0 v (by
        show a.vg.gpr .rsi = _
        rw [ga' .rsi (by decide), E.rsi]
        exact (BitVec.add_zero buf).symm)]
      simp only [Nat.zero_add, Nat.mul_zero]
    · rw [zmm_ofLanes]
      unfold fullOut
      apply ofLanes128_congr
      intro i hi
      have e := lg v hv4 i hi
      rw [ma', ea .rdi (by decide) E.rdi] at e
      refine e.trans ?_
      simp only [Nat.zero_add, Nat.mul_zero]
      rfl
  have hb2 : I.eval (.vg .b) b = some (decide (len < 512)) := by
    rw [cb, rdxB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Option.some.injEq, decide_eq_decide]
    omega
  have cipher_not_key (v : Nat) (hv : v < 4) : VReg.lo cipherRegs[v]! ∉ keyRegs := by
    interval_cases v <;> decide
  have mk (X : S) (kX : Keeps b X) (mX : X.vg.mem = b.vg.mem)
      (vX : ∀ r ∉ keyRegs, ∀ i, X.vg.vz r i = b.vg.vz r i) :
      MainPass true X s.vg.mem buf len alg kw icb h (s.vg.vz r10 0) 1 X :=
    { rdi := by rw [kX.gpr]; exact rdiB
      rsi := by rw [kX.gpr]; exact rsiB
      rdx := by rw [kX.gpr]; exact rdxB
      gpr := fun _ _ => rfl
      rd := rfl
      wr := rfl
      mxcsr := rfl
      lo := rfl
      frame := fun _ _ _ => rfl
      ctr := fun i hi => by rw [vX _ (by decide) i]; exact ctrB i hi
      acc := by
        rw [vX _ (by decide) 0, accB 0]
        simp only [lag, ite_true, Nat.sub_self, Nat.mul_zero, List.range_zero, List.map_nil, ghashPoly_nil]
      acc₁ := fun i h₁ h₂ => by rw [vX _ (by decide) i, accB i]; exact E.acc i h₁ h₂
      last := fun _ v hv i hi => by rw [vX _ (cipher_not_key v hv) i]; exact lastB v hv i hi
      mem := by rw [mX, memB] }
  have fin (X d : S) (tr : List Leak) (kX : Keeps b X) (vX : ∀ r ∉ keyRegs, ∀ i, X.vg.vz r i = b.vg.vz r i)
      (P : MainPass true X s.vg.mem buf len alg kw icb h (s.vg.vz r10 0) (len / 256) d)
      (xd : Exec I (.ite (.vg .b) (.block [])
        (seqs [.block EncUpdate.vaesencLoopFirst4Vecs_2, .loop (mainBody true) (.vg .ae)])) b tr d) :
      ∃ out tr, Exec I encBulk s tr out ∧ Bulk true s buf len alg kw icb h out := by
    have vXs (r : VReg) (h₀ : r ∉ keyRegs) (h₁ : r ∉ powRegs) (h₂ : r ∉ bodyRegs) (i : Nat) :
        X.vg.vz r i = s.vg.vz r i := by
      rw [vX r h₀ i, vB r h₁ h₂ i]
    obtain ⟨out, xo, ko, mo, fo, ao, a₁o⟩ := enc_last (by omega) P
      (fun i hi => by rw [vXs r8 (by decide) (by decide) (by decide) i]; exact E.mask i hi)
      (fun i hi => by rw [vXs r31 (by decide) (by decide) (by decide) i]; exact E.poly i hi)
      (fun k hk => by rw [vX _ (pow_not_key (k / 4) (by omega)) (k % 4)]; exact powB k hk)
    refine ⟨out, _, Exec.iteF hb (Exec.seq (Exec.block xbegin) (Exec.seq xl (Exec.seq (Exec.block xv1)
      (Exec.seq xd (Exec.block xo))))), ?_⟩
    exact
      { rdi := by rw [ko.gpr]; exact P.rdi
        rsi := by rw [ko.gpr]; exact P.rsi
        rdx := by rw [ko.gpr]; exact P.rdx
        gpr := fun r hr => by
          have hr' : r ∉ [Reg.rdi, .rsi, .rdx] := fun h => hr (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            tauto)
          rw [ko.gpr, P.gpr r hr', kX.gpr, gb r hr]
        rd := by rw [ko.rd, P.rd, kX.rd, rdB]
        wr := by rw [ko.wr, P.wr, kX.wr, wrB]
        mxcsr := by rw [ko.mxcsr, P.mxcsr, kX.mxcsr, mxB]
        lo := by rw [ko.lo, P.lo, kX.lo, loB]
        consts := fun r hr i => by
          rw [fo r (const_not_ghash r hr) i, P.frame r (const_not_body r hr) i,
            vXs r (const_not_key r hr) (const_not_pow r hr) (const_not_body r hr) i]
        ctr := fun i hi => by rw [fo _ (by decide) i]; exact P.ctr i hi
        acc := ao
        acc₁ := a₁o
        mem := by rw [mo, P.mem] }
  by_cases hmid : len < 512
  · have h1 : len / 256 = 1 := by omega
    exact fin b b _ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ _ => rfl)
      (by rw [h1]; exact mk b ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ _ _ => rfl))
      (Exec.iteT (by rw [hb2]; simpa using hmid) (Exec.block rfl))
  obtain ⟨c, tc, xc, kc, -, mc, fc, lc⟩ := load_keys b base alg (keyToRoundKeys alg kw)
    (by rw [gb _ (by decide)]; exact E.r11) (fun k h₁ h₂ => by rw [rdB, wrB]; exact E.keyRegion k h₁ h₂)
    (fun k h₁ h₂ => by
      obtain ⟨o, ho, hl, hb⟩ := E.keyOff k h₁ h₂
      rw [memB, ho, readW_writeVectors _ _ _ _ _ _ (by omega) (by decide) (by omega), ← ho]
      exact E.keyAt k h₁ h₂)
  have C : MainCtx c s.vg.mem buf len base alg kw h :=
    { len_lt := hlen
      r10 := by rw [kc.gpr, gb _ (by decide)]; exact E.keyLen
      r11 := by rw [kc.gpr, gb _ (by decide)]; exact E.r11
      keyRegion := fun k h₁ h₂ => by rw [kc.rd, kc.wr, rdB, wrB]; exact E.keyRegion k h₁ h₂
      keyOff := E.keyOff
      keyAt := E.keyAt
      keys := lc
      key0 := fun i hi => by rw [fc _ (by decide) i, vB _ (by decide) (by decide) i]; exact E.key0 i hi
      keyN := fun i hi => by rw [fc _ (by decide) i, vB _ (by decide) (by decide) i]; exact E.keyN i hi
      mask := fun i hi => by rw [fc _ (by decide) i, vB _ (by decide) (by decide) i]; exact E.mask i hi
      poly := fun i hi => by rw [fc _ (by decide) i, vB _ (by decide) (by decide) i]; exact E.poly i hi
      inc := fun i hi => by rw [fc _ (by decide) i, vB _ (by decide) (by decide) i]; exact E.inc i hi
      powers := fun k hk => by rw [fc _ (pow_not_key (k / 4) (by omega)) (k % 4)]; exact powB k hk
      region := by rw [kc.wr, wrB]; exact E.region }
  obtain ⟨d, td, xd, Pd⟩ := main_passes true C 1 c (mk c kc mc fc) (by simp [lag]) (by omega)
  exact fin c d _ kc fc Pd
    (Exec.iteF (by rw [hb2]; simpa using hmid) (Exec.seq (Exec.block (by rw [enc_keys]; exact xc)) xd))

end rind.x86_64.aesgcmavx512asm
