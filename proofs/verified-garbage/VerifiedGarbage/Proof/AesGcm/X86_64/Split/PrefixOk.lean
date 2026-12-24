module

import VerifiedGarbage.Proof.Framework.Omega
public import VerifiedGarbage.Proof.AesGcm.X86_64.StreamTo.BlkCall
public import VerifiedGarbage.Proof.AesGcm.X86_64.OneBlocks.Piece
public import VerifiedGarbage.Impl.AesGcm.X86_64.Short
public import VerifiedGarbage.Impl.ChaCha20Poly1305.X86_64.SealGather
import VerifiedGarbage.Proof.Framework.X86_64.CallSp
import VerifiedGarbage.Proof.AesGcm.X86_64.Arith
import VerifiedGarbage.Proof.Gcm.Stream
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.AesGcm.X86_64.Absorb
import VerifiedGarbage.Proof.AesGcm.X86_64.Loops

/-! ### `AesGcm.X86_64.Split.Prefix`, which only this module used -/

section

/-!
# AES-GCM `seal_split` on x86-64: the whole blocks at `src`

Untrusted: everything here is checked by Lean. After `J₀` and the
additional data, `prefix` encrypts the `q = ⌊sl / 16⌋` whole blocks at `src`
to `dst` and absorbs them by a call of `vg_aes_gcm_encrypt_blocks_to` with
`dst`, `q` and its working space pushed for it (`preCall_ok`), copies the
`sl mod 16` bytes left to `dst` (`copyLoop`), and keeps `len` at `auxO` and
the data from those bytes on as the data (`prefix_ok`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.StreamTo (BlkToFn covers_cons' covers_nil' sub_add_ofNat off_bound stackArg_entry)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

/-- Environment and input/output regions for the fused
out-of-place block call shared by split and gather sealing. -/
structure CallRegions (M : CtxMode) (Ctx W SP D S : Addr) (R n sl : Nat) (s : State)
    (layout : Prop := (⟨S, sl⟩ : Region).Disjoint ⟨D, n⟩) (depth : Nat := 56) : Prop where
  env : Env Ctx (W + BitVec.ofNat 64 16) W SP s
  lay : Lay Ctx (W + BitVec.ofNat 64 16) W SP
  rounds : RoundsAt s.mem W R
  data : DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n
  srcCov : Covers [⟨S, sl⟩] (s.rd ++ s.wr)
  sW : (⟨S, sl⟩ : Region).Disjoint ⟨W, 2560⟩
  sD : layout
  sWrap : S.toNat + sl ≤ 2 ^ 64
  sl_le : sl ≤ n
  kw : (below SP depth).Disjoint ⟨W, 2560⟩
  kd : (below SP depth).Disjoint ⟨D, n⟩
  ks : (below SP depth).Disjoint ⟨S, sl⟩
  kM : (below SP depth).Disjoint ⟨Ctx, M.len⟩
  stackSpace : depth ≤ SP.toNat
  ext : CtxExt M Ctx (W + BitVec.ofNat 64 16) W SP D n s

/-- Register and region conditions of the compact seal call, common to both
supported layouts. Its input and output start at the same address or occupy
disjoint regions. -/
abbrev SealRegions (M : CtxMode) (Ctx W SP D S : Addr) (R n sl : Nat) (s : State) :=
  CallRegions M Ctx W SP D S R n sl s (S = D ∨ (⟨S, sl⟩ : Region).Disjoint ⟨D, n⟩) 24

theorem CallRegions.forSeal {M : CtxMode} {Ctx W SP D S : Addr} {R n sl : Nat} {s : State}
    (h : CallRegions M Ctx W SP D S R n sl s) : SealRegions M Ctx W SP D S R n sl s :=
  { h with
    sD := Or.inr h.sD
    kw := h.kw.sub_left (below_sub (by decide) (by decide))
    kd := h.kd.sub_left (below_sub (by decide) (by decide))
    ks := h.ks.sub_left (below_sub (by decide) (by decide))
    kM := h.kM.sub_left (below_sub (by decide) (by decide))
    stackSpace := Nat.le_trans (by decide) h.stackSpace }

/-- Environment, input and output regions, and argument slots for the fused
out-of-place block call shared by split and gather sealing. -/
structure CallInputs (M : CtxMode) (Ctx W SP D S : Addr) (R n sl : Nat) (s : State) : Prop where
  env : Env Ctx (W + BitVec.ofNat 64 16) W SP s
  lay : Lay Ctx (W + BitVec.ofNat 64 16) W SP
  rounds : RoundsAt s.mem W R
  dat : s.mem.readW (W + BitVec.ofNat 64 200) 64 = D
  src : s.mem.readW (W + BitVec.ofNat 64 224) 64 = S
  data : DataW Ctx (W + BitVec.ofNat 64 16) W SP s D n
  srcCov : Covers [⟨S, sl⟩] (s.rd ++ s.wr)
  sW : (⟨S, sl⟩ : Region).Disjoint ⟨W, 2560⟩
  sD : (⟨S, sl⟩ : Region).Disjoint ⟨D, n⟩
  sWrap : S.toNat + sl ≤ 2 ^ 64
  sl_le : sl ≤ n
  kw : (below SP 56).Disjoint ⟨W, 2560⟩
  kd : (below SP 56).Disjoint ⟨D, n⟩
  ks : (below SP 56).Disjoint ⟨S, sl⟩
  kM : (below SP 56).Disjoint ⟨Ctx, M.len⟩
  sp56 : 56 ≤ SP.toNat
  ext : CtxExt M Ctx (W + BitVec.ofNat 64 16) W SP D n s

/-- The fused callee uses only its registers and regions. Split's argument loader
also reads the two saved pointers. -/
theorem CallInputs.regions {M : CtxMode} {Ctx W SP D S : Addr} {R n sl : Nat} {s : State}
    (h : CallInputs M Ctx W SP D S R n sl s) : CallRegions M Ctx W SP D S R n sl s :=
  ⟨h.env, h.lay, h.rounds, h.data, h.srcCov, h.sW, h.sD, h.sWrap, h.sl_le,
   h.kw, h.kd, h.ks, h.kM, h.sp56, h.ext⟩

/-- Split sealing additionally saves the two lengths used by its tail. -/
structure PP (M : CtxMode) (Ctx W SP D S : Addr) (R n sl : Nat) (s : State) : Prop extends CallInputs M Ctx W SP D S R n sl s where
  len : s.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 n
  slen : s.mem.readW (W + BitVec.ofNat 64 192) 64 = BitVec.ofNat 64 sl

/-- A part of a region covered is covered. -/
theorem covers_off' {p : Addr} {k d m : Nat} {ts : List Region} (h : Covers [⟨p, k⟩] ts) (hd : d + m ≤ k)
    (hk : k < 2 ^ 64 := by decide) : Covers [⟨p + BitVec.ofNat 64 d, m⟩] ts := X86_64.covers_off h hd hk

/-- A prefix of a region covered is covered. -/
theorem covers_pre {p : Addr} {k m : Nat} {ts : List Region} (h : Covers [⟨p, k⟩] ts) (hm : m ≤ k) :
    Covers [⟨p, m⟩] ts := fun a j ⟨r, hr, hc⟩ => by
  simp only [List.mem_singleton] at hr; subst hr
  exact h a j ⟨_, List.mem_singleton_self _, by simp only [Region.Contains] at hc ⊢; omega_arith⟩

/-- Covered by a list, so by it after another region. -/
theorem covers_tail {rs ts : List Region} {r : Region} (h : Covers rs ts) : Covers rs (r :: ts) :=
  fun a j ⟨x, hx, hc⟩ => by
    obtain ⟨y, hy, hc'⟩ := h a j ⟨x, hx, hc⟩
    exact ⟨y, List.mem_cons_of_mem _ hy, hc'⟩

/-- Covered by `ts ++ us`, so by `ts ++ x :: us`. -/
theorem covers_ins {rs ts us : List Region} {x : Region} (h : Covers rs (ts ++ us)) : Covers rs (ts ++ x :: us) :=
  fun a j hx => by
    obtain ⟨y, hy, hc'⟩ := h a j hx
    rcases List.mem_append.mp hy with hy | hy
    · exact ⟨y, List.mem_append_left _ hy, hc'⟩
    · exact ⟨y, List.mem_append_right _ (List.mem_cons_of_mem _ hy), hc'⟩

theorem covers_right {rs ts us : List Region} (h : Covers rs us) : Covers rs (ts ++ us) :=
  fun a j hx => by
    obtain ⟨y, hy, hc'⟩ := h a j hx
    exact ⟨y, List.mem_append_right _ hy, hc'⟩

section
variable {M : CtxMode} {Ctx W SP D S : Addr} {R n sl : Nat} {s : State} (h : CallRegions M Ctx W SP D S R n sl s)
include h

omit h in
/-- A region of the stack below `SP - a`, in the 56 bytes below `SP`. -/
theorem stk56_sub {a k : Nat} (ha : a ≤ 56) (hk : k ≤ a) :
    Region.Sub ⟨SP - BitVec.ofNat 64 a, k⟩ (below SP 56) := Offset.sub_below _ (by omega_arith) (by omega_arith)

/-- The regions the call reads and writes, for `q` whole blocks. -/
abbrev callRd (M : CtxMode) (Ctx SP S : Addr) (q : Nat) : List Region :=
  [⟨Ctx, M.len⟩, ⟨S, q * 16⟩, ⟨SP - BitVec.ofNat 64 24, 24⟩]
abbrev callWr (W D : Addr) (q : Nat) : List Region :=
  [⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48, 16⟩, ⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16, 16⟩,
    ⟨D, q * 16⟩, ⟨W + BitVec.ofNat 64 448, 2112⟩]

/-- The counter block and `Y` of the state, and the working space of the call. -/
abbrev cbR (W : Addr) : Region := ⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48, 16⟩
abbrev yR (W : Addr) : Region := ⟨W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16, 16⟩
abbrev scR (W : Addr) : Region := ⟨W + BitVec.ofNat 64 448, 2112⟩

omit h in
theorem cb_sub : Region.Sub (cbR W) ⟨W + BitVec.ofNat 64 16, 80⟩ := Offset.sub_base _ (by decide)
omit h in
theorem y_sub : Region.Sub (yR W) ⟨W + BitVec.ofNat 64 16, 80⟩ := Offset.sub_base _ (by decide)
omit h in
theorem st_w : Region.Sub ⟨W + BitVec.ofNat 64 16, 80⟩ ⟨W, 2560⟩ := Lay.wSub (by decide)
omit h in
theorem sc_w : Region.Sub (scR W) ⟨W, 2560⟩ := Lay.wSub (by decide)
omit h in
theorem sc_b : Region.Sub (scR W) ⟨W + BitVec.ofNat 64 96, 2464⟩ := Offset.sub _ (by decide) (by decide)

/-- What the call of `vg_aes_gcm_encrypt_blocks_to` needs, at its entry. -/
theorem callPre {q : Nat} (hq : 16 * q ≤ sl) {u : State}
    (hrsp : u.gpr .rsp = SP - BitVec.ofNat 64 32) (hrd : u.rd = callRd M Ctx SP S q) (hwr : u.wr = callWr W D q)
    (h_di : u.gpr .rdi = Ctx) (h_si : u.gpr .rsi = BitVec.ofNat 64 R)
    (h_dx : u.gpr .rdx = W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48)
    (h_cx : u.gpr .rcx = W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (h_8 : u.gpr .r8 = S)
    (h_9 : u.gpr .r9 = BitVec.ofNat 64 q) (a0 : stackArg u 0 = D) (a1 : stackArg u 1 = BitVec.ofNat 64 q)
    (a2 : stackArg u 2 = W + BitVec.ofNat 64 448) (hok : M.ok u.mem Ctx) :
    (Proof.AesGcm.encryptBlocksToX86_64M M).pre u := by
  have L := h.lay
  have hn := h.data.ok.lt
  obtain sl64 : sl < 2 ^ 64 := by have := h.sl_le; omega_arith
  obtain hqn : (BitVec.ofNat 64 q).toNat = q := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega_arith)
  obtain hRn : (BitVec.ofNat 64 R).toNat = R := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by rcases h.rounds.2 with h | h | h <;> subst h <;> decide)
  have sp : 56 ≤ SP.toNat := h.stackSpace
  obtain hargs : (Proof.AesGcm.args u 3) = ⟨SP - BitVec.ofNat 64 24, 24⟩ := by
    simp only [Proof.AesGcm.args, stackArgAddr, hrsp]
    rw [sub_add_ofNat _ (by decide)]
  obtain hret : (Proof.AesGcm.ret u) = ⟨SP - BitVec.ofNat 64 32, 8⟩ := by simp only [Proof.AesGcm.ret, hrsp]
  obtain hstk : (Proof.AesGcm.stk24 u) = ⟨SP - BitVec.ofNat 64 56, 24⟩ := by
    simp only [Proof.AesGcm.stk24, below, hrsp]
    rw [← Offset.sub_add_eq, ← BitVec.ofNat_add]
  obtain tA : Region.Sub ⟨SP - BitVec.ofNat 64 24, 24⟩ (below SP 56) := stk56_sub (by decide) (by decide)
  obtain tR' : Region.Sub ⟨SP - BitVec.ofNat 64 32, 8⟩ (below SP 56) := stk56_sub (by decide) (by decide)
  obtain tS : Region.Sub ⟨SP - BitVec.ofNat 64 56, 24⟩ (below SP 56) := stk56_sub (by decide) (by decide)
  obtain pr : Region.Sub ⟨S, q * 16⟩ ⟨S, sl⟩ := Region.sub_prefix (by omega_arith)
  obtain ds : Region.Sub ⟨D, q * 16⟩ ⟨D, n⟩ := Region.sub_prefix (by have := h.sl_le; omega_arith)
  obtain cW : Region.Sub (cbR W) ⟨W, 2560⟩ := fun a hc => st_w a (cb_sub a hc)
  obtain yW : Region.Sub (yR W) ⟨W, 2560⟩ := fun a hc => st_w a (y_sub a hc)
  obtain ws : (W + BitVec.ofNat 64 448).toNat = W.toNat + 448 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 448) (by decide)]
    have := L.ww; omega_arith
  obtain st16 : (W + BitVec.ofNat 64 16).toNat = W.toNat + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 16) (by decide)]
    have := L.ww; omega_arith
  obtain st48 : (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48).toNat = W.toNat + 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 48) (by decide), st16]
    have := L.ww; omega_arith
  obtain st32 : (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16).toNat = W.toNat + 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 16) (by decide), st16]
    have := L.ww; omega_arith
  obtain hsp32 : (SP - BitVec.ofNat 64 32).toNat = SP.toNat - 32 := toNat_sub_ofNat (by omega_arith)
  obtain dS := h.sW.sub_left pr
  obtain dD := h.data.ok.w.sub_left ds
  simp only [Proof.AesGcm.encryptBlocksToX86_64M, Proof.AesGcm.blocksToPreM, Proof.AesGcm.arg, hargs, hret,
    hstk, hrd, hwr, h_di, h_si, h_dx, h_cx, h_8, h_9, a0, a1, a2, hqn, hrsp, Proof.AesGcm.rounds, hRn]
  refine ⟨trivial, trivial, trivial, h.ext.cs.sub_right cb_sub, h.ext.cs.sub_right y_sub, h.ext.cd.sub_right ds,
    h.ext.cw.sub_right sc_w,
    Offset.disjoint _ (.inr (by decide)) (by have := L.sw; omega_arith) (by have := L.sw; omega_arith),
    (dS.sub_right cW).symm, (dD.sub_right cW).symm, (L.sb.sub_left cb_sub).sub_right sc_b,
    (h.kw.sub_right cW).symm.sub_right tA,
    (dS.sub_right yW).symm, (dD.sub_right yW).symm, (L.sb.sub_left y_sub).sub_right sc_b,
    (h.kw.sub_right yW).symm.sub_right tA,
    (h.sD.sub_left pr).sub_right ds, dS.sub_right sc_w, dD.sub_right sc_w,
    (h.kd.sub_right ds).symm.sub_right tA, (h.kw.sub_right sc_w).symm.sub_right tA,
    (h.kw.sub_left tR').sub_right cW, (h.kw.sub_left tR').sub_right yW, (h.kd.sub_left tR').sub_right ds,
    (h.kw.sub_left tR').sub_right sc_w,
    h.kM.sub_left tS, (h.kw.sub_left tS).sub_right cW, (h.kw.sub_left tS).sub_right yW,
    (h.ks.sub_left tS).sub_right pr, (h.kd.sub_left tS).sub_right ds, (h.kw.sub_left tS).sub_right sc_w,
    h.ext.w, by rw [st48]; have := L.ww; omega_arith, by rw [st32]; have := L.ww; omega_arith, by have := h.sWrap; omega_arith,
    by have := h.data.ok.wrap; have := h.sl_le; omega_arith, by rw [ws]; have := L.ww; omega_arith,
    by rw [hsp32]; omega_arith, by rw [hsp32]; omega_arith, h.rounds.2, hok⟩

/-- The state the call of `vg_aes_gcm_encrypt_blocks_to` starts from. -/
abbrev callU (M : CtxMode) (Ctx W SP D S : Addr) (q : Nat) (st : State) : State :=
  (pushed [.rax, .r10, .r11] st).callEntry.withRegions (callRd M Ctx SP S q) (callWr W D q)

/-- What the call of `vg_aes_gcm_encrypt_blocks_to` starts from: its
precondition, the regions it may access, and its arguments. -/
theorem callIn {q : Nat} (hq : 16 * q ≤ sl) {st : State}
    (hsp : st.gpr .rsp = SP) (hrd : st.rd = s.rd) (hwr : st.wr = s.wr) (hm : st.mem = s.mem)
    (h_di : st.gpr .rdi = Ctx) (h_si : st.gpr .rsi = BitVec.ofNat 64 R)
    (h_dx : st.gpr .rdx = W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48)
    (h_cx : st.gpr .rcx = W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (h_8 : st.gpr .r8 = S)
    (h_9 : st.gpr .r9 = BitVec.ofNat 64 q) (h_10 : st.gpr .r10 = BitVec.ofNat 64 q) (h_11 : st.gpr .r11 = D)
    (h_ax : st.gpr .rax = W + BitVec.ofNat 64 448) :
    (Proof.AesGcm.encryptBlocksToX86_64M M).pre (callU M Ctx W SP D S q st) ∧
      Covers (callRd M Ctx SP S q ++ callWr W D q)
        ((pushed [.rax, .r10, .r11] st).rd ++ (pushed [.rax, .r10, .r11] st).wr) ∧
      Covers (callWr W D q) (pushed [.rax, .r10, .r11] st).wr ∧
      (∀ r, r ≠ .rsp → (callU M Ctx W SP D S q st).gpr r = st.gpr r) ∧
      (callU M Ctx W SP D S q st).gpr .rsp = SP - BitVec.ofNat 64 32 ∧
      stackArg (callU M Ctx W SP D S q st) 0 = D ∧ stackArg (callU M Ctx W SP D S q st) 1 = BitVec.ofNat 64 q ∧
      stackArg (callU M Ctx W SP D S q st) 2 = W + BitVec.ofNat 64 448 := by
  have L := h.lay
  have sp : 56 ≤ SP.toNat := h.stackSpace
  have hn := h.data.ok.lt
  obtain hqs : q * 16 ≤ sl := by omega_arith
  obtain hn8 : 8 * [Reg.rax, .r10, .r11].length ≤ (st.gpr .rsp).toNat := by rw [hsp]; simp; omega_arith
  obtain ⟨hpf, hpj⟩ := pushRegs_mem st [.rax, .r10, .r11] (by decide) hn8
  obtain hpj' : ∀ j (hj : j < 3), (pushed [.rax, .r10, .r11] st).mem.readW (SP - BitVec.ofNat 64 (8 * (j + 1))) 64 =
      st.gpr ([Reg.rax, .r10, .r11][j]'hj) := fun j hj => by rw [← hsp]; exact hpj j hj
  obtain hP : (pushed [.rax, .r10, .r11] st).gpr .rsp = SP - BitVec.ofNat 64 24 := by rw [pushed_rsp, hsp]; rfl
  obtain hpf' : Frame [⟨SP - BitVec.ofNat 64 24, 24⟩] st.mem (pushed [.rax, .r10, .r11] st).mem := by
    rw [hsp] at hpf; exact hpf
  obtain hE : Frame [⟨SP - BitVec.ofNat 64 32, 8⟩] (pushed [.rax, .r10, .r11] st).mem
      (pushed [.rax, .r10, .r11] st).callEntry.mem := by
    have := callEntry_frame (pushed [.rax, .r10, .r11] st)
    rw [hP] at this
    simpa only [below, ← Offset.sub_add_eq, ← BitVec.ofNat_add] using this
  obtain b56 : ∀ {a k : Nat}, a ≤ 56 → k ≤ a → ∃ r ∈ [below SP 56], Region.Sub ⟨SP - BitVec.ofNat 64 a, k⟩ r :=
    fun ha hk => ⟨_, List.mem_singleton_self _, stk56_sub ha hk⟩
  obtain fS : Frame [below SP 56] st.mem (pushed [.rax, .r10, .r11] st).callEntry.mem :=
    (hpf'.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact b56 (by decide) (by decide)).trans
      (hE.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact b56 (by decide) (by decide))
  obtain hPsp8 : 8 ≤ (SP - BitVec.ofNat 64 24).toNat := by rw [toNat_sub_ofNat (by omega_arith)]; omega_arith
  obtain hPt : (SP - BitVec.ofNat 64 24).toNat = SP.toNat - 24 := toNat_sub_ofNat (by omega_arith)
  obtain ea : ∀ i, i < 3 → stackArg ((pushed [.rax, .r10, .r11] st).callEntry.withRegions (callRd M Ctx SP S q)
      (callWr W D q)) i =
      (pushed [.rax, .r10, .r11] st).mem.readW (SP - BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * i)) 64 :=
    fun i hi => stackArg_entry hP hPsp8 _ _ (by rw [hPt]; omega_arith)
  obtain a0 := ea 0 (by decide)
  obtain a1 := ea 1 (by decide)
  obtain a2 := ea 2 (by decide)
  rw [show SP - BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * 0) = SP - BitVec.ofNat 64 (8 * (2 + 1)) from
    by simp, hpj' 2 (by decide)] at a0
  rw [show SP - BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * 1) = SP - BitVec.ofNat 64 (8 * (1 + 1)) from
    sub_add_ofNat _ (by decide), hpj' 1 (by decide)] at a1
  rw [show SP - BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * 2) = SP - BitVec.ofNat 64 (8 * (0 + 1)) from
    sub_add_ofNat _ (by decide), hpj' 0 (by decide)] at a2
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at a0 a1 a2
  obtain gU : ∀ r, r ≠ .rsp →
      ((pushed [.rax, .r10, .r11] st).callEntry.withRegions (callRd M Ctx SP S q) (callWr W D q)).gpr r = st.gpr r :=
    fun r hr => by rw [State.withRegions_gpr, State.callEntry_gpr _ hr, pushed_gpr _ _ hr]
  obtain hU : ((pushed [.rax, .r10, .r11] st).callEntry.withRegions (callRd M Ctx SP S q) (callWr W D q)).gpr .rsp =
      SP - BitVec.ofNat 64 32 := by
    rw [State.withRegions_gpr, State.callEntry_rsp, hP, ← Offset.sub_add_eq]; rfl
  have kM := h.kM
  obtain hok : M.ok ((pushed [.rax, .r10, .r11] st).callEntry.withRegions (callRd M Ctx SP S q) (callWr W D q)).mem Ctx := by
    rw [State.withRegions_mem]
    exact M.frame fS (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact kM.symm) h.ext.w
      (hm ▸ h.ext.ok)
  obtain hpre := callPre h hq hU rfl rfl (by rw [gU _ (by decide)]; exact h_di) (by rw [gU _ (by decide)]; exact h_si)
    (by rw [gU _ (by decide)]; exact h_dx) (by rw [gU _ (by decide)]; exact h_cx) (by rw [gU _ (by decide)]; exact h_8)
    (by rw [gU _ (by decide)]; exact h_9) (by rw [a0, h_11]) (by rw [a1, h_10]) (by rw [a2, h_ax]) hok
  obtain hPw : (pushed [.rax, .r10, .r11] st).wr = ⟨SP - BitVec.ofNat 64 24, 24⟩ :: s.wr := by
    rw [pushed_wr, hsp, hwr]; rfl
  obtain hPr : (pushed [.rax, .r10, .r11] st).rd = s.rd := by rw [pushed_rd, hrd]
  have perm := h.env.perm
  obtain cC : Covers [cbR W] s.wr := covers_off' perm.st (show 48 + 16 ≤ 80 by decide)
  obtain cY : Covers [yR W] s.wr := covers_off' perm.st (show 16 + 16 ≤ 80 by decide)
  obtain cSc : Covers [scR W] s.wr := covers_off' perm.w (show 448 + 2112 ≤ 2560 by decide)
  obtain cD : Covers [⟨D, q * 16⟩] s.wr := covers_pre h.data.wr (by have := h.sl_le; omega_arith)
  obtain cR : Covers [⟨S, q * 16⟩] (s.rd ++ s.wr) := covers_pre h.srcCov hqs
  have cK : Covers [⟨Ctx, M.len⟩] (s.rd ++ s.wr) := h.ext.cov
  obtain cw : Covers (callWr W D q) (pushed [.rax, .r10, .r11] st).wr := by
    rw [hPw]
    exact covers_cons' (covers_tail cC) (covers_cons' (covers_tail cY) (covers_cons' (covers_tail cD)
      (covers_cons' (covers_tail cSc) covers_nil')))
  obtain cr : Covers (callRd M Ctx SP S q ++ callWr W D q)
      ((pushed [.rax, .r10, .r11] st).rd ++ (pushed [.rax, .r10, .r11] st).wr) := by
    rw [hPr, hPw]
    exact covers_cons' (covers_ins cK) (covers_cons' (covers_ins cR)
      (covers_cons' (covers_of_mem (by simp)) (covers_cons' (covers_right (covers_tail cC))
      (covers_cons' (covers_right (covers_tail cY)) (covers_cons' (covers_right (covers_tail cD))
      (covers_cons' (covers_right (covers_tail cSc)) covers_nil'))))))
  exact ⟨hpre, cr, cw, gU, hU, a0.trans h_11, a1.trans h_10, a2.trans h_ax⟩

/-- The call of `vg_aes_gcm_encrypt_blocks_to` on the `q` whole blocks at
`S`, to `D`, with `D`, `q` and the working space pushed for it. -/
theorem preCall_ok (T : BlkToFn M) {q : Nat} (hq : 16 * q ≤ sl) {st : State}
    (hsp : st.gpr .rsp = SP) (hrd : st.rd = s.rd) (hwr : st.wr = s.wr) (hm : st.mem = s.mem)
    (h_di : st.gpr .rdi = Ctx) (h_si : st.gpr .rsi = BitVec.ofNat 64 R)
    (h_dx : st.gpr .rdx = W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48)
    (h_cx : st.gpr .rcx = W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (h_8 : st.gpr .r8 = S)
    (h_9 : st.gpr .r9 = BitVec.ofNat 64 q) (h_10 : st.gpr .r10 = BitVec.ofNat 64 q) (h_11 : st.gpr .r11 = D)
    (h_ax : st.gpr .rax = W + BitVec.ofNat 64 448) :
    WP isa (.frame (.push [.rax, .r10, .r11]) (.call T.fn.name T.fn.code) (.pop .rax 3)) st fun st' =>
      (∀ r ∈ calleeSaved, st'.gpr r = st.gpr r) ∧ st'.rd = st.rd ∧ st'.wr = st.wr ∧
      Frame (callWr W D q ++ [below SP 56]) st.mem st'.mem ∧
      blocksAt st'.mem D q = ctr32 (ctxCiph s.mem Ctx R) (blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48))
        (blocksAt s.mem S q) ∧
      blockAt st'.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48) =
        Nat.repeat inc32 q (blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48)) ∧
      blockAt st'.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) =
        ghashFrom (ctxH s.mem Ctx) (blockAt s.mem (W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)) (blocksAt st'.mem D q) := by
  have L := h.lay
  have sp : 56 ≤ SP.toNat := h.stackSpace
  have hn := h.data.ok.lt
  obtain hqs : q * 16 ≤ sl := by omega_arith
  obtain hn8 : 8 * [Reg.rax, .r10, .r11].length ≤ (st.gpr .rsp).toNat := by rw [hsp]; simp; omega_arith
  obtain ⟨hpf, hpj⟩ := pushRegs_mem st [.rax, .r10, .r11] (by decide) hn8
  obtain hP : (pushed [.rax, .r10, .r11] st).gpr .rsp = SP - BitVec.ofNat 64 24 := by rw [pushed_rsp, hsp]; rfl
  obtain hpf' : Frame [⟨SP - BitVec.ofNat 64 24, 24⟩] st.mem (pushed [.rax, .r10, .r11] st).mem := by
    rw [hsp] at hpf; exact hpf
  obtain hE : Frame [⟨SP - BitVec.ofNat 64 32, 8⟩] (pushed [.rax, .r10, .r11] st).mem
      (pushed [.rax, .r10, .r11] st).callEntry.mem := by
    have := callEntry_frame (pushed [.rax, .r10, .r11] st)
    rw [hP] at this
    simpa only [below, ← Offset.sub_add_eq, ← BitVec.ofNat_add] using this
  obtain b56 : ∀ {a k : Nat}, a ≤ 56 → k ≤ a → ∃ r ∈ [below SP 56], Region.Sub ⟨SP - BitVec.ofNat 64 a, k⟩ r :=
    fun ha hk => ⟨_, List.mem_singleton_self _, stk56_sub ha hk⟩
  obtain fS : Frame [below SP 56] st.mem (pushed [.rax, .r10, .r11] st).callEntry.mem :=
    (hpf'.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact b56 (by decide) (by decide)).trans
      (hE.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact b56 (by decide) (by decide))
  have kM := h.kM
  obtain ⟨hpre, cr, cw, gU, -, a0, -, -⟩ := callIn h hq hsp hrd hwr hm h_di h_si h_dx h_cx h_8 h_9 h_10 h_11 h_ax
  -- What the push and the return address leave as it was.
  obtain keep : ∀ {p : Addr} {k : Nat}, (⟨p, k⟩ : Region).Disjoint (below SP 56) → k ≤ 2 ^ 64 →
      bytesAt (pushed [.rax, .r10, .r11] st).callEntry.mem p k = bytesAt s.mem p k := fun hd hk => by
    rw [← hm]
    exact bytesAt_frame fS (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact hd) hk
  obtain keepB : ∀ {p : Addr}, (⟨p, 16⟩ : Region).Disjoint (below SP 56) →
      blockAt (pushed [.rax, .r10, .r11] st).callEntry.mem p = blockAt s.mem p := fun hd => by
    rw [blockAt, blockAt, keep hd (by decide)]
  obtain cW : Region.Sub (cbR W) ⟨W, 2560⟩ := fun a hc => st_w a (cb_sub a hc)
  obtain yW : Region.Sub (yR W) ⟨W, 2560⟩ := fun a hc => st_w a (y_sub a hc)
  obtain eC := keepB ((h.kw.sub_right cW).symm)
  obtain eY := keepB ((h.kw.sub_right yW).symm)
  obtain eS : blocksAt (pushed [.rax, .r10, .r11] st).callEntry.mem S q = blocksAt s.mem S q := by
    rw [Proof.Gcm.blocksAt_eq, Proof.Gcm.blocksAt_eq,
      keep ((h.ks.sub_right (Region.sub_prefix (by omega_arith))).symm) (by have := h.sWrap; omega_arith)]
  obtain hRb : 16 * (R + 1) ≤ 256 := by rcases h.rounds.2 with h | h | h <;> subst h <;> decide
  obtain eK : ctxCiph (pushed [.rax, .r10, .r11] st).callEntry.mem Ctx R = ctxCiph s.mem Ctx R := by
    simp only [ctxCiph]
    rw [keep ((kM.sub_right (Region.sub_prefix (Nat.le_trans hRb M.ge))).symm) (Nat.le_trans hRb (by decide))]
  obtain eH : ctxH (pushed [.rax, .r10, .r11] st).callEntry.mem Ctx = ctxH s.mem Ctx := by
    simp only [ctxH]
    exact keepB ((kM.sub_right (Offset.sub_base _ (by have := M.ge; omega_arith))).symm)
  obtain hqn : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := h.sl_le; omega_arith)
  obtain hRn : (BitVec.ofNat 64 R).toNat = R := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by rcases h.rounds.2 with h | h | h <;> subst h <;> decide)
  refine WP.frame (by simp) (by decide) (by decide) hn8 (WP.call_sp_mx (k := Proof.AesGcm.encryptBlocksToX86_64M M)
    T.ok T.sp (by have := T.xd; omega_arith) hpre cr cw fun s' hrd' hwr' hcs hfr _ ⟨s₂, hm₂, _, hpost⟩ _ => ?_)
  obtain r₃ := hcs _ (by decide : Reg.rsp ∈ calleeSaved)
  simp only [Proof.AesGcm.encryptBlocksToX86_64M, Proof.AesGcm.blocksToPost, Proof.AesGcm.blocksPostAt, Proof.AesGcm.arg, a0,
    State.withRegions_mem, gU _ (by decide : Reg.rdi ≠ .rsp), gU _ (by decide : Reg.rsi ≠ .rsp),
    gU _ (by decide : Reg.rdx ≠ .rsp), gU _ (by decide : Reg.rcx ≠ .rsp), gU _ (by decide : Reg.r8 ≠ .rsp),
    gU _ (by decide : Reg.r9 ≠ .rsp), h_di, h_si, h_dx, h_cx, h_8, h_9, h_11, hqn, hRn, hm₂, eK, eH,
    eC, eY, eS] at hpost
  obtain ⟨o₁, o₂, o₃⟩ := hpost
  refine ⟨r₃, hwr', fun m u fm => ?_⟩
  -- The `pop` loses the frame's 24 bytes, in the stack below `SP`, apart from
  -- the outputs.
  obtain fm' : Frame [below SP 56] s'.mem m := by
    rw [hsp] at fm
    exact fm.sub fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact b56 (by decide) (by decide)
  obtain one : ∀ {r : Region}, (below SP 56).Disjoint r → ∀ r' ∈ [below SP 56], r.Disjoint r' := fun hd r' hr => by
    simp only [List.mem_singleton] at hr; subst hr; exact hd.symm
  obtain kD : blocksAt m D q = blocksAt s'.mem D q :=
    blocksAt_frame fm' (one (h.kd.sub_right (Region.sub_prefix (by have := h.sl_le; omega_arith))))
      (by have := h.data.ok.wrap; have := h.sl_le; omega_arith)
  obtain kC := blockAt_frame fm' (one (h.kw.sub_right cW))
  obtain kY := blockAt_frame fm' (one (h.kw.sub_right yW))
  dsimp only
  refine ⟨fun r hr => ?_, by rw [popped_rd, hrd', pushed_rd], by rw [popped_wr, hwr', pushed_wr]; rfl,
    ?_, ?_, ?_, ?_⟩
  · by_cases hr' : r = .rsp
    · subst hr'; rw [popped_rsp, r₃, hP, hsp]
      show SP - BitVec.ofNat 64 24 + BitVec.ofNat 64 24 = SP
      exact BitVec.sub_add_cancel _ _
    · rw [popped_gpr _ _ _ hr' (fun e => by subst e; simp [calleeSaved] at hr), hcs r hr, pushed_gpr _ _ hr']
  · refine Frame.trans ?_ (fm'.sub fun r hr => ⟨below SP 56, by simp, by
      simp only [List.mem_singleton] at hr; subst hr; exact fun _ h => h⟩)
    obtain bT : Region.Sub (below ((pushed [.rax, .r10, .r11] st).gpr .rsp) (T.fn.code.x86_64Depth + 8)) (below SP 56) := by
      obtain h₁ := below_sub (sp := (pushed [.rax, .r10, .r11] st).gpr .rsp) (a := T.fn.code.x86_64Depth + 8) (b := 32)
        (by have := T.xd; omega_arith) (by decide)
      obtain e : below (SP - BitVec.ofNat 64 24) 32 = ⟨SP - BitVec.ofNat 64 56, 32⟩ := by
        simp only [below, ← Offset.sub_add_eq, ← BitVec.ofNat_add]
      rw [hP] at h₁ ⊢
      rw [e] at h₁
      exact fun a h' => stk56_sub (by decide) (by decide) a (h₁ a h')
    refine (hpf'.sub fun r hr => ?_).trans (hfr.sub fun r hr => ?_)
    · simp only [List.mem_singleton] at hr; subst hr
      exact ⟨below SP 56, by simp, stk56_sub (by decide) (by decide)⟩
    · rcases List.mem_append.mp hr with hr | hr
      · exact ⟨r, List.mem_append_left _ hr, fun _ h => h⟩
      · simp only [List.mem_singleton] at hr; subst hr
        exact ⟨below SP 56, by simp, bT⟩
  · rw [kD]; exact o₁
  · rw [kC]; exact o₂
  · rw [kY, kD, o₁]; exact o₃

end

/-! ## The blocks around the call -/

end VG.Proof.AesGcm.X86_64.Split

end

end


/-!
# AES-GCM `seal_split` on x86-64: `prefix`

Untrusted: everything here is checked by Lean. `prefix` leaves the
`q = ⌊sl / 16⌋` whole blocks at `src` encrypted to `dst` and absorbed, the
counter block advanced by `q`, the `sl mod 16` bytes left copied after them,
`len` kept at `auxO` and the data from those bytes on as the data
(`prefix_ok`), having written only the counter block and `Y`, the blocks and
the bytes copied, the slots it keeps, the call's working space and the 56
bytes below `SP`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace VG.Proof.AesGcm.X86_64.Split

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesGcm.X86_64 VG.WriteBytes
open VG.Proof.Gcm.X86_64.Stitch (CtxMode)
open VG.Proof.AesGcm.X86_64.StreamTo (BlkToFn)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt ctxCiph ctxH ctr32 ghashFrom inc32)

/-- The counter block and `Y` of the state. -/
abbrev cbA (W : Addr) : Addr := W + BitVec.ofNat 64 16 + BitVec.ofNat 64 48
abbrev yA (W : Addr) : Addr := W + BitVec.ofNat 64 16 + BitVec.ofNat 64 16

/-- After the call (or none, for no whole block): what it did. -/
structure Mid2 (Ctx W SP D S : Addr) (R sl : Nat) (s s₂ : State) : Prop where
  env : Env Ctx (W + BitVec.ofNat 64 16) W SP s₂
  rd : s₂.rd = s.rd
  wr : s₂.wr = s.wr
  frame : Frame (callWr W D (sl / 16) ++ [below SP 56]) s.mem s₂.mem
  blocks : blocksAt s₂.mem D (sl / 16) = ctr32 (ctxCiph s.mem Ctx R) (blockAt s.mem (cbA W)) (blocksAt s.mem S (sl / 16))
  ctr : blockAt s₂.mem (cbA W) = Nat.repeat inc32 (sl / 16) (blockAt s.mem (cbA W))
  y : blockAt s₂.mem (yA W) = ghashFrom (ctxH s.mem Ctx) (blockAt s.mem (yA W)) (blocksAt s₂.mem D (sl / 16))

/-- What `prefix` leaves. -/
structure PPost (Ctx W SP D S : Addr) (R n sl : Nat) (s s' : State) : Prop where
  env : Env Ctx (W + BitVec.ofNat 64 16) W SP s'
  rd : s'.rd = s.rd
  wr : s'.wr = s.wr
  frame : Frame (callWr W D (sl / 16) ++ [⟨D + BitVec.ofNat 64 (16 * (sl / 16)), sl % 16⟩,
    ⟨W + BitVec.ofNat 64 200, 24⟩, below SP 56]) s.mem s'.mem
  blocks : blocksAt s'.mem D (sl / 16) = ctr32 (ctxCiph s.mem Ctx R) (blockAt s.mem (cbA W)) (blocksAt s.mem S (sl / 16))
  ctr : blockAt s'.mem (cbA W) = Nat.repeat inc32 (sl / 16) (blockAt s.mem (cbA W))
  y : blockAt s'.mem (yA W) = ghashFrom (ctxH s.mem Ctx) (blockAt s.mem (yA W)) (blocksAt s'.mem D (sl / 16))
  tail : bytesAt s'.mem (D + BitVec.ofNat 64 (16 * (sl / 16))) (sl % 16) =
    bytesAt s.mem (S + BitVec.ofNat 64 (16 * (sl / 16))) (sl % 16)
  dat : s'.mem.readW (W + BitVec.ofNat 64 200) 64 = D + BitVec.ofNat 64 (16 * (sl / 16))
  len : s'.mem.readW (W + BitVec.ofNat 64 208) 64 = BitVec.ofNat 64 (n - 16 * (sl / 16))
  aux : s'.mem.readW (W + BitVec.ofNat 64 216) 64 = BitVec.ofNat 64 n

section
variable {M : CtxMode} {Ctx W SP D S : Addr} {R n sl : Nat} {s : State} (h : PP M Ctx W SP D S R n sl s)
include h

omit h in
/-- A slot of `W` from `W + 128` on is apart from what the call writes. -/
theorem block_slot_disj (h : CallRegions M Ctx W SP D S R n sl s) {q d : Nat} (hq : q * 16 ≤ n) (h₁ : 128 ≤ d) (h₂ : d + 8 ≤ 448) :
    ∀ r ∈ callWr W D q ++ [below SP 56], (⟨W + BitVec.ofNat 64 d, 8⟩ : Region).Disjoint r := by
  have L := h.lay
  intro r hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | rfl
  · rw [add_ofNat_assoc]; exact L.w_w (.inr (by omega_arith)) (by omega_arith) (by decide)
  · rw [add_ofNat_assoc]; exact L.w_w (.inr (by omega_arith)) (by omega_arith) (by decide)
  · exact ((h.data.ok.w.sub_left (Region.sub_prefix hq)).sub_right (Lay.wSub (by omega_arith))).symm
  · exact L.w_w (.inl (by omega_arith)) (by omega_arith) (by decide)
  · exact (h.kw.sub_right (Lay.wSub (by omega_arith))).symm

theorem slot_disj {q d : Nat} (hq : q * 16 ≤ n) (h₁ : 128 ≤ d) (h₂ : d + 8 ≤ 448) :
    ∀ r ∈ callWr W D q ++ [below SP 56], (⟨W + BitVec.ofNat 64 d, 8⟩ : Region).Disjoint r :=
  block_slot_disj h.toCallInputs.regions hq h₁ h₂

/-- `src` is apart from what the call writes. -/
theorem src_disj {q : Nat} (hq : q * 16 ≤ n) {p : Addr} {k : Nat} (hs : Region.Sub ⟨p, k⟩ ⟨S, sl⟩) :
    ∀ r ∈ callWr W D q ++ [below SP 56], (⟨p, k⟩ : Region).Disjoint r := by
  intro r hr
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | rfl
  · exact (h.sW.sub_left hs).sub_right (fun a hc => st_w a (cb_sub a hc))
  · exact (h.sW.sub_left hs).sub_right (fun a hc => st_w a (y_sub a hc))
  · exact (h.sD.sub_left hs).sub_right (Region.sub_prefix hq)
  · exact (h.sW.sub_left hs).sub_right sc_w
  · exact (h.ks.sub_right hs).symm

/-- A slot of `W` from `W + 128` on is apart from what the call and the copy write. -/
theorem slot_disj2 {d : Nat} (h₁ : 128 ≤ d) (h₂ : d + 8 ≤ 448) :
    ∀ r ∈ callWr W D (sl / 16) ++ [⟨D + BitVec.ofNat 64 (16 * (sl / 16)), sl % 16⟩, below SP 56],
      (⟨W + BitVec.ofNat 64 d, 8⟩ : Region).Disjoint r := by
  have hsl := h.sl_le
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact slot_disj h (by omega_arith) h₁ h₂ r (List.mem_append_left _ hr)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ((h.data.ok.w.sub_left (Offset.sub_base D (by omega_arith))).sub_right (Lay.wSub (by omega_arith))).symm
    · exact slot_disj h (q := sl / 16) (by omega_arith) h₁ h₂ _ (List.mem_append_right _ (List.mem_singleton_self _))

end

end VG.Proof.AesGcm.X86_64.Split
