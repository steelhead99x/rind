module

public import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.DirectBatches
public import VerifiedGarbage.Proof.Gcm.StreamTo
import VerifiedGarbage.Proof.Gcm.Split
import VerifiedGarbage.Proof.AesGcm.AArch64.Body
import VerifiedGarbage.Proof.AesGcm.AArch64.Loops
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GenericStream
import VerifiedGarbage.Proof.AesGcm.AArch64.Callee
import VerifiedGarbage.Proof.Cmac.Frame
import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Framework.AArch64.Inline
import VerifiedGarbage.Proof.Gcm.SealGather
import VerifiedGarbage.Proof.AesGcm.AArch64.Env
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd

/-! The effect of a gather batch on the descriptor loop's counter and hash
positions, including the pending ciphertext from earlier descriptors. -/
@[expose] public section
namespace VG.Proof.Gcm.AArch64.Stitch
open VG VG.AArch64
open VG.Proof.AesGcm.AArch64
open VG.Proof.AesGcm.AArch64.Stitch (pre sFrame tblR)
open VG.Proof.Gcm (Ctr xorKs)
open VG.Spec.Gcm (Block blockAt blocksAt ghashFrom)
open VG.Spec.Aes (bytesAt)
open VG.Impl.AesGcm.AArch64.DirectGather (hashO)

abbrev batchFrame (Wn : Nat) (O St W : Addr) (b : Nat) : List Region :=
  [⟨O, b⟩, ⟨St + BitVec.ofNat 64 16, 16⟩, ⟨St + BitVec.ofNat 64 48, 32⟩,
   ⟨W + BitVec.ofNat 64 hashO, 8⟩, ⟨W + BitVec.ofNat 64 512, Wn - 512⟩]

structure BatchProgress (Wn R n T : Nat) (Ctx St W SP D O B : Addr) (icb Y : Block) (s t : State)
    (b j : Nat) : Prop where
  le : b ≤ n
  whole : 16 ∣ b
  hashed : 16*j ≤ T+b
  data : bytesAt t.mem O b = xorKs (ciphOf s.mem Ctx R) icb T (bytesAt s.mem D b)
  ctr : Ctr t.mem (St + BitVec.ofNat 64 48) (St + BitVec.ofNat 64 64) (ciphOf s.mem Ctx R) icb (T+b)
  y : blockAt t.mem (St + BitVec.ofNat 64 16) = ghashFrom (Spec.Gcm.ctxH s.mem Ctx) Y (blocksAt t.mem B j)
  hashPtr : t.mem.readW (W + BitVec.ofNat 64 hashO) 64 = B + BitVec.ofNat 64 (16*j)
  src : t.gpr .x23 = D + BitVec.ofNat 64 b
  dst : t.gpr .x26 = O + BitVec.ofNat 64 b
  rest : t.gpr .x24 = BitVec.ofNat 64 (n-b)
  env : Env Wn Ctx St W SP t
  saved : ∀ r ∈ preserved, r ≠ .x23 → r ≠ .x24 → r ≠ .x26 → r ≠ .x30 → t.gpr r = s.gpr r
  frame : Frame (batchFrame Wn O St W b) s.mem t.mem
  rd : t.rd = s.rd
  wr : t.wr = s.wr

theorem batches_progress {Wn R n T h k : Nat} {Ctx St W SP D O B : Addr} {icb Y : Block} {s t : State}
    (hs : BatchIn Wn Ctx St W SP D O R n s) (L : Lay Wn Ctx St W)
    (whole : T = 16 * (h+k)) (atO : O = B + BitVec.ofNat 64 T)
    (base : DataW Wn Ctx St W s B (T+n))
    (hy : blockAt s.mem (St + BitVec.ofNat 64 16) = ghashFrom (Spec.Gcm.ctxH s.mem Ctx) Y (blocksAt s.mem B h))
    (hc : Ctr s.mem (St + BitVec.ofNat 64 48) (St + BitVec.ofNat 64 64) (ciphOf s.mem Ctx R) icb T)
    (slot : s.mem.readW (W + BitVec.ofNat 64 hashO) 64 = B + BitVec.ofNat 64 (16*h))
    (res : BatchesPost Ctx St W D O (B + BitVec.ofNat 64 (16*h)) R n k s t) :
    ∃ b j, b = (if batchTest n = 0 then 0 else pre n) ∧
      j = (if batchTest n = 0 then h else (T+b)/16) ∧ BatchProgress Wn R n T Ctx St W SP D O B icb Y s t b j := by
  rcases res with ⟨zero, q⟩ | ⟨nz, u, p, z⟩
  · refine ⟨0, h, by simp [zero], by simp [zero], Nat.zero_le _, ⟨0,rfl⟩, by omega, by rfl, by simpa only [q.mem, Nat.add_zero] using hc,
      by simpa only [q.mem] using hy, by rwa [q.mem], by rw [q.others _ (by decide), hs.x23]; simp,
      by rw [q.others _ (by decide), hs.x26]; simp, by rw [q.others _ (by decide), hs.x24, Nat.sub_zero],
      hs.env.of_regs q, fun r hr _ _ _ _ => q.others r (by simp only [List.mem_singleton]; intro e; subst r; contradiction),
      q.mem ▸ Frame.refl _ _, q.rd, q.wr⟩
  have hw := L.hWn
  have pSep {X : Region} (xs : X.Disjoint ⟨St,80⟩) (xw : X.Disjoint ⟨W,Wn⟩) :
      ∀ r ∈ [⟨St + BitVec.ofNat 64 16,16⟩, ⟨W + BitVec.ofNat 64 512,256⟩], X.Disjoint r := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact xs.sub_right (Lay.stSub (by decide))
    · exact xw.sub_right (Lay.wSub (by omega))
  have keySep := pSep L.cs L.cw'
  have cipher := ciph_frame p.frame keySep hs.rounds
  have hash : Spec.Gcm.ctxH u.mem Ctx = Spec.Gcm.ctxH s.mem Ctx :=
    blockAt_frame p.frame fun r hr => (keySep r hr).sub_left (Lay.ctxSub (by decide))
  have hc' : Ctr u.mem (St + BitVec.ofNat 64 48) (St + BitVec.ofNat 64 64) (ciphOf s.mem Ctx R) icb T :=
    Ctr.frame p.frame (fun r hr => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact L.st_st (.inr (by decide)) (by decide) (by decide)
      · exact L.st_wn (by decide) (.inr ⟨by decide, by omega⟩)) hc
  have npre : pre n ≤ n := Nat.mul_div_le n _
  have bsize : 16*(8*(n/128)) = pre n := by unfold pre; omega
  have data := z.data
  rw [cipher] at data
  obtain ⟨bytes, ctr⟩ := Proof.Gcm.ctr_wholeTo hc' (by omega) data z.ctr
  rw [bsize] at bytes ctr
  rw [bytesAt_frame p.frame (fun r hr =>
    (pSep hs.src.st hs.src.w r hr).sub_left (Region.sub_prefix npre)) (by have := hs.src.lt; omega)] at bytes
  have F : Frame (batchFrame Wn O St W (pre n)) s.mem t.mem :=
    (p.frame.sub fun r hr => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨⟨St + BitVec.ofNat 64 16,16⟩, by simp [batchFrame], fun _ hx => hx⟩
      · exact ⟨⟨W + BitVec.ofNat 64 512, Wn-512⟩, by simp [batchFrame], Region.sub_prefix (by omega)⟩).trans
    (z.frame.sub fun r hr => by
      simp only [sFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨W + BitVec.ofNat 64 hashO,8⟩, by simp [batchFrame], fun _ hx => hx⟩
      · exact ⟨⟨St + BitVec.ofNat 64 16,16⟩, by simp [batchFrame], fun _ hx => hx⟩
      · exact ⟨⟨St + BitVec.ofNat 64 48,32⟩, by simp [batchFrame], Region.sub_prefix (by decide)⟩
      · exact ⟨⟨O,pre n⟩, by simp [batchFrame], fun _ hx => hx⟩
      · exact ⟨⟨W + BitVec.ofNat 64 512,Wn-512⟩, by simp [batchFrame], Region.sub_prefix (by omega)⟩)
  have keptPrefix : blocksAt t.mem B (h+k) = blocksAt s.mem B (h+k) := by
    apply blocksAt_frame F
    · intro r hr
      simp only [batchFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
      have sub : Region.Sub ⟨B,16*(h+k)⟩ ⟨B,T+n⟩ := Region.sub_prefix (by omega)
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · rw [atO]; exact Offset.base_disjoint _ (by omega) (by have := base.ok.lt; omega)
      · exact (base.ok.st.sub_left sub).sub_right (Lay.stSub (by decide))
      · exact (base.ok.st.sub_left sub).sub_right (Lay.stSub (by decide))
      · exact (base.ok.w.sub_left sub).sub_right (Lay.wSub (by unfold hashO; omega))
      · exact (base.ok.w.sub_left sub).sub_right (Lay.wSub (by omega))
    · have := base.ok.lt; omega
  have jsize : 16*(h+k+8*(n/128)) = T+pre n := by omega
  have rd := z.rd.trans p.rd
  have wr := z.wr.trans p.wr
  have keep (r : Reg) (hr : r ∈ preserved) (h23 : r ≠ .x23) (h24 : r ≠ .x24) (h26 : r ≠ .x26) (h30 : r ≠ .x30) :=
    (z.saved r hr h23 h24 h26 h30).trans (p.saved r hr h30)
  refine ⟨pre n, h+k+8*(n/128),by rw [ite_eq_right nz],by rw [ite_eq_right nz]; omega, npre, ⟨_, bsize.symm⟩, Nat.le_of_eq jsize, bytes, ctr, ?_, ?_, z.src, z.dst,
    by rw [z.rest]; congr 1; unfold pre; omega, hs.env.keep (fun r hr => ?_) (z.sp.trans p.sp) rd wr,
    keep, F, rd, wr⟩
  · rw [z.y, hash, p.out, hy, Proof.Gcm.blocksAt_add t.mem B (h+k), keptPrefix,
      Proof.Gcm.blocksAt_add s.mem B h k, ← whole, ← atO, Proof.Gcm.ghashFrom_append, Proof.Gcm.ghashFrom_append]
    rfl
  · rw [z.hashPtr, atO, Offset.add_add, jsize]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact keep _ (by decide) (by decide) (by decide) (by decide) (by decide)

end VG.Proof.Gcm.AArch64.Stitch

/-! Frame rules for growing the ciphertext prefix in the generic gather loop. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather.Generic

open VG VG.AArch64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (Block blockAt blocksAt)
open VG.Proof.Gcm (Ctr xorKs)
variable {a : TextArgs} {s t u : State} {n h k : Nat} {pt : List Byte}

theorem frameGrow {m m' : Mem} {base O : Addr} {j l : Nat} {rs rs' : List Region}
    (f : Frame (⟨O,l⟩::rs) m m') (cover : Region.Sub ⟨O,l⟩ ⟨base,j⟩) (other : ∀ r ∈ rs, r ∈ rs') :
    Frame (⟨base,j⟩::rs') m m' := f.sub fun r hr => by
  rcases List.mem_cons.mp hr with rfl|hm
  · exact ⟨_,List.mem_cons_self ..,cover⟩
  · exact ⟨_,List.mem_cons_of_mem _ (other _ hm),fun _ h => h⟩

theorem crSub {O : Addr} {m m' : Mem} {k : Nat} (f : Frame (crFrame a.Wn a.St a.W O k) m m') :
    Frame (textFrame a O k) m m' := f.mono fun r hr => by
  simp only [crFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> simp [textFrame,atOff]

end VG.Proof.AesGcm.AArch64.DirectGather.Generic

/-! Stream and descriptor cursors between the three encryption stages of a piece. -/

@[expose] public section
@[expose] public section
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather.Generic

open VG VG.AArch64
open VG.Impl.AesGcm.AArch64.DirectGather (batches)
open VG.Proof.Gcm.AArch64.Stitch (batchTest BatchIn PendingIn batches_ok batches_progress GatherLaws)
variable {a : TextArgs} {s t : State} {i j h : Nat}

theorem StreamAt.ofRegs {u : State} {pt : List Byte} {n : Nat} (p : StreamAt a s pt n h t) {rs : List Reg}
    (r : Regs rs t u) (keep : ∀ z ∈ [Reg.x19,.x20,.x21,.x22,.x25,.x26], z ∉ rs) : StreamAt a s pt n h u := by
  have g (z : Reg) (hz : z ∈ [Reg.x19,.x20,.x21,.x22,.x25,.x26]) := r.others _ (keep _ hz)
  exact ⟨p.env.keep (fun z hz => g z (List.mem_append_left [Reg.x22,.x25,.x26] hz)) r.sp r.rd r.wr,
    (g _ (by decide)).trans p.x22,(g _ (by decide)).trans p.offset,(g _ (by decide)).trans p.dst,
    r.rd.trans p.rd,r.wr.trans p.wr,by rw [r.mem]; exact p.ctr,by rw [r.mem]; exact p.out,p.hashBound,
    by rw [r.mem]; exact p.hashPtr,by rw [r.mem]; exact p.y,by rw [r.mem]; exact p.frame⟩

abbrev batchDone (stitch : Bool) (n : Nat) := if stitch && decide (batchTest n ≠ 0) then VG.Proof.AesGcm.AArch64.Stitch.pre n else 0
abbrev hashedAfter (stitch : Bool) (n T h : Nat) :=
  if stitch && decide (batchTest n ≠ 0) then (T+batchDone stitch n)/16 else h

end VG.Proof.AesGcm.AArch64.DirectGather.Generic

/-! The generic gather loop, including empty descriptors, arbitrary splits
of a counter block, and interleaved authentication of long fragments. -/

@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather.Generic

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64.DirectGather (batches aligned leftover pieces)
open VG.Proof.Gcm.AArch64.Stitch (GatherLaws)
variable {a : TextArgs} {s t : State} {i h : Nat}

abbrev decodeCode : List Instr := [.ldr .x .x23 .x27 0,.ldr .x .x24 .x27 8,ptr .x27 .x27 16]

abbrev body (v : GcmImpl) (stitch : Bool) : Prog isa :=
  .seq (.block decodeCode) <| .seq leftover <| .seq (if stitch then batches v.callees else .block []) <|
    .seq (.ite (.zero .x .x24) (.block []) (aligned v.callees)) (.block [.subImm .x .x28 .x28 1])

abbrev nextHash (stitch : Bool) (off n h : Nat) :=
  let z := crHead (off%16) n
  hashedAfter stitch (n-z) (off+z) h

end VG.Proof.AesGcm.AArch64.DirectGather.Generic
