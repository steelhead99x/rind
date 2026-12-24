module

public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GeneralFrame
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GenericStream
public import VerifiedGarbage.Proof.AesGcm.AArch64.Seal
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.RegionsSub
public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GenericLoop
import VerifiedGarbage.Proof.AesGcm.AArch64.Loops
import VerifiedGarbage.Proof.Cmac.Spec
import VerifiedGarbage.Proof.Gcm.Compose
import VerifiedGarbage.Proof.Gcm.Ctr
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Mem

/-! Public gather layout viewed as the work, key, descriptor and buffer
regions used by the AArch64 descriptor loop. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather
open VG VG.AArch64
open VG.Proof.AesGcm.AArch64

abbrev genState (o : State) (wn : Nat) := genWork o wn + BitVec.ofNat 64 16

theorem genWork_sub (o : State) {wn : Nat} (hw : wn ≤ 2560) :
    Region.Sub ⟨genWork o wn,wn⟩ (Gather.stkR o) :=
  fun x hx => genStack_sub o hw x (Offset.sub_base (genBase o wn) (d := 32) (by change 32+wn ≤ wn+32; omega) x hx)

theorem genState_sub (o : State) {wn : Nat} (hw : 768 ≤ wn) :
    Region.Sub ⟨genState o wn,80⟩ ⟨genWork o wn,wn⟩ := Lay.wSub (by omega)

theorem recordLay {o : State} {wn : Nat} (b : wn ≤ 2560) (hwn : 768 ≤ wn)
    (sep : (⟨Gather.K o,256⟩ : Region).Disjoint ⟨genWork o wn,wn⟩)
    (wc : (Gather.K o).toNat+256 ≤ 2^64) (wsp : wn+32 ≤ o.sp.toNat) :
    Lay wn (Gather.K o) (genState o wn) (genWork o wn) := by
  have hbase : (genBase o wn).toNat + wn + 32 ≤ 2^64 := by
    unfold genBase
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := wn+32) (by omega)]
    have := o.sp.isLt
    omega
  have ww : (genWork o wn).toNat + wn ≤ 2^64 := by
    unfold genWork
    rw [BitVec.toNat_add]; have := (genBase o wn).isLt
    change ((genBase o wn).toNat + 32) % 2^64 + wn ≤ 2^64
    omega
  refine ⟨⟨hwn,b⟩,wc,?_,ww,sep.sub_right (genState_sub o hwn),sep,?_,?_⟩
  · unfold genState; rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := 16) (by decide)]
    have := (genWork o wn).isLt; omega
  · simpa using Offset.disjoint (genWork o wn)
      (d := 16) (n := 80) (e := 0) (k := 16) (.inr (by decide)) (by decide) (by decide)
  · exact Offset.disjoint (genWork o wn) (.inl (by decide)) (by decide) (by omega)

end VG.Proof.AesGcm.AArch64.DirectGather

/-! The general descriptor path meets the public gather contract with
the original caller's plaintext, key, nonce, AAD and output locations. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather
open VG VG.AArch64 VG.AArch64.RegUpd
open VG.Proof.AesGcm.AArch64
open VG.Impl.AesGcm.AArch64 (mov imm dataO)
open VG.Impl.AesGcm.AArch64.DirectGather (hashO countO descO)
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blockAt blocksAt)
open VG.Proof.Gcm.AArch64.Stitch (GatherLaws)

abbrev textSetup : List Instr := [.ldr .x .x27 .x19 descO,.ldr .x .x28 .x19 countO,.ldr .x .x26 .x19 dataO,
  .str .x .x26 .x19 hashO,imm .x25 0]

structure TextSetupPost (s u : State) (W S D : Addr) (n : Nat) : Prop where
  x25 : u.gpr .x25 = 0
  x26 : u.gpr .x26 = D
  x27 : u.gpr .x27 = S
  x28 : u.gpr .x28 = BitVec.ofNat 64 n
  ptr : u.mem.readW (W+352) 64 = D
  mem : Frame [⟨W+352,8⟩] s.mem u.mem
  gpr : Others [.x27,.x28,.x26,.x25] s u
  sp : u.sp = s.sp
  rd : u.rd = s.rd
  wr : u.wr = s.wr

theorem textSetup_ok {wn n : Nat} {Ctx St W SP S D : Addr} {s : State} (he : Env wn Ctx St W SP s)
    (desc : s.mem.readW (W+336) 64 = S) (count : s.mem.readW (W+344) 64 = BitVec.ofNat 64 n)
    (dst : s.mem.readW (W+232) 64 = D) : WP isa (.block textSetup) s (fun u => TextSetupPost s u W S D n) := by
  have r (d : Nat) (h : d+8 ≤ 512) := he.perm.wR h
  have w := he.perm.wW (d := 352) (n := 8) (by decide)
  have s1 : s.mem.read (W+336#64) 8 = S := desc
  have s2 : s.mem.read (W+344#64) 8 = BitVec.ofNat 64 n := count
  have s3 : s.mem.read (W+232#64) 8 = D := dst
  have r1 := r 336 (by decide)
  have r2 := r 344 (by decide)
  have r3 := r 232 (by decide)
  refine WP.of_runBlock ⟨_,by arun [textSetup,descO,countO,hashO,he.x19,r1,r2,r3,w],?_⟩
  refine ⟨by simp [gpr_write],by simp [gpr_write,s3],by simp [gpr_write,s1],by simp [gpr_write,s2],?_,?_,
    by others_tac,rfl,rfl,rfl⟩
  · change (s.mem.writeW (W+352) (s.mem.read (W+232#64) 8)).readW (W+352) 64 = _
    rw [s3,Mem.readW_writeW_self64]
  · change Frame [⟨W+352,8⟩] s.mem (s.mem.writeW (W+352) (s.mem.read (W+232#64) 8))
    exact (Frame.refl _ _).writeW (List.mem_singleton_self _) (s.mem.read (W+232#64) 8) (Region.contains_self _ _)

abbrev afterFrame (wn : Nat) (W D : Addr) (n : Nat) : List Region :=
  [⟨W+BitVec.ofNat 64 32,96⟩,⟨W+BitVec.ofNat 64 352,wn-352⟩,⟨D,n⟩]

private theorem lowSub (W : Addr) {d n : Nat} (hd : 32 ≤ d) (hn : d+n ≤ 128) :
    Region.Sub ⟨W+BitVec.ofNat 64 d,n⟩ ⟨W+BitVec.ofNat 64 32,96⟩ := Offset.sub _ hd (by omega)

private theorem frameText {wn n : Nat} {W D : Addr} {m m' : Mem} (hw : 768 ≤ wn)
    (f : Frame [⟨D,n⟩,⟨(W+BitVec.ofNat 64 16)+BitVec.ofNat 64 16,16⟩,
      ⟨(W+BitVec.ofNat 64 16)+BitVec.ofNat 64 48,32⟩,⟨W+BitVec.ofNat 64 352,8⟩,
      ⟨W+BitVec.ofNat 64 512,wn-512⟩] m m') : Frame (afterFrame wn W D n) m m' := by
  refine f.sub fun r hr => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false,Offset.add_add] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨D,n⟩,by simp [afterFrame],fun _ h => h⟩
  · exact ⟨_,List.mem_cons_self ..,lowSub _ (by decide) (by decide)⟩
  · exact ⟨_,List.mem_cons_self ..,lowSub _ (by decide) (by decide)⟩
  · exact ⟨⟨W+BitVec.ofNat 64 352,wn-352⟩,by simp [afterFrame],Region.sub_prefix (by omega)⟩
  · exact ⟨⟨W+BitVec.ofNat 64 352,wn-352⟩,by simp [afterFrame],Offset.sub _ (by decide) (by omega)⟩

private theorem preservedAfter {wn n d k : Nat} {W D : Addr} (hw : 768 ≤ wn ∧ wn ≤ 2560)
    (dd : (⟨D,n⟩ : Region).Disjoint ⟨W,wn⟩) (lo : d+k ≤ 32 ∨ 128 ≤ d) (hi : d+k ≤ 352) :
    ∀ r ∈ afterFrame wn W D n, (⟨W+BitVec.ofNat 64 d,k⟩ : Region).Disjoint r := by
  intro r hr; simp only [afterFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact Offset.disjoint _ lo (by omega) (by decide)
  · exact Offset.disjoint _ (.inl hi) (by omega) (by omega)
  · exact dd.symm.sub_left (Lay.wSub (by omega))

private theorem separateAfter {wn n : Nat} {W D : Addr} {X : Region} (hw : 768 ≤ wn)
    (w : X.Disjoint ⟨W,wn⟩) (d : X.Disjoint ⟨D,n⟩) : ∀ r ∈ afterFrame wn W D n, X.Disjoint r := by
  intro r hr; simp only [afterFrame,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact w.sub_right (Lay.wSub (by omega))
  · exact w.sub_right (Lay.wSub (by omega))
  · exact d

private theorem seq4 {a b c d e : Prog isa} {s : State} {Q : State → Prop}
    (p : WP isa (.seq a (.seq b (.seq c d))) s (fun t => WP isa e t Q)) :
    WP isa (.seq a (.seq b (.seq c (.seq d e)))) s Q :=
  WP.seq (WP.mono (WP.seq_iff.mp p) fun _ q => WP.seq
    (WP.mono (WP.seq_iff.mp q) fun _ u => WP.seq (WP.mono (WP.seq_iff.mp u) fun _ => WP.seq)))


abbrev generalIv (o : State) := bytesAt o.mem (Gather.Nn o) (Gather.NL o)
abbrev generalAad (o : State) := bytesAt o.mem (Gather.Ad o) (Gather.AL o)
abbrev generalH (o : State) := Spec.Gcm.ctxH o.mem (Gather.K o)
abbrev generalArgs (o s : State) (wn : Nat) : Generic.TextArgs :=
  ⟨wn,Gather.K o,genState o wn,genWork o wn,s.sp,(o.gpr .x1).toNat,
    Spec.Gcm.inc32 (Spec.Gcm.j0 (generalH o) (generalIv o)),Gather.Src o,Gather.Cnt o,Gather.Dst o⟩

abbrev GeneralTextSetup (o : State) (wn : Nat) (b c : State) :=
  TextSetupPost b c (genWork o wn) (Gather.Src o) (Gather.Dst o) (Gather.Cnt o)

end VG.Proof.AesGcm.AArch64.DirectGather
