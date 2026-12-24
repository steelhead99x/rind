module

public import VerifiedGarbage.Proof.AesGcm.AArch64.DirectGather.GenericAlignedCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.SealCT
public import VerifiedGarbage.Proof.AesGcm.AArch64.PieceCT
import VerifiedGarbage.Proof.Framework.RelCTAssoc
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.Offset
meta import VerifiedGarbage.Proof.AesGcm.AArch64.RelBase
import VerifiedGarbage.Proof.AesGcm.AArch64.Seal
import VerifiedGarbage.Proof.AesGcm.AArch64.Env
import VerifiedGarbage.Proof.AesGcm.AArch64.Tag
import VerifiedGarbage.Proof.AesGcm.AArch64.Rel
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.AddrArith
public import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.DirectBody
meta import VerifiedGarbage.Proof.Gcm.AArch64.Stitch.DirectBody

/-! Public addresses and lengths determine the traces of scratch initialization,
nonce processing, and additional-data hashing. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather
open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blockAt)

abbrev generalAadOff : List Instr := [.ldr .x .x25 .x19 alenO,imm .x9 15,.logic .and .x .x25 .x25 .x9]
abbrev aadCode (c : Callees) : Prog isa := .seq (.seq (.seq (j0 c) (oneAad c)) (.block generalAadOff)) (flush c 16)

private theorem off_ok {wn al : Nat} {C St W SP : Addr} {s : State} (e : Env wn C St W SP s)
    (slot : s.mem.readW (W+224#64) 64 = BitVec.ofNat 64 al) (ha : al<2^64) :
    WP isa (.block generalAadOff) s (fun t => t.gpr .x25 = BitVec.ofNat 64 (al%16) ∧ Regs [.x25,.x9] s t) := by
  have rd := e.perm.wR (d := 224) (n := 8) (by decide)
  refine WP.of_runBlock ⟨_,by arun [generalAadOff,e.x19,rd],?_⟩
  refine ⟨?_,by others_tac,rfl,rfl,rfl,rfl⟩
  simp only [gpr_write,ite_true,ite_false,reduceCtorEq,BitVec.setWidth_eq]
  rw [show s.mem.read (W+224#64) 8 = s.mem.readW (W+224#64) 64 from rfl,slot,
    show BitVec.setWidth 64 (15#16) <<< 0 = BitVec.ofNat 64 15 by decide,and15,toNat_ofNat_of_lt ha]

theorem aadCode_rel {wn nl al n : Nat} {C St W SP N A D : Addr} {s t : State} (v : GcmImpl)
    (L : Lay wn C St W) (p : FrontIn wn C St W SP s.gpr N A D nl al n s)
    (q : FrontIn wn C St W SP t.gpr N A D nl al n t) : RelCT isa (Eq2 s t) (aadCode v.callees) TT := by
  have front {u : State} (a : FrontIn wn C St W SP u.gpr N A D nl al n u) :=
    (WP.seq_iff.mp (WP.assoc' (aadFront_ok L v a.env a.kept a.x23 a.x24 a.x26 a.x27 a.non a.aad
      (H := blockAt u.mem (C+240)) rfl a.sA a.sL (rest := .block []) fun _ f => WP.block_nil f))).mono
      (fun _ => WP.block_nil_iff.mp)
  apply RelCT.assoc'
  refine rel_seq (nonceAad_rel L v p q) (front p) (front q) fun _ _ f g => ?_
  have a := (slot_kept f.frame (slots_frontFrame L) (d := 224) (by decide) (by decide)).trans p.sL
  have b := (slot_kept g.frame (slots_frontFrame L) (d := 224) (by decide) (by decide)).trans q.sL
  refine rel_seq (rel_taint [.x19] (f.env.sp.trans g.env.sp.symm) (by agree_tac [f.env.x19,g.env.x19])
    ⟨_,by taint_decide⟩) (off_ok f.env a p.aad.lt) (off_ok g.env b q.aad.lt) fun _ _ ⟨h,r⟩ ⟨j,z⟩ => ?_
  exact flush_rel L v (.inr rfl) (f.env.of_regs r) (g.env.of_regs z) (fun _ _ => rfl) (fun _ _ => rfl) h j
    (Nat.mod_lt _ (by decide))
end VG.Proof.AesGcm.AArch64.DirectGather

/-! Relational proof of tag generation, the direct tag store, and register restoration. -/

@[expose] public section
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather

open VG VG.AArch64 VG.AArch64.RegUpd VG.Impl.AesGcm.AArch64
open VG.Spec.Gcm (blockAt)
variable {wn n : Nat} {Ctx St W SP D : Addr}

theorem remainderMid {s : State} (e : Env wn Ctx St W SP s) (src : s.gpr .x23 = D)
    (len : s.gpr .x24 = BitVec.ofNat 64 n) (data : DataOk wn St W s D n) :
    AbsMid wn Ctx St W SP s.gpr 16 (blockAt s.mem (Ctx+240)) [] D n (s.gpr .x25).toNat s.mem 0 s :=
  ⟨e,fun _ _ => rfl,Nat.zero_le _,by simpa using src,by simpa using len,by simp,data,rfl,
    fun ha => by simpa [Spec.Aes.bytesAt] using ha,.inr rfl,Frame.refl _ _⟩

theorem absorbRemainder_rel (v : GcmImpl) {s t : State} (L : Lay wn Ctx St W) (ea : Env wn Ctx St W SP s)
    (eb : Env wn Ctx St W SP t) (sa : s.gpr .x23 = D) (sb : t.gpr .x23 = D)
    (la : s.gpr .x24 = BitVec.ofNat 64 n) (lb : t.gpr .x24 = BitVec.ofNat 64 n)
    (da : DataOk wn St W s D n) (db : DataOk wn St W t D n) :
    RelCT isa (Eq2 s t) (absorbAl v.callees 16) TT := by
  let p := remainderMid ea sa la da
  let q := remainderMid eb sb lb db
  refine rel_seq (rel_taint [.x19,.x20,.x21,.x23,.x24] (ea.sp.trans eb.sp.symm)
    (by agree_tac [ea.x19,eb.x19,ea.x20,eb.x20,ea.x21,eb.x21,sa,sb,la,lb]) ⟨_,by taint_decide⟩)
    (absSeg2_ok L (.inr rfl) p) (absSeg2_ok L (.inr rfl) q) fun _ _ x y => ?_
  refine rel_seq (rel_gh v.gh x.call y.call (x.env.sp.trans y.env.sp.symm))
    (absCall2_ok L (.inr rfl) v x) (absCall2_ok L (.inr rfl) v y) fun _ _ ⟨k,_⟩ ⟨l,_⟩ => ?_
  exact rel_taint [.x20,.x23,.x24] (k.env.sp.trans l.env.sp.symm)
    (by agree_tac [k.env.x20,l.env.x20,k.x23,l.x23,k.x24,l.x24]) ⟨_,by taint_decide⟩

abbrev suffixStart : List Instr :=
  [.ldr .x .x23 .x19 Impl.AesGcm.AArch64.DirectGather.hashO, .sub .x .x24 .x26 .x23]

theorem suffixStart_ok {j : Nat} {O : Addr} {s : State} (he : Env wn Ctx St W SP s) (hb : 16*j ≤ n) (hn : n < 2^64)
    (x26 : s.gpr .x26 = O + BitVec.ofNat 64 n) (slot : s.mem.readW (W+352) 64 = O + BitVec.ofNat 64 (16*j)) :
    WP isa (.block suffixStart) s fun t => t.gpr .x23 = O+BitVec.ofNat 64 (16*j) ∧
      t.gpr .x24 = BitVec.ofNat 64 (n-16*j) ∧ Regs [.x23,.x24] s t := by
  have w := he.perm.wR (d := 352) (n := 8) (by decide)
  refine WP.of_runBlock ⟨_, by arun [suffixStart,he.x19,Impl.AesGcm.AArch64.DirectGather.hashO,w],?_⟩
  have load : s.mem.read (W+352#64) 8 = O+BitVec.ofNat 64 (16*j) := slot
  refine ⟨by simp [gpr_write,load],?_,by others_tac,rfl,rfl,rfl,rfl⟩
  simp only [gpr_write,ite_true,ite_false,reduceCtorEq,BitVec.setWidth_eq,load,x26]
  rw [Offset.add_sub_add_left,ofNat_sub hb hn]

end VG.Proof.AesGcm.AArch64.DirectGather

/-! Two general gather calls with the same public arguments and descriptors
take the same branches and access the same addresses throughout. -/
@[expose] public section
namespace VG.Proof.AesGcm.AArch64.DirectGather
open VG VG.AArch64 VG.Impl.AesGcm.AArch64
open VG.Spec.Aes (bytesAt)
open VG.Spec.Gcm (blockAt)
open VG.Proof.Gcm.AArch64.Stitch (GatherLaws)

private abbrev PublicFront (wn : Nat) (o s a : State) := FrontIn wn (Gather.K o) (genState o wn) (genWork o wn)
  s.sp a.gpr (Gather.Nn o) (Gather.Ad o) (Gather.Dst o) (Gather.NL o) (Gather.AL o) (Gather.L o) a

private theorem tailThen {P Q : State → State → Prop} {a b c d e : Prog isa}
    (h : RelCT isa P (.seq (.seq a (.seq b (.seq c d))) e) Q) :
    RelCT isa P (.seq a (.seq b (.seq c (.seq d e)))) Q := by
  intro s t _ _ _ _ p x y
  cases x with | seq a₁ x => cases x with | seq b₁ x => cases x with | seq c₁ x => cases x with | seq d₁ e₁ =>
  cases y with | seq a₂ y => cases y with | seq b₂ y => cases y with | seq c₂ y => cases y with | seq d₂ e₂ =>
  have z := h _ _ _ _ _ _ p (.seq (.seq a₁ (.seq b₁ (.seq c₁ d₁))) e₁)
    (.seq (.seq a₂ (.seq b₂ (.seq c₂ d₂))) e₂)
  simpa only [List.append_assoc] using z

private abbrev finalIn (a : Generic.TextArgs) (Tg : Addr) (u : State) :=
  Env a.Wn a.Ctx a.St a.W a.SP u ∧ u.gpr .x22 = BitVec.ofNat 64 a.R ∧ u.mem.readW (a.W+248) 64 = Tg

end VG.Proof.AesGcm.AArch64.DirectGather
