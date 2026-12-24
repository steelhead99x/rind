module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.NafDigitRead
import VerifiedGarbage.Proof.Weierstrass.X86_64.JacZero
import VerifiedGarbage.Proof.Framework.X86_64.Syms
import VerifiedGarbage.Proof.Weierstrass.X86_64.TCombDigit
import VerifiedGarbage.Impl.Weierstrass.Layout.Point
import VerifiedGarbage.Proof.Weierstrass.X86_64.JacState
import VerifiedGarbage.Proof.Weierstrass.JacAdd
import VerifiedGarbage.Proof.Framework.Block
public import VerifiedGarbage.Impl.Weierstrass.X86_64.JointFixed
public import VerifiedGarbage.Proof.Weierstrass.X86_64.NafState
public import VerifiedGarbage.Proof.Weierstrass.X86_64.JointFixedLoad

/-! ### `Weierstrass.X86_64.JointFixedFields`, which this module and modules that import it used -/

section

/-! The affine generator row supplies an exact public field environment. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 Spec.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps)

/-- Row `a` of an external table of `16 n`-byte affine entries at symbol `tsym`:
readable, outside the scratch allocation, with coordinates `x` and `y`. -/
structure FixedSource (n : Nat) (base T : Addr) (tsym : String) (size a x y : Nat) (s : State) : Prop where
  symbol : s.syms tsym=T
  read : ∀ i<n,InRegions (s.rd++s.wr) (off (off T (16*n*(a-1))) (16*i)) 16
  outside : ∀ i<n,∀ b<16,size≤ofs base (off (off T (16*n*(a-1))) (16*i)+BitVec.ofNat 64 b)
  xval : wordsVal s.mem (off T (16*n*(a-1))) 0 n=x
  yval : wordsVal s.mem (off T (16*n*(a-1))) (8*n) n=y

theorem FixedSource.of_keeps {n : Nat} {base T : Addr} {tsym : String} {size a x y : Nat} {s t : State}
    (h : FixedSource n base T tsym size a x y s) {rs : List Reg}
    (hk : Keeps rs s t) (hs : t.syms=s.syms) : FixedSource n base T tsym size a x y t := by
  refine ⟨by rw [hs]; exact h.symbol,?_,h.outside,?_,?_⟩
  · intro i hi; rw [hk.2.2.1,hk.2.2.2]; exact h.read i hi
  · rw [hk.2.1]; exact h.xval
  · rw [hk.2.1]; exact h.yval

/-- The external row survives any write confined to scratch, regardless of register clobbers. -/
theorem FixedSource.keep_of_mem {n : Nat} {base T : Addr} {tsym : String} {size a x y : Nat}
    {s t : State} (h : FixedSource n base T tsym size a x y s)
    (hs : t.syms=s.syms) (hr : t.rd=s.rd) (hw : t.wr=s.wr)
    (hmem : ∀ z,size≤ofs base z → t.mem z=s.mem z) :
    FixedSource n base T tsym size a x y t := by
  have ep : ∀ i<n,t.mem.readW (off (off T (16*n*(a-1))) (0+16*i)) 128=
      s.mem.readW (off (off T (16*n*(a-1))) (16*i)) 128 := by
    intro i hi
    rw [Nat.zero_add]
    apply Mem.readW_congr
    intro b hb
    exact hmem _ (h.outside i hi b (by omega_using [hb]))
  have ef (d : Nat) (hd : d%8=0) (hj : d+8*n≤16*n) :
      wordsVal t.mem (off T (16*n*(a-1))) d n=wordsVal s.mem (off T (16*n*(a-1))) d n := by
    simpa only [Nat.zero_add] using nafExternalCopy_fieldAt (o:=0) ep hd hj
  refine ⟨by rw [hs]; exact h.symbol,?_,h.outside,?_,?_⟩
  · intro i hi; rw [hr,hw]; exact h.read i hi
  · rw [ef 0 (by decide) (by omega_using [])]; exact h.xval
  · rw [ef (8*n) (by omega_using []) (by omega_using [])]; exact h.yval

/-- Any bounded scratch write preserves the external affine coordinates. -/
theorem FixedSource.keep {M : Mod} {n : Nat} {base T : Addr} {tsym : String} {size a x y : Nat}
    {s t : State} {W : List Nat} (h : FixedSource n base T tsym size a x y s)
    (hk : ProgKeep M base W s t) (hs : t.syms=s.syms)
    (hw : ∀ w∈W,w+8*M.n≤size) (htmp : M.tmp+8*M.n≤size) :
    FixedSource n base T tsym size a x y t :=
  h.keep_of_mem hs hk.rd hk.wr (fun z hz => hk.mem z
    (fun w hm => Or.inr (Nat.le_trans (hw w hm) hz)) (Or.inr (Nat.le_trans htmp hz)))

def fixedLoadEnv (K : WinCfg) (m : Nat) [NeZero m] (E : Nat → Fin m) (x y : Nat) (a : Nat) : Fin m :=
  if a=K.E.x then toM m (2^(64*K.M.n)) x else if a=K.E.y then toM m (2^(64*K.M.n)) y
  else if a=K.E.z then toM m (2^(64*K.M.n)) K.one else E a

theorem jointFixedFields_ok {K : WinCfg} {s : State} {base T : Addr} {size a x y m : Nat}
    [NeZero m] {tsym : String} {Sl : Nat → Prop} {V : List Nat} {E : Nat → Fin m} {odd : Bool}
    (hL : Lay K.M size Sl) (hn : K.M.n=4 ∨ K.M.n=6 ∨ K.M.n=9) (hi : Inv K.M base size m Sl V E s)
    (ha : 1≤a) (ha' : a≤2^31) (hodd : odd = true → a%2=1) (h8 : s.gpr .r8=BitVec.ofNat 64 a)
    (hS : FixedSource K.M.n base T tsym size (gIdx odd a) x y s)
    (hy : K.E.y=K.E.x+8*K.M.n) (hz : K.E.z=K.E.x+16*K.M.n)
    (hD : ∀ v∈jacCoords K.E,Sl v) (hx : x<m) (hyy : y<m) (hOne : K.one<m) :
    WP isa (.block (Joint.fixedLoad K tsym odd)) s fun t =>
      ProgKeep K.M base (jacCoords K.E) s t ∧
      Inv K.M base size m Sl (jacCoords K.E++V) (fixedLoadEnv K m E x y) t := by
  have bz := hL.le K.E.z (hD _ (by simp [jacCoords]))
  have hR : m<2^(64*K.M.n) := by
    have h := wordsVal_lt s.mem base K.M.mo K.M.n
    rw [hi.mod.val] at h
    exact h
  rw [hz] at bz
  refine WP.mono (jointFixedLoad_ok hi.scr ha ha' (by omega_using [hn]) hodd h8 hS.symbol hy (by omega_using [bz])
    (by rw [hz]; exact bz) (by omega_using [hz]) (Nat.lt_trans hOne hR) hS.read hS.outside)
    fun t ⟨vx,vy,vz,kt,ut⟩ => ?_
  have kp : ProgKeep K.M base (jacCoords K.E) s t := by
    refine ⟨fun r hr => kt.gpr r (fun hh => hr ?_),kt.rd,kt.wr,fun z hz' _ => ut z ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with rfl|rfl|rfl <;> simp [clob]
    · intro w hw
      have hx0 := hz' K.E.x (by simp [jacCoords])
      have hx1 := hz' K.E.y (by simp [jacCoords])
      have hx2 := hz' K.E.z (by simp [jacCoords])
      rw [hy] at hx1
      rw [hz] at hx2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl <;> dsimp only <;> omega_arith
  have hlt : ∀ v∈jacCoords K.E,wordsVal t.mem base v K.M.n<m := by
    intro v hv
    simp only [jacCoords,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl
    · rw [vx,hS.xval]; exact hx
    · rw [vy,hS.yval]; exact hyy
    · rw [vz]; exact hOne
  have it := hi.of_progKeep hL kp hD hlt
  refine ⟨kp,{it with val := ?_}⟩
  intro v hv
  simp only [fixedLoadEnv]
  split
  · subst v; rw [vx,hS.xval]
  · split
    · subst v; rw [vy,hS.yval]
    · split
      · subst v; rw [vz]
      · have hnot : v∉jacCoords K.E := by
          simp_all only [jacCoords,List.mem_cons,List.not_mem_nil,or_false,not_false_eq_true]
        have hv' := (List.mem_append.mp hv).resolve_left hnot
        rw [kp.slot hL hi.scr hD (hi.sl v hv') hnot,hi.val v hv']

theorem fixedLoadEnv_point {K : WinCfg} {C : Curve} {E : Nat → Fe C} {x y : Nat}
    (hn : 0<K.M.n) (hy : K.E.y=K.E.x+8*K.M.n) (hz : K.E.z=K.E.x+16*K.M.n)
    (hOne : toM C.p (2^(64*K.M.n)) K.one=1) {P : Point C}
    (hp : InvJ C (toM C.p (2^(64*K.M.n)) x) (toM C.p (2^(64*K.M.n)) y) 1 P) :
    InvJ C (fixedLoadEnv K C.p E x y K.E.x) (fixedLoadEnv K C.p E x y K.E.y)
      (fixedLoadEnv K C.p E x y K.E.z) P ∧ fixedLoadEnv K C.p E x y K.E.z=1 := by
  have hyx : K.E.y≠K.E.x := by omega_using [hn, hy]
  have hzx : K.E.z≠K.E.x := by omega_using [hn, hz]
  have hzy : K.E.z≠K.E.y := by omega_using [hy, hz, hyx]
  simpa only [fixedLoadEnv,ite_true,hyx,hzx,hzy,ite_false,hOne,and_true] using hp

end VG.Proof.Weierstrass.X86_64

end

end

/-! Signed generator lookup keeps an exact field environment and affine Z. -/

@[expose] public section

namespace VG.Proof.Weierstrass.X86_64
open VG VG.X86_64 VG.Impl.Mont VG.Impl.Mont.X86_64 VG.Impl.Weierstrass VG.Impl.Weierstrass.X86_64
open VG.Proof.Mont VG.Proof.Mont.X86_64 Spec.Weierstrass
open VG.Proof.X25519.X86_64 (Keeps)

def fixedEntryEnv (K : WinCfg) (m : Nat) [NeZero m] (E : Nat → Fin m) (b : BitVec 8) (x y : Nat) : Nat → Fin m :=
  let e := fixedLoadEnv K m E x y
  if b.toNat<128 then e else Fun.update e K.E.y (-e K.E.y)

private theorem prefix_keep {M : Mod} {base : Addr} {W : List Nat} {s t : State}
    {rs : List Reg} (hk : Keeps rs s t) (hr : ∀ r∈rs,r∈clob M.n) :
    ProgKeep M base W s t :=
  ⟨fun r h => hk.1 r (fun h' => h (hr r h')),hk.2.2.1,hk.2.2.2,
    fun x _ _ => congrFun hk.2.1 x⟩

theorem jointFixedEntry_fields_ok {K : WinCfg} {s : State} {base T : Addr} {size x y m : Nat}
    [NeZero m] {tsym : String} {Sl : Nat → Prop} {V : List Nat} {E : Nat → Fin m}
    (hL : Lay K.M size Sl) (hn : K.M.n=4 ∨ K.M.n=6 ∨ K.M.n=9) (hm : UnitMod m (2^(64*K.M.n)))
    (hi : Inv K.M base size m Sl V E s) {b : BitVec 8}
    (ha : 1≤nafMagnitude b) (h8 : s.gpr .r8=b.setWidth 64)
    (hS : FixedSource K.M.n base T tsym size (nafMagnitude b) x y s)
    (hy : K.E.y=K.E.x+8*K.M.n) (hz : K.E.z=K.E.x+16*K.M.n)
    (hD : ∀ v∈jacCoords K.E,Sl v) (hx : x<m) (hyy : y<m) (hOne : K.one<m)
    (hZero : K.zero∈V) (heZero : E K.zero=0) (hApart : K.zero∉jacCoords K.E) :
    WP isa (Joint.fixedEntry K tsym) s fun t =>
      ProgKeep K.M base (jacCoords K.E) s t ∧
      Inv K.M base size m Sl (jacCoords K.E++V) (fixedEntryEnv K m E b x y) t := by
  have ha' : nafMagnitude b≤2^31 := by
    have := b.isLt
    unfold nafMagnitude
    split <;> omega_using []
  rw [Joint.fixedEntry]
  apply WP.seq
  refine WP.mono_syms (nafSign_ok s h8) fun u ⟨hu,ku⟩ su => ?_
  have iu := hi.of_keeps ku (by decide)
  have pu : ProgKeep K.M base (jacCoords K.E) s u := prefix_keep ku (by simp)
  have us := hS.of_keeps ku su
  have hu8 : u.gpr .r8=b.setWidth 64 := (ku.1 .r8 (by simp)).trans h8
  refine WP.ite (decide (b.toNat<128)) hu (fun hb => ?_) (fun hb => ?_)
  · have hp := of_decide_eq_true hb
    have hmag : u.gpr .r8=BitVec.ofNat 64 (nafMagnitude b) := by
      rw [hu8,nafMagnitude,ite_eq_left hp]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    refine WP.mono (jointFixedFields_ok (odd:=false) hL hn iu ha ha' nofun hmag us hy hz hD hx hyy hOne)
      fun t ⟨kt,it⟩ => ⟨pu.trans kt,?_⟩
    simpa only [fixedEntryEnv,ite_eq_left hp] using it
  · have hp := of_decide_eq_false hb
    rw [List.append_assoc,WP.block_append_iff]
    refine WP.mono_syms (nafAbs_ok u hu8) fun v ⟨hv,kv⟩ sv => ?_
    have iv := iu.of_keeps kv (by decide)
    have pv : ProgKeep K.M base (jacCoords K.E) u v := prefix_keep kv (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl <;> simp [clob,acc])
    rw [WP.block_append_iff]
    refine WP.mono (jointFixedFields_ok (odd:=false) hL hn iv ha ha' nofun
      (by rw [nafMagnitude,ite_eq_right hp]; exact hv) (us.of_keeps kv sv) hy hz hD hx hyy hOne)
      fun w ⟨kw,iw⟩ => ?_
    have hz0 : fixedLoadEnv K m E x y K.zero=0 := by
      simp only [jacCoords,List.mem_cons,List.not_mem_nil,or_false,not_or] at hApart
      simp only [fixedLoadEnv,hApart.1,hApart.2.1,hApart.2.2,ite_false,heZero]
    have sy : K.E.y∈jacCoords K.E++V := by simp [jacCoords]
    have sz : K.zero∈jacCoords K.E++V := List.mem_append_right _ hZero
    have hs : ∀ v∈(FOp.sub K.E.y K.zero K.E.y).out::(FOp.sub K.E.y K.zero K.E.y).ins,Sl v := by
      intro v hv
      simp only [FOp.out,FOp.ins,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact iw.sl _ sy
      · exact iw.sl _ sz
      · exact iw.sl _ sy
    have hr : ∀ v∈(FOp.sub K.E.y K.zero K.E.y).ins,v∈jacCoords K.E++V := by
      intro v hv
      simp only [FOp.ins,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl
      · exact sz
      · exact sy
    refine WP.mono (fop_ok hL hm iw hs hr) fun t ⟨kt,it⟩ => ?_
    refine ⟨(pu.trans pv).trans (kw.trans (progKeep_of_op kt (by simp [jacCoords,FOp.out]))),?_⟩
    have ie := it.sub (fun v hv => List.mem_cons_of_mem _ hv)
    simpa only [fixedEntryEnv,ite_eq_right hp,FOp.run,hz0,
      show (0 : Fin m)-fixedLoadEnv K m E x y K.E.y = -fixedLoadEnv K m E x y K.E.y from by grind] using ie

theorem fixedEntryEnv_point {K : WinCfg} {C : Curve} {E : Nat → Fe C} {x y : Nat} {b : BitVec 8}
    (hn : 0<K.M.n) (hy : K.E.y=K.E.x+8*K.M.n) (hz : K.E.z=K.E.x+16*K.M.n)
    (hOne : toM C.p (2^(64*K.M.n)) K.one=1) {P : Point C}
    (hp : InvJ C (toM C.p (2^(64*K.M.n)) x) (toM C.p (2^(64*K.M.n)) y) 1 P) :
    InvJ C (fixedEntryEnv K C.p E b x y K.E.x) (fixedEntryEnv K C.p E b x y K.E.y)
      (fixedEntryEnv K C.p E b x y K.E.z) (if b.toNat<128 then P else negPt P) ∧
      fixedEntryEnv K C.p E b x y K.E.z=1 := by
  have h := fixedLoadEnv_point (E:=E) hn hy hz hOne hp
  have hxy : K.E.x≠K.E.y := by omega_using [hn, hy]
  have hzy : K.E.z≠K.E.y := by omega_using [hy, hz, hxy]
  unfold fixedEntryEnv
  split
  · exact h
  · simp only [Fun.update_self,Fun.update_of_ne hxy,Fun.update_of_ne hzy]
    exact ⟨h.1.negY,h.2⟩

end VG.Proof.Weierstrass.X86_64
