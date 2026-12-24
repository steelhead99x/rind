module

public import VerifiedGarbage.Impl.AesCbc.X86_64.VaesDecrypt
public import VerifiedGarbage.Proof.AesCbc.X86_64.Decrypt
import VerifiedGarbage.Proof.Aes.X86_64.BlocksVariant
import VerifiedGarbage.Proof.Framework.X86_64.Avx
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.X86_64.Reduce
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.AddrArith
import VerifiedGarbage.Proof.Framework.Contract
meta import VerifiedGarbage.Impl.AesCbc.X86_64.VaesDecrypt
meta import VerifiedGarbage.Proof.Framework.X86_64.Taint
meta import VerifiedGarbage.Proof.Framework.Taint

-- separate module: the VAES loop's verification is independent of the AES-NI caller's.
/-! # CBC decryption with two independent states in each VAES register -/

@[expose] public section
namespace VG.Proof.AesCbc.X86_64.VaesDecrypt
open VG VG.X86_64 VG.X86_64.RegUpd
open VG.Proof.Aes.X86_64.AesNi
open VG.Proof.AesCbc.X86_64.Decrypt (DataInv chaining output)
open VG.Impl.Aes.X86_64.AesNi (at_ regs8 imcKeys blocksLoad)
open VG.Impl.AesCbc.X86_64.VaesDecrypt
open VG.Spec.Aes (bytesAt)


theorem finishVex_ok (b : XReg) (j : Nat) (s : State) (hb : b ≠ .xmm15)
    (hin : InRegions s.wr (s.gpr .rdx + BitVec.ofNat 64 (16*j)) 16) :
    WP isa (.block (finishVex b j)) s fun t =>
      t.mem = s.mem.writeW (s.gpr .rdx + BitVec.ofNat 64 (16*j)) (s.xmm b ^^^ s.xmm .xmm15) ∧
      t.xmm .xmm15 = s.mem.readW (s.gpr .rdx + BitVec.ofNat 64 (16*j)) 128 ∧
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ r, r ≠ b → r ≠ .xmm15 → ∀ l, t.lane r l = s.lane r l) := by
  let u := (VOp.vbin .vpxor .l128 b b .xmm15).exec s
  let a := s.gpr .rdx + BitVec.ofNat 64 (16*j)
  let v := u.setV .l128 .xmm15 (s.mem.readW a 128) 0
  have ug : u.gpr = s.gpr := VOp.exec_gpr _ _
  have um : u.mem = s.mem := VOp.exec_mem _ _
  have ur : u.rd = s.rd := VOp.exec_rd _ _
  have uw : u.wr = s.wr := VOp.exec_wr _ _
  have ux : u.xmm b = s.xmm b ^^^ s.xmm .xmm15 := by
    change u.lane b 0 = _
    rw [lane_vbin128]
    simp only [ite_true,VBinOp.sse,XBinOp.eval,State.lane]
  rw [finishVex,WP.block_cons_iff]
  refine ⟨u,rfl,?_⟩
  rw [WP.block_cons_iff]
  refine ⟨v,by
    simp only [isa,exec,State.load128,ea_at,ofInt_natCast,ug,ur,uw,um]
    rw [ite_eq_left (inRegions_wr hin)]
    rfl,?_⟩
  rw [WP.block_cons_iff]
  refine ⟨v.setMem (s.mem.writeW a (s.xmm b ^^^ s.xmm .xmm15)),by
    simp only [isa,exec,State.store128_eq,ea_at,ofInt_natCast,v,State.setV_gpr,State.setV_wr,
      State.setV_mem,ug,uw,um,hin,ite_true,xmm_setV,ite_eq_right hb,ux]
    rfl,WP.block_nil ?_⟩
  refine ⟨rfl,?_,by simp [v,ug],by simp [v,ur],by simp [v,uw],fun r h₁ h₂ l => ?_⟩
  · change v.xmm .xmm15 = _
    simp only [v,xmm_setV,ite_true,a]
  · rw [State.setMem_lane,State.lane_setV128,ite_eq_right h₂,lane_vbin128,ite_eq_right h₁]

theorem finishBlocks_ok {m₀ : Mem} {D : Addr} {n c : Nat} {F : Nat → Spec.Aes.State}
    {chain : Nat → BitVec 128} (hn : 16*n ≤ 2^64)
    (hnext : ∀ k < n, chain (k+1) = m₀.readW (D + BitVec.ofNat 64 (16*k)) 128) :
    ∀ (rs : List XReg) (j : Nat) (s : State), rs.Nodup → .xmm15 ∉ rs →
    s.gpr .rdx = D + BitVec.ofNat 64 (16*c) → c+j+rs.length ≤ n →
    (⟨D,16*n⟩ : Region) ∈ s.wr → DataInv m₀ s.mem D n (c+j) F →
    s.xmm .xmm15 = chain (c+j) →
    (∀ k (h : k < rs.length), st (s.xmm rs[k] ^^^ chain (c+j+k)) = F (c+j+k)) →
    WP isa (.block (finishBlocks rs j)) s fun t =>
      DataInv m₀ t.mem D n (c+j+rs.length) F ∧ t.xmm .xmm15 = chain (c+j+rs.length) ∧
      Frame [⟨D,16*n⟩] s.mem t.mem ∧ t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ r, r ≠ .xmm15 → r ∉ rs → ∀ l, t.lane r l = s.lane r l)
  | [], _, s, _, _, _, _, _, hd, hx, _ =>
    WP.block_nil ⟨hd,hx,Frame.refl _ _,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
  | b::bs, j, s, hnd, h15, hg, hc, hw, hd, hx, hv => by
    have hb : b ≠ .xmm15 := fun h => h15 (h ▸ List.mem_cons_self)
    have hbs : b ∉ bs := (List.nodup_cons.mp hnd).1
    have h15' : .xmm15 ∉ bs := fun h => h15 (List.mem_cons_of_mem _ h)
    simp only [List.length_cons] at hc
    have addr : s.gpr .rdx + BitVec.ofNat 64 (16*j) = D + BitVec.ofNat 64 (16*(c+j)) := by
      rw [hg, Offset.add_add_eq D (c := 16*(c+j)) (by omega_arith)]
    rw [finishBlocks, WP.block_append_iff]
    refine WP.mono (finishVex_ok b j s hb (by
      rw [addr]; exact ⟨_, hw, Offset.contains_base _ (by omega_arith) (by omega_arith)⟩))
      fun t ⟨hm,hx',hg',hr,hw',ho⟩ => ?_
    rw [addr] at hm hx'
    have hv0 : st (s.xmm b ^^^ s.xmm .xmm15) = F (c+j) := by
      rw [hx]; exact hv 0 (by simp)
    have hd' := Decrypt.data_write hn (by omega_arith) hd hv0
    rw [← hm] at hd'
    have hchain : t.xmm .xmm15 = chain (c+(j+1)) := by
      rw [hx', Decrypt.original_word hd (by omega_arith) (by omega_arith), ← hnext (c+j) (by omega_arith)]
      congr 1
    have hf : Frame [⟨D,16*n⟩] s.mem t.mem := by
      rw [hm]; exact (Frame.refl _ _).writeW List.mem_cons_self _ (Offset.contains_base _ (by omega_arith) (by omega_arith))
    refine WP.mono (finishBlocks_ok (m₀ := m₀) (D := D) (n := n) (c := c) (F := F) (chain := chain) hn hnext bs (j+1) t (List.nodup_cons.mp hnd).2 h15'
      (by rw [hg']; exact hg) (by omega_arith) (hw' ▸ hw) (by simpa [Nat.add_assoc] using hd') hchain
      (fun k hk => by
        rw [← show t.lane bs[k] 0 = t.xmm bs[k] from rfl,
          ho _ (fun h => hbs (h ▸ List.getElem_mem hk)) (fun h => h15' (h ▸ List.getElem_mem hk)) 0,
          show c+(j+1)+k=c+j+(k+1) by omega_arith]
        exact hv (k+1) (by simp; omega_arith))) fun u ⟨hu,hx'',hf',hg'',hr',hw'',ho'⟩ => ?_
    have he : c+(j+1)+bs.length = c+j+(b::bs).length := by simp; omega_arith
    rw [he] at hu hx''
    exact ⟨hu,hx'',hf.trans hf',hg''.trans hg',hr'.trans hr,hw''.trans hw',fun r h₁ h₂ l =>
      (ho' r h₁ (fun h => h₂ (List.mem_cons_of_mem _ h)) l).trans
        (ho r (fun h => h₂ (h ▸ List.mem_cons_self)) h₁ l)⟩

theorem extract_ok (b : XReg) (s : State) :
    WP isa (.block [.vop (.vextracti128 .xmm14 b 1)]) s fun t =>
      t.xmm .xmm14 = s.lane b 1 ∧ t.gpr = s.gpr ∧ t.mem = s.mem ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ r, r ≠ .xmm14 → ∀ l, t.lane r l = s.lane r l) := by
  rw [WP.block_cons_iff]
  refine ⟨_,rfl,WP.block_nil ?_⟩
  simp only [reduceVOpExec,show (1 : BitVec 8).getLsbD 0 = true from rfl,ite_true]
  refine ⟨by simp only [xmm_setV,ite_true],rfl,rfl,rfl,rfl,fun r hr l => ?_⟩
  simp only [State.lane_setV128,ite_eq_right hr]

theorem finishData_ok {m₀ : Mem} {D : Addr} {n c : Nat} {F : Nat → Spec.Aes.State}
    {chain : Nat → BitVec 128} (hn : 16*n ≤ 2^64)
    (hnext : ∀ k < n, chain (k+1) = m₀.readW (D + BitVec.ofNat 64 (16*k)) 128) :
    ∀ (rs : List XReg) (j : Nat) (s : State), rs.Nodup → .xmm14 ∉ rs → .xmm15 ∉ rs →
    s.gpr .rdx = D + BitVec.ofNat 64 (16*c) → c+2*j+2*rs.length ≤ n →
    (⟨D,16*n⟩ : Region) ∈ s.wr → DataInv m₀ s.mem D n (c+2*j) F →
    s.xmm .xmm15 = chain (c+2*j) →
    (∀ k (h : k < rs.length), ∀ l < 2,
      st (s.lane rs[k] l ^^^ chain (c+2*(j+k)+l)) = F (c+2*(j+k)+l)) →
    WP isa (.block (finishData rs j)) s fun t =>
      DataInv m₀ t.mem D n (c+2*j+2*rs.length) F ∧
      t.xmm .xmm15 = chain (c+2*j+2*rs.length) ∧ Frame [⟨D,16*n⟩] s.mem t.mem ∧
      t.gpr = s.gpr ∧ t.rd = s.rd ∧ t.wr = s.wr ∧
      (∀ r, r ≠ .xmm15 → r ≠ .xmm14 → r ∉ rs → ∀ l < 2, t.lane r l = s.lane r l)
  | [], _, s, _, _, _, _, _, _, hd, hx, _ =>
    WP.block_nil ⟨by simpa using hd,by simpa using hx,Frame.refl _ _,rfl,rfl,rfl,fun _ _ _ _ _ _ => rfl⟩
  | b::bs, j, s, hnd, h14, h15, hg, hc, hw, hd, hx, hv => by
    have hb14 : b ≠ .xmm14 := fun h => h14 (h ▸ List.mem_cons_self)
    have hb15 : b ≠ .xmm15 := fun h => h15 (h ▸ List.mem_cons_self)
    have hbs : b ∉ bs := (List.nodup_cons.mp hnd).1
    have h14' : .xmm14 ∉ bs := fun h => h14 (List.mem_cons_of_mem _ h)
    have h15' : .xmm15 ∉ bs := fun h => h15 (List.mem_cons_of_mem _ h)
    rw [finishData,WP.block_append_iff,WP.block_append_iff]
    refine WP.mono (extract_ok b s) fun u ⟨hu,gu,mu,ru,wu,ou⟩ => ?_
    refine WP.mono (finishBlocks_ok (m₀ := m₀) (D := D) (n := n) (c := c) (F := F) (chain := chain)
      hn hnext [b,.xmm14] (2*j) u (by simp [hb14]) (by
        intro h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with h | h
        · exact hb15 h.symm
        · cases h)
      (by rw [gu]; exact hg) (by simp only [List.length_cons,List.length_nil]; simp only [List.length_cons] at hc; omega_arith) (wu ▸ hw) (by rw [mu]; exact hd)
      (by rw [← show u.lane .xmm15 0 = u.xmm .xmm15 from rfl,ou _ (by decide),State.lane]; exact hx)
      (fun k hk => by
        have hh : k < 2 := hk
        rcases (show k=0 ∨ k=1 by omega_arith) with rfl | rfl
        · have hv0 : st (s.lane b 0 ^^^ chain (c+2*j)) = F (c+2*j) := hv 0 (by simp) 0 (by decide)
          change st (u.xmm b ^^^ chain (c+2*j)) = F (c+2*j)
          rw [← show u.lane b 0 = u.xmm b from rfl,ou b hb14 0]
          exact hv0
        · have hv1 : st (s.lane b 1 ^^^ chain (c+2*j+1)) = F (c+2*j+1) := hv 0 (by simp) 1 (by decide)
          change st (u.xmm .xmm14 ^^^ chain (c+2*j+1)) = F (c+2*j+1)
          rw [hu]
          exact hv1))
      fun v ⟨hdv,hxv,hfv,gv,rv,wv,ov⟩ => ?_
    have keep (r : XReg) (h₁ : r ≠ .xmm15) (h₂ : r ≠ .xmm14) (h₃ : r ≠ b) (l : Nat) :
        v.lane r l = s.lane r l :=
      (ov r h₁ (by simp [h₂,h₃]) l).trans (ou r h₂ l)
    refine WP.mono (finishData_ok (m₀ := m₀) (D := D) (n := n) (c := c) (F := F) (chain := chain)
      hn hnext bs (j+1) v (List.nodup_cons.mp hnd).2 h14' h15'
      (by rw [gv,gu]; exact hg) (by simp only [List.length_cons] at hc; omega_arith) (by rw [wv,wu]; exact hw)
      (by simpa [Nat.mul_add,Nat.add_assoc] using hdv) (by simpa [Nat.mul_add,Nat.add_assoc] using hxv)
      (fun k hk l hl => by
        rw [keep _ (fun h => h15' (h ▸ List.getElem_mem hk)) (fun h => h14' (h ▸ List.getElem_mem hk))
          (fun h => hbs (h ▸ List.getElem_mem hk)) l]
        have he := hv (k+1) (by simp; omega_arith) l hl
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he))
      fun t ⟨hdt,hxt,hft,gt,rt,wt,ot⟩ => ?_
    have he : c+2*(j+1)+2*bs.length = c+2*j+2*(b::bs).length := by simp; omega_arith
    rw [he] at hdt hxt
    rw [mu] at hfv
    exact ⟨hdt,hxt,hfv.trans hft,gt.trans (gv.trans gu),rt.trans (rv.trans ru),wt.trans (wv.trans wu),
      fun r h₁ h₂ h₃ l hl => (ot r h₁ h₂ (fun h => h₃ (List.mem_cons_of_mem _ h)) l hl).trans
        (keep r h₁ h₂ (fun h => h₃ (h ▸ List.mem_cons_self)) l)⟩

theorem compare16_ok {s₀ s : State} {c : Nat} (hI : Decrypt.Inv s₀ c c s) :
    WP isa (.block [.alu .cmp .rcx (.imm 16)]) s fun t =>
      Decrypt.Inv s₀ c c t ∧ t.cf = some (decide (N s₀-c < 16)) := by
  apply WP.of_runBlock
  have e16 : BitVec.signExtend 64 (16 : BitVec 32) = 16 := by decide
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,execAlu,readSrc,arithFlags,
    State.setFlags,isa,e16,Option.bind_some,Option.some.injEq,exists_eq_left']
  refine ⟨{ hI with keys := hI.keys.of_frame (rs := []) ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩ },?_⟩
  rw [hI.rcx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have hn : N s₀ < 2^64 := (s₀.gpr .r8).isLt; omega_arith)]
  rfl

theorem exit_ok {s₀ s : State} {c : Nat} (hI : Decrypt.Inv s₀ c c s) :
    WP isa (.block [.vop .vzeroupper,.alu .cmp .rcx (.imm 8)]) s fun t =>
      Decrypt.Inv s₀ c c t ∧ t.cf = some (decide (N s₀-c < 8)) := by
  apply WP.of_runBlock
  have e8 : BitVec.signExtend 64 (8 : BitVec 32) = 8 := by decide
  simp only [runBlock_cons,runStep_some,runBlock_nil,exec,execAlu,readSrc,reduceVOpExec,
    arithFlags,State.setFlags,isa,e8,Option.bind_some,Option.some.injEq,exists_eq_left']
  refine ⟨{ hI with keys := hI.keys.of_frame (rs := []) ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩ },?_⟩
  rw [hI.rcx,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have hn : N s₀ < 2^64 := (s₀.gpr .r8).isLt; omega_arith)]
  rfl

theorem keeps (r : Reg) (hr : r ∈ calleeSaved) : ∀ i ∈ instrs decrypt, Taint.clobbers i r = false := by
  have h : decrypt.allInstrs (fun i => calleeSaved.all fun r => !Taint.clobbers i r) = true := by
    decide +kernel
  rw [Code.allInstrs_eq,List.all_eq_true] at h
  intro i hi
  simpa using List.all_eq_true.mp (h i hi) r hr

theorem ct : ConstantTime isa (cbcX86_64 false).pre (cbcX86_64 false).pub decrypt := by
  refine VG.Taint.constantTime (A := taint) (Taint.ofRegs [.rdi,.rsi,.rdx,.rcx,.r8,.r9,.rsp])
    ?_ (by taint_decide)
  intro s₁ s₂ _ _ ⟨h1,h2,h3,h4,h5,h6,h7⟩
  refine Taint.agree_ofRegs fun r hr => ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> with_reducible assumption

end VG.Proof.AesCbc.X86_64.VaesDecrypt
