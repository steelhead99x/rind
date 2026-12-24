module
import Rind.Program
public import Rind.Leakage
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import VerifiedGarbage.Spec.Rsa.Contract
public import VerifiedGarbage.Proof.Bignum.X86_64.CrtContract
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineSig
public import VerifiedGarbage.Proof.Framework.X86_64.CallInlineN
public import VerifiedGarbage.Proof.Variants.RsaPublicPrecomputed.X86_64.Ifma
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.Rsa.X86_64
import all Rind.VgAudit.Proof.Variants.RsaPrivateCrt.X86_64.Ifma
import all Rind.VgAudit.Proof.Variants.RsaPublicPrecomputed.X86_64.Ifma
import all VgOwned.Artifacts.Rsa.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The modulus, its Montgomery values and the public exponent are public. The
public operation's input, the factors and the CRT values are secret.
These results cover the assembly alone.
-/

namespace rind.x86_64

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open VG rind.leakage VG.X86_64

@[expose] noncomputable def publicPrecomputeAdxProgram :=
  specialize_program% Impl.Rsa.X86_64.Fn.publicPrecomputeAdx

theorem vg_rsa_public_precompute_adx_ct :
    ConstantTime X86_64.isa (rsaPublicPrecomputeInputs X86_64.abi 8).pre
      (rsaPublicPrecomputeInputs X86_64.abi 8).pub
      publicPrecomputeAdxProgram :=
  rind.vg.x86_64.vg_rsa_public_precompute_adx.ct

theorem vg_rsa_public_precompute_adx_ct.witness : hypotheses_of% vg_rsa_public_precompute_adx_ct :=
  rind.vg.paired rind.vg.x86_64.vg_rsa_public_precompute_adx.artifact
    (fun _ => ⟨⟨⟨rfl, rfl⟩, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

/-- A 512-bit modulus, a one-byte exponent and the stack arguments at `0x6008`. -/
def rsaPublicState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x2000 | .rcx => 16 | .r8 => 0x3000 | .r9 => 1
    | .rsp => 0x6000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a := match a.toNat with
    | 0x6009 => 0x40 | 0x6010 => 64 | 0x6019 => 0x80 | 0x6020 => 112 | _ => 0
  rd := [⟨0x2000, 128⟩, ⟨0x3000, 1⟩, ⟨0x4000, 64⟩, ⟨0x6008, 32⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x8000, 896⟩]

@[expose] def rsaCtWords (m : Mem) (p : Addr) (n : Nat) :=
  (List.range n).map fun i => m.readW (p + BitVec.ofNat 64 (8 * i)) 64

/-- The precomputed modulus and exponent are public. The input buffer's
address and length are public, but its contents are not. The four stack
arguments follow the return address and the inlined call needs a free slot. -/
@[expose] def rsaPublicPrecomputedInputs : Inputs X86_64.isa where
  pre s :=
    let n := (s.gpr .rsi).toNat
    let words := (n + 7) / 8
    let out : Region := ⟨s.gpr .rdi, n⟩
    let pre : Region := ⟨s.gpr .rdx, (s.gpr .rcx).toNat * 8⟩
    let e : Region := ⟨s.gpr .r8, (s.gpr .r9).toNat⟩
    let inp : Region := ⟨stackArg s 0, (stackArg s 1).toNat⟩
    let scr : Region := ⟨stackArg s 2, (stackArg s 3).toNat * 8⟩
    let args : Region := ⟨stackArgAddr s 0, 32⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    ((s.gpr .rsp).toNat + 40 ≤ 2 ^ 64 ∧
      s.rd = [pre, e, inp, args] ∧ s.wr = [out, scr] ∧
      out.Disjoint pre ∧ out.Disjoint e ∧ out.Disjoint inp ∧ out.Disjoint scr ∧ out.Disjoint args ∧
      pre.Disjoint scr ∧ e.Disjoint scr ∧ inp.Disjoint scr ∧ scr.Disjoint args ∧
      ret.Disjoint out ∧ ret.Disjoint pre ∧ ret.Disjoint e ∧ ret.Disjoint inp ∧ ret.Disjoint scr ∧
      ret.Disjoint args ∧
      (s.gpr .rdi).toNat + n ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + (s.gpr .rcx).toNat * 8 ≤ 2 ^ 64 ∧
      (s.gpr .r8).toNat + (s.gpr .r9).toNat ≤ 2 ^ 64 ∧ (stackArg s 0).toNat + (stackArg s 1).toNat ≤ 2 ^ 64 ∧
      (stackArg s 2).toNat + (stackArg s 3).toNat * 8 ≤ 2 ^ 64 ∧
      (64 ≤ n ∧ n ≤ 1024) ∧ (s.gpr .rcx).toNat = 2 * words ∧
      (stackArg s 1).toNat = n ∧ 1 ≤ (s.gpr .r9).toNat ∧
      (s.gpr .r9).toNat ≤ n ∧ 8 * words + 48 ≤ (stackArg s 3).toNat) ∧
      Clear (hole (s.gpr .rsp)) s
  pub s₁ s₂ :=
    (∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp], s₁.gpr r = s₂.gpr r) ∧
      stackArg s₁ 0 = stackArg s₂ 0 ∧ stackArg s₁ 1 = stackArg s₂ 1 ∧ stackArg s₁ 2 = stackArg s₂ 2 ∧
      stackArg s₁ 3 = stackArg s₂ 3 ∧
      rsaCtWords s₁.mem (s₁.gpr .rdx) (s₁.gpr .rcx).toNat =
        rsaCtWords s₂.mem (s₂.gpr .rdx) (s₂.gpr .rcx).toNat ∧
      bytes s₁.mem (s₁.gpr .r8) (s₁.gpr .r9).toNat =
        bytes s₂.mem (s₂.gpr .r8) (s₂.gpr .r9).toNat

theorem vg_rsa_public_precomputed_checked_ifma_ct :
    ConstantTime X86_64.isa rsaPublicPrecomputedInputs.pre rsaPublicPrecomputedInputs.pub
      Proof.Variants.RsaPublicPrecomputed.X86_64.Ifma.code :=
  rind.vg.x86_64.vg_rsa_public_precomputed_checked_ifma.ct

theorem vg_rsa_public_precomputed_checked_ifma_ct.witness :
    hypotheses_of% vg_rsa_public_precomputed_checked_ifma_ct :=
  rind.vg.x86_64.vg_rsa_public_precomputed_checked_ifma.paired
    (fun _ => by simp [rind.vg.x86_64.vg_rsa_public_precomputed_checked_ifma,
      Contract.clear, Proof.Bignum.X86_64.pdContract])
    ⟨rsaPublicState, by
      show Proof.Bignum.X86_64.pdContract.clear.pre rsaPublicState
      refine ⟨?_, ?_⟩
      · unfold Proof.Bignum.X86_64.pdContract
        repeat' apply And.intro
        all_goals first
          | exact Region.disjoint_of_sep (by decide +kernel)
          | decide +kernel
      · intro r hr
        exact Region.disjoint_of_sep ((by decide +kernel :
          ∀ r ∈ rsaPublicState.rd ++ rsaPublicState.wr,
            Region.sep r (hole (rsaPublicState.gpr .rsp)) = true) r hr)⟩

/-- The factors `2^504 - 1` and 255 of a 512-bit modulus. -/
def rsaCrtModulus : Nat := (2 ^ 504 - 1) * 255

/-- What `privatePrecompute` writes for `rsaCrtModulus`, least significant byte first. -/
def rsaCrtPrecomputed : Nat :=
  rsaCrtModulus + 2 ^ 512 * (2 ^ 1024 % rsaCrtModulus) +
    2 ^ 1024 * (2 ^ 1024 % (2 ^ 504 - 1)) + 2 ^ 1536 * (2 ^ 256 % 255)

/-- The stack arguments of `rsaCrtState`, the first least significant. -/
def rsaCrtArgs : Nat :=
  [0x4000, 63, 0x4100, 1, 0x4200, 63, 0x4300, 1, 0x4400, 63, 0x8000, 1056, 0x5000, 26].foldr
    (fun w n => w + 2 ^ 64 * n) 0

/-- `rsaCrtModulus`, its factors and its precomputed values, zero for the
input, exponents and `qInv`, and the stack arguments at `0x6008`. -/
def rsaCrtState : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 64 | .rdx => 0x2000 | .rcx => 64 | .r8 => 0x3000 | .r9 => 64
    | .rsp => 0x6000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem a :=
    let a := a.toNat
    if 0x2000 ≤ a ∧ a < 0x2040 then BitVec.ofNat 8 (rsaCrtModulus / 256 ^ (0x203f - a))
    else if (0x4000 ≤ a ∧ a < 0x403f) ∨ a = 0x4100 then 0xff
    else if 0x5000 ≤ a ∧ a < 0x50d0 then BitVec.ofNat 8 (rsaCrtPrecomputed / 256 ^ (a - 0x5000))
    else if 0x6008 ≤ a ∧ a < 0x6078 then BitVec.ofNat 8 (rsaCrtArgs / 256 ^ (a - 0x6008))
    else 0
  rd := [⟨0x2000, 64⟩, ⟨0x3000, 64⟩, ⟨0x4000, 63⟩, ⟨0x4100, 1⟩, ⟨0x4200, 63⟩, ⟨0x4300, 1⟩,
    ⟨0x4400, 63⟩, ⟨0x5000, 208⟩, ⟨0x6008, 112⟩]
  wr := [⟨0x1000, 64⟩, ⟨0x8000, 8448⟩]

theorem rsaCrtState_pre : (Proof.Bignum.X86_64.crtContractP.clearN 2).pre rsaCrtState := by
  refine ⟨?_, ?_⟩
  · unfold Proof.Bignum.X86_64.crtContractP
    repeat' apply And.intro
    all_goals first
      | exact Region.disjoint_of_sep (by decide +kernel)
      | decide +kernel
  · intro r hr
    exact Region.disjoint_of_sep ((by decide +kernel :
      ∀ r ∈ rsaCrtState.rd ++ rsaCrtState.wr,
        Region.sep r (holeN (rsaCrtState.gpr .rsp) 2) = true) r hr)

theorem rsaCrt_pub (s : State) : (Proof.Bignum.X86_64.crtContractP.clearN 2).pub s s := by
  simp [Contract.clearN, Proof.Bignum.X86_64.crtContractP, Proof.Bignum.X86_64.crtContract]

/-- The precomputed CRT input layout, including the two nested return slots.
Only the modulus prefix of the precomputation is public. Both registrations
below check this input contract by definitional equality. -/
@[expose] def rsaCrtInputs : Inputs X86_64.isa where
  pre s :=
    let out : Region := ⟨s.gpr .rdi, (s.gpr .rsi).toNat⟩
    let n : Region := ⟨s.gpr .rdx, (s.gpr .rcx).toNat⟩
    let inp : Region := ⟨s.gpr .r8, (s.gpr .r9).toNat⟩
    let p : Region := ⟨stackArg s 0, (stackArg s 1).toNat⟩
    let q : Region := ⟨stackArg s 2, (stackArg s 3).toNat⟩
    let dp : Region := ⟨stackArg s 4, (stackArg s 5).toNat⟩
    let dq : Region := ⟨stackArg s 6, (stackArg s 7).toNat⟩
    let qi : Region := ⟨stackArg s 8, (stackArg s 9).toNat⟩
    let scr : Region := ⟨stackArg s 10, (stackArg s 11).toNat * 8⟩
    let pr : Region := ⟨stackArg s 12, (stackArg s 13).toNat * 8⟩
    let args : Region := ⟨stackArgAddr s 0, 112⟩
    let ret : Region := ⟨s.gpr .rsp, 8⟩
    ((s.gpr .rsp).toNat + 120 ≤ 2 ^ 64 ∧
      s.rd = [n, inp, p, q, dp, dq, qi, pr, args] ∧ s.wr = [out, scr] ∧
      out.Disjoint n ∧ out.Disjoint inp ∧ out.Disjoint p ∧ out.Disjoint q ∧ out.Disjoint dp ∧
      out.Disjoint dq ∧ out.Disjoint qi ∧ out.Disjoint pr ∧ out.Disjoint scr ∧ out.Disjoint args ∧
      n.Disjoint scr ∧ inp.Disjoint scr ∧ p.Disjoint scr ∧ q.Disjoint scr ∧ dp.Disjoint scr ∧
      dq.Disjoint scr ∧ qi.Disjoint scr ∧ pr.Disjoint scr ∧ scr.Disjoint args ∧
      ret.Disjoint out ∧ ret.Disjoint n ∧ ret.Disjoint inp ∧ ret.Disjoint p ∧ ret.Disjoint q ∧
      ret.Disjoint dp ∧ ret.Disjoint dq ∧ ret.Disjoint qi ∧ ret.Disjoint pr ∧ ret.Disjoint scr ∧
      ret.Disjoint args ∧
      (s.gpr .rdi).toNat + (s.gpr .rsi).toNat ≤ 2 ^ 64 ∧ (s.gpr .rdx).toNat + (s.gpr .rcx).toNat ≤ 2 ^ 64 ∧
      (s.gpr .r8).toNat + (s.gpr .r9).toNat ≤ 2 ^ 64 ∧ (stackArg s 0).toNat + (stackArg s 1).toNat ≤ 2 ^ 64 ∧
      (stackArg s 2).toNat + (stackArg s 3).toNat ≤ 2 ^ 64 ∧ (stackArg s 4).toNat + (stackArg s 5).toNat ≤ 2 ^ 64 ∧
      (stackArg s 6).toNat + (stackArg s 7).toNat ≤ 2 ^ 64 ∧ (stackArg s 8).toNat + (stackArg s 9).toNat ≤ 2 ^ 64 ∧
      (stackArg s 10).toNat + (stackArg s 11).toNat * 8 ≤ 2 ^ 64 ∧
      (stackArg s 12).toNat + (stackArg s 13).toNat * 8 ≤ 2 ^ 64 ∧
      (64 ≤ (s.gpr .rcx).toNat ∧ (s.gpr .rcx).toNat ≤ 1024) ∧ (s.gpr .rsi).toNat = (s.gpr .rcx).toNat ∧
      (s.gpr .r9).toNat = (s.gpr .rcx).toNat ∧ 1 ≤ (stackArg s 1).toNat ∧
      (stackArg s 1).toNat < (s.gpr .rcx).toNat ∧ 1 ≤ (stackArg s 3).toNat ∧
      (stackArg s 3).toNat < (s.gpr .rcx).toNat ∧ (stackArg s 5).toNat = (stackArg s 1).toNat ∧
      (stackArg s 9).toNat = (stackArg s 1).toNat ∧ (stackArg s 7).toNat = (stackArg s 3).toNat ∧
      16 * (s.gpr .rcx).toNat + 32 ≤ (stackArg s 11).toNat ∧
      (stackArg s 13).toNat = layoutSize (s.gpr .rcx).toNat (stackArg s 1).toNat
        (stackArg s 3).toNat ∧
      precomputed (bytes s.mem (s.gpr .rdx) (s.gpr .rcx).toNat)
        (bytes s.mem (stackArg s 0) (stackArg s 1).toNat)
        (bytes s.mem (stackArg s 2) (stackArg s 3).toNat) =
        some (rsaCtWords s.mem (stackArg s 12) (stackArg s 13).toNat)) ∧
      Clear (holeN (s.gpr .rsp) 2) s
  pub s₁ s₂ :=
    ((∀ r ∈ [Reg.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rsp], s₁.gpr r = s₂.gpr r) ∧
      stackArg s₁ 0 = stackArg s₂ 0 ∧ stackArg s₁ 1 = stackArg s₂ 1 ∧ stackArg s₁ 2 = stackArg s₂ 2 ∧
      stackArg s₁ 3 = stackArg s₂ 3 ∧ stackArg s₁ 4 = stackArg s₂ 4 ∧ stackArg s₁ 5 = stackArg s₂ 5 ∧
      stackArg s₁ 6 = stackArg s₂ 6 ∧ stackArg s₁ 7 = stackArg s₂ 7 ∧ stackArg s₁ 8 = stackArg s₂ 8 ∧
      stackArg s₁ 9 = stackArg s₂ 9 ∧ stackArg s₁ 10 = stackArg s₂ 10 ∧ stackArg s₁ 11 = stackArg s₂ 11 ∧
      bytes s₁.mem (s₁.gpr .rdx) (s₁.gpr .rcx).toNat =
        bytes s₂.mem (s₂.gpr .rdx) (s₂.gpr .rcx).toNat) ∧
      stackArg s₁ 12 = stackArg s₂ 12 ∧ stackArg s₁ 13 = stackArg s₂ 13 ∧
      publicPrefix s₁.mem (stackArg s₁ 12) (s₁.gpr .rcx).toNat =
        publicPrefix s₂.mem (stackArg s₂ 12) (s₂.gpr .rcx).toNat
where
  modulusSize (n : Nat) := (n + 7) / 8
  factorSize (n : Nat) := max 2 (modulusSize n)
  layoutSize (n p q : Nat) := 2 * modulusSize n + factorSize p + factorSize q
  publicPrefix (m : Mem) (p : Addr) (n : Nat) :=
    (rsaCtWords m p (2 * modulusSize n)).map (·.toNat)
  integer (bs : List (BitVec 8)) := bs.foldl (fun x b => 256 * x + b.toNat) 0
  limbs (x w : Nat) := (List.range w).map fun i => BitVec.ofNat 64 (x / 2 ^ (64 * i))
  factorR2 (bs : List (BitVec 8)) :=
    let w := factorSize bs.length
    limbs (2 ^ (128 * w) % integer bs) w
  modulusData (bs : List (BitVec 8)) :=
    let n := integer bs
    let w := modulusSize bs.length
    if n % 2 == 1 && 2 ^ 511 ≤ n && n < 2 ^ 8192 && 256 ^ (bs.length - 1) ≤ n then
      some (limbs n w ++ limbs (2 ^ (128 * w) % n) w)
    else none
  precomputed (n p q : List (BitVec 8)) :=
    if integer p * integer q = integer n then
      (modulusData n).map fun ws => ws ++ factorR2 p ++ factorR2 q
    else none

set_option exponentiation.threshold 8192

theorem vg_rsa_private_crt_precomputed_ifma_ct :
    ConstantTime X86_64.isa rsaCrtInputs.pre rsaCrtInputs.pub
      (Cosim.ProgsX86_64.crt Impl.Rsa.X86_64.CrtIfma.lay2048) :=
  rind.vg.x86_64.vg_rsa_private_crt_precomputed_ifma.ct

theorem vg_rsa_private_crt_precomputed_ifma_ct.witness :
    hypotheses_of% vg_rsa_private_crt_precomputed_ifma_ct :=
  rind.vg.x86_64.vg_rsa_private_crt_precomputed_ifma.paired rsaCrt_pub ⟨rsaCrtState, rsaCrtState_pre⟩

theorem vg_rsa_private_crt_precomputed_ifma512_ct :
    ConstantTime X86_64.isa rsaCrtInputs.pre rsaCrtInputs.pub
      (Cosim.ProgsX86_64.crt Impl.Rsa.X86_64.CrtIfma.lay2048z) :=
  rind.vg.x86_64.vg_rsa_private_crt_precomputed_ifma512.ct

theorem vg_rsa_private_crt_precomputed_ifma512_ct.witness :
    hypotheses_of% vg_rsa_private_crt_precomputed_ifma512_ct :=
  rind.vg.x86_64.vg_rsa_private_crt_precomputed_ifma512.paired rsaCrt_pub ⟨rsaCrtState, rsaCrtState_pre⟩

end rind.x86_64
