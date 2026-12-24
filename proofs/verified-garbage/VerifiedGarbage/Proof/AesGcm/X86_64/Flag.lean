module

import VerifiedGarbage.Proof.Framework.X86_64.StackArgScratch

public import VerifiedGarbage.Proof.Gcm.PreparedPowers
public import VerifiedGarbage.Proof.AesGcm.X86_64.Frame
public import VerifiedGarbage.Proof.AesGcm.X86_64.Gather.Verified
public import VerifiedGarbage.Proof.AesGcm.X86_64.Prepared.Verified
public import VerifiedGarbage.Proof.AesGcm.ScratchPrepared
public import VerifiedGarbage.Proof.AesGcm.Rounds
public import VerifiedGarbage.Proof.Framework.X86_64.WidenArray
public import VerifiedGarbage.Proof.AesGcm.Flag
public import VerifiedGarbage.Proof.Framework.X86_64.FlagBranch
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.SigEval
import VerifiedGarbage.Proof.Framework.Offset
public import VerifiedGarbage.Impl.Gcm.X86_64.Flag

/-!
# AES-GCM on x86-64 against the flagged prepared contracts

Every implementation of the functions on the prepared key context, against
the contracts of `Proof/AesGcm/Flag.lean`:

* an implementation that reads no powers runs its code on the key context,
  whose proof moves to the 1032-byte context (`Verified.widenFirstArray`)
  and leaks the flag's (`Verified.with_leak`, `Verified.leak_mono`);
* one that reads them runs, by the count (`onFlag t`, `t` the powers it
  reads, 48 or 16), its code on the prepared powers if they are there, and its
  code on the key context if not (`Verified.of_onFlagCtx`).
-/

@[expose] public section

-- separate module: what only the registration of the flagged contracts needs

namespace VG.Proof.AesGcm.X86_64.Flag

open VG VG.X86_64

/-! ## `open` -/

def openSatF : State :=
  { openFrameSat with rd := [⟨0x1000, 1032⟩, ⟨0x2000, 0⟩, ⟨0x2100, 0⟩, ⟨0, 0⟩, ⟨0x8008, 32⟩] }

theorem open_satF : ∃ s, (Spec.Gcm.openPreparedSig.contract abi (Spec.Gcm.openPreparedPre 64)
    (Proof.AesGcm.openRoundsPost 64) true 2632 none).pre s := by
  refine ⟨openSatF, ?_⟩
  sig_pre [Spec.Gcm.openPreparedSig, Spec.Gcm.openPreparedPre, Spec.Gcm.PreparedRepr, Proof.AesGcm.openRoundsPost, X86_64.abi,
    X86_64.argRegs, openSatF, openFrameSat, openSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (intro _
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       refine preparedPowers16Repr_of ?_
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       exact preparedPowers8Repr_of (preparedPowers16Repr_of (preparedPowersRepr_of_zero fun _ _ => rfl)))


theorem open_satpow : ∃ s, (Spec.Gcm.openPreparedSig.contract abi (Proof.Gcm.openPowersPre 64)
    (Proof.AesGcm.openRoundsPost 64) true 2632 none).pre s := by
  refine ⟨openSatF, ?_⟩
  sig_pre [Spec.Gcm.openPreparedSig, Proof.Gcm.openPowersPre, Spec.Gcm.PreparedRepr, Proof.AesGcm.openRoundsPost, X86_64.abi,
    X86_64.argRegs, openSatF, openFrameSat, openSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (exact preparedPowersRepr_of_zero fun _ _ => rfl)


theorem open_satpow16 : ∃ s, (Spec.Gcm.openPreparedSig.contract abi (Proof.Gcm.openPrepared16Pre 64)
    (Proof.AesGcm.openRoundsPost 64) true 2632 none).pre s := by
  refine ⟨openSatF, ?_⟩
  sig_pre [Spec.Gcm.openPreparedSig, Proof.Gcm.openPrepared16Pre, Spec.Gcm.PreparedRepr, Proof.AesGcm.openRoundsPost, X86_64.abi,
    X86_64.argRegs, openSatF, openFrameSat, openSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (refine preparedPowers16Repr_of ?_
       exact preparedPowersRepr_of_zero fun _ _ => rfl)


theorem open_satbase : ∃ s, (Spec.Gcm.openPreparedSig.contract abi (Spec.Gcm.openPre 64)
    (Proof.AesGcm.openRoundsPost 64) true 2632 none).pre s := by
  refine ⟨openSatF, ?_⟩
  sig_pre [Spec.Gcm.openPreparedSig, Spec.Gcm.openPre, Spec.Gcm.PreparedRepr, Proof.AesGcm.openRoundsPost, X86_64.abi,
    X86_64.argRegs, openSatF, openFrameSat, openSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)


/-- From the key context. -/
theorem open_of_base {c : Prog isa}
    (h : Verified target c (Proof.AesGcm.openRoundsContract abi 2632)) :
    Verified target c (AesGcm.Flag.openRoundsContract abi 2632) :=
  Verified.leak_flag (VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 129) (by decide) h
    (fun _ _ _ _ _ _ _ _ _ _ _ h => h.1) open_satF) (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)

/-- From its proof leaking only whether the count is at least `t`. -/
theorem open_ofB {t : Nat} (ht : t = 16 ∨ t = 48) {c : Prog isa} {stack : Nat}
    (h : Verified target c (AesGcm.Flag.openRoundsContractB t abi stack)) :
    Verified target c (AesGcm.Flag.openRoundsContract abi stack) :=
  Verified.leak_head (AesGcm.Flag.flagBit t) Spec.Gcm.flagLeak (AesGcm.Flag.flagBit_of_flagLeak ht) h
    (fun _ _ _ _ _ _ _ _ _ _ _ => ⟨_, rfl, rfl⟩)

/-- By the flag: `c₁` on the prepared powers, `c₂` on the key context. -/
theorem open_onFlagB {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.openPreparedRoundsContract abi 2632))
    (h₂ : Verified target c₂ (Proof.AesGcm.openRoundsContract abi 2632)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 48 c₁ c₂) (AesGcm.Flag.openRoundsContractB 48 abi 2632) :=
  Verified.of_onFlagCtxL (.inr (.inr rfl)) (VG.X86_64.flagBit 48) VG.X86_64.flagBit_iff (by decide)
    (VG.X86_64.Verified.widenFirstArray (n := 128) (n' := 129) (by decide) h₁
      (fun _ _ _ _ _ _ _ _ _ _ _ h => h) open_satpow)
    (VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 129) (by decide) h₂
      (fun _ _ _ _ _ _ _ _ _ _ _ h => h) open_satbase)
    (fun _ _ _ _ _ _ _ _ _ _ _ h hf => ⟨h.1, h.2.2.2.1 hf⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ h _ => h.1)
    (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
    open_satF

theorem open_onFlag {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.openPreparedRoundsContract abi 2632))
    (h₂ : Verified target c₂ (Proof.AesGcm.openRoundsContract abi 2632)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 48 c₁ c₂) (AesGcm.Flag.openRoundsContract abi 2632) :=
  open_ofB (Or.inr rfl) (open_onFlagB h₁ h₂)

/-- By the flag: `c₁` on the first sixteen prepared powers, `c₂` on the key
context. -/
theorem open_onFlag16B {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.openPrepared16RoundsContract abi 2632))
    (h₂ : Verified target c₂ (Proof.AesGcm.openRoundsContract abi 2632)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 16 c₁ c₂) (AesGcm.Flag.openRoundsContractB 16 abi 2632) :=
  Verified.of_onFlagCtxL (.inr (.inl rfl)) (VG.X86_64.flagBit 16) VG.X86_64.flagBit_iff (by decide)
    (VG.X86_64.Verified.widenFirstArray (n := 128) (n' := 129) (by decide) h₁
      (fun _ _ _ _ _ _ _ _ _ _ _ h => h) open_satpow16)
    (VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 129) (by decide) h₂
      (fun _ _ _ _ _ _ _ _ _ _ _ h => h) open_satbase)
    (fun _ _ _ _ _ _ _ _ _ _ _ h hf => ⟨h.1, h.2.2.1 hf⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ h _ => h.1)
    (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
    open_satF

theorem open_onFlag16 {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.openPrepared16RoundsContract abi 2632))
    (h₂ : Verified target c₂ (Proof.AesGcm.openRoundsContract abi 2632)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 16 c₁ c₂) (AesGcm.Flag.openRoundsContract abi 2632) :=
  open_ofB (Or.inl rfl) (open_onFlag16B h₁ h₂)

/-! ## `streamEncrypt` -/

def crSatF : State := { crFrameSat with rd := [⟨0x1000, 1032⟩, ⟨0x8008, 8⟩] }

theorem streamEncrypt_satF : ∃ s, (Spec.Gcm.streamCryptPreparedSig.contract abi (Spec.Gcm.streamCryptPreparedPre 64)
    (Proof.AesGcm.streamEncryptRoundsPost 64) true 2608 none).pre s := by
  refine ⟨crSatF, ?_⟩
  sig_pre [Spec.Gcm.streamCryptPreparedSig, Spec.Gcm.streamCryptPreparedPre, Spec.Gcm.PreparedRepr, Proof.AesGcm.streamEncryptRoundsPost, X86_64.abi,
    X86_64.argRegs, crSatF, crFrameSat, crSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (intro _
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       refine preparedPowers16Repr_of ?_
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       exact preparedPowers8Repr_of (preparedPowers16Repr_of (preparedPowersRepr_of_zero fun _ _ => rfl)))


theorem streamEncrypt_satpow : ∃ s, (Spec.Gcm.streamCryptPreparedSig.contract abi (Proof.Gcm.streamCryptPowersPre 64)
    (Proof.AesGcm.streamEncryptRoundsPost 64) true 2608 none).pre s := by
  refine ⟨crSatF, ?_⟩
  sig_pre [Spec.Gcm.streamCryptPreparedSig, Proof.Gcm.streamCryptPowersPre, Spec.Gcm.PreparedRepr, Proof.AesGcm.streamEncryptRoundsPost, X86_64.abi,
    X86_64.argRegs, crSatF, crFrameSat, crSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (exact preparedPowersRepr_of_zero fun _ _ => rfl)


theorem streamEncrypt_satpow16 : ∃ s, (Spec.Gcm.streamCryptPreparedSig.contract abi (Proof.Gcm.streamCryptPrepared16Pre 64)
    (Proof.AesGcm.streamEncryptRoundsPost 64) true 2608 none).pre s := by
  refine ⟨crSatF, ?_⟩
  sig_pre [Spec.Gcm.streamCryptPreparedSig, Proof.Gcm.streamCryptPrepared16Pre, Spec.Gcm.PreparedRepr, Proof.AesGcm.streamEncryptRoundsPost, X86_64.abi,
    X86_64.argRegs, crSatF, crFrameSat, crSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (refine preparedPowers16Repr_of ?_
       exact preparedPowersRepr_of_zero fun _ _ => rfl)


theorem streamEncrypt_satbase : ∃ s, (Spec.Gcm.streamCryptPreparedSig.contract abi (Spec.Gcm.streamTextPre 64)
    (Proof.AesGcm.streamEncryptRoundsPost 64) true 2608 none).pre s := by
  refine ⟨crSatF, ?_⟩
  sig_pre [Spec.Gcm.streamCryptPreparedSig, Spec.Gcm.streamTextPre, Spec.Gcm.PreparedRepr, Proof.AesGcm.streamEncryptRoundsPost, X86_64.abi,
    X86_64.argRegs, crSatF, crFrameSat, crSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)


/-- From the key context. -/
theorem streamEncrypt_of_base {c : Prog isa}
    (h : Verified target c (Proof.AesGcm.streamEncryptRoundsContract abi 2608)) :
    Verified target c (AesGcm.Flag.streamEncryptRoundsContract abi 2608) :=
  Verified.leak_flag (VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 129) (by decide) h
    (fun _ _ _ _ _ _ _ _ h => h.1) streamEncrypt_satF) (fun _ _ _ _ _ _ _ _ => rfl)

/-- From its proof leaking only whether the count is at least `t`. -/
theorem streamEncrypt_ofB {t : Nat} (ht : t = 16 ∨ t = 48) {c : Prog isa} {stack : Nat}
    (h : Verified target c (AesGcm.Flag.streamEncryptRoundsContractB t abi stack)) :
    Verified target c (AesGcm.Flag.streamEncryptRoundsContract abi stack) :=
  Verified.leak_head (AesGcm.Flag.flagBit t) Spec.Gcm.flagLeak (AesGcm.Flag.flagBit_of_flagLeak ht) h
    (fun _ _ _ _ _ _ _ _ => ⟨_, rfl, rfl⟩)

/-- By the flag: `c₁` on the prepared powers, `c₂` on the key context. -/
theorem streamEncrypt_onFlagB {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.streamEncryptPreparedRoundsContract abi 2608))
    (h₂ : Verified target c₂ (Proof.AesGcm.streamEncryptRoundsContract abi 2608)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 48 c₁ c₂) (AesGcm.Flag.streamEncryptRoundsContractB 48 abi 2608) :=
  Verified.of_onFlagCtxL (.inr (.inr rfl)) (VG.X86_64.flagBit 48) VG.X86_64.flagBit_iff (by decide)
    (VG.X86_64.Verified.widenFirstArray (n := 128) (n' := 129) (by decide) h₁
      (fun _ _ _ _ _ _ _ _ h => h) streamEncrypt_satpow)
    (VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 129) (by decide) h₂
      (fun _ _ _ _ _ _ _ _ h => h) streamEncrypt_satbase)
    (fun _ _ _ _ _ _ _ _ h hf => ⟨h.1, h.2.2.2.1 hf⟩)
    (fun _ _ _ _ _ _ _ _ h _ => h.1)
    (fun _ _ _ _ _ _ _ _ => rfl)
    streamEncrypt_satF

theorem streamEncrypt_onFlag {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.streamEncryptPreparedRoundsContract abi 2608))
    (h₂ : Verified target c₂ (Proof.AesGcm.streamEncryptRoundsContract abi 2608)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 48 c₁ c₂) (AesGcm.Flag.streamEncryptRoundsContract abi 2608) :=
  streamEncrypt_ofB (Or.inr rfl) (streamEncrypt_onFlagB h₁ h₂)

/-- By the flag: `c₁` on the first sixteen prepared powers, `c₂` on the key
context. -/
theorem streamEncrypt_onFlag16B {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.streamEncryptPrepared16RoundsContract abi 2608))
    (h₂ : Verified target c₂ (Proof.AesGcm.streamEncryptRoundsContract abi 2608)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 16 c₁ c₂) (AesGcm.Flag.streamEncryptRoundsContractB 16 abi 2608) :=
  Verified.of_onFlagCtxL (.inr (.inl rfl)) (VG.X86_64.flagBit 16) VG.X86_64.flagBit_iff (by decide)
    (VG.X86_64.Verified.widenFirstArray (n := 128) (n' := 129) (by decide) h₁
      (fun _ _ _ _ _ _ _ _ h => h) streamEncrypt_satpow16)
    (VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 129) (by decide) h₂
      (fun _ _ _ _ _ _ _ _ h => h) streamEncrypt_satbase)
    (fun _ _ _ _ _ _ _ _ h hf => ⟨h.1, h.2.2.1 hf⟩)
    (fun _ _ _ _ _ _ _ _ h _ => h.1)
    (fun _ _ _ _ _ _ _ _ => rfl)
    streamEncrypt_satF

theorem streamEncrypt_onFlag16 {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.streamEncryptPrepared16RoundsContract abi 2608))
    (h₂ : Verified target c₂ (Proof.AesGcm.streamEncryptRoundsContract abi 2608)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 16 c₁ c₂) (AesGcm.Flag.streamEncryptRoundsContract abi 2608) :=
  streamEncrypt_ofB (Or.inl rfl) (streamEncrypt_onFlag16B h₁ h₂)

/-! ## `streamDecrypt` -/

theorem streamDecrypt_satF : ∃ s, (Spec.Gcm.streamCryptPreparedSig.contract abi (Spec.Gcm.streamCryptPreparedPre 64)
    (Proof.AesGcm.streamDecryptRoundsPost 64) true 2608 none).pre s := by
  refine ⟨crSatF, ?_⟩
  sig_pre [Spec.Gcm.streamCryptPreparedSig, Spec.Gcm.streamCryptPreparedPre, Spec.Gcm.PreparedRepr, Proof.AesGcm.streamDecryptRoundsPost, X86_64.abi,
    X86_64.argRegs, crSatF, crFrameSat, crSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (intro _
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       refine preparedPowers16Repr_of ?_
       exact preparedPowersRepr_of_zero fun _ _ => rfl)
    | (intro _
       exact preparedPowers8Repr_of (preparedPowers16Repr_of (preparedPowersRepr_of_zero fun _ _ => rfl)))


theorem streamDecrypt_satpow : ∃ s, (Spec.Gcm.streamCryptPreparedSig.contract abi (Proof.Gcm.streamCryptPowersPre 64)
    (Proof.AesGcm.streamDecryptRoundsPost 64) true 2608 none).pre s := by
  refine ⟨crSatF, ?_⟩
  sig_pre [Spec.Gcm.streamCryptPreparedSig, Proof.Gcm.streamCryptPowersPre, Spec.Gcm.PreparedRepr, Proof.AesGcm.streamDecryptRoundsPost, X86_64.abi,
    X86_64.argRegs, crSatF, crFrameSat, crSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (exact preparedPowersRepr_of_zero fun _ _ => rfl)


theorem streamDecrypt_satpow16 : ∃ s, (Spec.Gcm.streamCryptPreparedSig.contract abi (Proof.Gcm.streamCryptPrepared16Pre 64)
    (Proof.AesGcm.streamDecryptRoundsPost 64) true 2608 none).pre s := by
  refine ⟨crSatF, ?_⟩
  sig_pre [Spec.Gcm.streamCryptPreparedSig, Proof.Gcm.streamCryptPrepared16Pre, Spec.Gcm.PreparedRepr, Proof.AesGcm.streamDecryptRoundsPost, X86_64.abi,
    X86_64.argRegs, crSatF, crFrameSat, crSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)
    | (refine preparedPowers16Repr_of ?_
       exact preparedPowersRepr_of_zero fun _ _ => rfl)


theorem streamDecrypt_satbase : ∃ s, (Spec.Gcm.streamCryptPreparedSig.contract abi (Spec.Gcm.streamTextPre 64)
    (Proof.AesGcm.streamDecryptRoundsPost 64) true 2608 none).pre s := by
  refine ⟨crSatF, ?_⟩
  sig_pre [Spec.Gcm.streamCryptPreparedSig, Spec.Gcm.streamTextPre, Spec.Gcm.PreparedRepr, Proof.AesGcm.streamDecryptRoundsPost, X86_64.abi,
    X86_64.argRegs, crSatF, crFrameSat, crSat]
  sig_and_intros
  all_goals first
    | rfl
    | decide
    | exact Region.disjoint_of_sep (by decide)


/-- From the key context. -/
theorem streamDecrypt_of_base {c : Prog isa}
    (h : Verified target c (Proof.AesGcm.streamDecryptRoundsContract abi 2608)) :
    Verified target c (AesGcm.Flag.streamDecryptRoundsContract abi 2608) :=
  Verified.leak_flag (VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 129) (by decide) h
    (fun _ _ _ _ _ _ _ _ h => h.1) streamDecrypt_satF) (fun _ _ _ _ _ _ _ _ => rfl)

/-- From its proof leaking only whether the count is at least `t`. -/
theorem streamDecrypt_ofB {t : Nat} (ht : t = 16 ∨ t = 48) {c : Prog isa} {stack : Nat}
    (h : Verified target c (AesGcm.Flag.streamDecryptRoundsContractB t abi stack)) :
    Verified target c (AesGcm.Flag.streamDecryptRoundsContract abi stack) :=
  Verified.leak_head (AesGcm.Flag.flagBit t) Spec.Gcm.flagLeak (AesGcm.Flag.flagBit_of_flagLeak ht) h
    (fun _ _ _ _ _ _ _ _ => ⟨_, rfl, rfl⟩)

/-- By the flag: `c₁` on the prepared powers, `c₂` on the key context. -/
theorem streamDecrypt_onFlagB {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.streamDecryptPreparedRoundsContract abi 2608))
    (h₂ : Verified target c₂ (Proof.AesGcm.streamDecryptRoundsContract abi 2608)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 48 c₁ c₂) (AesGcm.Flag.streamDecryptRoundsContractB 48 abi 2608) :=
  Verified.of_onFlagCtxL (.inr (.inr rfl)) (VG.X86_64.flagBit 48) VG.X86_64.flagBit_iff (by decide)
    (VG.X86_64.Verified.widenFirstArray (n := 128) (n' := 129) (by decide) h₁
      (fun _ _ _ _ _ _ _ _ h => h) streamDecrypt_satpow)
    (VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 129) (by decide) h₂
      (fun _ _ _ _ _ _ _ _ h => h) streamDecrypt_satbase)
    (fun _ _ _ _ _ _ _ _ h hf => ⟨h.1, h.2.2.2.1 hf⟩)
    (fun _ _ _ _ _ _ _ _ h _ => h.1)
    (fun _ _ _ _ _ _ _ _ => rfl)
    streamDecrypt_satF

theorem streamDecrypt_onFlag {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.streamDecryptPreparedRoundsContract abi 2608))
    (h₂ : Verified target c₂ (Proof.AesGcm.streamDecryptRoundsContract abi 2608)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 48 c₁ c₂) (AesGcm.Flag.streamDecryptRoundsContract abi 2608) :=
  streamDecrypt_ofB (Or.inr rfl) (streamDecrypt_onFlagB h₁ h₂)

/-- By the flag: `c₁` on the first sixteen prepared powers, `c₂` on the key
context. -/
theorem streamDecrypt_onFlag16B {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.streamDecryptPrepared16RoundsContract abi 2608))
    (h₂ : Verified target c₂ (Proof.AesGcm.streamDecryptRoundsContract abi 2608)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 16 c₁ c₂) (AesGcm.Flag.streamDecryptRoundsContractB 16 abi 2608) :=
  Verified.of_onFlagCtxL (.inr (.inl rfl)) (VG.X86_64.flagBit 16) VG.X86_64.flagBit_iff (by decide)
    (VG.X86_64.Verified.widenFirstArray (n := 128) (n' := 129) (by decide) h₁
      (fun _ _ _ _ _ _ _ _ h => h) streamDecrypt_satpow16)
    (VG.X86_64.Verified.widenFirstArray (n := 32) (n' := 129) (by decide) h₂
      (fun _ _ _ _ _ _ _ _ h => h) streamDecrypt_satbase)
    (fun _ _ _ _ _ _ _ _ h hf => ⟨h.1, h.2.2.1 hf⟩)
    (fun _ _ _ _ _ _ _ _ h _ => h.1)
    (fun _ _ _ _ _ _ _ _ => rfl)
    streamDecrypt_satF

theorem streamDecrypt_onFlag16 {c₁ c₂ : Prog isa}
    (h₁ : Verified target c₁ (Proof.AesGcm.streamDecryptPrepared16RoundsContract abi 2608))
    (h₂ : Verified target c₂ (Proof.AesGcm.streamDecryptRoundsContract abi 2608)) :
    Verified target (Impl.Gcm.X86_64.Flag.onFlag 16 c₁ c₂) (AesGcm.Flag.streamDecryptRoundsContract abi 2608) :=
  streamDecrypt_ofB (Or.inl rfl) (streamDecrypt_onFlag16B h₁ h₂)

/-! ## `sealGather` -/

def gatherSatF : State :=
  { Gather.gatherFrameSat with rd := [⟨0x1000, 1032⟩, ⟨0x2000, 0⟩, ⟨0x3000, 0⟩, ⟨0x4000, 0⟩, ⟨0x9008, 40⟩] }

end VG.Proof.AesGcm.X86_64.Flag
