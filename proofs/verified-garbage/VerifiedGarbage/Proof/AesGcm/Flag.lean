module

public import VerifiedGarbage.Proof.AesGcm.Rounds
import VerifiedGarbage.Proof.Framework.Scratch
public import VerifiedGarbage.Spec.Gcm.Prepared
import VerifiedGarbage.Proof.AesGcm.ScratchPrepared
import VerifiedGarbage.Proof.AesGcm.ScratchPrepared16
import VerifiedGarbage.Proof.AesGcm.Scratch
import VerifiedGarbage.Proof.Gcm.PreparedPowers
import all Init.Data.Nat.Bitwise.Basic
import VerifiedGarbage.Proof.Framework.Sig
import VerifiedGarbage.Proof.Framework.Omega

/-!
# AES-GCM's functions on a prepared key context, with the number of rounds

The contracts of `Spec/Gcm/Prepared.lean`'s functions on a prepared key
context (`PreparedRepr`, whose powers may be absent) in the form of
`Proof/AesGcm/Rounds.lean`, which the proofs target (`*RoundsContract`), and
from them the contracts with the key (`*_keyed`).
-/

@[expose] public section

namespace VG.Proof.AesGcm.Flag

open VG.Spec.Gcm

/-! ## Their contracts with the number of rounds -/

def openRoundsContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  openPreparedSig.contract A (pre := openPreparedPre A.ptrBits) (post := AesGcm.openRoundsPost A.ptrBits)
    (writeArgs := true) (stack := stack) (leak := some (openPreparedLeak A.ptrBits))

def streamEncryptRoundsContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamCryptPreparedSig.contract A (pre := streamCryptPreparedPre A.ptrBits)
    (post := AesGcm.streamEncryptRoundsPost A.ptrBits)
    (writeArgs := true) (stack := stack) (leak := some (streamCryptPreparedLeak A.ptrBits))

def streamDecryptRoundsContract {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamCryptPreparedSig.contract A (pre := streamCryptPreparedPre A.ptrBits)
    (post := AesGcm.streamDecryptRoundsPost A.ptrBits)
    (writeArgs := true) (stack := stack) (leak := some (streamCryptPreparedLeak A.ptrBits))

/-- Whether the count of the prepared key context at `p` is at least `t`. -/
def flagBit (t : Nat) (m : Mem) (p : Addr) : Nat := if t ≤ powerCount m p then 1 else 0

theorem flagBit_of_flagLeak {t : Nat} (ht : t = 16 ∨ t = 48) {m₁ m₂ : Mem} {p₁ p₂ : Addr}
    (h : flagLeak m₁ p₁ = flagLeak m₂ p₂) : flagBit t m₁ p₁ = flagBit t m₂ p₂ := by
  have hi : t ≤ powerCount m₁ p₁ ↔ t ≤ powerCount m₂ p₂ := by
    simp only [flagLeak] at h
    generalize powerCount m₁ p₁ = a at h ⊢
    generalize powerCount m₂ p₂ = b at h ⊢
    by_cases h48a : 48 ≤ a <;> by_cases h48b : 48 ≤ b <;> by_cases h16a : 16 ≤ a <;>
      by_cases h16b : 16 ≤ b <;> by_cases h8a : 8 ≤ a <;> by_cases h8b : 8 ≤ b <;>
      simp only [h48a, h48b, h16a, h16b, h8a, h8b, ↓reduceIte] at h <;>
      rcases ht with rfl | rfl <;> omega
  simp only [flagBit, hi]

theorem flagBit_of_le {t : Nat} {m : Mem} {p : Addr} (h : t ≤ powerCount m p) : flagBit t m p = 1 := by
  simp only [flagBit, h, ↓reduceIte]

def openLeakB (t pb : Nat) : Curry (openPreparedSig.words pb) (Mem → List Nat) :=
  fun ctx rounds nonce nonceLen aad aadLen data len tag tagLen m =>
    flagBit t m ctx :: openLeak pb ctx rounds nonce nonceLen aad aadLen data len tag tagLen m

def streamCryptLeakB (t pb : Nat) : Curry (streamCryptPreparedSig.words pb) (Mem → List Nat) :=
  fun ctx _rounds _state _aadLen _textLen _data _len m => [flagBit t m ctx]

def openRoundsContractB (t : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  openPreparedSig.contract A (pre := openPreparedPre A.ptrBits) (post := AesGcm.openRoundsPost A.ptrBits)
    (writeArgs := true) (stack := stack) (leak := some (openLeakB t A.ptrBits))

def streamEncryptRoundsContractB (t : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamCryptPreparedSig.contract A (pre := streamCryptPreparedPre A.ptrBits)
    (post := AesGcm.streamEncryptRoundsPost A.ptrBits)
    (writeArgs := true) (stack := stack) (leak := some (streamCryptLeakB t A.ptrBits))

def streamDecryptRoundsContractB (t : Nat) {M : ISA} (A : Abi M) (stack : Nat := 0) : Contract M :=
  streamCryptPreparedSig.contract A (pre := streamCryptPreparedPre A.ptrBits)
    (post := AesGcm.streamDecryptRoundsPost A.ptrBits)
    (writeArgs := true) (stack := stack) (leak := some (streamCryptLeakB t A.ptrBits))

/-! ## With the key -/

theorem open_keyed {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack : Nat}
    (h : Verified T c (openRoundsContract A stack)) : Verified T c (openPreparedContract A stack) :=
  h.post_mono (AesGcm.openPost_imp _)

theorem streamEncrypt_keyed {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack : Nat}
    (h : Verified T c (streamEncryptRoundsContract A stack)) :
    Verified T c (streamEncryptPreparedContract A stack) :=
  h.post_mono (AesGcm.streamEncryptPost_imp _)

theorem streamDecrypt_keyed {T : Target} {c : Prog T.isa} {A : Abi T.isa} {stack : Nat}
    (h : Verified T c (streamDecryptRoundsContract A stack)) :
    Verified T c (streamDecryptPreparedContract A stack) :=
  h.post_mono (AesGcm.streamDecryptPost_imp _)

/-- The prepared key context at `p`, whose count is at least `t`. -/
def FlaggedPowers (t : Nat) (m : Mem) (p : Addr) : Prop :=
  t ≤ (m.readW (p + 1024) 64).toNat ∧ PreparedRepr m p

def openToFlaggedPre (t pb : Nat) : Curry (openToPreparedSig.words pb) (Mem → Prop) :=
  fun ctx rounds _nonce _nonceLen _aad _aadLen _src len _dst dstLen _tag _tagLen m =>
    (rounds.toNat = 10 ∨ rounds.toNat = 12 ∨ rounds.toNat = 14) ∧
      dstLen.toNat = len.toNat ∧ FlaggedPowers t m ctx

/-- `open_to` on the prepared key context with `work: *mut [u64; 320]`. -/
def openToFlaggedScratchSig : Sig where
  params := [("ctx", .array false .u64 129), ("rounds", .int .usize true),
    ("nonce", .slice false .u8 "nonce_len"), ("aad", .slice false .u8 "aad_len"),
    ("src", .slice false .u8 "len"), ("dst", .slice true .u8 "dst_len"),
    ("tag", .slice false .u8 "tag_len"), ("work", .array true .u64 320)]
  ret := some .u32

/-- `FlaggedPowers` depends only on bytes within the context. -/
theorem flaggedPowers_congr {t : Nat} {m₁ m₂ : Mem} {p : Addr}
    (h : ∀ i < 129 * 8, m₂ (p + BitVec.ofNat 64 i) = m₁ (p + BitVec.ofNat 64 i))
    (hr : FlaggedPowers t m₁ p) : FlaggedPowers t m₂ p := by
  have e : m₂.readW (p + BitVec.ofNat 64 1024) 64 = m₁.readW (p + BitVec.ofNat 64 1024) 64 := by
    apply Mem.readW_congr
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h (1024 + i) (by omega_using [hi])
  have ec : powerCount m₂ p = powerCount m₁ p := by
    simp only [Proof.Gcm.powerCount_wide]
    rw [show (p + 1024 : Addr) = p + BitVec.ofNat 64 1024 from rfl, e]
  refine ⟨?_, fun h8 => AesGcm.preparedPowers8Repr_congr (fun i hi => h i (by omega_using [hi])) (hr.2.1 (ec ▸ h8)),
    fun h16 => AesGcm.preparedPowers16Repr_congr (fun i hi => h i (by omega_using [hi])) (hr.2.2.1 (ec ▸ h16)),
    fun h48 => AesGcm.preparedPowersRepr_congr (fun i hi => h i (by omega_using [hi])) (hr.2.2.2.1 (ec ▸ h48)), Proof.Gcm.wide_unfixed⟩
  rw [show (p + 1024 : Addr) = p + BitVec.ofNat 64 1024 from rfl, e]
  exact hr.1

/-- The witnesses' contexts, at `0x1000`: none of their first 1024 bytes is the
count's. -/
theorem ctx_ne1024 {i : Nat} (hi : i < 128 * 8) : ¬ ((0x1000 + BitVec.ofNat 64 i : Addr) = 0x1400) := by
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega_using [hi])] at this
  simp at this
  omega_using [hi, this]

/-- A context whose first 1024 bytes are zeros has the powers (of the hash
subkey 0), and a count of 48 says so. -/
theorem flaggedPowers_of_zeroMem {t : Nat} (ht : t ≤ 48) {m : Mem} {p : Addr}
    (h : ∀ i < 128 * 8, m (p + BitVec.ofNat 64 i) = 0)
    (hc : m.readW (p + 1024) 64 = 48) : FlaggedPowers t m p :=
  ⟨by rw [hc]; exact ht,
    fun _ => AesGcm.preparedPowers8Repr_of (AesGcm.preparedPowers16Repr_of (AesGcm.preparedPowersRepr_of_zeroMem h)),
    fun _ => AesGcm.preparedPowers16Repr_of (AesGcm.preparedPowersRepr_of_zeroMem h),
    fun _ => AesGcm.preparedPowersRepr_of_zeroMem h, Proof.Gcm.wide_unfixed⟩

theorem openToFlaggedPre_local (t pb : Nat) : ∀ vs m₁ m₂, vs.length = (openToPreparedSig.words pb).length →
    (∀ b ∈ Sig.bufs openToPreparedSig.params vs, ∀ a, b.1.Contains a 1 → m₁ a = m₂ a) →
    Curry.apply (openToPreparedSig.words pb) (openToFlaggedPre t pb) vs m₁ →
      Curry.apply (openToPreparedSig.words pb) (openToFlaggedPre t pb) vs m₂ := by
  intro vs m₁ m₂ hlen hb h
  obtain ⟨ctx, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one (n := 11) hlen
  replace hlen := Nat.succ.inj hlen
  iterate 11
    obtain ⟨_, vs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    replace hlen := Nat.succ.inj hlen
  obtain rfl := List.eq_nil_of_length_eq_zero hlen
  simp only [openToPreparedSig, Proof.Gcm.wide_words, Sig.bufs, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, Elem.size, Nat.mul_one] at hb
  have hc := AesGcm.agree_of hb.1
  change Curry.apply [ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr,
    ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb]
    (openToFlaggedPre t pb) _ m₁ at h
  change Curry.apply [ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr,
    ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb, ArgWord.addr, ArgWord.int pb]
    (openToFlaggedPre t pb) _ m₂
  dsimp only [Curry.apply, openToFlaggedPre, ArgWord.ofRaw, IntTy.bits] at h ⊢
  exact ⟨h.1, h.2.1, flaggedPowers_congr hc h.2.2⟩

end VG.Proof.AesGcm.Flag
