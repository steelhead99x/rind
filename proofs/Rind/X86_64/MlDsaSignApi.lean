module
public import Rind.X86_64.MlDsaKeyPair
public import Rind.X86_64.MlDsaSignFips
@[expose] public section

/-!
# ML-DSA's signing API on x86_64, against FIPS 204

`KeyPair::sign` of a key pair holding what `sign_internal` reads of its
private key (`Signs`), as `KeyPair::from_seed`, `generate` and loading an
expanded private key (`MlDsaLoad`) leave it, is FIPS 204's hedged
`ML-DSA.Sign(sk, M, ctx)` (Algorithm 2): a context of more than 255 bytes is
refused, and otherwise the signature is `ML-DSA.Sign_internal(sk, M′, rnd)`
(Algorithm 7) of the formatted message `M′` and the 32 bytes `rnd` the system
random source draws, or a refusal if the draw fails, or `Fault` when every
attempt at rind's limit (`signAttempts`) rejects. The draw is a hypothesis, as
in `MlDsaKeyPair`'s `generate_*`.

The parameter sets' `Params` impls are the hand models `MlDsaApi` describes,
whose quote check covers `sign` too: `IsSign` states it.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.x86_64

open MlKemCoding MlDsaRoutines MlDsaVerify MlDsaVerifyFips MlDsaApi MlDsaKeygen MlDsaKeyPair
  MlDsaSignFips

namespace MlDsaSignApi

/-- `P`'s signature is an array of bytes, and its `sign` is `sign_internal`
over the key's polynomials and `scr` fresh ones, into a zeroed signature, as
`params!` writes it with `scr = 2L + 2K`. -/
structure IsSign {X : Type} {n m s : Usize}
    (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)) (scr : Usize) : Prop where
  sig : IsBytes P.utilByteArraySignatureInst
  sign : ∀ sk expanded mu rnd, P.sign () sk expanded mu rnd = do
    let signature ← P.utilByteArraySignatureInst.zeroed
    let scratch ← mid.mldsa.Polys.new scr
    let e ← mid.mldsa.Polys.polys expanded
    let (sc, _) ← mid.mldsa.Polys.polys_mut scratch
    let (sg, back) ← P.utilByteArraySignatureInst.coreconvertAsMutSelfSliceU8Inst.as_mut signature
    let (r, _, sg1) ← mid.mldsa.sign_internal P sk e mu rnd sc sg
    match r with
    | .Ok _ => ok (.Ok (back sg1))
    | .Err err => ok (.Err err)

/-- What signing returns for outcome `o` (`SignedAs`): the signature `σ` for
`some σ`, and `Fault` for `none`. -/
def SignedRes {s : Usize} (o : Option (List Byte)) (res : core.result.Result (Std.Array U8 s) error.Error) :
    Prop :=
  match o with
  | some σ => ∃ sg, res = .Ok sg ∧ bv sg.val = σ
  | none => res = .Err .Fault

/-- `P.sign`, by `IsSign`, of a key whose polynomials are `expanded`: what
`sign_internal` returns for outcome `o` on any scratch and signature buffers
of the lengths `params!` allocates. -/
theorem p_sign_spec {X : Type} {n m s : Usize}
    (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)) (scr : Usize)
    (hS : IsSign P scr) (sk : Slice U8) (expanded : Slice Coeffs) (mu : Std.Array U8 64#usize)
    (rnd : Std.Array U8 32#usize) (o : Option (List Byte))
    (hsi : ∀ (scratch : Slice Coeffs) (sig : Slice U8), scratch.length = scr.val → sig.length = s.val →
      mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
        SignedAs o r.1 r.2.2 ∧ r.2.2.length = s.val ⦄) :
    P.sign () sk (some expanded) mu rnd ⦃ res => SignedRes o res ⦄ := by
  rw [hS.sign]
  simp only [hS.sig.zeroed, bind_ok]
  refine WP.spec_bind (polys_new_spec scr) fun p hp => ?_
  obtain ⟨sc, rfl, hscl⟩ := hp
  simp only [mid.mldsa.Polys.polys, polys_mut_some, hS.sig.as_mut, Array.Insts.CoreConvertAsMutSlice,
    Array.Insts.CoreConvertAsMutSlice.as_mut, bind_ok]
  refine WP.spec_bind (hsi sc _ hscl (by simp [Slice.length])) fun r hr => ?_
  obtain ⟨r1, r2, sg1⟩ := r
  obtain ⟨hr, hr3⟩ := hr
  simp only at hr hr3
  cases o with
  | some σ =>
    obtain ⟨rfl, hr2⟩ := hr
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, by rw [dite_eq_left hr3, Std.Array.from_val, hr2]⟩
  | none =>
    subst hr
    exact (WP.spec_ok _).mpr rfl

/-- `KeyPair::sign` (the mid layer's) is `P.sign` of `μ`, from the key's
`tr` and the formatted message, and the 32 bytes the system random source
draws; it refuses a context over 255 bytes and a failed draw. -/
theorem mid_sign_spec (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} {n m : Usize} (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (hI : IsKeygen P) (hm : 128 ≤ m.val)
    (kp : mid.mldsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (ctx msg : Slice U8) (R : core.result.Result Sig error.Error → Prop)
    (hsign : ∀ M' (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize),
      formatMessage (bv ctx.val) (bv msg.val) = some M' →
      bv mu.val = messageRep (skTr (bv kp.secret_key.val)) M' → rnd.val = out.val →
      P.sign () kp.secret_key.to_slice kp.expanded mu rnd ⦃ res => R res ⦄) :
    mid.mldsa.KeyPair.sign P kp ctx msg ⦃ res =>
      (ctx.length ≤ 255 →
        match (generalizing := false) r with
        | .Ok _ => R res
        | .Err _ => res = .Err .RngFailed) ∧
      (¬ctx.length ≤ 255 → res = .Err .WrongLength) ⦄ := by
  obtain ⟨e, he⟩ := hent
  unfold mid.mldsa.KeyPair.sign mid.mldsa.KeyPair.mu
  simp only [he, bind_ok, key_pair_tr P hI, Std.bind_assoc]
  refine WP.spec_bind (tr_of_spec _ (by simp [Slice.length]; omega)) fun t ht => ?_
  refine WP.spec_bind (mu_spec h t ctx msg) fun r0 hr0 => ?_
  obtain ⟨hr1, hr2⟩ := hr0
  by_cases hc : ctx.length ≤ 255
  · have hf := format_some ctx msg hc
    generalize integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ bv ctx.val ++ bv msg.val = M' at hf
    obtain ⟨mu, rfl, hmu⟩ := hr1 M' hf
    have hmu' : bv mu.val = messageRep (skTr (bv kp.secret_key.val)) M' := by
      rw [hmu, ht, Std.Array.val_to_slice, skTr, bv, bv, List.map_take, List.map_drop]
    unfold mid.mldsa.KeyPair.sign_mu mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, Std.Array.to_slice_mut, hfill, bind_ok,
      Std.bind_assoc, uncurry_apply_pair]
    rcases r with _ | err
    · simp only [core.result.Result.map_err, bind_ok, low.ct.secret_slice, utilByteArrayInst_secretKey, hI.sk.as_ref, Array.Insts.CoreConvertAsRefSlice,
        Array.Insts.CoreConvertAsRefSlice.as_ref,
        core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref]
      have hval : (Std.Array.from_slice (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out)
          (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out).to_slice).val = out.val := by
        rw [Std.Array.from_slice_val _ _ (by simp [hout]), Std.Array.val_to_slice,
          Std.Array.from_slice_val _ _ hout]
      refine WP.spec_mono (hsign M' mu _ hf hmu' hval) fun res hres => ?_
      exact ⟨fun _ => hres, fun h' => absurd hc h'⟩
    · simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once, hc]
  · rw [hr2 (format_none ctx msg hc)]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc]

/-- `KeyPair::sign` (the API's) is the mid layer's, its signature wrapped. -/
theorem api_sign_spec {X : Type} {n m s : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (ctx msg : Slice U8) (R : core.result.Result (Std.Array U8 s) error.Error → Prop)
    (hmid : mid.mldsa.KeyPair.sign P.midmldsaParamsInst kp.pair ctx msg ⦃ r => R r ⦄) :
    high.signature.ml_dsa.KeyPair.sign P kp ctx msg ⦃ r => R r ⦄ := by
  unfold high.signature.ml_dsa.KeyPair.sign
  refine WP.spec_bind hmid fun r hr => ?_
  rcases r with sg | err <;> simpa [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using hr

/-- What `KeyPair::sign` returns, for a draw `r` of `rnd = out`: a context
over 255 bytes is `WrongLength`; otherwise a failed draw is `RngFailed`, and a
successful one what signing returns for outcome `o` (`SignedRes`). -/
def Signed {s : Usize} (ctx : Slice U8) (r : core.result.Result Unit getrandom.error.Error)
    (o : Option (List Byte)) (res : core.result.Result (Std.Array U8 s) error.Error) : Prop :=
  (ctx.length ≤ 255 →
    match (generalizing := false) r with
    | .Ok _ => SignedRes o res
    | .Err _ => res = .Err .RngFailed) ∧
  (¬ctx.length ≤ 255 → res = .Err .WrongLength)

/-- Key pair `kp` holds private key `sk` and, in its expanded polynomials,
what `sign_internal` reads of it (`Holds`), as `KeyPair::from_seed` and
`generate` leave it (`Expanded.signs`), and `mldsa::KeyPair::from_secret_key`
a key that passes its checks (`MlDsaLoad`). -/
def Signs {X : Type} {n m s : Usize}
    (kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)) (p : Params)
    (b : Bounds) (skS : List Byte) : Prop :=
  bv kp.pair.secret_key.val = skS ∧ ∃ ex, kp.pair.expanded = some ex ∧ Holds p b skS ex

theorem Expanded.signs {X : Type} {n m s : Usize}
    {kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)} {p : Params}
    {b : Bounds} {ξ pkS skS : List Byte} (h : Expanded kp ξ pkS skS (Holds p b skS)) : Signs kp p b skS :=
  ⟨h.2.1, h.2.2.2.2.2⟩

/-- ML-DSA-87's `KeyPair::sign`, of a key pair that holds private key `sk`
and its expansion (`Signs`), is FIPS 204's hedged
`ML-DSA.Sign(sk, M, ctx)` (Algorithm 2) with `rnd` the 32 bytes the system
random source draws: it refuses a context over 255 bytes, then a failed draw,
and otherwise, for the formatted message `M′`, returns what
`ML-DSA.Sign_internal(sk, M′, rnd)` (Algorithm 7) returns within any bounds
whose signing bound keeps `κ` within 16 bits (`SignMuOutcome`), or `Fault`
when its loops finish within bounds whose signing bound is rind's attempt
limit and each attempt rejects. -/
theorem sign_87 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize)
      (Std.Array U8 4627#usize))
    (hP : Is87 P.midmldsaParamsInst) (hI : IsKeygen P.midmldsaParamsInst) (hS : IsSign P.midmldsaParamsInst 30#usize)
    (kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize)
      (Std.Array U8 4627#usize))
    (b : Bounds) (hsign : b.sign * 7 ≤ 65535) (skS : List Byte) (hkp : Signs kp mlDsa87 b skS)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (ctx msg : Slice U8) (o : Option (List Byte))
    (ho : ∀ M', formatMessage (bv ctx.val) (bv msg.val) = some M' →
      SignMuOutcome mlDsa87 b skS (messageRep (skTr skS) M') (bv out.val) o) :
    high.signature.ml_dsa.KeyPair.sign P kp ctx msg ⦃ res => Signed ctx r o res ⦄ := by
  obtain ⟨hsk, ex, hex, hold⟩ := hkp
  refine api_sign_spec P kp ctx msg _ (mid_sign_spec h hent _ hI (by decide) kp.pair r out hout hfill ctx msg
    (SignedRes o) fun M' mu rnd hM' hmu hrnd => ?_)
  rw [hex]
  refine p_sign_spec _ _ hS _ ex mu rnd o fun sc sg hsc hsg => ?_
  have hskv : bv kp.pair.secret_key.to_slice.val = skS := by rw [Std.Array.val_to_slice, hsk]
  refine WP.spec_mono (sign_mu_87 havx h hmcdt _ hP b hsign _ (by simp [Slice.length]) ex (by rw [hskv]; exact hold)
    mu rnd sc hsc sg hsg o ?_) fun r' hr' => ⟨hr'.1, hr'.2.2⟩
  have hs := ho M' hM'
  rw [← hsk, ← hmu, ← hrnd] at hs
  rw [hskv, ← hsk]
  exact hs

/-- ML-DSA-65's, as `sign_87`. -/
theorem sign_65 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize)
      (Std.Array U8 3309#usize))
    (hP : Is65 P.midmldsaParamsInst) (hI : IsKeygen P.midmldsaParamsInst) (hS : IsSign P.midmldsaParamsInst 22#usize)
    (kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize)
      (Std.Array U8 3309#usize))
    (b : Bounds) (hsign : b.sign * 5 ≤ 65535) (skS : List Byte) (hkp : Signs kp mlDsa65 b skS)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (ctx msg : Slice U8) (o : Option (List Byte))
    (ho : ∀ M', formatMessage (bv ctx.val) (bv msg.val) = some M' →
      SignMuOutcome mlDsa65 b skS (messageRep (skTr skS) M') (bv out.val) o) :
    high.signature.ml_dsa.KeyPair.sign P kp ctx msg ⦃ res => Signed ctx r o res ⦄ := by
  obtain ⟨hsk, ex, hex, hold⟩ := hkp
  refine api_sign_spec P kp ctx msg _ (mid_sign_spec h hent _ hI (by decide) kp.pair r out hout hfill ctx msg
    (SignedRes o) fun M' mu rnd hM' hmu hrnd => ?_)
  rw [hex]
  refine p_sign_spec _ _ hS _ ex mu rnd o fun sc sg hsc hsg => ?_
  have hskv : bv kp.pair.secret_key.to_slice.val = skS := by rw [Std.Array.val_to_slice, hsk]
  refine WP.spec_mono (sign_mu_65 havx h hmcdt _ hP b hsign _ (by simp [Slice.length]) ex (by rw [hskv]; exact hold)
    mu rnd sc hsc sg hsg o ?_) fun r' hr' => ⟨hr'.1, hr'.2.2⟩
  have hs := ho M' hM'
  rw [← hsk, ← hmu, ← hrnd] at hs
  rw [hskv, ← hsk]
  exact hs

/-- ML-DSA-44's, as `sign_87`. -/
theorem sign_44 (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize)
      (Std.Array U8 2420#usize))
    (hP : Is44 P.midmldsaParamsInst) (hI : IsKeygen P.midmldsaParamsInst) (hS : IsSign P.midmldsaParamsInst 16#usize)
    (kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize)
      (Std.Array U8 2420#usize))
    (b : Bounds) (hsign : b.sign * 4 ≤ 65535) (skS : List Byte) (hkp : Signs kp mlDsa44 b skS)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (ctx msg : Slice U8) (o : Option (List Byte))
    (ho : ∀ M', formatMessage (bv ctx.val) (bv msg.val) = some M' →
      SignMuOutcome mlDsa44 b skS (messageRep (skTr skS) M') (bv out.val) o) :
    high.signature.ml_dsa.KeyPair.sign P kp ctx msg ⦃ res => Signed ctx r o res ⦄ := by
  obtain ⟨hsk, ex, hex, hold⟩ := hkp
  refine api_sign_spec P kp ctx msg _ (mid_sign_spec h hent _ hI (by decide) kp.pair r out hout hfill ctx msg
    (SignedRes o) fun M' mu rnd hM' hmu hrnd => ?_)
  rw [hex]
  refine p_sign_spec _ _ hS _ ex mu rnd o fun sc sg hsc hsg => ?_
  have hskv : bv kp.pair.secret_key.to_slice.val = skS := by rw [Std.Array.val_to_slice, hsk]
  refine WP.spec_mono (sign_mu_44 havx h hmcdt _ hP b hsign _ (by simp [Slice.length]) ex (by rw [hskv]; exact hold)
    mu rnd sc hsc sg hsg o ?_) fun r' hr' => ⟨hr'.1, hr'.2.2⟩
  have hs := ho M' hM'
  rw [← hsk, ← hmu, ← hrnd] at hs
  rw [hskv, ← hsk]
  exact hs

/-! ## What signing returns, without termination

The theorems above assume bounds within which every loop finishes. Those below
assume only that `ExpandA` finishes on the key's `ρ`, which `keyGen_expandA`
and `from_secret_key_*_returns` supply, and state the signing loop at rind's
attempt limit (`signAttempts`): whenever `KeyPair::sign` returns a signature,
some `SampleInBall` bound makes `ML-DSA.Sign_internal` return it, and it fails
only as `Signed` does or with `Fault` when each attempt rejects, where
`ML-DSA.Sign_internal` returns `none` at that bound. -/

/-- A signature `P.sign` returns satisfies `Q`, and its only failure is `Fault`,
when `F` holds. -/
def SignOutcome {s : Usize} (Q : List Byte → Prop) (F : Prop) :
    core.result.Result (Std.Array U8 s) error.Error → Prop
  | .Ok sg => Q (bv sg.val)
  | .Err e => e = .Fault ∧ F

/-- `P.sign`, as `p_sign_spec`, whenever it returns: given that
`sign_internal`'s signature satisfies `Q` whenever it returns `Ok`, and that it
fails only with `Fault`, when `F` holds, so does `P.sign`. -/
theorem p_sign_returns {X : Type} {n m s : Usize}
    (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s)) (scr : Usize)
    (hS : IsSign P scr) (sk : Slice U8) (expanded : Slice Coeffs) (mu : Std.Array U8 64#usize)
    (rnd : Std.Array U8 32#usize) (Q : List Byte → Prop) (F : Prop)
    (hsi : ∀ (scratch : Slice Coeffs) (sig : Slice U8), scratch.length = scr.val → sig.length = s.val →
      mid.mldsa.sign_internal P sk expanded mu rnd scratch sig ⦃ r =>
        r.2.2.length = s.val ∧ (r.1 = .Ok () → Q (bv r.2.2.val)) ∧ (r.1 ≠ .Ok () → r.1 = .Err .Fault ∧ F) ⦄div) :
    P.sign () sk (some expanded) mu rnd ⦃ res => SignOutcome Q F res ⦄div := by
  rw [hS.sign]
  simp only [hS.sig.zeroed, bind_ok]
  refine WP.dspec_bind (WP.spec_dspec _ _ _ (polys_new_spec scr)) fun p hp => ?_
  obtain ⟨sc, rfl, hscl⟩ := hp
  simp only [mid.mldsa.Polys.polys, polys_mut_some, hS.sig.as_mut, Array.Insts.CoreConvertAsMutSlice,
    Array.Insts.CoreConvertAsMutSlice.as_mut, bind_ok]
  refine WP.dspec_bind (hsi sc _ hscl (by simp [Slice.length])) fun r hr => ?_
  obtain ⟨r1, r2, sg1⟩ := r
  obtain ⟨hr3, hq, hf⟩ := hr
  simp only at hr3 hq hf
  rcases r1 with u | err
  · simp only [uncurry_apply_pair]
    refine (WP.dspec_ok _).mpr ?_
    rw [SignOutcome, dite_eq_left hr3, Std.Array.from_val]
    exact hq rfl
  · obtain ⟨he, hF⟩ := hf (by simp)
    cases he
    exact (WP.dspec_ok _).mpr ⟨rfl, hF⟩

/-- `KeyPair::sign` (the mid layer's), as `mid_sign_spec`, whenever it
returns: given that `P.sign`'s result of `μ`, from the formatted message `M′`,
satisfies `R M′` whenever it returns, so does this, beside `Signed`'s refusals. -/
theorem mid_sign_returns (h : RunsSha3) (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X Sig : Type} {n m : Usize} (P : mid.mldsa.Params X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (hI : IsKeygen P) (hm : 128 ≤ m.val)
    (kp : mid.mldsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) Sig)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (ctx msg : Slice U8) (R : List Byte → core.result.Result Sig error.Error → Prop)
    (hsign : ∀ M' (mu : Std.Array U8 64#usize) (rnd : Std.Array U8 32#usize),
      formatMessage (bv ctx.val) (bv msg.val) = some M' →
      bv mu.val = messageRep (skTr (bv kp.secret_key.val)) M' → rnd.val = out.val →
      P.sign () kp.secret_key.to_slice kp.expanded mu rnd ⦃ res => R M' res ⦄div) :
    mid.mldsa.KeyPair.sign P kp ctx msg ⦃ res =>
      (ctx.length ≤ 255 →
        match (generalizing := false) r with
        | .Ok _ => ∃ M', formatMessage (bv ctx.val) (bv msg.val) = some M' ∧ R M' res
        | .Err _ => res = .Err .RngFailed) ∧
      (¬ctx.length ≤ 255 → res = .Err .WrongLength) ⦄div := by
  obtain ⟨e, he⟩ := hent
  unfold mid.mldsa.KeyPair.sign mid.mldsa.KeyPair.mu
  simp only [he, bind_ok, key_pair_tr P hI, Std.bind_assoc]
  refine WP.dspec_bind (WP.spec_dspec _ _ _ (tr_of_spec _ (by simp [Slice.length]; omega))) fun t ht => ?_
  refine WP.dspec_bind (WP.spec_dspec _ _ _ (mu_spec h t ctx msg)) fun r0 hr0 => ?_
  obtain ⟨hr1, hr2⟩ := hr0
  by_cases hc : ctx.length ≤ 255
  · have hf := format_some ctx msg hc
    generalize integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ bv ctx.val ++ bv msg.val = M' at hf
    obtain ⟨mu, rfl, hmu⟩ := hr1 M' hf
    have hmu' : bv mu.val = messageRep (skTr (bv kp.secret_key.val)) M' := by
      rw [hmu, ht, Std.Array.val_to_slice, skTr, bv, bv, List.map_take, List.map_drop]
    unfold mid.mldsa.KeyPair.sign_mu mid.rng.SystemRandom.Insts.RindMidRngRandomSource.fill
    simp only [core.result.Result.Insts.CoreOpsTry.branch, lift, Std.Array.to_slice_mut, hfill, bind_ok,
      Std.bind_assoc, uncurry_apply_pair]
    rcases r with u | err
    · simp only [core.result.Result.map_err, bind_ok, low.ct.secret_slice, utilByteArrayInst_secretKey,
        hI.sk.as_ref, Array.Insts.CoreConvertAsRefSlice, Array.Insts.CoreConvertAsRefSlice.as_ref,
        core.mem.manually_drop.ManuallyDrop.Insts.CoreOpsDerefDeref.deref]
      have hval : (Std.Array.from_slice (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out)
          (Std.Array.from_slice (Std.Array.repeat 32#usize 0#u8) out).to_slice).val = out.val := by
        rw [Std.Array.from_slice_val _ _ (by simp [hout]), Std.Array.val_to_slice,
          Std.Array.from_slice_val _ _ hout]
      exact WP.dspec_mono (hsign M' mu _ hf hmu' hval) fun res hres =>
        ⟨fun _ => ⟨M', hf, hres⟩, fun h' => absurd hc h'⟩
    · simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        mid.rng.RandomSourceSystemRandom.fill.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once, hc]
  · rw [hr2 (format_none ctx msg hc)]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hc]

/-- `KeyPair::sign` (the API's) is the mid layer's, its signature wrapped, as
`api_sign_spec`. -/
theorem api_sign_returns {X : Type} {n m s : Usize}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 n) (Std.Array U8 m) (Std.Array U8 s))
    (ctx msg : Slice U8) (R : core.result.Result (Std.Array U8 s) error.Error → Prop)
    (hmid : mid.mldsa.KeyPair.sign P.midmldsaParamsInst kp.pair ctx msg ⦃ r => R r ⦄div) :
    high.signature.ml_dsa.KeyPair.sign P kp ctx msg ⦃ r => R r ⦄div := by
  unfold high.signature.ml_dsa.KeyPair.sign
  refine WP.dspec_bind hmid fun r hr => ?_
  rcases r with sg | err <;> simpa [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] using hr

/-- What `KeyPair::sign` of private key `sk` within bounds `b` returns, for a
draw `r` of `rnd`: `Signed`'s refusals, and otherwise, for the formatted
message `M′`, a signature `ML-DSA.Sign_internal(sk, M′, rnd)` returns at rind's
attempt limit within some `SampleInBall` bound, or `Fault` when each attempt
rejects. -/
def SignReturns {s : Usize} (ctx msg : Slice U8) (r : core.result.Result Unit getrandom.error.Error)
    (p : Params) (b : Bounds) (skS rnd : List Byte) (res : core.result.Result (Std.Array U8 s) error.Error) :
    Prop :=
  (ctx.length ≤ 255 →
    match (generalizing := false) r with
    | .Ok _ => ∃ M', formatMessage (bv ctx.val) (bv msg.val) = some M' ∧ SignOutcome
      (fun σ => ∃ ball, signInternal p { b with ball := ball, sign := signAttempts p } skS M' rnd = some σ)
      (∃ ball, signMuRejects p { b with ball := ball, sign := signAttempts p } skS
        (messageRep (skTr skS) M') rnd) res
    | .Err _ => res = .Err .RngFailed) ∧
  (¬ctx.length ≤ 255 → res = .Err .WrongLength)

/-- ML-DSA-87's `KeyPair::sign`, of a key pair that holds private key `sk`
and its expansion (`Signs`) within bounds `b` whose `ExpandA` finishes on `sk`'s
`ρ`, whenever it returns (`SignReturns`): it refuses a context over 255 bytes,
then a failed draw of `rnd`, and otherwise returns a signature
`ML-DSA.Sign_internal(sk, M′, rnd)` (Algorithm 7) of the formatted message `M′`
returns at rind's attempt limit within some `SampleInBall` bound, or `Fault`
when each attempt rejects, where `ML-DSA.Sign_internal` returns `none`. It
never fails otherwise; when a `SampleInBall` never finishes, it runs forever. -/
theorem sign_87_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize)
      (Std.Array U8 4627#usize))
    (hP : Is87 P.midmldsaParamsInst) (hI : IsKeygen P.midmldsaParamsInst) (hS : IsSign P.midmldsaParamsInst 30#usize)
    (kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 2592#usize) (Std.Array U8 4896#usize)
      (Std.Array U8 4627#usize))
    (b : Bounds) (skS : List Byte) (hkp : Signs kp mlDsa87 b skS)
    (hA : ∃ Ahat, expandA mlDsa87 b (skS.take 32) = some Ahat)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (ctx msg : Slice U8) :
    high.signature.ml_dsa.KeyPair.sign P kp ctx msg ⦃ res =>
      SignReturns ctx msg r mlDsa87 b skS (bv out.val) res ⦄div := by
  obtain ⟨hsk, ex, hex, hold⟩ := hkp
  refine api_sign_returns P kp ctx msg _ (mid_sign_returns h hent _ hI (by decide) kp.pair r out
    hout hfill ctx msg (fun M' res => SignOutcome
      (fun σ => ∃ ball, signInternal mlDsa87 { b with ball := ball, sign := signAttempts mlDsa87 } skS M'
        (bv out.val) = some σ)
      (∃ ball, signMuRejects mlDsa87 { b with ball := ball, sign := signAttempts mlDsa87 } skS
        (messageRep (skTr skS) M') (bv out.val)) res) fun M' mu rnd hM' hmu hrnd => ?_)
  rw [hex]
  have hskv : bv kp.pair.secret_key.to_slice.val = skS := by rw [Std.Array.val_to_slice, hsk]
  refine p_sign_returns _ _ hS _ ex mu rnd _ _ fun sc sg hsc hsg => WP.dspec_mono
    (sign_mu_87_returns havx h hmcdt _ hP b _ (by simp [Slice.length]) ex (by rw [hskv]; exact hold)
      (by rw [hskv]; exact hA) mu rnd sc hsc sg hsg) fun r' hr' => ⟨hr'.2.1, fun hok => ?_, fun hne => ?_⟩
  · obtain ⟨ball, hs⟩ := hr'.2.2.1 hok
    refine ⟨ball, ?_⟩
    rw [signInternal, ← hsk, ← hmu, ← hrnd]
    rw [hskv, ← hsk] at hs
    exact hs
  · obtain ⟨hf, ball, hrej⟩ := hr'.2.2.2 hne
    refine ⟨hf, ball, ?_⟩
    rw [← hsk, ← hmu, ← hrnd]
    rw [hskv, ← hsk] at hrej
    exact hrej

/-- ML-DSA-65's, as `sign_87_returns`. -/
theorem sign_65_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize)
      (Std.Array U8 3309#usize))
    (hP : Is65 P.midmldsaParamsInst) (hI : IsKeygen P.midmldsaParamsInst) (hS : IsSign P.midmldsaParamsInst 22#usize)
    (kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 1952#usize) (Std.Array U8 4032#usize)
      (Std.Array U8 3309#usize))
    (b : Bounds) (skS : List Byte) (hkp : Signs kp mlDsa65 b skS)
    (hA : ∃ Ahat, expandA mlDsa65 b (skS.take 32) = some Ahat)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (ctx msg : Slice U8) :
    high.signature.ml_dsa.KeyPair.sign P kp ctx msg ⦃ res =>
      SignReturns ctx msg r mlDsa65 b skS (bv out.val) res ⦄div := by
  obtain ⟨hsk, ex, hex, hold⟩ := hkp
  refine api_sign_returns P kp ctx msg _ (mid_sign_returns h hent _ hI (by decide) kp.pair r out
    hout hfill ctx msg (fun M' res => SignOutcome
      (fun σ => ∃ ball, signInternal mlDsa65 { b with ball := ball, sign := signAttempts mlDsa65 } skS M'
        (bv out.val) = some σ)
      (∃ ball, signMuRejects mlDsa65 { b with ball := ball, sign := signAttempts mlDsa65 } skS
        (messageRep (skTr skS) M') (bv out.val)) res) fun M' mu rnd hM' hmu hrnd => ?_)
  rw [hex]
  have hskv : bv kp.pair.secret_key.to_slice.val = skS := by rw [Std.Array.val_to_slice, hsk]
  refine p_sign_returns _ _ hS _ ex mu rnd _ _ fun sc sg hsc hsg => WP.dspec_mono
    (sign_mu_65_returns havx h hmcdt _ hP b _ (by simp [Slice.length]) ex (by rw [hskv]; exact hold)
      (by rw [hskv]; exact hA) mu rnd sc hsc sg hsg) fun r' hr' => ⟨hr'.2.1, fun hok => ?_, fun hne => ?_⟩
  · obtain ⟨ball, hs⟩ := hr'.2.2.1 hok
    refine ⟨ball, ?_⟩
    rw [signInternal, ← hsk, ← hmu, ← hrnd]
    rw [hskv, ← hsk] at hs
    exact hs
  · obtain ⟨hf, ball, hrej⟩ := hr'.2.2.2 hne
    refine ⟨hf, ball, ?_⟩
    rw [← hsk, ← hmu, ← hrnd]
    rw [hskv, ← hsk] at hrej
    exact hrej

/-- ML-DSA-44's, as `sign_87_returns`. -/
theorem sign_44_returns (havx : MlDsaRoutines.HasAvx2) (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e) {X : Type}
    (P : high.signature.ml_dsa.ParameterSet X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize)
      (Std.Array U8 2420#usize))
    (hP : Is44 P.midmldsaParamsInst) (hI : IsKeygen P.midmldsaParamsInst) (hS : IsSign P.midmldsaParamsInst 16#usize)
    (kp : high.signature.ml_dsa.KeyPair X (Std.Array U8 1312#usize) (Std.Array U8 2560#usize)
      (Std.Array U8 2420#usize))
    (b : Bounds) (skS : List Byte) (hkp : Signs kp mlDsa44 b skS)
    (hA : ∃ Ahat, expandA mlDsa44 b (skS.take 32) = some Ahat)
    (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8) (hout : out.length = 32)
    (hfill : getrandom.fill (Std.Array.repeat 32#usize 0#u8).to_slice = ok (r, out))
    (ctx msg : Slice U8) :
    high.signature.ml_dsa.KeyPair.sign P kp ctx msg ⦃ res =>
      SignReturns ctx msg r mlDsa44 b skS (bv out.val) res ⦄div := by
  obtain ⟨hsk, ex, hex, hold⟩ := hkp
  refine api_sign_returns P kp ctx msg _ (mid_sign_returns h hent _ hI (by decide) kp.pair r out
    hout hfill ctx msg (fun M' res => SignOutcome
      (fun σ => ∃ ball, signInternal mlDsa44 { b with ball := ball, sign := signAttempts mlDsa44 } skS M'
        (bv out.val) = some σ)
      (∃ ball, signMuRejects mlDsa44 { b with ball := ball, sign := signAttempts mlDsa44 } skS
        (messageRep (skTr skS) M') (bv out.val)) res) fun M' mu rnd hM' hmu hrnd => ?_)
  rw [hex]
  have hskv : bv kp.pair.secret_key.to_slice.val = skS := by rw [Std.Array.val_to_slice, hsk]
  refine p_sign_returns _ _ hS _ ex mu rnd _ _ fun sc sg hsc hsg => WP.dspec_mono
    (sign_mu_44_returns havx h hmcdt _ hP b _ (by simp [Slice.length]) ex (by rw [hskv]; exact hold)
      (by rw [hskv]; exact hA) mu rnd sc hsc sg hsg) fun r' hr' => ⟨hr'.2.1, fun hok => ?_, fun hne => ?_⟩
  · obtain ⟨ball, hs⟩ := hr'.2.2.1 hok
    refine ⟨ball, ?_⟩
    rw [signInternal, ← hsk, ← hmu, ← hrnd]
    rw [hskv, ← hsk] at hs
    exact hs
  · obtain ⟨hf, ball, hrej⟩ := hr'.2.2.2 hne
    refine ⟨hf, ball, ?_⟩
    rw [← hsk, ← hmu, ← hrnd]
    rw [hskv, ← hsk] at hrej
    exact hrej

end MlDsaSignApi

end rind.x86_64
