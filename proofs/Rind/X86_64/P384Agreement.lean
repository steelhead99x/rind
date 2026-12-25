module
public import Rind.X86_64.P384Keygen
public import Rind.X86_64.Dispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-! The agreement API for P-384, over the curve proof and the shared dispatch model. -/

set_option exponentiation.threshold 400

namespace rind.x86_64

/-- P-384 ECDH's outcome, for scalar `k` and the peer's encoded key: refused
unless it is an X9.62 uncompressed point on the curve, with coordinates below
`p384`, and otherwise the x-coordinate of `k` times that point, or a fault
unless that is a finite point on the curve. -/
def p384Agreement (k : Nat) (peer : List U8) (r : core.result.Result high.agreement.Secret error.Error) :
    Prop :=
  match peer.head? with
  | none => r = .Err (.KeyRejected .WrongLength)
  | some b0 =>
    if b0 = 4#u8 then
      if peer.length = 97 then
        if p384OnCurve (some (p384Coords peer)) then
          match p384Pow (some (p384Coords peer)) k with
          | some (x, y) =>
            if p384OnCurve (some (x, y)) then ∃ s, r = .Ok (.P384 s) ∧ beNat s.val = x
            else r = .Err .Fault
          | none => r = .Err .Fault
        else r = .Err (.KeyRejected .NotOnCurve)
      else r = .Err (.KeyRejected .WrongLength)
    else r = .Err (.KeyRejected .Compressed)

/-- `key` is a P-384 key whose scalar is `d`, holding its public key: X9.62's
uncompressed encoding of `d` times the generator. -/
def p384Key (d : Nat) (key : high.agreement.PrivateKey) : Prop :=
  ∃ k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey, key.«private» = .P384 k ∧
    wordsNat k.key.scalar.val = d ∧
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref key.«public» ⦃ b =>
      p384PublicKey d b.val ⦄

/-- P-384 key generation's outcome, given what the system source's first draw
returns: refused if it failed, and otherwise a `p384Key` whose scalar is the first draw, read big-endian,
if that is in [1, n). If not, up to 63 redraws follow, whose bytes the
model of the source does not give, so this claims only that any key is a
`p384Key` of a scalar in [1, n). -/
def p384Keygen (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (key : core.result.Result high.agreement.PrivateKey error.Error) : Prop :=
  match r with
  | .Err _ => key = .Err .RngFailed
  | .Ok _ =>
    if 0 < beNat out.val ∧ beNat out.val < n384 then
      ∃ key', key = .Ok key' ∧ p384Key (beNat out.val) key'
    else key = .Err .RngFailed ∨ ∃ d key', (0 < d ∧ d < n384) ∧ key = .Ok key' ∧ p384Key d key'

namespace P384

theorem encode_public_spec (h : Runs) (hvg : RunsP384) (k : mid.p384.PrivateKey) (algorithm : high.agreement.Algorithm)
    (x y : Nat) (hk : wordsNat k.scalar.val < n384) (hq : p384Pow p384G (wordsNat k.scalar.val) = some (x, y))
    (hc : p384OnCurve (some (x, y))) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
        b.length = 97 ∧ b.val.head? = some 4#u8 ∧ p384Coords b.val = (x, y) ⦄ ⦄ := by
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public high.agreement.PublicKey.from_encoding
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref low.generic.zeroise.ZeroableRef.new
  step with public_key_uncompressed_spec h hvg k x y hk hq hc as ⟨a, ha4, hac⟩
  step as ⟨sl, hsl⟩
  subst hsl
  have hlen : a.to_slice.len.val = 97 := by simp
  step as ⟨s, back, hs, hsl, hback⟩
  step as ⟨x', hx⟩
  step as ⟨b, hb, hbl⟩
  have ha97 : (a.val).length = 97 := a.property
  have hz : (Array.repeat 133#usize 0#u8).val.length = 133 := (Array.repeat 133#usize 0#u8).property
  have hbv : b.val = a.val := by
    have := take_setSlice! (Array.repeat 133#usize 0#u8).val a.val 0 (by omega)
    rw [hb, Array.val_to_slice, hback, hx, Array.val_to_slice, hlen, List.slice]
    simp only [ha97, Nat.zero_add, List.take_zero, List.nil_append] at this
    simp only [List.drop_zero, Nat.sub_zero, this]
  refine ⟨by rw [hbl, hlen], ?_, ?_⟩
  · rw [hbv]; exact ha4
  · rw [hbv]; exact hac

/-- An encoded public key, as `encode_public_spec` states it, is `p384PublicKey`'s. -/
theorem public_key_of_coords (d x y : Nat) (hq : p384Pow p384G d = some (x, y))
    (pk : high.agreement.PublicKey)
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      b.length = 97 ∧ b.val.head? = some 4#u8 ∧ p384Coords b.val = (x, y) ⦄) :
    high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      p384PublicKey d b.val ⦄ :=
  WP.spec_mono hpk fun b ⟨hl, h4, hxy⟩ => ⟨hl, h4, by rw [hq, hxy]⟩

/-- The public key `encode_public` computes for a scalar in [1, n). -/
theorem encode_public_key_spec (h : Runs) (hvg : RunsP384) (k : mid.p384.PrivateKey) (algorithm : high.agreement.Algorithm)
    (hk0 : 0 < wordsNat k.scalar.val) (hk : wordsNat k.scalar.val < n384) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public k algorithm ⦃ pk =>
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
        p384PublicKey (wordsNat k.scalar.val) b.val ⦄ ⦄ := by
  obtain ⟨x, y, hq, hc⟩ := p384_g_mult _ hk0 hk
  exact WP.spec_mono (encode_public_spec h hvg k algorithm x y hk hq hc)
    fun pk hpk => public_key_of_coords _ x y hq pk hpk

/-- A key and its public key, as `Keyed::private_key` keeps them, is a `p384Key`. -/
theorem private_key_spec (k : mid.p384.PrivateKey) (pk : high.agreement.PublicKey)
    (hpk : high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b =>
      p384PublicKey (wordsNat k.scalar.val) b.val ⦄) :
    high.agreement.Keyed.private_key high.curve.P384.Insts.RindHighAgreementAgreePrivateKey k pk ⦃ key =>
      p384Key (wordsNat k.scalar.val) key ⦄ := by
  simp only [high.agreement.Keyed.private_key,
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.wrap, bind_ok, WP.spec_ok]
  exact ⟨{ key := k, ops := () }, rfl, rfl, hpk⟩

theorem load_scalar_spec (h : Runs) (hvg : RunsP384) (algorithm : high.agreement.Algorithm) (b : Slice U8) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.load algorithm (.Scalar b) ⦃ r =>
      if b.length = 48 then
        if 0 < beNat b.val ∧ beNat b.val < n384 then
          ∃ k pk, r = .Ok (k, pk) ∧ wordsNat k.scalar.val = beNat b.val ∧
            high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk ⦃ b' =>
              p384PublicKey (beNat b.val) b'.val ⦄
        else r = .Err (.KeyRejected .ScalarOutOfRange)
      else r = .Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.load
  step as ⟨_⟩
  by_cases hl : b.length = 48
  · have hlen : Slice.len b = mid.p384.Scalar.BYTES := by
      apply UScalar.eq_of_val_eq
      simpa [Slice.len, Slice.length, mid.p384.Scalar.BYTES] using hl
    simp only [hlen, ↓reduceIte, hl]
    step with from_bytes_spec b as ⟨r, hr⟩
    split_ifs at hr ⊢ with hrange
    · obtain ⟨k, rfl, hk⟩ := hr
      step with core.result.Result.Insts.CoreOpsTry.branch_Ok.spec as ⟨cf, hcf⟩
      subst hcf
      simp only
      step with encode_public_key_spec h hvg k algorithm (hk ▸ hrange.1) (hk ▸ hrange.2) as ⟨pk, hpk⟩
      exact ⟨k, pk, rfl, hk, hk ▸ hpk⟩
    · subst hr
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · have hlen : ¬ Slice.len b = mid.p384.Scalar.BYTES := by
      intro h'
      exact hl (by simpa [Slice.len, Slice.length, mid.p384.Scalar.BYTES] using congrArg UScalar.val h')
    simp [hlen, hl, error.Error.Insts.CoreConvertFromKeyFormatError.from]

end P384

open P384

/-! ## The agreement API, `high::agreement`, through the modelled dispatch -/

/-- P-384 key generation: `p384Keygen`. `drawKey_first` is what the loop does
for any source: a key of the first of up to 64 draws in [1, n), unless a draw
fails before one is. -/
theorem p384_generate (h : Runs) (hvg : RunsP384) (r : core.result.Result Unit getrandom.error.Error) (out : Slice U8)
    (hfill : getrandom.fill (Array.repeat 48#usize 0#u8).to_slice = ok (r, out)) :
    high.agreement.PrivateKey.generate high.agreement.ECDH_P384 ⦃ key => p384Keygen r out key ⦄ := by
  have hl : out.length = 48 := by simpa [Slice.length] using getrandom.fill_length hfill
  have hout : ((Array.repeat 48#usize 0#u8).from_slice out).val = out.val := by
    simp only [Slice.length] at hl
    simp [Array.from_slice, hl]
  have wrap (k : mid.p384.PrivateKey) (d : Nat) (hk : wordsNat k.scalar.val = d) (hd : 0 < d ∧ d < n384) :
      (do
        let pk ← high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.encode_public k high.agreement.ECDH_P384
        let key ← high.agreement.Keyed.private_key high.curve.P384.Insts.RindHighAgreementAgreePrivateKey k pk
        ok (core.result.Result.Ok key : core.result.Result high.agreement.PrivateKey error.Error)) ⦃ key => ∃ key', key = .Ok key' ∧ p384Key d key' ⦄ := by
    subst hk
    step with P384.encode_public_key_spec h hvg k _ hd.1 hd.2 as ⟨pk, hpk⟩
    step with P384.private_key_spec k pk hpk as ⟨key, hkey⟩
    exact ⟨_, rfl, hkey⟩
  unfold high.agreement.PrivateKey.generate high.agreement.ECDH_P384 high.agreement.Algorithm.generate
    high.agreement.Keyed.generate
  simp only [high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.random]
  step with P384.new_random_spec h hfill as ⟨key, hkey⟩
  simp only [SystemKey, P384.ValidDraw, P384.OfDraw, hout] at hkey
  simp only [p384Keygen]
  rcases r with _ | e
  · simp only at hkey ⊢
    rcases hkey with ⟨hv, k, rfl, hk⟩ | ⟨hv, rfl | ⟨b, k, hb, rfl, hk⟩⟩
    · simp only [hv, and_self, ↓reduceIte]
      exact wrap k _ hk hv
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      apply WP.spec_mono (wrap k _ hk hb)
      rintro key ⟨key', rfl, hkey'⟩
      exact .inr ⟨_, key', hb, rfl, hkey'⟩
  · subst hkey
    simp

/-- A P-384 key loaded from its scalar is refused unless it is 48 bytes and,
read big-endian, in [1, n), and otherwise is that scalar, as
`p384_generate`'s is a draw's. -/
theorem p384_from_scalar (h : Runs) (hvg : RunsP384) (b : Slice U8) :
    high.agreement.PrivateKey.from_scalar high.agreement.ECDH_P384 b ⦃ key =>
      if b.length = 48 then
        if 0 < beNat b.val ∧ beNat b.val < n384 then
          ∃ key', key = .Ok key' ∧ p384Key (beNat b.val) key'
        else key = core.result.Result.Err (.KeyRejected .ScalarOutOfRange)
      else key = core.result.Result.Err (.KeyRejected .WrongLength) ⦄ := by
  unfold high.agreement.PrivateKey.from_scalar high.agreement.ECDH_P384 high.agreement.Algorithm.load
    high.agreement.Keyed.load
  step with load_scalar_spec h hvg _ b as ⟨r, hr⟩
  split_ifs at hr ⊢
  · obtain ⟨k, pk, rfl, hk, hpk⟩ := hr
    simp only
    step with private_key_spec k pk (hk ▸ hpk) as ⟨key', hkey'⟩
    exact ⟨key', rfl, hk ▸ hkey'⟩
  · subst hr
    simp
  · subst hr
    simp

/-- A P-384 key's public key: X9.62's uncompressed encoding of its scalar
times the generator, which `p384_generate` and `p384_from_scalar` show every
key holds. -/
theorem p384_public_key (key : high.agreement.PrivateKey) (d : Nat) (hkey : p384Key d key) :
    (do
      let pk ← high.agreement.PrivateKey.public_key key
      high.agreement.PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref pk) ⦃ b =>
      p384PublicKey d b.val ⦄ := by
  obtain ⟨_, _, _, hpk⟩ := hkey
  simpa [high.agreement.PrivateKey.public_key] using hpk

namespace P384

theorem agree_spec (h : Runs) (k : mid.p384.PrivateKey) (peer : Slice U8) :
    high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.agree k peer ⦃ r =>
      p384Agreement (wordsNat k.scalar.val) peer.val r ⦄ := by
  unfold high.curve.P384.Insts.RindHighAgreementAgreePrivateKey.agree p384Agreement
  step with public_from_x962_spec h peer as ⟨r, hr⟩
  simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  rcases hb : peer.val.head? with _ | b0
  · simp only [hb] at hr
    subst hr
    simp
  · simp only [hb] at hr ⊢
    by_cases h4 : b0 = 4#u8 <;> simp only [h4, ↓reduceIte] at hr ⊢
    · by_cases hl : peer.length = 97 <;> simp only [hl, ↓reduceIte] at hr ⊢
      · by_cases hon : p384OnCurve (some (p384Coords peer.val)) <;> simp only [hon, ↓reduceIte] at hr ⊢
        · obtain ⟨pk, rfl, hpk⟩ := hr
          simp only
          step with diffie_hellman_spec h k pk _ hon hpk as ⟨r1, hr1⟩
          rcases hq : p384Pow (some (p384Coords peer.val)) (wordsNat k.scalar.val) with _ | ⟨x, y⟩ <;>
            simp only [hq] at hr1 ⊢
          · subst hr1; simp
          · by_cases hc : p384OnCurve (some (x, y)) <;> simp only [hc, ↓reduceIte] at hr1 ⊢
            · obtain ⟨s, rfl, hs⟩ := hr1
              simp [hs]
            · subst hr1; simp
        · subst hr; simp
      · subst hr; simp
    · subst hr; simp

end P384

open P384 in
/-- P-384 ECDH with a key whose scalar is `k`'s: `p384Agreement`. -/
theorem p384_agree (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    (peer : Slice U8) :
    high.agreement.PrivateKey.agree key peer ⦃ r =>
      p384Agreement (wordsNat k.key.scalar.val) peer.val r ⦄ := by
  unfold high.agreement.PrivateKey.agree high.agreement.Keyed.agree
  rw [hk]
  step with agree_spec h k.key peer as ⟨r, hr⟩
  rcases r with s | e <;> simpa using hr

/-- The shared secret's bytes are the ones `p384_agree` states. -/
theorem p384_shared_secret (s : mid.p384.SharedSecret) :
    high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref (.P384 s) ⦃ b =>
      b.val = s.val ⦄ := by
  simp [high.agreement.SharedSecret.Insts.CoreConvertAsRefSliceU8.as_ref, Array.val_to_slice]

end rind.x86_64
