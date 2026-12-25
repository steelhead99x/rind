module
public import Rind.X86_64.RsaPipeline
public import Rind.X86_64.RsaOaepLoad
public import Rind.Yields
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa

/-!
# What RSA key generation returns

The translated search draws candidates, tests them, and retries until two
primes are far enough apart and give a private exponent. Nothing bounds its
retries, so each theorem is about a key it returns: `Yields` allows it to
diverge. The primality test is opaque, and no theorem assumes anything of it:
a returned key passes the checks whichever candidates it accepts. The
coefficient words from `mod_inverse` are arbitrary too, as
`Rsa/AssemblyExternal` models.

The API wrappers are quoted in `RsaDispatch` and `RsaOaepLoad`.
-/

namespace rind.x86_64
open rind.x86_64.rsa rsaGen

namespace rsaGen

private theorem prime_bits_spec (s : Size) : s.prime_bits ⦃ b => b.val = 64 * s.words.val ⦄ := by
  cases s <;> simp [mid.rsa_key_size.RsaKeySize.prime_bits, Size.words]

/-- Runs `?` on a known `Result`. -/
local macro "tries" : tactic => `(tactic| simp only [uncurry_apply_pair,
  core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok, core.convert.FromSame.from,
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])

/-- Marking the candidate's words secret leaves the candidate. -/
private theorem as_mut_words_spec (p : PrimeInt) (hp : p.used.val ≤ 64) :
    low.posint.PosInt.as_mut_words p ⦃ s back => back s = p ⦄ := by
  unfold low.posint.PosInt.as_mut_words
  step with Array.index_mut_SliceIndexRangeToUsizeSlice p.words { «end» := p.used } hp as ⟨s, back, hs, hl, hback⟩
  have h : back s = p.words := by
    apply Std.Array.ext
    have hw : p.words.val.length = 64 := p.words.property
    rw [hback, hs]
    simp [List.setSlice!, List.slice, hw, Nat.min_eq_left hp]
    rw [List.take_take, Nat.min_self, List.take_append_drop]
  rw [h]

private theorem random_prime_one_yields {T U : Type} (c : mid.rng.RandomSource T) (k : mid.rng.RandomSource U)
    (s : Size) (rc : T) (rk : U) :
    Yields (mid.rsa_priv.generate.random_prime_one c k s rc rk) fun r => ∀ p, r.1 = .Ok (some p) → Candidate s p := by
  have hs := s.bounds.2
  unfold mid.rsa_priv.generate.random_prime_one
  refine .bind (.of_spec (prime_bits_spec s)) fun bits hbits => ?_
  refine .bind (.of_spec (Usize.div_spec bits (y := 8#usize) (by decide))) fun bytes hbytes => ?_
  have hb : bytes.val = 8 * s.words.val := by simp at hbytes; omega
  refine .bind (.any _) fun ⟨_, back⟩ _ => ?_
  refine .bind (.any _) fun ⟨r, rc, s1⟩ _ => ?_
  rcases r with _ | e
  swap
  · tries
    exact .ok (by simp)
  tries
  refine .bind (.of_spec (Array.index_mut_SliceIndexRangeToUsizeSlice (back s1) { «end» := bytes }
    (by scalar_tac))) fun ⟨b, _⟩ ⟨_, hl, _⟩ => ?_
  refine .bind (.of_spec (candidate_spec s b (hl.trans hb))) fun ⟨r, _⟩ ⟨p, hr, hp⟩ => ?_
  subst hr
  tries
  refine .bind (.of_spec (as_mut_words_spec p (by rw [hp.1]; exact hs))) fun ⟨w, back'⟩ hw => ?_
  simp only [uncurry_apply_pair, WP.uncurry'_pair, low.ct.secret_slice, bind_ok] at hw ⊢
  rw [hw]
  refine .bind (.any _) fun ⟨r, rk⟩ _ => ?_
  rcases r with t | e
  · tries
    cases t
    · exact .ok (by simp)
    · exact .ok (by simpa using hp)
  · tries
    exact .ok (by simp)

/-- An accepted candidate is full-width and odd. -/
private theorem random_prime_yields {T U : Type} (c : mid.rng.RandomSource T) (k : mid.rng.RandomSource U)
    (s : Size) (rc : T) (rk : U) :
    Yields (mid.rsa_priv.generate.random_prime c k s rc rk) fun r => ∀ p, r.1 = .Ok p → Candidate s p := by
  unfold mid.rsa_priv.generate.random_prime mid.rsa_priv.generate.random_prime_loop
  apply yields_loop
  rintro ⟨rk, rc⟩
  simp only [mid.rsa_priv.generate.random_prime_loop.body]
  refine .bind (random_prime_one_yields c k s rc rk) fun ⟨r, rc, rk⟩ hr => ?_
  rcases r with (_ | p) | e
  · exact .ok (by simp)
  · refine .ok ?_
    rintro y hy
    cases hy
    exact fun q hq => hr q (by cases hq; rfl)
  · refine .ok ?_
    rintro y hy
    cases hy
    simp

/-- Both primes of an accepted pair are. -/
private theorem pair_yields {T U : Type} (c : mid.rng.RandomSource T) (k : mid.rng.RandomSource U)
    (s : Size) (p d : PrimeInt) (hp : Candidate s p) (rc : T) (rk : U) :
    Yields (mid.rsa_priv.generate.pair c k p s d rc rk) fun r =>
      ∀ a b, r.1 = .Ok (a, b) → Candidate s a ∧ Candidate s b := by
  unfold mid.rsa_priv.generate.pair mid.rsa_priv.generate.pair_loop
  apply yields_loop
  rintro ⟨rc, rk⟩
  simp only [mid.rsa_priv.generate.pair_loop.body]
  refine .bind (random_prime_yields c k s rc rk) fun ⟨r, rc, rk⟩ hr => ?_
  rcases r with q | e
  swap
  · tries
    refine .ok ?_
    rintro y hy
    cases hy
    simp
  have hq := hr q rfl
  tries
  refine .bind (.any _) fun _ _ => .bind (.any _) fun _ _ => ?_
  split
  · refine .ok ?_
    rintro y hy
    cases hy
    simp
  refine .bind (.of_spec (prime_bits_spec s)) fun bits hbits => ?_
  refine .bind (.of_spec (Usize.div_spec bits (y := 64#usize) (by decide))) fun words hwords => ?_
  have hw : words = s.words := UScalar.eq_of_val_eq (by simp at hwords; omega)
  subst hw
  refine .bind (.of_spec (ordered_spec s p q hp hq)) fun r ⟨hi, lo, hr, ha, hb⟩ => ?_
  subst hr
  tries
  refine .bind (.any _) fun _ _ => .bind (.any _) fun _ _ => .bind (.any _) fun _ _ => ?_
  split
  · refine .ok ?_
    rintro y hy
    cases hy
    rintro a b h
    cases h
    exact ⟨ha, hb⟩
  · exact .ok (by simp)

/-- The search returns only checked keys. -/
private theorem generate_key_yields {T U : Type} (c : mid.rng.RandomSource T) (k : mid.rng.RandomSource U)
    (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild) (s : Size) (rc : T) (rk : U) :
    Yields (mid.rsa_priv.generate.generate_key c k s rc rk) fun r => ∀ key, r.1 = .Ok key → Returned s key := by
  unfold mid.rsa_priv.generate.generate_key
  refine .bind (.of_spec (prime_bits_spec s)) fun bits hbits => ?_
  refine .bind (.of_spec (Usize.div_spec bits (y := 64#usize) (by decide))) fun words hwords => ?_
  have hw : words = s.words := UScalar.eq_of_val_eq (by simp at hwords; omega)
  subst hw
  refine .bind (.any _) fun _ _ => .bind (.any _) fun _ _ => .bind (.any _) fun _ _ => .bind (.any _) fun _ _ =>
    .bind (.any _) fun _ _ => .bind (.any _) fun _ _ => .bind (.any _) fun r _ => ?_
  rcases r with d | e
  swap
  · tries
    exact .ok (by simp)
  tries
  unfold mid.rsa_priv.generate.generate_key_loop
  apply yields_loop
  rintro ⟨rc, rk⟩
  simp only [mid.rsa_priv.generate.generate_key_loop.body]
  refine .bind (random_prime_yields _ _ s rc rk) fun ⟨r, rc, rk⟩ hr => ?_
  rcases r with p | e
  swap
  · tries
    refine .ok ?_
    rintro y hy
    cases hy
    simp
  tries
  refine .bind (pair_yields _ _ s p d (hr p rfl) rc rk) fun ⟨r, rc, rk⟩ hr => ?_
  rcases r with ⟨p, q⟩ | e
  swap
  · tries
    refine .ok ?_
    rintro y hy
    cases hy
    simp
  obtain ⟨hp, hq⟩ := hr p q rfl
  tries
  refine .bind (.of_spec (finish_spec h held hi hl s p q hp hq)) fun r hr => ?_
  rcases r with (_ | key) | e
  · tries
    exact .ok (by simp)
  · tries
    refine .ok ?_
    rintro y hy
    cases hy
    rintro key h
    cases h
    exact hr
  · tries
    refine .ok ?_
    rintro y hy
    cases hy
    simp

end rsaGen

/-- Every key `SigningKey::generate` returns is a checked one of the requested width. -/
theorem rsa_generate_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild) (s : Size) :
    Yields (high.rsa.SigningKey.generate s) fun r => ∀ key, r = .Ok key → Returned s key := by
  unfold high.rsa.SigningKey.generate mid.rsa_priv.RsaPrivateKey.generate
  refine .bind (.any _) fun _ _ => ?_
  refine .bind (generate_key_yields _ _ h held hi hl s () ()) fun ⟨r, _, _⟩ hr => ?_
  rcases r with key | e
  · simp only [core.result.Result.map, uncurry_apply_pair, bind_ok, high.rsa.SigningKey.constructor,
      P.Insts.CoreOpsFunctionFnOnceTupleRsaPrivateKeySigningKey.call_once]
    refine .ok ?_
    rintro key h
    cases h
    exact hr key rfl
  · simp only [core.result.Result.map, uncurry_apply_pair]
    exact .ok (by simp)

/-- `KeyPair::generate`. -/
def high.signature.rsa.KeyPair.generate (s : mid.rsa_key_size.RsaKeySize) :
    Result (core.result.Result high.signature.rsa.KeyPair error.Error) := do
  let r ← high.rsa.SigningKey.generate s
  match r with
  | .Ok key => high.signature.rsa.KeyPair.new key
  | .Err e => ok (.Err e)

/-- `DecryptingKey::generate`. -/
def high.oaep.DecryptingKey.generate (a : high.oaep.OaepAlgorithm) (s : mid.rsa_key_size.RsaKeySize) :=
  high.oaep.DecryptingKey.load a (high.signature.rsa.KeyPair.generate s)

/-- Every key pair `KeyPair::generate` returns is of a checked key. -/
theorem rsa_key_pair_generate_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild) (s : Size) :
    Yields (high.signature.rsa.KeyPair.generate s) fun r => ∀ kp, r = .Ok kp → GeneratedPair s kp := by
  unfold high.signature.rsa.KeyPair.generate
  refine .bind (rsa_generate_spec h held hi hl s) fun r hr => ?_
  rcases r with key | err
  · refine .of_spec ?_
    unfold high.signature.rsa.KeyPair.new high.rsa.SigningKey.public_key mid.rsa_priv.RsaPrivateKey.public_key
    step with new_public_spec h
    step with rsa_public_key_clone_spec key.public as ⟨pk, hpk⟩
    subst pk
    simp only [high.signature.rsa.PublicKey.from_key, bind_ok, WP.spec_ok]
    rintro kp h
    cases h
    exact hr key rfl
  · exact .ok (by simp)

/-- Every key `DecryptingKey::generate` returns is a checked one bound to its algorithm. -/
theorem rsa_oaep_generate_spec (h : Runs) (held : low.entry.Entry.assert_held = ok ()) (hi : IfmaCheckReturns)
    (hl : ∀ o, low.x86_64.cpu.HaveBmi2Adx.check = ok o → o.isSome → LinuxBuild)
    (a : high.oaep.OaepAlgorithm) (s : Size) :
    Yields (high.oaep.DecryptingKey.generate a s) fun r => ∀ k, r = .Ok k →
      GeneratedPair s ⟨k.key, ⟨k.public.key⟩⟩ ∧ ∃ n, n.size = 2 * s.bits ∧ OaepPublic a n 65537 k.public := by
  unfold high.oaep.DecryptingKey.generate high.oaep.DecryptingKey.load
  refine .bind (rsa_key_pair_generate_spec h held hi hl s) fun r hr => ?_
  rcases r with kp | err
  · obtain ⟨n, d, p, q, dp, dq, iq, hk, hn, hbounds⟩ := hr kp rfl
    refine .of_spec ?_
    step with oaep_checked_spec h a kp.public.key hk.2.2.1 (by decide) as ⟨r, hp⟩
    rw [ite_eq_left (show 2048 ≤ n.size by have := s.bounds.1; omega)] at hp
    obtain ⟨k, rfl, he, ho⟩ := hp
    simp only [WP.spec_ok]
    rintro _ h
    cases h
    simp only [he]
    exact ⟨⟨n, d, p, q, dp, dq, iq, hk, hn, hbounds⟩, n, hn, ho⟩
  · exact .ok (by simp)

end rind.x86_64
