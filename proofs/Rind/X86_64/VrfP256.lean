module
public import Rind.X86_64.OprfP256
public import Rind.X86_64.Hmac
public import Rind.X86_64.Pbkdf2
public import Rind.X86_64.Vrf
public import Rind.Rfc6979
public import Rind.Iter
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# ECVRF-P256-SHA256-TAI on x86_64

`high::vrf`'s P-256 suite computes RFC 9381 section 5 with section 5.5's
P256-SHA256-TAI, over Mathlib's group of the curve's points: try-and-increment,
RFC 6979's nonce through `hmac_drbg::State`, proof-to-hash, key loading,
proving, and verification, over `Rind.X86_64.OprfP256`'s point and scalar
theorems. The suite's `suite_string` is 0x01, its hash SHA-256, `ptLen` 33,
`qLen` 32, `cLen` 16, and its integers big-endian.

`admin/prove` writes the aarch64 copy by renaming the target.
-/

namespace rind.x86_64.VrfP256

open P256 OprfP256

/-! ## RFC 9381's P256-SHA256-TAI -/

/-- HMAC-SHA-256, RFC 6979's PRF for this suite. -/
abbrev hmacSha256 : List Byte → List Byte → List Byte := hmac sha256.hash 64

/-- One try of RFC 9381 section 5.4.1.1's
`ECVRF_encode_to_curve_try_and_increment`, with the public key's string as
`encode_to_curve_salt` and counter `ctr`: section 5.5's
`interpret_hash_value_as_a_point`, the point whose SEC 1 string is 0x02 then
the hash, or `none` if there is none. The cofactor is 1. -/
noncomputable def vrfTry (pk alpha : List U8) (ctr : Nat) : Option C :=
  decompress (2#u8 :: sha256U8 ([1#u8, 1#u8] ++ pk ++ alpha ++ leBytesOf 1 ctr ++ [0#u8]))

/-- RFC 9381 section 5.4.1.1's `ECVRF_encode_to_curve_try_and_increment`: the
first counter's `vrfTry` that finds a point, or `none` if no counter up to
255, the largest `int_to_string(ctr, 1)` takes, does. -/
noncomputable def vrfEncodeToCurve (pk alpha : List U8) : Option C :=
  (List.range 256).findSome? (vrfTry pk alpha)

open Classical in
/-- RFC 9381 section 5.5's `point_to_string`: SEC 1 section 2.3.3's string,
compressed, which is the one byte 0x00 at infinity. -/
noncomputable def vrfPointString (P : C) : List U8 :=
  if P = 0 then [0#u8] else p256Sha256.serialize P

/-- RFC 9381 section 5.4.3's `ECVRF_challenge_generation`: the first `cLen`
bytes of the hash of the five points' strings. -/
noncomputable def vrfChallenge (P1 P2 P3 P4 P5 : C) : List U8 :=
  (sha256U8 ([1#u8, 2#u8] ++ vrfPointString P1 ++ vrfPointString P2 ++
    vrfPointString P3 ++ vrfPointString P4 ++ vrfPointString P5 ++ [0#u8])).take 16

/-- RFC 6979 section 3.2's seed for RFC 9381 section 5.4.2.1's nonce, for the
secret scalar `x` and the message `h_string`: qlen and SHA-256's output are
both 256 bits, so `int2octets(x)` is `x`'s 32 big-endian bytes and
`bits2octets(h1)` those of `h1 = SHA-256(h_string)` reduced mod n. -/
def vrfSeed (x : Nat) (hStr : List U8) : List Byte :=
  bv ((leBytesOf 32 x).reverse ++ (leBytesOf 32 (beNat (sha256U8 hStr) % n256)).reverse)

/-- The `j`-th of RFC 6979's candidates for the nonce, as an integer. -/
def vrfCandidate (x : Nat) (hStr : List U8) (j : Nat) : Nat :=
  beNat (ofBv (rfc6979Candidate hmacSha256 32 (vrfSeed x hStr) j))

open Classical in
/-- RFC 9381 section 5.4.2.1's `ECVRF_nonce_generation_RFC6979`: the first
candidate from 1 to n - 1, or `none` if no candidate is. -/
noncomputable def vrfNonce (x : Nat) (hStr : List U8) : Option Nat :=
  if h : ∃ j, 0 < vrfCandidate x hStr j ∧ vrfCandidate x hStr j < n256
  then some (vrfCandidate x hStr (Nat.find h)) else none

/-- RFC 9381 section 5.1's `ECVRF_prove` under the secret scalar `x`: the
proof `Gamma || c || s`, or `none` if encode-to-curve finds no point or RFC
6979 no nonce. -/
noncomputable def vrfProve (x : Nat) (alpha : List U8) : Option (List U8) :=
  let Y := x • gen
  (vrfEncodeToCurve (p256Sha256.serialize Y) alpha).bind fun H =>
    (vrfNonce x (p256Sha256.serialize H)).map fun k =>
      let c := vrfChallenge Y H (x • H) (k • gen) (k • H)
      p256Sha256.serialize (x • H) ++ c ++ (leBytesOf 32 ((k + beNat c * x) % n256)).reverse

/-- RFC 9381 section 5.4.4's `ECVRF_decode_proof`: `Gamma`, `c`, and `s`, or
`none` unless `pi` is `ptLen + cLen + qLen` bytes whose first `ptLen` are a
point's string and whose last `qLen` are an integer below the order. -/
noncomputable def vrfDecodeProof (pi : List U8) : Option (C × Nat × Nat) :=
  if pi.length = 81 ∧ beNat (pi.drop 49) < n256 then
    (decompress (pi.take 33)).map fun Gamma => (Gamma, beNat ((pi.drop 33).take 16), beNat (pi.drop 49))
  else none

/-- RFC 9381 section 5.2's `ECVRF_proof_to_hash`: the hash of `Gamma`, the
cofactor being 1, or `none` if `pi` does not decode. -/
noncomputable def vrfProofToHash (pi : List U8) : Option (List U8) :=
  (vrfDecodeProof pi).map fun D => sha256U8 ([1#u8, 3#u8] ++ p256Sha256.serialize D.1 ++ [0#u8])

/-- RFC 9381 section 5.4.5's `ECVRF_validate_key`: `pk` is a point's string.
The cofactor is 1, and no 33-byte string is the identity's. -/
def vrfValidKey (pk : List U8) : Prop := ∃ Y, decompress pk = some Y

open Classical in
/-- RFC 9381 section 5.3's `ECVRF_verify`, steps 7 through 10, for the proof
`pi` decoded to `Gamma`, `c`, and `s`, under the public key's point `Y` with
`H` its encode-to-curve point: `ECVRF_proof_to_hash(pi)` if the challenge of
`U = s*B - c*Y` and `V = s*H - c*Gamma` is `c`, and otherwise `none`. `U` or
`V` at infinity hashes as `vrfPointString`'s one byte. -/
noncomputable def vrfCheck (pi : List U8) (Y H Gamma : C) (c s : Nat) : Option (List U8) :=
  let U := s • gen - c • Y
  let V := s • H - c • Gamma
  if beNat (vrfChallenge Y H Gamma U V) = c then vrfProofToHash pi else none

/-- RFC 9381 section 5.3's `ECVRF_verify` of the proof `pi` for the input
`alpha` under the public key `pk`, once `vrfValidKey` has accepted it:
`vrfCheck` once the key, the proof, and encode-to-curve succeed, and
otherwise `none`. -/
noncomputable def vrfVerify (pk alpha pi : List U8) : Option (List U8) :=
  (decompress pk).bind fun Y => (vrfDecodeProof pi).bind fun D =>
    (vrfEncodeToCurve pk alpha).bind fun H => vrfCheck pi Y H D.1 D.2.1 D.2.2

/-! ## RFC 6979's generator, `high::hmac_drbg::State` -/

abbrev St := high.hmac_drbg.State high.hash.Sha256 high.hash.Sha256Context high.hash.Sha256State

/-- The state holds the key and value `KV`, each a SHA-256 digest. -/
def KVRep (KV : List Byte × List Byte) (st : St) : Prop :=
  outLen st.k.algorithm = 32 ∧ digestBytes st.k = KV.1 ∧
    outLen st.v.algorithm = 32 ∧ digestBytes st.v = KV.2

theorem hmac_states_none (key : Slice U8) : Sha256Hash.hmac_states key = ok none := rfl

theorem with_key_spec (sha : Sha256Blocks) (key : Slice U8) (hk : key.length = 32) :
    high.hmac.HmacKey.with_key Sha256Hash key ⦃ k =>
      HmacKeyed Sha256Absorbed sha256.hash 64 (bv key.val) k ⦄ :=
  hmac_key_fallback_spec (sha256_hashSpec sha) key (by rw [hk]; unfold maxInput; scalar_tac)
    (hmac_states_none key)

theorem slice_as_ref (s : Slice U8) :
    (Shared0T.Insts.CoreConvertAsRef (Slice.Insts.CoreConvertAsRefSlice U8)).as_ref s = ok s := rfl

theorem bv_append (a b : List U8) : bv (a ++ b) = bv a ++ bv b := by simp [bv]

/-- A round: `K = HMAC (K, V || separator || a || b || c)`, then `V = HMAC (K, V)`. -/
theorem round_spec (sha : Sha256Blocks) (KV : List Byte × List Byte) (st : St) (hst : KVRep KV st)
    (sep : U8) (a b c : Slice U8) (hl : a.length + b.length + c.length ≤ 2 ^ 32) :
    high.hmac_drbg.State.round Sha256Hash st sep a b c ⦃ st' =>
      KVRep (hmacSha256 KV.1 (KV.2 ++ [sep.bv] ++ bv (a.val ++ b.val ++ c.val)),
        hmacSha256 (hmacSha256 KV.1 (KV.2 ++ [sep.bv] ++ bv (a.val ++ b.val ++ c.val))) KV.2) st' ⦄ := by
  obtain ⟨hkl, hk, hvl, hv⟩ := hst
  have hs := sha256_hashSpec sha
  have hmax : 2 ^ 40 ≤ maxInput := by unfold maxInput; scalar_tac
  have hl' : a.val.length + b.val.length + c.val.length ≤ 2 ^ 32 := hl
  unfold high.hmac_drbg.State.round
  step with digest_as_ref_spec st.k as ⟨s, hsl, hsv⟩
  step with with_key_spec sha s (by rw [hsl, hkl]) as ⟨k0, hk0⟩
  step with hmac_start_spec hs _ k0 hk0 as ⟨ctx, hctx⟩
  step with digest_as_ref_spec st.v as ⟨s1, hs1l, hs1v⟩
  have h1 : s1.val.length = 32 := by rw [← hvl, ← hs1l]
  step with hmac_update_spec hs _ [] _ ctx hctx s1 s1 (slice_as_ref s1)
    (by simp [Slice.length] ; omega) as ⟨ctx1, hctx1⟩
  step with hmac_update_spec hs _ ([] ++ s1.val) (Array.Insts.CoreConvertAsRefSlice U8 1#usize) ctx1 hctx1
    (Array.make 1#usize [sep])
    (Slice.from [sep] (by scalar_tac)) rfl (by simp [Slice.length, h1] ; omega) as ⟨ctx2, hctx2⟩
  step with hmac_update_spec hs _ _ _ ctx2 hctx2 a a (slice_as_ref a)
    (by simp [Slice.length, h1]; omega) as ⟨ctx3, hctx3⟩
  step with hmac_update_spec hs _ _ _ ctx3 hctx3 b b (slice_as_ref b)
    (by simp [Slice.length, h1]; omega) as ⟨ctx4, hctx4⟩
  step with hmac_update_spec hs _ _ _ ctx4 hctx4 c c (slice_as_ref c)
    (by simp [Slice.length, h1]; omega) as ⟨ctx5, hctx5⟩
  step with hmac_finish_spec hs _ _ ctx5 hctx5 (by simp [h1]; omega) as ⟨d, hdl, hd⟩
  step with digest_as_ref_spec d as ⟨s2, hs2l, hs2v⟩
  step with with_key_spec sha s2 (by rw [hs2l, hdl]) as ⟨k1, hk1⟩
  step with hmac_sign_spec hs _ k1 hk1 s1 (by simp only [Slice.length]; omega) as ⟨d1, hd1l, hd1⟩
  simp only [KVRep]
  refine ⟨hdl, ?_, hd1l, ?_⟩
  · rw [hd, hsv, hk, ← hv, ← hs1v]
    simp [bv]
  · rw [hd1, hs2v, hd, hsv, hk, ← hv, ← hs1v]
    simp [bv]

/-- An update with provided data runs both rounds. -/
theorem update_spec (sha : Sha256Blocks) (KV : List Byte × List Byte) (st : St) (hst : KVRep KV st)
    (a b c : Slice U8) (hl : a.length + b.length + c.length ≤ 2 ^ 32) (hne : a.val ++ b.val ++ c.val ≠ []) :
    high.hmac_drbg.State.update Sha256Hash st a b c ⦃ st' =>
      KVRep (hmacDrbgUpdate hmacSha256 (bv (a.val ++ b.val ++ c.val)) KV) st' ⦄ := by
  unfold high.hmac_drbg.State.update
  step with round_spec sha KV st hst 0#u8 a b c hl as ⟨st1, h1⟩
  apply WP.spec_mono (round_spec sha _ st1 h1 1#u8 a b c hl)
  intro st2 h2
  have hne' : bv (a.val ++ b.val ++ c.val) ≠ [] := by simpa [bv] using hne
  simp only [hmacDrbgUpdate, hne', ↓reduceIte]
  exact h2

theorem zeroed_output_eq :
    Sha256Hash.zeroed_output = ok ⟨.SHA256, Std.Array.repeat 64#usize 0#u8⟩ := by
  simp [high.hash.Sha256.Insts.RindHighHashHashSha256ContextSha256State.ALGORITHM,
    high.digest.SHA256, high.digest.Digest.zeroed]

/-- Instantiation sets `K` to zeros and `V` to ones, then updates with the
seed material. -/
theorem instantiate_spec (sha : Sha256Blocks) (e n p : Slice U8)
    (hl : e.length + n.length + p.length ≤ 2 ^ 32) (hne : e.val ++ n.val ++ p.val ≠ []) :
    high.hmac_drbg.State.instantiate Sha256Hash e n p ⦃ st =>
      KVRep (hmacDrbgInstantiate hmacSha256 32 (bv (e.val ++ n.val ++ p.val))) st ⦄ := by
  unfold high.hmac_drbg.State.instantiate
  rw [zeroed_output_eq, bind_ok]
  step with kdf.digest_as_mut_spec _ as ⟨s, back, hsl, _, hback⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU8 s 1#u8 (by simp [WP.spec_ok]) as ⟨s1, hs1l, hs1v⟩
  obtain ⟨hba, hbd⟩ := hback s1 (by rw [hs1l, hsl])
  apply update_spec sha _ _ ?_ e n p hl hne
  simp only [KVRep]
  refine ⟨rfl, ?_, by rw [hba]; rfl, ?_⟩
  · simp [digestBytes, Std.Array.repeat, outLen, bv]
  · rw [hbd, hs1v, hsl]
    simp [bv, outLen]

/-- The output loop, for one block: `V = HMAC (K, V)`, copied out. -/
theorem generate_loop_spec (sha : Sha256Blocks) (k v : high.digest.Digest) (hkl : outLen k.algorithm = 32)
    (hvl : outLen v.algorithm = 32) (out : Slice U8) (hout : out.length = 32) (hashlen : Usize)
    (hh : hashlen.val = 32) :
    high.hmac_drbg.State.generate_loop Sha256Hash k v out hashlen 0#usize ⦃ r =>
      outLen r.1.algorithm = 32 ∧ digestBytes r.1 = hmacSha256 (digestBytes k) (digestBytes v) ∧
        r.2.length = 32 ∧ bv r.2.val = digestBytes r.1 ⦄ := by
  have hs := sha256_hashSpec sha
  have hmax : 2 ^ 40 ≤ maxInput := by unfold maxInput; scalar_tac
  unfold high.hmac_drbg.State.generate_loop
  rw [loop]
  unfold high.hmac_drbg.State.generate_loop.body
  have h0 : (0#usize : Usize) < Slice.len out := by scalar_tac
  simp only [h0, ↓reduceIte]
  step with digest_as_ref_spec k as ⟨s, hsl, hsv⟩
  step with with_key_spec sha s (by rw [hsl, hkl]) as ⟨k0, hk0⟩
  step with digest_as_ref_spec v as ⟨s1, hs1l, hs1v⟩
  have h1 : s1.val.length = 32 := by rw [← hvl, ← hs1l]
  step with hmac_sign_spec hs _ k0 hk0 s1 (by simp only [Slice.length]; omega) as ⟨d, hdl, hd⟩
  step as ⟨x, hx⟩
  have hx32 : x.val = 32 := by simp only [Slice.len_val] at hx; omega
  have hnx : ¬ x < hashlen := by scalar_tac
  simp only [hnx, ↓reduceIte, bind_ok]
  step as ⟨i2, hi2⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := 0#usize, «end» := i2 } out
    (by scalar_tac) (by simp only; scalar_tac) as ⟨p2, hs2v, hs2l, hback⟩
  obtain ⟨s2, back⟩ := p2
  simp only at hs2v hs2l hback ⊢
  step with digest_as_ref_spec d as ⟨s3, hs3l, hs3v⟩
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := hashlen } s3
    (by simp only; rw [hs3l, hdl]; omega) as ⟨s4, hs4v, hs4l⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s2 s4 (by scalar_tac)
    as ⟨s5, hs5⟩
  rw [loop]
  have hbl : (back s5).length = 32 := by
    rw [hback s5]; simpa [Slice.length] using hout
  have hnlt : ¬ (i2 < (back s5).len) := by scalar_tac
  dsimp only
  simp only [hnlt, ite_false, bind_ok, WP.spec_ok]
  have h3 : s3.val.length = 32 := by rw [← hdl, ← hs3l]
  refine ⟨hdl, by rw [hd, hsv, hs1v], hbl, ?_⟩
  rw [hback s5, hs5, Slice.setSlice!_val, setSlice!_zero _ _ (by scalar_tac), hs4v]
  have hol : out.val.length = 32 := hout
  simp only [List.slice, hh, Nat.sub_zero, List.drop_zero]
  rw [List.take_of_length_le (by omega), h3, List.drop_of_length_le (by omega), List.append_nil, hs3v]

/-- One 32-byte block with no additional input: `V = HMAC (K, V)` is the
block, then the update with no data. -/
theorem generate_spec (sha : Sha256Blocks) (KV : List Byte × List Byte) (st : St) (hst : KVRep KV st)
    (out add : Slice U8) (hout : out.length = 32) (hadd : add.val = []) :
    high.hmac_drbg.State.generate Sha256Hash st out add ⦃ r =>
      r.2.length = 32 ∧ bv r.2.val = (hmacDrbgBlock hmacSha256 KV).1 ∧
        KVRep (hmacDrbgBlock hmacSha256 KV).2 r.1 ⦄ := by
  obtain ⟨hkl, hk, hvl, hv⟩ := hst
  have hadd0 : add.length = 0 := by simp [Slice.length, hadd]
  unfold high.hmac_drbg.State.generate
  step with core.slice.Slice.is_empty_spec add as ⟨b, hb⟩
  have hbt : b = true := by simpa [hadd0] using hb
  subst hbt
  simp only [↓reduceIte, bind_ok]
  step with digest_as_ref_spec st.v as ⟨s, hsl, hsv⟩
  step with generate_loop_spec sha st.k st.v hkl hvl out hout s.len (by simp [Slice.len, hsl, hvl])
    as ⟨d, out1, hdl, hd, ho1l, ho1⟩
  step with core.slice.Slice.is_empty_spec add as ⟨b1, hb1⟩
  have hbt1 : b1 = true := by simpa [hadd0] using hb1
  subst hbt1
  simp only [↓reduceIte]
  step as ⟨e1, he1⟩
  step as ⟨e2, he2⟩
  step as ⟨e3, he3⟩
  have hst1 : KVRep (KV.1, hmacSha256 KV.1 KV.2) { st with v := d } := by
    simp only [KVRep]; exact ⟨hkl, hk, hdl, by rw [hd, hk, hv]⟩
  step with round_spec sha _ _ hst1 0#u8 e1 e2 e3 (by simp [Slice.length, he1, he2, he3]) as ⟨st', hst'⟩
  refine ⟨ho1l, ?_, ?_⟩
  · rw [ho1, hd, hk, hv]; rfl
  · simpa [hmacDrbgBlock, hmacDrbgUpdate, he1, he2, he3, bv] using hst'

/-! ## RFC 6979's nonce, `high::vrf::p256_nonce` -/

theorem sha256_ctx_new_spec : mid.sha2.Sha256Context.new ⦃ c => Sha256Ctx [] c ⦄ := by
  unfold mid.sha2.Sha256Context.new
  step with sha256_new_spec as ⟨s, hs⟩
  exact sha256_resume_spec [] s hs

theorem as_bytes_spec (n : Nat) (s : mid.p256.Scalar) (hs : SRep n s) :
    mid.p256.Scalar.as_bytes s ⦃ a => a.val = (leBytesOf 32 n).reverse ⦄ := by
  unfold mid.p256.Scalar.as_bytes
  apply WP.spec_mono (u64x4_to_be_spec s)
  intro a ha
  have hal : a.val.length = 32 := a.property
  rw [← hs.1]
  change a.val = (leBytesOf 32 (wordsNat s.val)).reverse
  rw [← ha, leBytesOf_beNat hal]

/-- Any string of at most 32 bytes reduces to its integer mod n. -/
theorem from_bytes_reduced (bytes : Slice U8) (hb : beNat bytes.val < 2 ^ 256) :
    mid.p256.Scalar.from_bytes_reduced bytes ⦃ r => ∃ s, r = .Ok s ∧ SRep (beNat bytes.val % n256) s ⦄ := by
  unfold mid.p256.Scalar.from_bytes_reduced
  step with P256.be_any_size_4_spec bytes as ⟨o, ho⟩
  simp only [hb, ↓reduceIte] at ho
  obtain ⟨w, rfl, hw⟩ := ho
  simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step as ⟨r, hr⟩
  refine ⟨r, rfl, ?_, Nat.mod_lt _ (by decide)⟩
  simp only [scNat] at *
  rw [hr, hw]

/-- The `j`-th candidate is drawn from the state after `j` blocks. -/
theorem candidate_eq (x : Nat) (hStr : List U8) (j : Nat) :
    vrfCandidate x hStr j =
      beNat (ofBv (hmacDrbgBlock hmacSha256 (rfc6979State hmacSha256 32 (vrfSeed x hStr) j)).1) := rfl

/-- The nonce loop draws RFC 6979's candidates in turn and returns the first
from 1 to n - 1, if it returns. -/
theorem nonce_loop_spec (sha : Sha256Blocks) (x : Nat) (hStr : List U8) (j : Nat) (drbg : St)
    (cand : Std.Array U8 32#usize)
    (hst : KVRep (rfc6979State hmacSha256 32 (vrfSeed x hStr) j) drbg)
    (hprev : ∀ i < j, ¬ (0 < vrfCandidate x hStr i ∧ vrfCandidate x hStr i < n256)) :
    high.vrf.p256_nonce_loop drbg cand ⦃ k => ∃ n, vrfNonce x hStr = some n ∧ SRep n k ⦄div := by
  unfold high.vrf.p256_nonce_loop
  refine loop_dspec (fun y => ∃ j, KVRep (rfc6979State hmacSha256 32 (vrfSeed x hStr) j) y.1 ∧
      ∀ i < j, ¬ (0 < vrfCandidate x hStr i ∧ vrfCandidate x hStr i < n256)) _ _ ?_ (drbg, cand)
    ⟨j, hst, hprev⟩
  rintro ⟨drbg, cand⟩ ⟨j, hst, hprev⟩
  apply WP.spec_dspec
  unfold high.vrf.p256_nonce_loop.body
  step as ⟨s, back, hs, hback⟩
  step as ⟨e, he⟩
  step with generate_spec sha _ drbg hst s e (by simp [Slice.length, hs]) (by simp [he]) as ⟨drbg1, s2, hl2, hv2, hst1⟩
  step as ⟨s3, hs3⟩
  have hs3v : s3.val = s2.val := by
    rw [hs3, Array.val_to_slice, hback, Array.from_slice_val _ _ (by simpa [Slice.length] using hl2)]
  have hc : beNat s3.val = vrfCandidate x hStr j := by
    rw [candidate_eq, hs3v, ← hv2, ofBv_bv]
  step with P256.from_bytes_checked_spec s3 as ⟨r, hr⟩
  rw [hc] at hr
  split_ifs at hr with hin
  · obtain ⟨sc, rfl, hsc⟩ := hr
    simp only [WP.spec_ok]
    have hex : ∃ j, 0 < vrfCandidate x hStr j ∧ vrfCandidate x hStr j < n256 := ⟨j, hin⟩
    have hfind : Nat.find hex = j := by
      rw [Nat.find_eq_iff]
      exact ⟨hin, fun i hi => hprev i hi⟩
    refine ⟨vrfCandidate x hStr j, ?_, ?_, hin.2⟩
    · simp only [vrfNonce, hex, ↓reduceDIte, hfind]
    · exact hsc
  · subst hr
    simp only [WP.spec_ok]
    refine ⟨j + 1, hst1, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hprev i hi
    · exact hin

/-- RFC 9381 section 5.4.2.1's nonce for the secret scalar `x` and the
message `h_string`, if the loop returns. -/
theorem nonce_spec (sha : Sha256Blocks) (x : Nat) (sx : mid.p256.Scalar) (hx : SRep x sx)
    (hStr : Slice U8) (hl : hStr.length ≤ 2 ^ 32) :
    high.vrf.p256_nonce sx hStr ⦃ k => ∃ n, vrfNonce x hStr.val = some n ∧ SRep n k ⦄div := by
  have hmax := max_input
  unfold high.vrf.p256_nonce
  step with sha256_ctx_new_spec as ⟨c0, hc0⟩
  step with sha256_ctx_update_spec sha [] c0 hStr hc0 (by simp only [List.length_nil]; omega) as ⟨c1, hc1⟩
  step with sha256_ctx_finish_spec sha _ c1 hc1 (by simp [Slice.length] at *; omega) as ⟨a, ha⟩
  have hav : a.val = sha256U8 hStr.val := by
    simp only [List.nil_append] at ha
    rw [sha256U8, ← ha, ofBv_bv]
  step as ⟨s, hs⟩
  have hsv : s.val = a.val := by rw [hs, Array.val_to_slice]
  have hal : a.val.length = 32 := a.property
  step with from_bytes_reduced s (by rw [hsv]; have := beNat_lt a.val; rwa [hal] at this)
    as ⟨r, s1, hr, hs1⟩
  subst hr
  simp only [core.result.Result.expect, bind_ok]
  step with as_bytes_spec _ s1 hs1 as ⟨h1, hh1⟩
  step with as_bytes_spec x sx hx as ⟨a1, ha1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, hs3⟩
  step as ⟨s4, hs4⟩
  have hseed : s2.val ++ s3.val ++ s4.val =
      (leBytesOf 32 x).reverse ++ (leBytesOf 32 (beNat (sha256U8 hStr.val) % n256)).reverse := by
    rw [hs2, hs3, hs4]
    simp [Array.val_to_slice, ha1, hh1, hsv, hav]
  have hsl := congrArg List.length hseed
  simp only [List.length_append, List.length_reverse, length_leBytesOf] at hsl
  step with instantiate_spec sha s2 s3 s4 (by simp only [Slice.length]; omega)
    (fun h => by have := congrArg List.length h; simp only [List.length_append, List.length_nil] at this; omega)
    as ⟨drbg, hdrbg⟩
  rw [hseed] at hdrbg
  exact nonce_loop_spec sha x hStr.val 0 drbg _ hdrbg (fun i hi => absurd hi (Nat.not_lt_zero i))

/-! ## The group, at `mid::p256` -/

theorem point_mul (h : Runs) (X : C) (e : mid.p256.Point) (n : Nat) (s : mid.p256.Scalar) (he : ERep X e)
    (hX : X ≠ 0) (hs : SRep n s) : mid.p256.Point.mul e s ⦃ e' => ERep (n • X) e' ⦄ := by
  have h' := OprfP256.mul h X e n s he hX hs
  dsimp only [G] at h'
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.mul at h'
  exact h'

theorem point_mul_base (h : Runs) (n : Nat) (s : mid.p256.Scalar) (hs : SRep n s) :
    mid.p256.Point.mul_base s ⦃ e => ERep (n • gen) e ⦄ := by
  have h' := OprfP256.mul_base h n s hs
  dsimp only [G] at h'
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.mul_base at h'
  exact h'

theorem scalar_mul_add (h : Runs) (a b c : Nat) (sa sb sc : mid.p256.Scalar) (ha : SRep a sa)
    (hb : SRep b sb) (hc : SRep c sc) :
    mid.p256.Scalar.mul_add sa sb sc ⦃ t => SRep ((a * b + c) % n256) t ⦄ := by
  have h' := OprfP256.mul_add h a b c sa sb sc ha hb hc
  dsimp only [G] at h'
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.mul_add at h'
  exact h'

theorem scalar_neg (n : Nat) (s : mid.p256.Scalar) (hs : SRep n s) :
    mid.p256.Scalar.neg s ⦃ t => SRep ((n256 - n) % n256) t ⦄ := by
  have h' := OprfP256.neg n s hs
  dsimp only [G] at h'
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.neg at h'
  exact h'

/-- `s • gen + m • X`, or `none` at infinity. -/
theorem point_public_mul_base_add (h : Runs) (g : Nat) (X : C) (e : mid.p256.Point) (p : Nat)
    (sg sp : mid.p256.Scalar) (he : ERep X e) (hX : X ≠ 0) (hg : SRep g sg) (hp : SRep p sp) :
    mid.p256.Point.public_mul_base_add e sg sp ⦃ o =>
      (g • gen + p • X = 0 → o = none) ∧
      (¬g • gen + p • X = 0 → ∃ e', o = some e' ∧ ERep (g • gen + p • X) e') ⦄ := by
  have h' := OprfP256.public_mul_base_add h g X e p sg sp he hX hg hp
  dsimp only [G] at h'
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.public_mul_base_add at h'
  exact h'

/-- The scalar for `-c`, as `n - c` reduced, multiplies a point to its negation. -/
theorem neg_nsmul (c : Nat) (hc : c < n256) (X : C) : ((n256 - c) % n256) • X = -(c • X) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · simp
  · rw [Nat.mod_eq_of_lt (by omega), eq_neg_iff_add_eq_zero, ← add_nsmul, Nat.sub_add_cancel hc.le,
      order_nsmul]

/-! ## Try-and-increment, `high::vrf::p256_encode_to_curve` -/

/-- `b` holds the point `P`, other than zero, with its string. -/
def Encoded (P : C) (b : mid.p256.Point × Std.Array U8 33#usize) : Prop :=
  ERep P b.1 ∧ b.2.val = p256Sha256.serialize P ∧ P ≠ 0

/-- One try hashes the suite, the public key, `alpha`, and the counter, and
returns the point whose string is 0x02 then the hash, with that string. -/
theorem encode_try_spec (h : Runs) (sha : Sha256Blocks) (c : high.vrf.p256_encode_to_curve.closure)
    (hl : c.2.length < 2 ^ 60) (i : U8) :
    high.vrf.p256_encode_to_curve.closure.Insts.CoreOpsFunctionFnMutTupleU8OptionPairPointArrayU833.call_mut
      c i
    ⦃ r => r.2 = c ∧ Option.Rel Encoded (vrfTry c.1.val c.2.val i.val) r.1 ⦄ := by
  have hmax : 2 ^ 61 - 1 ≤ maxInput := by unfold maxInput; scalar_tac
  unfold high.vrf.p256_encode_to_curve.closure.Insts.CoreOpsFunctionFnMutTupleU8OptionPairPointArrayU833.call_mut
  obtain ⟨pk, alpha⟩ := c
  simp only at hl ⊢
  have hpkl : pk.val.length = 33 := pk.property
  step with sha256_ctx_new_spec as ⟨c0, hc0⟩
  step as ⟨s1, hs1⟩
  step with sha256_ctx_update_spec sha [] c0 s1 hc0 (by simp [Slice.length, hs1]; omega) as ⟨c1, hc1⟩
  step as ⟨s2, hs2⟩
  step with sha256_ctx_update_spec sha _ c1 s2 hc1 (by simp [Slice.length, hs1, hs2, hpkl]; omega)
    as ⟨c2, hc2⟩
  step with sha256_ctx_update_spec sha _ c2 alpha hc2 (by simp [Slice.length, hs1, hs2, hpkl] at *; omega)
    as ⟨c3, hc3⟩
  step as ⟨s3, hs3⟩
  step with sha256_ctx_update_spec sha _ c3 s3 hc3 (by simp [Slice.length, hs1, hs2, hs3, hpkl] at *; omega)
    as ⟨c4, hc4⟩
  step with sha256_ctx_finish_spec sha _ c4 hc4 (by simp [Slice.length, hs1, hs2, hs3, hpkl] at *; omega)
    as ⟨hash, hhash⟩
  have hmsg : [] ++ s1.val ++ s2.val ++ alpha.val ++ s3.val =
      [1#u8, 1#u8] ++ pk.val ++ alpha.val ++ leBytesOf 1 i.val ++ [0#u8] := by
    rw [leBytesOf_one]
    simp [hs1, hs2, hs3, Array.val_to_slice, high.vrf.P256_SUITE, high.vrf.ENCODE_TO_CURVE, Array.make]
  rw [hmsg] at hhash
  have hH : hash.val = sha256U8 ([1#u8, 1#u8] ++ pk.val ++ alpha.val ++ leBytesOf 1 i.val ++ [0#u8]) := by
    rw [sha256U8, ← hhash, ofBv_bv]
  have hhl : hash.val.length = 32 := hash.property
  step with index_mut_from_spec (Array.repeat 33#usize 2#u8) 1#usize (by simp) as ⟨s4, back, hs4, hback⟩
  step as ⟨s5, hs5⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s4 s5
    (by simp [hs4, Slice.length, hs5, Array.val_to_slice, hhl]) as ⟨s6, hs6⟩
  have hencl : (back s6).val = 2#u8 :: hash.val := by
    rw [hback s6 (by simp [Slice.length, hs6, hs5, Array.val_to_slice, hhl]), hs6, hs5, Array.val_to_slice]
    simp [Array.repeat]
  step as ⟨s7, hs7⟩
  have hs7v : s7.val = 2#u8 :: hash.val := by rw [hs7, Array.val_to_slice, hencl]
  step with from_compressed h s7 (by simp [Slice.length, hs7v, hhl]) as ⟨o, ho⟩
  rw [hs7v] at ho
  unfold vrfTry
  rw [← hH]
  split at ho
  · rename_i P hP
    obtain ⟨e, rfl, he⟩ := ho
    simp only [hP, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, WP.spec_ok]
    obtain ⟨hser, hP0⟩ := deserialize_serialize (2#u8 :: hash.val) P hP
    exact ⟨rfl, Option.Rel.some ⟨he, by rw [hencl, hser], hP0⟩⟩
  · rename_i hP
    subst ho
    simp only [hP, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    exact ⟨rfl, Option.Rel.none⟩

/-- Try-and-increment returns `vrfEncodeToCurve`'s point, with its string. -/
theorem encode_to_curve_spec (h : Runs) (sha : Sha256Blocks) (pk : Std.Array U8 33#usize) (alpha : Slice U8)
    (hl : alpha.length < 2 ^ 60) :
    high.vrf.p256_encode_to_curve pk alpha
    ⦃ o => Option.Rel Encoded (vrfEncodeToCurve pk.val alpha.val) o ⦄ := by
  unfold high.vrf.p256_encode_to_curve
  step with core.ops.range.RangeInclusive.new_spec as ⟨r, hs0, he0, hx0⟩
  step with find_map_u8_spec
    high.vrf.p256_encode_to_curve.closure.Insts.CoreOpsFunctionFnMutTupleU8OptionPairPointArrayU833
    (pk, alpha) (vrfTry pk.val alpha.val) Encoded (fun i => encode_try_spec h sha (pk, alpha) hl i) r
    as ⟨o, it, ho⟩
  rw [hx0, hs0, he0] at ho
  simpa [vrfEncodeToCurve, List.range_eq_range', core.num.U8.MAX, U8.rMax] using ho

/-! ## Proof to hash, `high::vrf::p256_proof_to_hash` -/

/-- The output is the hash of `Gamma`'s string. -/
theorem proof_to_hash_spec (sha : Sha256Blocks) (gamma : Std.Array U8 33#usize) :
    high.vrf.p256_proof_to_hash gamma ⦃ out =>
      out.bytes.val.take out.len.val = sha256U8 ([1#u8, 3#u8] ++ gamma.val ++ [0#u8]) ⦄ := by
  have hmax : 2 ^ 61 - 1 ≤ maxInput := by unfold maxInput; scalar_tac
  have hgl : gamma.val.length = 33 := gamma.property
  unfold high.vrf.p256_proof_to_hash
  step with sha256_ctx_new_spec as ⟨c0, hc0⟩
  step as ⟨s, hs⟩
  step with sha256_ctx_update_spec sha [] c0 s hc0 (by simp [Slice.length, hs]; omega) as ⟨c1, hc1⟩
  step as ⟨s1, hs1⟩
  step with sha256_ctx_update_spec sha _ c1 s1 hc1 (by simp [Slice.length, hs, hs1, hgl]; omega) as ⟨c2, hc2⟩
  step as ⟨s2, hs2⟩
  step with sha256_ctx_update_spec sha _ c2 s2 hc2 (by simp [Slice.length, hs, hs1, hs2, hgl]; omega)
    as ⟨c3, hc3⟩
  step with sha256_ctx_finish_spec sha _ c3 hc3 (by simp [hs, hs1, hs2, hgl]; omega)
    as ⟨hash, hhash⟩
  have hmsg : [] ++ s.val ++ s1.val ++ s2.val = [1#u8, 3#u8] ++ gamma.val ++ [0#u8] := by
    simp [hs, hs1, hs2, Array.val_to_slice, high.vrf.P256_SUITE, high.vrf.PROOF_TO_HASH, Array.make]
  rw [hmsg] at hhash
  have hH : hash.val = sha256U8 ([1#u8, 3#u8] ++ gamma.val ++ [0#u8]) := by
    rw [sha256U8, ← hhash, ofBv_bv]
  have hhl : hash.val.length = 32 := hash.property
  step with Msm.index_mut_to_spec (Array.repeat 64#usize 0#u8) mid.sha2.Sha256Context.OUTPUT_SZ
    (by simp [mid.sha2.Sha256Context.OUTPUT_SZ]) as ⟨s3, back, hl3, hback⟩
  step as ⟨s4, hs4⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ s3 s4
    (by simp [hl3, Slice.length, hs4, Array.val_to_slice, hhl, mid.sha2.Sha256Context.OUTPUT_SZ]) as ⟨s5, hs5⟩
  step as ⟨s6, hs6⟩
  rw [hback s5 (by simp [Slice.length, hs5, hs4, Array.val_to_slice, hhl, mid.sha2.Sha256Context.OUTPUT_SZ]),
    hs5, hs4, hs6]
  simp [Array.val_to_slice, hH]

/-! ## Keys, `high::vrf::KeyPair::load` and `PublicKey::new` -/

/-- `kp` is the P-256 key pair of the secret scalar `x`, from 1 to n - 1: the
scalar, and the public key's string and point. -/
def KeyPairOf (kp : high.vrf.KeyPair) (x : Nat) : Prop :=
  ∃ sx pub pt, kp = ⟨.P256 sx, .P256 pub pt⟩ ∧ SRep x sx ∧ 0 < x ∧
    pub.val = p256Sha256.serialize (x • gen) ∧ ERep (x • gen) pt

/-- Loading a 32-byte private key takes its big-endian scalar, refused
unless it is from 1 to n - 1, and derives the public key. -/
theorem load_spec (h : Runs) (alg : high.vrf.Algorithm) (halg : alg.id = .P256Sha256Tai)
    (bytes : Std.Array U8 32#usize) :
    high.vrf.KeyPair.load alg bytes ⦃ r =>
      if 0 < beNat bytes.val ∧ beNat bytes.val < n256 then ∃ kp, r = .Ok kp ∧ KeyPairOf kp (beNat bytes.val)
      else ∃ e, r = .Err e ⦄ := by
  unfold high.vrf.KeyPair.load
  rw [halg]
  simp only
  step as ⟨s, hs⟩
  have hsv : s.val = bytes.val := by rw [hs, Array.val_to_slice]
  step with P256.from_bytes_checked_spec s as ⟨r, hr⟩
  rw [hsv] at hr
  split_ifs at hr ⊢ with hin
  · obtain ⟨sc, rfl, hsc⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with point_mul_base h _ sc ⟨hsc, hin.2⟩ as ⟨p, hp⟩
    simp only [low.ct.into_public, bind_ok]
    step with to_compressed h _ p hp as ⟨a, ha⟩
    exact ⟨_, rfl, sc, a, p, rfl, ⟨hsc, hin.2⟩, hin.1, ha, hp⟩
  · subst hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Loading the private key `seed` takes 32 bytes of a scalar from 1 to n - 1. -/
theorem from_seed_spec (h : Runs) (alg : high.vrf.Algorithm) (halg : alg.id = .P256Sha256Tai)
    (seed : Slice U8) :
    high.vrf.KeyPair.from_seed alg seed ⦃ r =>
      if seed.length = 32 ∧ 0 < beNat seed.val ∧ beNat seed.val < n256 then
        ∃ kp, r = .Ok kp ∧ KeyPairOf kp (beNat seed.val)
      else ∃ e, r = .Err e ⦄ := by
  unfold high.vrf.KeyPair.from_seed
  step with new_secret_spec h
  step with try_from_shared_spec 32#usize seed as ⟨r, hr⟩
  split_ifs at hr with hl
  · obtain ⟨a, rfl, ha⟩ := hr
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      low.ct.into_secret]
    apply WP.spec_mono (load_spec h alg halg a)
    intro r hr
    rw [ha] at hr
    simpa [hl] using hr
  · obtain ⟨e, rfl⟩ := hr
    simp [hl, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      high.vrf.KeyPair.from_seed.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorKeyFormatError.call_once,
      error.Error.Insts.CoreConvertFromKeyFormatError.from]

/-- `key` is the P-256 public key `pk`, which `vrfValidKey` accepts, with its
point. -/
def PubKey (key : high.vrf.PublicKey) (pk : List U8) : Prop :=
  ∃ b pt Y, key = .P256 b pt ∧ b.val = pk ∧ decompress pk = some Y ∧ ERep Y pt

theorem decompress_length {b : List U8} {Y : C} (h : decompress b = some Y) : b.length = 33 := by
  rcases b with _ | ⟨tag, xs⟩
  · simp [decompress] at h
  · by_cases hc : xs.length = 32 ∧ (tag.val = 2 ∨ tag.val = 3) ∧ beNat xs < p256
    · simp [hc.1]
    · simp [decompress, hc] at h

open Classical in
/-- `PublicKey::new` accepts exactly RFC 9381's valid keys. -/
theorem public_key_new_spec (h : Runs) (alg : high.vrf.Algorithm) (halg : alg.id = .P256Sha256Tai)
    (bytes : Slice U8) :
    high.vrf.PublicKey.new alg bytes ⦃ r =>
      if vrfValidKey bytes.val then ∃ key, r = .Ok key ∧ PubKey key bytes.val else ∃ e, r = .Err e ⦄ := by
  unfold high.vrf.PublicKey.new
  step with new_public_spec h
  rw [halg]
  simp only
  step with core.array.TryFromArrayCopySlice.try_from.step 33#usize core.marker.CopyU8 bytes as ⟨r, hr⟩
  rcases r with a | e
  · obtain ⟨ha, -⟩ := hr
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨s, hs⟩
    have hsv : s.val = bytes.val := by rw [hs, Array.val_to_slice, ha]
    step with from_compressed h s (by rw [Slice.length, hsv, ← ha]; exact a.property) as ⟨o, ho⟩
    rw [hsv] at ho
    split at ho
    · rename_i Y hY
      obtain ⟨e, rfl, he⟩ := ho
      have hk : vrfValidKey bytes.val := ⟨Y, hY⟩
      simp only [hk, ↓reduceIte, core.option.Option.ok_or, bind_ok,
        WP.spec_ok]
      exact ⟨_, rfl, a, e, Y, rfl, ha, hY, he⟩
    · rename_i hY
      subst ho
      have hk : ¬ vrfValidKey bytes.val := fun ⟨Y, hY'⟩ => by simp [hY'] at hY
      simp [hk, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        error.Error.Insts.CoreConvertFromKeyFormatError.from]
  · simp only at hr
    have hk : ¬ vrfValidKey bytes.val := fun ⟨Y, hY⟩ => hr (by simpa [Slice.length] using decompress_length hY)
    simp only [hk, ↓reduceIte]
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      error.Error.Insts.CoreConvertFromKeyFormatError.from,
      high.vrf.PublicKey.new.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorKeyFormatError.call_once]

/-! ## Proving, `high::vrf::KeyPair::prove` -/

theorem proof_len : high.vrf.P256_PROOF_LEN ⦃ i => i.val = 81 ⦄ := by
  unfold high.vrf.P256_PROOF_LEN high.vrf.CHALLENGE_LEN mid.p256.Point.COMPRESSED_BYTES
    mid.p256.FieldElement.BYTES
  step*

/-- A point other than zero's string is its compression. -/
theorem pointString_of_ne {P : C} (hP : P ≠ 0) : vrfPointString P = p256Sha256.serialize P := by
  simp [vrfPointString, hP]

/-- RFC 6979's nonce is from 1 to n - 1. -/
theorem vrfNonce_range {x : Nat} {hStr : List U8} {k : Nat} (hk : vrfNonce x hStr = some k) :
    0 < k ∧ k < n256 := by
  unfold vrfNonce at hk
  split at hk
  · rename_i hex
    cases hk
    exact Nat.find_spec hex
  · cases hk

/-- `u` holds `X`'s compression, or is `none` at infinity. -/
def StrOpt (X : C) (u : Option (Std.Array U8 33#usize)) : Prop :=
  (X = 0 ∧ u = none) ∨ (X ≠ 0 ∧ ∃ a, u = some a ∧ a.val = p256Sha256.serialize X)

/-- Mapping a point that is `none` exactly at infinity through
`to_compressed` gives its compression, or `none`. -/
theorem map_compressed (h : Runs) {F : Type} (fn : core.ops.function.FnOnce F mid.p256.Point (Std.Array U8 33#usize))
    (f : F) (hfn : ∀ e, fn.call_once f e = mid.p256.Point.to_compressed e) (X : C) (o : Option mid.p256.Point)
    (hz : X = 0 → o = none) (hnz : ¬X = 0 → ∃ e, o = some e ∧ ERep X e) :
    core.option.Option.map fn o f ⦃ u => StrOpt X u ⦄ := by
  by_cases hX : X = 0
  · rw [hz hX]
    simp [core.option.Option.map, StrOpt, hX]
  · obtain ⟨e, rfl, he⟩ := hnz hX
    simp only [core.option.Option.map, hfn]
    step with to_compressed h X e he as ⟨a, ha⟩
    exact Or.inr ⟨hX, a, rfl, ha⟩

/-- `p256_point_string` is RFC 9381's `point_to_string`. -/
theorem point_string_spec (X : C) (u : Option (Std.Array U8 33#usize)) (hu : StrOpt X u) :
    high.vrf.p256_point_string u ⦃ s => s.val = vrfPointString X ∧ s.val.length ≤ 33 ⦄ := by
  unfold high.vrf.p256_point_string
  rcases hu with ⟨hX, rfl⟩ | ⟨hX, a, rfl, ha⟩
  · simp only [WP.spec_ok, Array.val_to_slice, vrfPointString, ite_eq_left_of_eq_true _ _ (eq_true hX)]
    unfold high.vrf.SEC1_IDENTITY
    simp [Array.make]
  · have hal : a.val.length = 33 := a.property
    simp only [WP.spec_ok, Array.val_to_slice, vrfPointString, ite_eq_right_of_eq_false _ _ (eq_false hX)]
    exact ⟨ha, by omega⟩

theorem serialize_len (X : C) : (p256Sha256.serialize X).length = 33 := by
  simp [p256Sha256, OprfP256.compress, length_leBytesOf]

/-- A proof's three fields decode back. -/
theorem decodeProof_mk {G : C} (hG : G ≠ 0) (c : List U8) (hc : c.length = 16) (s : Nat) (hs : s < n256) :
    vrfDecodeProof (p256Sha256.serialize G ++ c ++ (leBytesOf 32 s).reverse) = some (G, beNat c, s) := by
  have h33 := serialize_len G
  have hs' : beNat (leBytesOf 32 s).reverse = s := by
    rw [beNat_leBytesOf, Nat.mod_eq_of_lt (hs.trans (by decide))]
  have hd : decompress (p256Sha256.serialize G) = some G := decompress_compress G hG
  have hd49 : (p256Sha256.serialize G ++ (c ++ (leBytesOf 32 s).reverse)).drop 49 = (leBytesOf 32 s).reverse := by
    simp [List.drop_append, h33, hc]
  unfold vrfDecodeProof
  rw [List.append_assoc]
  simp [h33, hc, hs', hs, length_leBytesOf, hd, hd49]

theorem response_mod (c x k : Nat) (hc : c < n256) : (c % n256 * x + k) % n256 = (k + c * x) % n256 := by
  rw [Nat.mod_eq_of_lt hc, Nat.add_comm]

theorem challenge_lt (c : List U8) (hc : c.length = 16) : beNat c < n256 := by
  have := beNat_lt c
  rw [hc] at this
  exact this.trans (by decide)

/-- `prove` under the key pair of `x` returns RFC 9381's proof of `alpha` and
its output, or `Fault` if try-and-increment finds no point, if it returns:
RFC 6979's retry has no bound. -/
theorem prove_spec (h : Runs) (sha : Sha256Blocks) (kp : high.vrf.KeyPair) (x : Nat) (hk : KeyPairOf kp x)
    (alpha : Slice U8) (hl : alpha.length < 2 ^ 60) :
    high.vrf.KeyPair.prove kp alpha ⦃ r =>
      match vrfProve x alpha.val with
      | some pi => ∃ proof out, r = .Ok (proof, out) ∧ proof.bytes.val.take proof.len.val = pi ∧
          vrfProofToHash pi = some (out.bytes.val.take out.len.val)
      | none => r = .Err .Fault ⦄div := by
  obtain ⟨sx, pub, pt, rfl, hsx, hx0, hpub, hpt⟩ := hk
  have hmax : 2 ^ 61 - 1 ≤ maxInput := by unfold maxInput; scalar_tac
  unfold high.vrf.KeyPair.prove high.vrf.CHALLENGE_LEN
  step with new_secret_spec h
  step with proof_len as ⟨i, hi⟩
  step with encode_to_curve_spec h sha pub alpha hl as ⟨o, ho⟩
  rw [hpub] at ho
  unfold vrfProve
  generalize hE : vrfEncodeToCurve (p256Sha256.serialize (x • gen)) alpha.val = E at ho ⊢
  cases ho with
  | none =>
    simp [hE, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | @some H b hr =>
    obtain ⟨hq, hstr⟩ := b
    obtain ⟨he, hs, hH0⟩ := hr
    simp only at he hs
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hxn : x % n256 ≠ 0 := by rw [Nat.mod_eq_of_lt hsx.2]; omega
    have hxH : x • H ≠ 0 := nsmul_ne_zero hH0 x hxn
    step with point_mul h H hq x sx he hH0 hsx as ⟨p1, hp1⟩
    step with to_compressed h _ p1 hp1 as ⟨gamma, hgamma⟩
    have hgamma' : gamma.val = p256Sha256.serialize (x • H) := hgamma
    step as ⟨s, hs0⟩
    have hsv : s.val = p256Sha256.serialize H := by rw [hs0, Array.val_to_slice, hs]
    step with nonce_spec sha x sx hsx s (by simp only [Slice.length, hsv, serialize_len]; omega)
      as ⟨k, n, hn, hkn⟩
    rw [hsv] at hn
    step with point_mul_base h n k hkn as ⟨p2, hp2⟩
    step with to_compressed h _ p2 hp2 as ⟨u, hu⟩
    have hu' : u.val = p256Sha256.serialize (n • gen) := hu
    step with point_mul h H hq n k he hH0 hkn as ⟨p3, hp3⟩
    step with to_compressed h _ p3 hp3 as ⟨v, hv⟩
    have hv' : v.val = p256Sha256.serialize (n • H) := hv
    have hpl : pub.val.length = 33 := pub.property
    have hql : hstr.val.length = 33 := hstr.property
    have hgl : gamma.val.length = 33 := gamma.property
    have hul : u.val.length = 33 := u.property
    have hvl : v.val.length = 33 := v.property
    step with sha256_ctx_new_spec as ⟨c0, hc0⟩
    step as ⟨s1, hs1⟩
    step with sha256_ctx_update_spec sha [] c0 s1 hc0 (by simp [Slice.length, hs1] ; omega) as ⟨c1, hc1⟩
    step as ⟨s2, hs2⟩
    step with sha256_ctx_update_spec sha _ c1 s2 hc1 (by simp [Slice.length, hs1, hs2, hpl] ; omega)
      as ⟨c2, hc2⟩
    step as ⟨s3, hs3⟩
    step with sha256_ctx_update_spec sha _ c2 s3 hc2 (by simp [Slice.length, hs1, hs2, hs3, hpl, hql] ; omega)
      as ⟨c3, hc3⟩
    step as ⟨s4, hs4⟩
    step with sha256_ctx_update_spec sha _ c3 s4 hc3
      (by simp [Slice.length, hs1, hs2, hs3, hs4, hpl, hql, hgl] ; omega) as ⟨c4, hc4⟩
    step as ⟨s5, hs5⟩
    step with sha256_ctx_update_spec sha _ c4 s5 hc4
      (by simp [Slice.length, hs1, hs2, hs3, hs4, hs5, hpl, hql, hgl, hul] ; omega) as ⟨c5, hc5⟩
    step as ⟨s6, hs6⟩
    step with sha256_ctx_update_spec sha _ c5 s6 hc5
      (by simp [Slice.length, hs1, hs2, hs3, hs4, hs5, hs6, hpl, hql, hgl, hul, hvl] ; omega) as ⟨c6, hc6⟩
    step as ⟨s7, hs7⟩
    step with sha256_ctx_update_spec sha _ c6 s7 hc6
      (by simp [Slice.length, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hpl, hql, hgl, hul, hvl] ; omega)
      as ⟨c7, hc7⟩
    step with sha256_ctx_finish_spec sha _ c7 hc7
      (by simp [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hpl, hql, hgl, hul, hvl] ; omega)
      as ⟨cc, hcc⟩
    have hmsg : [] ++ s1.val ++ s2.val ++ s3.val ++ s4.val ++ s5.val ++ s6.val ++ s7.val =
        [1#u8, 2#u8] ++ p256Sha256.serialize (x • gen) ++ p256Sha256.serialize H ++
          p256Sha256.serialize (x • H) ++ p256Sha256.serialize (n • gen) ++ p256Sha256.serialize (n • H) ++
          [0#u8] := by
      simp [hs1, hs2, hs3, hs4, hs5, hs6, hs7, Array.val_to_slice, hpub, hs, hgamma', hu', hv',
        high.vrf.P256_SUITE, high.vrf.CHALLENGE, Array.make]
    rw [hmsg] at hcc
    have hccl : cc.val.length = 32 := cc.property
    step as ⟨ch, hch, hchl⟩
    have hgen : gen ≠ 0 := generator_ne
    have hnr := vrfNonce_range hn
    have hnn : n % n256 ≠ 0 := by rw [Nat.mod_eq_of_lt hnr.2]; omega
    have hchv : ch.val = vrfChallenge (x • gen) H (x • H) (n • gen) (n • H) := by
      rw [hch, vrfChallenge, pointString_of_ne (nsmul_ne_zero hgen x hxn),
        pointString_of_ne hH0, pointString_of_ne hxH,
        pointString_of_ne (nsmul_ne_zero hgen n hnn), pointString_of_ne (nsmul_ne_zero hH0 n hnn),
        sha256U8, ← hcc, ofBv_bv]
      simp [List.slice, Array.val_to_slice]
    have hchl' : ch.val.length = 16 := by simpa [Slice.length] using hchl
    step with from_bytes_reduced ch (by have := beNat_lt ch.val; rw [hchl'] at this; omega)
      as ⟨r1, s8, hr1, hs8⟩
    subst hr1
    simp only [core.result.Result.expect, bind_ok]
    step with scalar_mul_add h _ x n s8 sx k hs8 hsx hkn as ⟨s9, hs9⟩
    rw [response_mod _ _ _ (challenge_lt _ hchl')] at hs9
    step with Msm.index_mut_to_spec (Array.repeat 81#usize 0#u8) 33#usize (by decide)
      as ⟨s10, back, hl10, hback⟩
    step as ⟨s11, hs11⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s10 s11
      (by simp [hl10, Slice.length, hs11, Array.val_to_slice, hgl]) as ⟨s12, hs12⟩
    step as ⟨s13, back1, h13, hl13, hback1⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s13 ch (by simp [hl13, hchl]) as ⟨s14, hs14⟩
    step as ⟨s15, back2, h15, hl15, hback2⟩
    step with as_bytes_spec _ s9 hs9 as ⟨a3, ha3⟩
    have hal : a3.val.length = 32 := a3.property
    step as ⟨s16, hs16⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ s15 s16
      (by simp [hl15, Slice.length, hs16, Array.val_to_slice, hal]) as ⟨s17, hs17⟩
    step with proof_to_hash_spec sha gamma as ⟨out, hout⟩
    simp only [low.ct.into_public, bind_ok, WP.dspec_ok]
    have hproof : (back2 s17).val = gamma.val ++ ch.val ++ a3.val := by
      have hb : (back s12).val = gamma.val ++ List.replicate 48 0#u8 := by
        rw [hback s12 (by rw [hs12, hs11]; simp [Slice.length, Array.val_to_slice, hgl]), hs12, hs11]
        simp [Array.val_to_slice, Array.repeat]
      have hb1 : (back1 s14).val = gamma.val ++ ch.val ++ List.replicate 32 0#u8 := by
        rw [hback1, hb, hs14, setSlice!_at _ _ _ 33 hgl (by simp [hchl'])]
        simp [hchl']
      rw [hback2, hb1, hs17, hs16, Array.val_to_slice,
        setSlice!_at _ _ _ 49 (by simp [hgl, hchl']) (by simp [hal])]
      simp [hal]
    rw [hE, Option.bind_some, hn, Option.map_some]
    simp only
    refine ⟨_, _, rfl, ?_, ?_⟩
    · rw [hproof, hi, List.take_of_length_le (by simp [hgl, hchl', hal]), hgamma', ha3, hchv]
    · rw [hchv] at hchl'
      rw [hout, vrfProofToHash, decodeProof_mk hxH _ hchl' _ (Nat.mod_lt _ (by decide)), Option.map_some,
        hgamma']

/-! ## Verification, `high::vrf::PublicKey::verify` -/

theorem point_public_mul_sum (h : Runs) {T I : Type}
    (ii : core.iter.traits.collect.IntoIterator T (mid.p256.Point × mid.p256.Scalar) I) (t : T) (it : I)
    (hit : ii.into_iter t = ok it) (xs : List (mid.p256.Point × mid.p256.Scalar))
    (hy : rind.publicSum.Yields ii.iteratorInst.next it xs) (terms : List (C × Nat))
    (hF : List.Forall₂ (fun (pn : C × Nat) (es : mid.p256.Point × mid.p256.Scalar) =>
      ERep pn.1 es.1 ∧ SRep pn.2 es.2) terms xs) (hnz : ∀ pn ∈ terms, pn.1 ≠ 0) :
    mid.p256.Point.public_mul_sum ii t ⦃ o =>
      (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0 = 0 → o = none) ∧
      (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0 ≠ 0 →
        ∃ e, o = some e ∧ ERep (terms.foldl (fun M pn => pn.2 • pn.1 + M) 0) e) ⦄ := by
  have h' := OprfP256.public_mul_sum h ii t it hit xs hy terms hF hnz
  dsimp only [G] at h'
  unfold high.oprf.P256.Insts.RindHighOprfGroupSha256ContextScalarPoint.public_mul_sum at h'
  exact h'

theorem beNat_inj (a b : List U8) (hl : a.length = b.length) (h : beNat a = beNat b) : a = b := by
  have := leNat_inj a.reverse b.reverse (by simp [hl]) h
  simpa using this

/-- The proof's three fields, decoded. -/
theorem decodeProof_split (gs cb sb : List U8) (hg : gs.length = 33) (hc : cb.length = 16)
    (hs : sb.length = 32) :
    vrfDecodeProof (gs ++ cb ++ sb) =
      if beNat sb < n256 then (decompress gs).map fun G => (G, beNat cb, beNat sb) else none := by
  unfold vrfDecodeProof
  have hlen : (gs ++ cb ++ sb).length = 81 := by simp [hg, hc, hs]
  have hd : (gs ++ cb ++ sb).drop 49 = sb := by
    rw [List.append_assoc]; simp [List.drop_append, hg, hc]
  have ht : (gs ++ cb ++ sb).take 33 = gs := by
    rw [List.append_assoc]; simp [hg]
  have hm : ((gs ++ cb ++ sb).drop 33).take 16 = cb := by
    rw [List.append_assoc]; simp [hg, hc]
  simp only [hlen, hd, ht, hm, true_and]

open Classical in
/-- `verify` under a public key that `PublicKey::new` accepted returns RFC
9381's output exactly when the proof verifies, and `BadSignature` otherwise. -/
theorem verify_spec (h : Runs) (sha : Sha256Blocks) (key : high.vrf.PublicKey) (pk : List U8)
    (hk : PubKey key pk) (alpha proof : Slice U8) (hl : alpha.length < 2 ^ 60) :
    high.vrf.PublicKey.verify key alpha proof ⦃ r =>
      match vrfVerify pk alpha.val proof.val with
      | some beta => ∃ out, r = .Ok out ∧ out.bytes.val.take out.len.val = beta
      | none => r = .Err .BadSignature ⦄ := by
  obtain ⟨b, pt, Y, rfl, hb, hY, hpt⟩ := hk
  have hmax : 2 ^ 61 - 1 ≤ maxInput := by unfold maxInput; scalar_tac
  obtain ⟨hYs, hY0⟩ := deserialize_serialize pk Y hY
  unfold high.vrf.PublicKey.verify high.vrf.CHALLENGE_LEN
  step with new_public_spec h
  step with vrf_split_proof 33#usize proof as ⟨parts, hparts⟩
  unfold vrfVerify
  rw [hY, Option.bind_some]
  by_cases hlen : proof.length = 33 + 16 + 32
  · simp only [hlen, ↓reduceIte] at hparts
    obtain ⟨gs, cb, sb, hp, hcat⟩ := hparts
    subst hp
    have hgl : gs.val.length = 33 := gs.property
    have hcl : cb.val.length = 16 := cb.property
    have hsl : sb.val.length = 32 := sb.property
    rw [← hcat, decodeProof_split _ _ _ hgl hcl hsl]
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨s, hs0⟩
    have hsv : s.val = gs.val := by rw [hs0, Array.val_to_slice]
    step with from_compressed h s (by simp [Slice.length, hsv, hgl]) as ⟨o1, ho1⟩
    rw [hsv] at ho1
    split at ho1
    · rename_i G hG
      obtain ⟨eG, rfl, heG⟩ := ho1
      obtain ⟨hGs, hG0⟩ := deserialize_serialize gs.val G hG
      simp only [bind_ok]
      step with vrf_p256_response sb as ⟨o2, ho2⟩
      by_cases hsv' : beNat sb.val < n256
      · simp only [hsv', ↓reduceIte] at ho2
        obtain ⟨sc, ho2, hsc⟩ := ho2
        subst ho2
        simp only [bind_ok]
        step with encode_to_curve_spec h sha b alpha hl as ⟨o3, ho3⟩
        rw [hb] at ho3
        generalize hE : vrfEncodeToCurve pk alpha.val = E at ho3 ⊢
        cases ho3 with
        | none =>
          simp [hsv', hG, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        | @some H bb hr =>
          obtain ⟨hq, hstr⟩ := bb
          obtain ⟨heH, hHs, hH0⟩ := hr
          simp only at heH hHs
          rw [ite_eq_left_of_eq_true _ _ (eq_true hsv'), hG, Option.map_some, Option.bind_some,
            Option.bind_some]
          simp only
          step as ⟨s1, hs1⟩
          have hs1v : s1.val = cb.val := by rw [hs1, Array.val_to_slice]
          have hclt : beNat cb.val < n256 := challenge_lt _ hcl
          step with from_bytes_reduced s1 (by rw [hs1v]; have := beNat_lt cb.val; rw [hcl] at this; omega)
            as ⟨r4, c8, hr4, hc8⟩
          subst hr4
          rw [hs1v, Nat.mod_eq_of_lt hclt] at hc8
          simp only [bind_ok]
          step with scalar_neg _ c8 hc8 as ⟨mc, hmc⟩
          step with point_public_mul_base_add h (beNat sb.val) Y pt _ sc mc hpt hY0 ⟨hsc, hsv'⟩ hmc
            as ⟨o4, hU0, hU⟩
          have hUe : beNat sb.val • gen + ((n256 - beNat cb.val) % n256) • Y =
              beNat sb.val • gen - beNat cb.val • Y := by
            rw [neg_nsmul _ hclt, sub_eq_add_neg]
          rw [hUe] at hU0 hU
          generalize hR : vrfCheck (gs.val ++ cb.val ++ sb.val) Y H G (beNat cb.val) (beNat sb.val) = R
          unfold vrfCheck at hR
          step with map_compressed h
            high.vrf.PublicKey.verify.closure.Insts.CoreOpsFunctionFnOnceTuplePointArrayU833 ()
            (fun _ => rfl) _ o4 hU0 hU as ⟨u, hu⟩
          have hsum := point_public_mul_sum h
            (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter (mid.p256.Point × mid.p256.Scalar) 2#usize)
            (Array.make 2#usize [(hq, sc), (eG, mc)] (by simp)) _ (array_into_iter _)
            [(hq, sc), (eG, mc)] (yields_array (N := 2#usize) _)
            [(H, beNat sb.val), (G, (n256 - beNat cb.val) % n256)]
            (List.Forall₂.cons ⟨heH, hsc, hsv'⟩ (List.Forall₂.cons ⟨heG, hmc⟩ List.Forall₂.nil))
            (by
              intro pn hpn
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hpn
              rcases hpn with rfl | rfl
              · exact hH0
              · exact hG0)
          have hVe : [(H, beNat sb.val), (G, (n256 - beNat cb.val) % n256)].foldl
              (fun M pn => pn.2 • pn.1 + M) 0 = beNat sb.val • H - beNat cb.val • G := by
            simp only [List.foldl_cons, List.foldl_nil, add_zero]
            rw [neg_nsmul _ hclt, sub_eq_add_neg, add_comm]
          rw [hVe] at hsum
          step with hsum as ⟨o5, hV0, hV⟩
          step with map_compressed h
            high.vrf.PublicKey.verify.closure_1.Insts.CoreOpsFunctionFnOnceTuplePointArrayU833 ()
            (fun _ => rfl) _ o5 hV0 hV as ⟨v, hv⟩
          have hql : hstr.val.length = 33 := hstr.property
          have hbl : b.val.length = 33 := b.property
          step with sha256_ctx_new_spec as ⟨c0, hc0⟩
          step as ⟨s2, hs2⟩
          step with sha256_ctx_update_spec sha [] c0 s2 hc0 (by simp [Slice.length, hs2]; omega) as ⟨c1, hc1⟩
          step as ⟨s3, hs3⟩
          step with sha256_ctx_update_spec sha _ c1 s3 hc1 (by simp [Slice.length, hs2, hs3, hbl]; omega)
            as ⟨c2, hc2⟩
          step as ⟨s4, hs4⟩
          step with sha256_ctx_update_spec sha _ c2 s4 hc2 (by simp [Slice.length, hs2, hs3, hs4, hbl, hql]; omega)
            as ⟨c3, hc3⟩
          step as ⟨s5, hs5⟩
          step with sha256_ctx_update_spec sha _ c3 s5 hc3
            (by simp [Slice.length, hs2, hs3, hs4, hs5, hbl, hql, hgl]; omega) as ⟨c4, hc4⟩
          step with point_string_spec _ u hu as ⟨s6, hs6, hual⟩
          step with sha256_ctx_update_spec sha _ c4 s6 hc4
            (by simp [Slice.length, hs2, hs3, hs4, hs5, hbl, hql, hgl]; omega) as ⟨c5, hc5⟩
          step with point_string_spec _ v hv as ⟨s7, hs7, hval⟩
          step with sha256_ctx_update_spec sha _ c5 s7 hc5
            (by simp [Slice.length, hs2, hs3, hs4, hs5, hbl, hql, hgl]; omega)
            as ⟨c6, hc6⟩
          step as ⟨s8, hs8⟩
          step with sha256_ctx_update_spec sha _ c6 s8 hc6
            (by simp [Slice.length, hs2, hs3, hs4, hs5, hs8, hbl, hql, hgl]; omega)
            as ⟨c7, hc7⟩
          step with sha256_ctx_finish_spec sha _ c7 hc7
            (by simp [hs2, hs3, hs4, hs5, hs8, hbl, hql, hgl]; omega)
            as ⟨want, hwant⟩
          have hmsg : [] ++ s2.val ++ s3.val ++ s4.val ++ s5.val ++ s6.val ++ s7.val ++ s8.val =
              [1#u8, 2#u8] ++ p256Sha256.serialize Y ++ p256Sha256.serialize H ++ p256Sha256.serialize G ++
                vrfPointString (beNat sb.val • gen - beNat cb.val • Y) ++
                vrfPointString (beNat sb.val • H - beNat cb.val • G) ++ [0#u8] := by
            simp [hs2, hs3, hs4, hs5, hs6, hs7, hs8, Array.val_to_slice, hb, hYs, hHs, hGs,
              high.vrf.P256_SUITE, high.vrf.CHALLENGE, Array.make]
          rw [hmsg] at hwant
          have hwl : want.val.length = 32 := want.property
          step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 16#usize }
            want.to_slice (by simp [Slice.length, Array.val_to_slice, hwl]) as ⟨w16, hw16, hw16l⟩
          have hwc : w16.val = vrfChallenge Y H G (beNat sb.val • gen - beNat cb.val • Y)
              (beNat sb.val • H - beNat cb.val • G) := by
            rw [hw16, vrfChallenge, pointString_of_ne hY0, pointString_of_ne hH0, pointString_of_ne hG0,
              sha256U8, ← hwant, ofBv_bv]
            simp [List.slice, Array.val_to_slice]
          have hw16l' : w16.val.length = 16 := by simpa [Slice.length] using hw16l
          step with vrf_challenge_eq w16 cb as ⟨beq, hbeq⟩
          have hcond : beq = true ↔ beNat (vrfChallenge Y H G (beNat sb.val • gen - beNat cb.val • Y)
              (beNat sb.val • H - beNat cb.val • G)) = beNat cb.val := by
            rw [hbeq, ← hwc]
            exact ⟨fun e => by rw [e], fun e => beNat_inj _ _ (by rw [hw16l', hcl]) e⟩
          by_cases hc : beNat (vrfChallenge Y H G (beNat sb.val • gen - beNat cb.val • Y)
              (beNat sb.val • H - beNat cb.val • G)) = beNat cb.val
          · have hbt : beq = true := hcond.mpr hc
            rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hR
            subst hR
            simp only [hbt, ↓reduceIte]
            step with proof_to_hash_spec sha gs as ⟨out, hout⟩
            rw [vrfProofToHash, decodeProof_split _ _ _ hgl hcl hsl,
              ite_eq_left_of_eq_true _ _ (eq_true hsv'), hG, Option.map_some, Option.map_some]
            exact ⟨out, rfl, by rw [hout, hGs]⟩
          · have hbf : beq = false := by
              cases beq
              · rfl
              · exact absurd (hcond.mp rfl) hc
            rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hR
            subst hR
            simp only [hbf, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      · simp only [hsv', ↓reduceIte] at ho2
        subst ho2
        simp [hsv', core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · rename_i hG
      subst ho1
      simp [hG, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · simp only [hlen, ↓reduceIte] at hparts
    subst hparts
    have hn : vrfDecodeProof proof.val = none := by
      unfold vrfDecodeProof
      have : ¬ proof.val.length = 81 := by simpa [Slice.length] using hlen
      simp [this]
    simp [hn, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end rind.x86_64.VrfP256
