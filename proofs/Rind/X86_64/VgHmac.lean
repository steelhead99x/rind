module
public import Rind.X86_64.Hmac
public import Rind.X86_64.Sha512
public import Rind.VgPbkdf2
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# pyca/verified-garbage's HMAC-SHA-384 and HMAC-SHA-512 key setup on x86_64

With AVX-512 FP16 (and the AVX-512 VL, AVX2, and BMI features VG's routines
list), `high::hash::Sha{384,512}::hmac_states` calls VG's
`vg_hmac_sha{384,512}_init_avx512`, which `admin/import-vg` vendors, and reads
the hash value of each state it keys. The axioms below restate VG's contract
for them, `VG.Spec.Hmac.Instance.initAnyKeyContract` of `sha384I` and
`sha512I`, which VG's Lean proof establishes of the routines' machine code
(`VerifiedGarbage.Proof.Variants.MdHash.X86_64.Sha512Avx512`, `init384` and
`init512`, at the revision `proofs/verified-garbage` pins): the two streaming
states represent `K₀ ⊕ ipad` and `K₀ ⊕ opad`, where `K₀` is the key made from
the `key_len` bytes by FIPS 198-1 §4's steps 1 to 3. A streaming state
represents a message (`VG.Spec.Sha512.Repr`) when its first 64 bytes are the
hash value, eight little-endian words, `compressList` of the initial value over
the message's whole blocks, which for one block is the state HMAC's keyed
states hold; this file reads that as the wrapper's result.

Trusted: the restatements, and that `low::x86_64::hmac_vg` passes the routine
the key's pointer and length and two 192-byte states, then reads each state's
first eight words as its hash value. The translated Rust counts the one block
each state has absorbed.
Its precondition holds for every call safe Rust makes: `key` is a shared
borrow and each state a local, so none overlaps another or the stack, and
`HaveFp16ForVgHmac` exists only once the CPU check has found the features.

`high::hash::Sha{384,512}::hmac_states` returns none on every CPU and target
without that check, so these hold vacuously where VG's routine does not run.
-/

namespace rind.x86_64

/-- The key `K₀` of VG's HMAC over `vgh`, whose blocks have 128 bytes. -/
abbrev vgPad (vgh : List Byte → List Byte) (key : List Byte) (pad : Byte) : List Byte :=
  VG.Spec.Hmac.xorPad (VG.Spec.Hmac.blockKey ⟨128, vgh⟩ key) pad

/-- `vg_hmac_sha384_init_avx512`, through the wrapper: the two states are the
hash values of VG's `Repr` of `K₀ ⊕ ipad` and `K₀ ⊕ opad`, one block each. VG's
contract is `VG.Spec.Hmac.Instance.initAnyKeyContract` of `sha384I`, which
`init384` proves of the machine code, for a key of any length as
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Hmac/AnyKey.lean#L26 (`initPostOut_local`) states it:
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MdHash/X86_64/Sha512Avx512.lean#L33, registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MdHash/X86_64.lean#L211. The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/HmacSha384/X86_64.lean#L43. The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Pbkdf2/Md/X86_64/ScrubStream.lean#L178. -/
axiom vg_hmac_sha384_init_avx512_spec (key : Slice U8) :
    low.x86_64.hmac_vg.sha384 key ⦃ r => ∀ inner outer, r = some (inner, outer) →
      inner.val.map (·.bv) = (VG.Spec.Sha512.compressList VG.Spec.Sha512.H0_384
        (vgPad VG.Spec.Sha512.sha384 (key.val.map (·.bv)) VG.Spec.Hmac.ipad)
        ((vgPad VG.Spec.Sha512.sha384 (key.val.map (·.bv)) VG.Spec.Hmac.ipad).length / 128)).toList ∧
      outer.val.map (·.bv) = (VG.Spec.Sha512.compressList VG.Spec.Sha512.H0_384
        (vgPad VG.Spec.Sha512.sha384 (key.val.map (·.bv)) VG.Spec.Hmac.opad)
        ((vgPad VG.Spec.Sha512.sha384 (key.val.map (·.bv)) VG.Spec.Hmac.opad).length / 128)).toList ⦄

/-- `vg_hmac_sha512_init_avx512`, as for SHA-384, with `sha512I` and `init512`, whose contract
is `VG.Spec.Hmac.Instance.initAnyKeyContract`, stated of a key of any length as
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Hmac/AnyKey.lean#L26 (`initPostOut_local`), and proven of the machine code at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MdHash/X86_64/Sha512Avx512.lean#L35, registered at
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Variants/MdHash/X86_64.lean#L217. The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Artifacts/HmacSha512/X86_64.lean#L43. The pinned declarations also include
https://github.com/pyca/verified-garbage/blob/7768cb5e97290ca61f29e75e8f22f4b267023554/lean/VerifiedGarbage/Proof/Pbkdf2/Md/X86_64/ScrubStream.lean#L178. -/
axiom vg_hmac_sha512_init_avx512_spec (key : Slice U8) :
    low.x86_64.hmac_vg.sha512 key ⦃ r => ∀ inner outer, r = some (inner, outer) →
      inner.val.map (·.bv) = (VG.Spec.Sha512.compressList VG.Spec.Sha512.H0_512
        (vgPad VG.Spec.Sha512.sha512 (key.val.map (·.bv)) VG.Spec.Hmac.ipad)
        ((vgPad VG.Spec.Sha512.sha512 (key.val.map (·.bv)) VG.Spec.Hmac.ipad).length / 128)).toList ∧
      outer.val.map (·.bv) = (VG.Spec.Sha512.compressList VG.Spec.Sha512.H0_512
        (vgPad VG.Spec.Sha512.sha512 (key.val.map (·.bv)) VG.Spec.Hmac.opad)
        ((vgPad VG.Spec.Sha512.sha512 (key.val.map (·.bv)) VG.Spec.Hmac.opad).length / 128)).toList ⦄

private theorem map_bv_injective : Function.Injective (List.map (fun x : U64 => x.bv)) :=
  List.map_injective_iff.2 fun x y h => by cases x; cases y; simp_all

theorem bv_ofBv (l : List Byte) : bv (ofBv l) = l := by
  simp [bv, ofBv, List.map_map]

/-- VG's `K₀` is rind's `keyBlock`, for hashes that agree on the key. -/
theorem blockKey_eq (vgh H : List Byte → List Byte) (key : List Byte) (h : vgh key = H key) :
    VG.Spec.Hmac.blockKey ⟨128, vgh⟩ key = keyBlock H 128 key := by
  simp only [VG.Spec.Hmac.blockKey, keyBlock]
  by_cases hk : key.length ≤ 128
  · simp [hk, Nat.not_lt.mpr hk]
  · simp [hk, Nat.lt_of_not_le hk, h]

/-- A state holding the hash value of VG's `Repr` of `k0 ⊕ pad`, one block, has
absorbed it. -/
theorem absorbed_of_vg (iv : List U64) (Hv : VG.Spec.Sha512.HashValue)
    (hH : Hv.toList = iv.map (·.bv)) (m : List Byte) (hm : m.length = 128)
    (st : mid.sha2.Sha512State)
    (h1 : st.h.val.map (·.bv) = (VG.Spec.Sha512.compressList Hv m (m.length / 128)).toList)
    (hn : st.nblocks.val = 1) : ∃ P : List U8, Sha512Absorbed iv P st ∧ bv P = m := by
  refine ⟨ofBv m, ⟨?_, ?_⟩, bv_ofBv m⟩
  · apply map_bv_injective
    have := vg.sha512_compressList (ofBv m) iv Hv hH
    have hb : (ofBv m).map (·.bv) = m := bv_ofBv m
    rw [h1, ← this, hb]
    have hl : (ofBv m).length = m.length := by simp [ofBv]
    rw [hl]
  · simp [ofBv, hn, hm]

/-- What `HmacKeyed` needs of a pair of states VG keyed. -/
theorem hmacKeyed_of_vg {Self C : Type} (iv : List U64) (Hv : VG.Spec.Sha512.HashValue)
    (hH : Hv.toList = iv.map (·.bv)) (vgh H : List Byte → List Byte) (key : List Byte)
    (hhash : vgh key = H key) (hlen : (keyBlock H 128 key).length = 128)
    (k : high.hmac.HmacKey Self C mid.sha2.Sha512State) (inner outer : mid.sha2.Sha512State)
    (hki : k.inner = inner) (hko : k.outer = outer)
    (hi : inner.h.val.map (·.bv) = (VG.Spec.Sha512.compressList Hv
      (vgPad vgh key VG.Spec.Hmac.ipad) ((vgPad vgh key VG.Spec.Hmac.ipad).length / 128)).toList)
    (hin : inner.nblocks.val = 1)
    (ho : outer.h.val.map (·.bv) = (VG.Spec.Sha512.compressList Hv
      (vgPad vgh key VG.Spec.Hmac.opad) ((vgPad vgh key VG.Spec.Hmac.opad).length / 128)).toList)
    (hon : outer.nblocks.val = 1) :
    HmacKeyed (Sha512Absorbed iv) H 128 key k := by
  unfold HmacKeyed
  rw [hki, hko]
  have hk := blockKey_eq vgh H key hhash
  have hl : ∀ pad, (vgPad vgh key pad).length = 128 := by
    intro pad
    simp only [vgPad, VG.Spec.Hmac.xorPad, List.length_map, hk, hlen]
  obtain ⟨ki, hki, hbi⟩ := absorbed_of_vg iv Hv hH (vgPad vgh key VG.Spec.Hmac.ipad) (hl _) inner hi hin
  obtain ⟨ko, hko, hbo⟩ := absorbed_of_vg iv Hv hH (vgPad vgh key VG.Spec.Hmac.opad) (hl _) outer ho hon
  refine ⟨ki, ko, hki, hko, ?_, ?_⟩
  · rw [hbi]; simp [vgPad, VG.Spec.Hmac.xorPad, VG.Spec.Hmac.ipad, hk]
  · rw [hbo]; simp [vgPad, VG.Spec.Hmac.xorPad, VG.Spec.Hmac.opad, hk]

/-- VG's hash of `key`, over spec bytes, is rind's. -/
theorem vg_sha512_bytes (key : List Byte) :
    VG.Spec.Sha512.sha512 key = sha512Bytes key := by
  have := vg.sha512_eq (ofBv key)
  have e : (ofBv key).map (fun x => x.bv) = key := bv_ofBv key
  rw [e] at this
  rw [this]
  rfl

theorem vg_sha384_bytes (key : List Byte) :
    VG.Spec.Sha512.sha384 key = sha384Bytes key := by
  have := vg.sha384_eq (ofBv key)
  have e : (ofBv key).map (fun x => x.bv) = key := bv_ofBv key
  rw [e] at this
  rw [this]
  rfl

/-- `HmacKey::with_key` keys HMAC-SHA-384 as `HmacKey::new` does. -/
theorem key_sha384_spec (hc : RunsSha512) (key : Slice U8) (hk : key.length ≤ maxInput) :
    high.hmac.HmacKey.with_key Sha384Hash key ⦃ k =>
      HmacKeyed (Sha512Absorbed sha384Iv) sha384Bytes 128 (bv key.val) k ⦄ := by
  simp only [high.hmac.HmacKey.with_key, Sha384Hash,
    high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State,
    high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.hmac_states,
    mid.sha2.Sha512State.hmac_sha384, hc.held, bind_ok, Std.bind_assoc]
  apply WP.spec_bind (vg_hmac_sha384_init_avx512_spec key)
  rintro (_ | ⟨inner, outer⟩) hr
  · simp only [core.option.Option.map_none, bind_ok]
    exact hmac_key_new_spec (sha384_hashSpec hc) key hk
  · obtain ⟨hi, ho⟩ := hr inner outer rfl
    simp only [core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State,
      P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State.call_once,
      mid.sha2.Sha512State.after_pads]
    simp only [bind_ok, core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [
      high.hash.HashSha384Sha384ContextSha384State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha384StateSha384State,
      high.hash.HashSha384Sha384ContextSha384State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha384StateSha384State.call_once]
    erw [bind_ok, bind_ok, WP.spec_ok]
    exact hmacKeyed_of_vg sha384Iv VG.Spec.Sha512.H0_384 rfl VG.Spec.Sha512.sha384 sha384Bytes
      (bv key.val) (vg_sha384_bytes _) (keyBlock_length (sha384_hashSpec hc) _) _ _ _ rfl rfl
      hi rfl ho rfl

/-- `HmacKey::with_key` keys HMAC-SHA-512 as `HmacKey::new` does. -/
theorem key_sha512_spec (hc : RunsSha512) (key : Slice U8) (hk : key.length ≤ maxInput) :
    high.hmac.HmacKey.with_key Sha512Hash key ⦃ k =>
      HmacKeyed (Sha512Absorbed sha512Iv) sha512Bytes 128 (bv key.val) k ⦄ := by
  simp only [high.hmac.HmacKey.with_key, Sha512Hash,
    high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State,
    high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.hmac_states,
    mid.sha2.Sha512State.hmac_sha512, hc.held, bind_ok, Std.bind_assoc]
  apply WP.spec_bind (vg_hmac_sha512_init_avx512_spec key)
  rintro (_ | ⟨inner, outer⟩) hr
  · simp only [core.option.Option.map_none, bind_ok]
    exact hmac_key_new_spec (sha512_hashSpec hc) key hk
  · obtain ⟨hi, ho⟩ := hr inner outer rfl
    simp only [core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State,
      P.Insts.CoreOpsFunctionFnOnceTuplePairArrayU648ArrayU648PairSha512StateSha512State.call_once,
      mid.sha2.Sha512State.after_pads]
    simp only [bind_ok, core.option.Option.map_some, bind_tc_eq, Std.bind_assoc]
    dsimp only [
      high.hash.HashSha512Sha512ContextSha512State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha512StateSha512State,
      high.hash.HashSha512Sha512ContextSha512State.hmac_states.closure.Insts.CoreOpsFunctionFnOnceTuplePairSha512StateSha512StatePairSha512StateSha512State.call_once]
    erw [bind_ok, bind_ok, WP.spec_ok]
    exact hmacKeyed_of_vg sha512Iv VG.Spec.Sha512.H0_512 rfl VG.Spec.Sha512.sha512 sha512Bytes
      (bv key.val) (vg_sha512_bytes _) (keyBlock_length (sha512_hashSpec hc) _) _ _ _ rfl rfl
      hi rfl ho rfl

end rind.x86_64
