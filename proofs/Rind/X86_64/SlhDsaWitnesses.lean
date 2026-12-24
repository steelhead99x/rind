module
public import Rind.HypothesisWitness
public import Rind.X86_64.Sha256Witnesses
public import Rind.X86_64.SlhDsaKeys
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec.slhdsa
namespace rind.x86_64.witness.slh
open rind.x86_64.slhdsa SlhDsaApi SlhDsaGlue

private abbrev Bytes := Std.Array U8
private def byteArray (n : Usize) : mid.util.ByteArray (Bytes n) where
  corecloneCloneInst := { clone := ok }
  corefmtDebugInst := ⟨fun _ f => ok (core.result.Result.Ok (), f)⟩
  coreconvertAsRefSelfSliceU8Inst := Array.Insts.CoreConvertAsRefSlice U8 n
  coreconvertAsMutSelfSliceU8Inst := Array.Insts.CoreConvertAsMutSlice U8 n
  corepanicunwind_safeUnwindSafeInst := ⟨⟩
  corepanicunwind_safeRefUnwindSafeInst := ⟨⟩
  zeroed := ok (Array.repeat n 0#u8)

-- FIPS 205's SHA2-128s parameters and RFC 9909's algorithm identifier.
private def params : mid.slhdsa.Params Unit (Bytes 32#usize) (Bytes 64#usize) where
  SHAKE := ok false
  N := ok 16#usize
  H := ok 63#usize
  D := ok 7#usize
  A := ok 12#usize
  K := ok 14#usize
  HP := ok 9#usize
  LEN := ok 35#usize
  FORS_LEN := ok 2912#usize
  XMSS_LEN := ok 704#usize
  SIG_LEN := ok 7856#usize
  corefmtDebugInst := ⟨fun _ f => ok (core.result.Result.Ok (), f)⟩
  corepanicunwind_safeUnwindSafeInst := ⟨⟩
  corepanicunwind_safeRefUnwindSafeInst := ⟨⟩
  utilByteArrayPublicKeyInst := byteArray 32#usize
  utilByteArraySecretKeyInst := byteArray 64#usize

private def alg : high.signature.slh_dsa.ParameterSet Unit (Bytes 32#usize) (Bytes 64#usize) :=
  ⟨ok ⟨toStr "SLH-DSA-SHA2-128s", ⟨Array.make 16#usize
    ([96#u8, 134#u8, 72#u8, 1#u8, 101#u8, 3#u8, 4#u8, 3#u8, 20#u8] ++ List.replicate 7 0#u8)
    (by decide), 9#usize⟩⟩, params⟩

private theorem constants : Consts params sha2_128s := by
  constructor
  · rfl
  all_goals exact ⟨_, rfl, rfl⟩

private theorem member : sha2_128s ∈ all := by simp [all]
private theorem pk : IsBytes params.utilByteArrayPublicKeyInst := ⟨rfl, rfl, rfl⟩
private theorem sk : IsBytes params.utilByteArraySecretKeyInst := ⟨rfl, rfl, rfl⟩
private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice

-- BEGIN x86_64
abbrev Checks := Sha256Checks ∧ ∃ t, low.x86_64.cpu.HaveSha256.check = ok t
private theorem blocks (h : Checks) : Sha256Blocks := sha256Blocks h.1
private theorem glue (h : Checks) : Glue := ⟨h.2⟩
-- END x86_64
/- BEGIN aarch64
abbrev Checks := Sha256Checks
private theorem blocks (h : Checks) : Sha256Blocks := sha256Blocks h
private theorem glue (_h : Checks) : Glue := ⟨⟩
END aarch64 -/

private theorem fill {n : Usize} (hf : getrandom.Returns n) :
    ∃ r, ∃ out : Slice U8, out.length = n.val ∧ ∀ s : Slice U8, s.val = List.replicate n.val 0#u8 →
      getrandom.fill s = ok (r, out) := by
  obtain ⟨r, out, hr⟩ := getrandom.fill_returns hf
  refine ⟨r, out, by simpa [Slice.length] using getrandom.fill_length hr, ?_⟩
  intro s hs
  rw [show s = (Array.repeat n 0#u8).to_slice by apply Slice.ext; simp [hs]]
  exact hr

theorem verify (h : Checks) (h5 : RunsSha512) (h3 : RunsSha3) (he : ∃ e, low.entry.Entry.new_public = ok e) :
    hypotheses_of% SlhDsaApi.api_verify_spec :=
  ⟨blocks h, h5, h3, he, Unit, _, _, alg, sha2_128s, member, constants, glue h, pk,
    Array.repeat 32#usize 0#u8, empty, empty, empty,
    by simp [empty, Slice.length, maxInput, U64.max_eq], /- armv7: by decide, -/ trivial⟩

theorem load (h : Checks) (h5 : RunsSha512) (h3 : RunsSha3) :
    hypotheses_of% SlhDsaSign.from_secret_key_spec :=
  ⟨blocks h, h5, h3, (blocks h).entry, Unit, _, _, params, sha2_128s, member, constants, glue h, sk, rfl,
    (Array.repeat 64#usize 0#u8).to_slice, trivial⟩

theorem newKey : hypotheses_of% SlhDsaSign.new_panic_free :=
  ⟨Unit, Bytes 64#usize, _, alg, pk, empty, trivial⟩

theorem spki : hypotheses_of% SlhDsaSign.spki_panic_free :=
  ⟨Unit, Bytes 64#usize, _, alg, pk, ⟨_, rfl⟩, empty, trivial⟩

theorem pkcs8 (h : Checks) (h5 : RunsSha512) (h3 : RunsSha3) :
    hypotheses_of% SlhDsaSign.pkcs8_panic_free :=
  ⟨blocks h, h5, h3, (blocks h).entry, Unit, _, _, alg, sha2_128s, member, constants, glue h, pk, rfl,
    sk, rfl, ⟨_, rfl⟩, empty, trivial⟩

theorem generate (h : Checks) (h5 : RunsSha512) (h3 : RunsSha3) (hf : getrandom.Returns 48#usize) :
    hypotheses_of% SlhDsaSign.api_generate_spec := by
  obtain ⟨r, out, hl, hr⟩ := fill hf
  exact ⟨blocks h, h5, h3, (blocks h).entry, Unit, _, _, alg, sha2_128s, member, constants, glue h, pk, rfl,
    sk, rfl, r, out, hl, hr, trivial⟩

theorem sign (h : Checks) (h5 : RunsSha512) (h3 : RunsSha3) (hf : getrandom.Returns 16#usize) :
    hypotheses_of% SlhDsaSign.api_sign_spec := by
  obtain ⟨r, out, hl, hr⟩ := fill hf
  exact ⟨blocks h, h5, h3, (blocks h).entry, Unit, _, _, alg, sha2_128s, member, constants, glue h, sk, rfl,
    ⟨⟨Array.repeat 64#usize 0#u8⟩, Array.repeat 32#usize 0#u8⟩, empty, empty,
    by simp [empty, Slice.length, maxInput, U64.max_eq], /- armv7: by decide, -/
    r, out, hl, hr, trivial⟩

end rind.x86_64.witness.slh
