module
public import Rind.Aarch64.VgStreamAudit
public import Rind.Aarch64.ChaChaSealer
public import Rind.Aarch64.ChaChaApiWitnesses
public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.aarch64
open rind.aarch64.chacha20 rind.aarch64.symmetric

/-! VgStreamAudit supplies the executions of VG's ChaCha20 routines that the
ordinary proofs take as `StreamRuns`. -/

/-- ChaCha20 at every length: RFC 8439's encryption of the buffer under the key,
the block counter, and the nonce, if the counter covers it before it wraps;
otherwise `WrongLength`, with the buffer unchanged. -/
theorem chacha20_apply_keystream (h : RunsCipher) (k : mid.chacha20.ChaCha20)
    (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    k.apply_keystream nonce counter inout ⦃ r inout' =>
      if counter.val + (inout.length + 63) / 64 ≤ 2 ^ 32 then
        r = .Ok () ∧
          bvs inout'.val = chacha20.encrypt (bvs k.key.val) counter.bv (bvs nonce.val) (bvs inout.val)
      else r = .Err .WrongLength ∧ inout' = inout ⦄ :=
  chacha20_apply_keystream_of_runs streamRuns h k nonce counter inout

/-- The public API, from key expansion through any partition and consuming
finish, computes RFC 8439's ciphertext and tag on the accepted pieces. -/
theorem chacha20_poly1305_sealer (runs : RunsCipher) (key : Slice U8)
    (nonce : aead.Nonce) (aad : Slice U8) (pieces : List (Slice U8)) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r =>
      if key.length = 32 then ∃ k, r = .Ok k ∧ aead.Sealer.new k nonce aad ⦃ started =>
        ∃ s, started = .Ok s ∧ ChaChaSeals (spec.bvs key.val) (spec.bvs nonce.bytes.val)
          (spec.bvs aad.val) s [] [] pieces ⦄
      else r = .Err .WrongLength ⦄ :=
  chacha20_poly1305_sealer_of_runs streamRuns runs key nonce aad pieces

namespace witness

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private abbrev nonce : aead.Nonce := ⟨Array.repeat 12#usize 0#u8⟩

theorem chachaCipher (h : RunsCipher) : hypotheses_of% chacha20_apply_keystream :=
  ⟨h, ⟨Array.repeat 32#usize 0#u8⟩, Array.repeat 12#usize 0#u8, 0#u32, bytes 0#usize, trivial⟩

theorem chachaSealer (h : RunsCipher) : hypotheses_of% chacha20_poly1305_sealer :=
  ⟨h, bytes 32#usize, nonce, bytes 13#usize, [bytes 1#usize, bytes 1152#usize], trivial⟩

end witness

end rind.aarch64
