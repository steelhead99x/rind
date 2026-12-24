module
public import Rind.HypothesisWitness
public import Rind.X86_64.ChaCha20Poly1305
public import Rind.X86_64.ChaCha20Cipher
public import Rind.X86_64.ChaCha20Poly1305Separate
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.x86_64.witness
open rind.x86_64.chacha20

private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice
abbrev Entry := ∃ e, low.entry.Entry.new_secret = ok e
abbrev Held := low.entry.Entry.assert_held = ok ()
abbrev Sse41 := ∃ s, low.x86_64.cpu.HaveSse41.check = ok s

theorem onePass (hs : ∃ s, low.x86_64.cpu.HaveSse41.check = ok (some s)) :
    hypotheses_of% one_pass := by
  obtain ⟨s, _⟩ := hs
  exact ⟨s, none, Array.repeat 32#usize 0#u8, Array.repeat 12#usize 0#u8, empty,
    (Array.repeat 64#usize 0#u8).to_slice, by decide, by decide, trivial⟩

theorem chachaGeneric : hypotheses_of% generic.cipher_spec :=
  ⟨Array.repeat 8#usize 0#u32, Array.repeat 4#usize 0#u32, empty, trivial⟩

end rind.x86_64.witness
