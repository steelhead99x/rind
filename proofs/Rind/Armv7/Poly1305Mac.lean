module
public import Rind.Armv7.Poly1305Finish
public import Rind.Armv7.Poly1305Update
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.armv7.poly1305
open low.arm.poly1305_arm

/-- Apply the translated streaming update once for each caller-supplied slice. -/
def addChunks : Poly1305Neon → List (Slice U8) → Result Poly1305Neon
  | s, [] => ok s
  | s, chunk :: chunks => do
    let s' ← s.add_bytes chunk
    addChunks s' chunks

private theorem chunks_spec (key msg : List U8) (s : Poly1305Neon)
    (hs : StateFor key msg s) (chunks : List (Slice U8)) :
    addChunks s chunks ⦃ out => StateFor key (msg ++ chunks.flatMap (·.val)) out ⦄ := by
  induction chunks generalizing s msg with
  | nil => simpa [addChunks] using hs
  | cons chunk chunks ih =>
    unfold addChunks
    step with update_spec key msg s chunk hs as ⟨s',hs'⟩
    simpa [List.append_assoc] using ih (msg ++ chunk.val) s' hs'

/-- RFC 8439 Poly1305 for the shipped NEON constructor, any sequence of
updates, and the finalizer, including an empty message or empty updates. -/
theorem mac_spec (key : Std.Array U8 32#usize) (hn : low.arm.cpu.HaveNeon)
    (chunks : List (Slice U8)) :
    (do let s ← Poly1305Neon.new key hn
        let s ← addChunks s chunks
        s.finish) ⦃ tag =>
      tag.val.map U8.bv = spec.poly1305.mac (key.val.map U8.bv) ((chunks.flatMap (·.val)).map U8.bv) ⦄ := by
  step with new_state key hn as ⟨s,hs⟩
  step with chunks_spec key.val [] s hs chunks as ⟨s',hs'⟩
  simpa using finish_spec key.val _ s' hs'

end rind.armv7.poly1305
