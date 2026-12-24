module

public import VerifiedGarbage.Impl.AesCbc.X86_64
public import VerifiedGarbage.Proof.Aes.X86_64.BlocksVariant
public import VerifiedGarbage.Proof.AesCbc.X86_64.Call
import VerifiedGarbage.Proof.AesCbc.X86_64.CT
import VerifiedGarbage.Proof.AesCbc.X86_64.Body
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit

/-!
# AES-CBC on x86-64: `Verified`

Correctness and constant time (for any implementation `v` of the block
functions; decryption four blocks at a time, `DecGroup.lean`, then one at a
time), a state satisfying the precondition, and the shared contracts of
`Spec/Cbc/Contract.lean` (with 8 bytes of stack, for the return address of
the call of the block function).
-/

@[expose] public section

namespace VG.Proof.AesCbc.X86_64

open VG VG.X86_64 VG.Impl.AesCbc.X86_64

/-- A state satisfying the precondition (with no blocks). -/
def sat : State where
  gpr r := match r with
    | .rdi => 0x1000 | .rsi => 10 | .rdx => 0x2000 | .rcx => 0x3000 | .r9 => 0x4000 | .rsp => 0x8000 | _ => 0
  cf := none
  zf := none
  sf := none
  of := none
  mem _ := 0
  rd := [⟨0x1000, 240⟩]
  wr := [⟨0x2000, 16⟩, ⟨0x3000, 0⟩, ⟨0x4000, 2176⟩]

end VG.Proof.AesCbc.X86_64
