module

public import VerifiedGarbage.Proof.Framework.Mem
public import VerifiedGarbage.Spec.Cbc
public import VerifiedGarbage.Impl.AesCbc.X86_64
public import VerifiedGarbage.Proof.Framework.Block
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Taint
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Aes.X86_64.CodeLit
import VerifiedGarbage.Proof.Aes.X86_64.Lit
import VerifiedGarbage.Proof.Framework.Contract
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub

/-!
# AES-CBC on x86-64: the code between the calls

The straight-line pieces of `encBody` and `decBody`, run once each:
`xorInto .r13 .r12` (the block at `r13` XORed with the chaining value) and
`copy` (a block copied, as two words), with their memories as explicit
writes (`xorMem`, `copyMem`, `Proof/AesCbc/Mem.lean`).
-/

@[expose] public section

namespace VG.Proof.AesCbc.X86_64

open VG VG.X86_64 VG.X86_64.RegUpd VG.Impl.AesCbc.X86_64
open VG.Spec.Aes (bytesAt)

theorem offset_nat (i : Nat) : BitVec.ofInt 64 (i : Int) = BitVec.ofNat 64 i := rfl

/-! ## Runs -/

end VG.Proof.AesCbc.X86_64
