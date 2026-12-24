module

public import VerifiedGarbage.Impl.Aes.AArch64.Aese
public import VerifiedGarbage.Impl.Tbl.AArch64
meta import VerifiedGarbage.Impl.Aes.AArch64.Aese
meta import VerifiedGarbage.Impl.Tbl.AArch64
import VerifiedGarbage.Proof.Framework.Bitslice.Machine
meta import VerifiedGarbage.Proof.Framework.Bitslice.Machine
import VerifiedGarbage.Proof.Aes.Vector
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Aes.Vector
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.AArch64.Lit

/-!
# AES on AArch64: the entry points, as literals

The code of the key expansion, CTR32 and the block functions, in their
bitsliced and AESE forms, built by functions, as literals
(`materialize_code`): the checks that evaluate it (`lit_decide`,
`taint_decide`, the registration file's `spSafe`) read the literal instead of
building the code again.
-/

@[expose] public section

namespace VG.Impl.Aes.AArch64.Aese
materialize_code expandKey
materialize_code ctr32
materialize_code ctr32To
end VG.Impl.Aes.AArch64.Aese
