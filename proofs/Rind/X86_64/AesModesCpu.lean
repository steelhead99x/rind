module
public import Rind.X86_64.Types
@[expose] public section

open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64

/-!
The VAES dispatch checks return one of two options based on the CPU
features. The options are opaque. Each proof handles both results.

```rust
impl HaveVaesForVgAesCtr {
    pub(crate) fn check() -> Option<Self> {
        has(AVX | SSSE3 | AES | AVX2 | VAES).then_some(Self(()))
    }
}

impl HaveVaesForAesCbc {
    pub(crate) fn check() -> Option<Self> {
        has(AVX | AES | AVX2 | VAES).then_some(Self(()))
    }
}

```
-/

opaque aesCtrVaesCpu : Option low.x86_64.cpu.HaveVaesForVgAesCtr
opaque aesCbcVaesCpu : Option low.x86_64.cpu.HaveVaesForAesCbc

/-- The CTR feature check gives a token exactly when its features are available. -/
def low.x86_64.cpu.HaveVaesForVgAesCtr.check : Result (Option low.x86_64.cpu.HaveVaesForVgAesCtr) :=
  ok aesCtrVaesCpu

/-- The CBC feature check gives a token exactly when its features are available. -/
def low.x86_64.cpu.HaveVaesForAesCbc.check : Result (Option low.x86_64.cpu.HaveVaesForAesCbc) :=
  ok aesCbcVaesCpu

end rind.x86_64
