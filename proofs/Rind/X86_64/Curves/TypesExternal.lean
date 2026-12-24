module
public import Rind.X86_64.Curve25519.Types
public import Rind.X86_64.Nist.Types
@[expose] public section

/-! The types the x86_64 cross-curve translation, `Rind.X86_64.Curves.Funs`,
leaves opaque, which it reaches as its sibling families' translations and the
target's define them: `admin/prove` opens the siblings' namespaces in the
translation, below its own and the target's. -/
