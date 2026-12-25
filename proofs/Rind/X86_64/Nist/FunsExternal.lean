module
public import Rind.X86_64.Funs
public import Rind.X86_64.Nist.Types
@[expose] public section

/-!
The x86_64 NIST curve and ECDSA translation, `Rind.X86_64.Nist.Funs`, leaves
nothing opaque beyond what the target's translation and
`Rind.X86_64.FunsExternal` define, so this module only imports them.
`admin/prove` writes the aarch64 copy by renaming the target.
-/
