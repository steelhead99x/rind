module
@[expose] public section

/-!
# rind's Linux build

`admin/prove` checks the objects of the `x86_64-unknown-linux-gnu` build, so
rind's HOL Light proofs of aws-lc's routines are of those objects. Where
`admin/apple-bytes` cannot show that Apple's build holds the same bytes, the
axioms restating those proofs take `LinuxBuild`.
-/

namespace rind.x86_64

/-- rind's build is the `x86_64-unknown-linux-gnu` target's, whose objects
`admin/prove` checks: the HOL Light proofs of aws-lc's SSSE3 ChaCha20 and its
AES-NI AES-CTR and AES-CBC cover them, not Apple's copies, and a musl build
is outside them too. Nothing states it: a caller on another target must not
claim it. -/
opaque LinuxBuild : Prop

end rind.x86_64
