module
@[expose] public section

/-!
# rind's Linux build

`admin/prove` checks the objects of the `aarch64-unknown-linux-gnu` build, so
rind's HOL Light proof of its copy of aws-lc's `bn_mul_mont` is of those
objects. `admin/apple-bytes` cannot show that Apple's build holds the same
bytes, so the axiom restating that proof takes `LinuxBuild`.
-/

namespace rind.aarch64

/-- rind's build is the `aarch64-unknown-linux-gnu` target's, whose objects
`admin/prove` checks: the proof of aws-lc's `bn_mul_mont` covers them, not
Apple's copy.
Nothing states it: a caller on another target must not claim it. -/
opaque LinuxBuild : Prop

end rind.aarch64
