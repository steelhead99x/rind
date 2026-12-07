module
@[expose] public section

/-!
# rind's Linux build

`admin/prove` checks the objects of the `aarch64-unknown-linux-gnu` build, so
rind's proofs of its copies of aws-lc's routines, the HOL Light one of
`bn_mul_mont` and the Lean ones of the NEON ChaCha20-Poly1305 seal and open,
are of those objects. Where `admin/apple-bytes` cannot show that Apple's build
holds the same bytes, the axioms restating those proofs take `LinuxBuild`.
-/

namespace rind.aarch64

/-- rind's build is the `aarch64-unknown-linux-gnu` target's, whose objects
`admin/prove` checks: the proofs of aws-lc's `bn_mul_mont` and of rind's copy
of its NEON ChaCha20-Poly1305 seal and open cover them, not Apple's copies.
Nothing states it: a caller on another target must not claim it. -/
opaque LinuxBuild : Prop

end rind.aarch64
