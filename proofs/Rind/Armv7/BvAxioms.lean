module
public meta import Lean

/-!
`#bv_axioms`, the pin `Rind/Armv7/Axioms.lean` puts on theorems that rest on
`bv_decide`'s axioms, too many to list. It is a module of its own since Lean
runs an `init` only where its module is imported.
-/

public meta section

namespace Rind.Armv7

open Lean Elab Command

/-- Registers `bvAxiomsExt`. `initialize` would name this itself, with a name
`leanexport` cannot read, so `admin/external-kernels` could not export it. -/
def registerBvAxiomsExt : IO (SimplePersistentEnvExtension Name (Array Name)) :=
  registerSimplePersistentEnvExtension {
    name := `Rind.Armv7.bvAxiomsExt, addEntryFn := Array.push, addImportedFn := fun _ => #[] }

/-- The axioms the module's `#bv_axioms` found under their theorems, for
`admin/axiom-pins.lean`. Resolving the theorem's name again after the build
could find another theorem, declared after the pin. -/
@[init registerBvAxiomsExt]
opaque bvAxiomsExt : SimplePersistentEnvExtension Name (Array Name)

/-- Fails unless the theorem rests only on Lean's axioms, `bv_decide`'s, and
the ones named after it. -/
elab "#bv_axioms " id:ident extra:ident* : command => do
  let thm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let allowed ← liftCoreM <| extra.toList.mapM (realizeGlobalConstNoOverloadWithInfo ·.raw)
  let axs ← liftCoreM <| collectAxioms thm
  let other := axs.filter fun a =>
    a != ``propext && a != ``Classical.choice && a != ``Quot.sound && !allowed.contains a &&
      (a.toString.splitOn "._native.bv_decide.ax_").length != 2
  unless other.isEmpty do throwError "{thm} depends on axioms: {other}"
  for a in axs do modifyEnv (bvAxiomsExt.addEntry · a)

end Rind.Armv7
