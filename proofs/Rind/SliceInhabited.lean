module
public import Aeneas
@[expose] public section

/-! The empty slice as `Slice`'s default, so that `l[i]!` reads a list of
slices. -/

namespace rind

instance instInhabitedSlice {α : Type} : Inhabited (Aeneas.Std.Slice α) := ⟨Aeneas.Std.Slice.new α⟩

end rind
