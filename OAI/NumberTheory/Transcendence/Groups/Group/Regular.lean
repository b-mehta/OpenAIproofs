module

public import OAI.NumberTheory.Transcendence.Groups.Affine.Regular

/-!
# Regularity for group operations

Instances of regular group operations on subgroups and regularity of
homomorphisms built via some basic operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

variable {X Y Z : Type} [Preaffine X] [Preaffine Y] [Preaffine Z]

section Subgroup

variable [Group X]

instance [RegularMul X] (G : Subgroup X) : RegularMul G where
  regular_mul := regular_subtype_iff.mpr (regular_fst.subtype_val.mul regular_snd.subtype_val)

instance [RegularInv X] (G : Subgroup X) : RegularInv G where
  regular_inv := regular_subtype_iff.mpr regular_subtype_val.inv

@[fun_prop] theorem regular_subgroup_subtype (G : Subgroup X) : Regular G.subtype :=
  regular_subtype_val

end Subgroup

/-! ### Constructions of homomorphisms -/

section

variable [MulOneClass X] [MulOneClass Y] [MulOneClass Z]

@[fun_prop]
theorem regular_monoidHom_fst : Regular (MonoidHom.fst X Y) := regular_fst

end

end OAI.NumberTheory.Transcendence.Groups
