module

public import Mathlib.Logic.Equiv.Prod

/-! # Swapping the last two coordinates of a triple -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

variable (A B C : Type*)

/-- Flip the last two coordinates. -/
def prodRightComm : (A × B) × C ≃ (A × C) × B :=
  (Equiv.prodAssoc ..).trans
    ((Equiv.prodCongr (.refl _) (Equiv.prodComm ..)).trans (Equiv.prodAssoc ..).symm)

end OAI.NumberTheory.Transcendence
