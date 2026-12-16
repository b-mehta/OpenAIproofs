module

public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.Transcendence.Eff.Search

/-!
# Effectivity with finite types

`listAll`, `finData`, finite-domain functions, equivalences; bounded
quantification and more semidecision rules.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ### Finite enumeration -/

@[effect] theorem can_listAll_bool : Can (listAll Bool) := by
  eff_use [false,true]
  · eff
  · rintro (_|_) <;> simp

end OAI.NumberTheory.Transcendence.Effective
