module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The logarithmic root discriminant -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ABC

open NumberField Real

/-- The logarithmic root discriminant. -/
def logRootDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / Module.finrank ℚ K

end OAI.NumberTheory.ABC
