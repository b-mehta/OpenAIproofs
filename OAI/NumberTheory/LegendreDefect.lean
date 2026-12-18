module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace OAI.NumberTheory

/-- Defect in Legendre's formula: `j / (p - 1) - v_p(j!)`, the base-`p` digit sum of `j` over `p - 1`. -/
noncomputable def legendreDefect (p j : ℕ) : ℝ := (j : ℝ) / ((p : ℝ) - 1) - padicValNat p j.factorial

end OAI.NumberTheory
