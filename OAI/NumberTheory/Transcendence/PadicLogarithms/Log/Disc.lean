module
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The radius of convergence of the p-adic exponential. -/

@[expose] public section

/-- `p ^ (-1/(p-1))`. -/
noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))
