module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Calculus of matrix exponentials

Includes analyticity with the elementwise matrix norm, derivative at zero
and along lines, and characterization of a one-parameter subgroup by its
derivative at zero.
-/

public section

namespace OAI.NumberTheory.Transcendence.MExp

open Matrix NormedSpace

variable {ι 𝕜 K : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [RCLike K]
  [NormedAlgebra 𝕜 K]

theorem hasSum (A : Matrix ι ι K) :
    HasSum (fun n => (n.factorial : K)⁻¹ • A ^ n) (exp A) := by
  open scoped Matrix.Norms.Operator in
  simpa only [expSeries_apply_eq] using! expSeries_hasSum_exp (𝕂 := K) A

end OAI.NumberTheory.Transcendence.MExp
