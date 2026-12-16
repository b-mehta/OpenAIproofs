import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Width
import OAI.LinearAlgebra.SpectralBooks.Width
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Mean width on arbitrary finite sets

Extend the spectral mean width to the empty set by zero.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open MeasureTheory ProbabilityTheory OAI.LinearAlgebra.SpectralBooks
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  {S T : Finset E}

theorem W_eq (h : S.Nonempty) : W S = meanWidth S h :=
  dite_eq_left h

@[simp] theorem W_empty : W (∅ : Finset E) = 0 :=
  dite_eq_right Finset.not_nonempty_empty

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
