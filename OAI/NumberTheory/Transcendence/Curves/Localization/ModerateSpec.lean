module

import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import OAI.NumberTheory.Transcendence.Curves.Punctured

/-!
# Moderate growth version of localization (specification)

With a *global* growth condition one can get exact norm inequalities
and doesn't need the `Extends` test. In fact this result can be used
to supply the latter test for other bundles sharing the same geometry.

* `ModerateClaim`: main ingredient.
* `ModerateClaim.with_multiplier`: allow a weight in the growth
  bound (e.g., a polynomial clearing poles).
-/

@[expose] public noncomputable section

open Path.Homotopic.Quotient

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

/-- Extra exponent allowed in the moderate bound. -/
def extra (A : Finset ℂ) : ℕ := 1000 * (A.card + 2)

end OAI.NumberTheory.Transcendence.Curves.Kernel
