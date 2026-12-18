module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Tactic.DeriveFintype
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.FlatSpec

/-!
# Ordinary flat prices for arithmetic transfer in EP

These definitions are for Paper 3 ("EP", e and π) transfer results,
also Paper 4's specialized transfer. For ordinary flat prices we use
`SensorTwo.FlatTest` (also applicable in Paper 1). As we'll detail
separately, these are exactly ordinary flat prices: the direct sum convention
with common formats is harmless by zero-padding; the axioms force all normalizations.
`FTP` is an upper bound on price, i.e., the supremum of log prices.
We use it at nonempty finite layouts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Classical

def FTP {X : Type} (L : Layout Plane X) (T : X → ℂ) (p : ℝ) : Prop :=
  ∀ v : SensorTwo.FlatTest, v.ρ L T ≤ (2 : ℝ) ^ p

/-- Gaussian mean width in the normalization of EP. -/
def width (S : Finset Plane) : ℝ :=
  if h : S.Nonempty then Real.sqrt (2 * Real.pi) *
    (∫ g, S.sup' h (fun x => ⟪g, x⟫) ∂stdGaussian Plane)
  else 0

end OAI.NumberTheory.Transcendence.Tensor.Flat
