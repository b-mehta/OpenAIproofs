/-
Modified and combined from openai/math, Apache-2.0 (see LICENSE).
Sources 231fff3d84657fd4e36282e32c099d048bbe6b68,
OAI/LinearAlgebra/SpectralBooks, basenames
TriangleDensity IntervalMoments SphereProjections HemisphereMoments
TriangleMeasure RieszSplit TriangleSpan.
Module port; using the simpler triangle family at the end.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Topology.ContinuousMap.Ordered
public import OAI.LinearAlgebra.SpectralBooks.RieszSplit
public import OAI.LinearAlgebra.SpectralBooks.TriangleMeasure

noncomputable section

/-!
# Density of triangle support functions

On the unit sphere of a finite-dimensional real inner product space, the support functions of
triangles with one vertex at the origin span a dense subspace of the continuous real
functions. Gaussian smoothing recovers even moments on hemispheres and shows that the triangle
integrals determine a finite measure.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ContDiff

section

open scoped RealInnerProductSpace

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Moment determinacy for measures concentrated on a bounded interval -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Determining a sphere measure from half-line projections -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Metric Set
open scoped InnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "S" => sphere (0 : E) 1

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Recovery of a sphere measure from even moments on hemispheres

On the negative hemisphere for a given projection, the squared projection determines
the projection by the negative square root. Its law is compactly supported, so
its moments determine its law. The scalar projections then determine the measure.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Set
open scoped RealInnerProductSpace

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Hemisphere projections determined by triangle supports -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
local notation "Sph" => Metric.sphere (0 : E) 1

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Decomposition of a real continuous functional into positive functionals -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

/-! # Uniform density from separation of finite Borel measures -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open Set MeasureTheory
open scoped CompactlySupported

section

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

end

section
open scoped RealInnerProductSpace

/-- On a Euclidean sphere, triangular support functions (max of two linear forms and zero)
span densely for the uniform norm. -/
public theorem dense_triangles (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Dense (Submodule.span ℝ
      {f | ∃ v w : E, ∀ x : Metric.sphere (0:E) 1,
        (f : C(_, ℝ)) x = max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫}
        : Set C(Metric.sphere (0:E) 1, ℝ)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  apply LinearAlgebra.SpectralBooks.dense_span_of_separates_measures
  intro μ ν _ _ h
  apply LinearAlgebra.SpectralBooks.eq_of_triangle_integrals μ ν
  intro v w
  exact h ⟨fun x => max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫, by fun_prop⟩
    ⟨v,w,fun _ => rfl⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments
