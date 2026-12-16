module

public import OAI.NumberTheory.Transcendence.Shared.IsPoly
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import OAI.NumberTheory.Transcendence.Shared.TensorPower
/-!
# Tensor powers of harmonic metrics

Includes polynomiality, positivity, derivative API and a general
functoriality principle for harmonic connections.

Also gives a subharmonic mean inequality with equality case, both
general and specialized to the log-energy of a harmonic metric.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix TPower Filter
open scoped Matrix.Norms.Elementwise

variable {m n p q d : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [Fintype d] [DecidableEq d]

namespace TPower

open MatrixApprox
variable {a b : d → Type*}

section
omit [Fintype m] [Fintype n] [DecidableEq d]
variable {R : Type*} [CommMonoid R] [TopologicalSpace R] [ContinuousMul R]

@[fun_prop] lemma continuous_piKronecker :
    Continuous (fun v : ∀ k, Matrix (a k) (b k) R => piKronecker v) := by
  refine continuous_matrix fun i j => ?_
  simp only [piKronecker_apply]
  fun_prop

end

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]
variable {R : Type*} [NormedCommRing R] [NormedAlgebra 𝕜 R]
variable [∀ k, Fintype (a k)] [∀ k, Fintype (b k)]

lemma fderiv_piKronecker (v w : ∀ k, Matrix (a k) (b k) R) :
    fderiv 𝕜 piKronecker v w = ∑ k, piKronecker (Function.update v k (w k)) := by
  let L : ContinuousMultilinearMap 𝕜 (fun k => Matrix (a k) (b k) R) _ :=
    ⟨piKroneckerMulti.restrictScalars 𝕜, continuous_piKronecker⟩
  exact (DFunLike.congr_fun (L.hasFDerivAt v).fderiv w).trans (L.linearDeriv_apply v w)

@[fun_prop]
lemma isPoly_piKronecker : IsPoly 𝕜 (fun v : ∀ k, Matrix (a k) (b k) R => piKronecker v) :=
  IsPoly.matrix_iff.mpr fun i j => IsPoly.prod fun k _ => (IsPoly.eval k).entry (i k) (j k)

end TPower

end OAI.NumberTheory.Transcendence
