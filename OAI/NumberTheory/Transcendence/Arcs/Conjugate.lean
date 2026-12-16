module

public import Mathlib.Algebra.Star.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs

open Matrix

abbrev Galois := ℂ ≃+* ℂ

variable {ι : Type*}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {σ τ : Galois} {U V : Submodule ℂ (ι → ℂ)} {x : ι → ℂ}

/-- The subspace is real, meaning defined over ℝ. -/
def RealSubspace (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ ⦃x⦄, x ∈ V → star x ∈ V

end OAI.NumberTheory.Transcendence.Arcs
