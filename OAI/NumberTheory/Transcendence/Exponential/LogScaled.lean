module

public import OAI.NumberTheory.Transcendence.Arith.Scale.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Independence with moving coefficients for logarithms, exponentials. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Arith

def LogAIScaled.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
    ∀ σ : Scale, AlgebraicIndependent σ.S (σ.ι ∘ ℓ)

end OAI.NumberTheory.Transcendence.Exponential
