module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Headline statements for the exponential program

Statements from P3 and P4, also relevant to P2 and P1. Here we just concern ourselves
with π, exponentials and logarithms; the results involving less elementary constants
are stated separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential

open Complex

/-- P2 cor:four-exp (part: first sentence). -/
def LogAI.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, exp (ℓ i) ∈ qbar) → LinearIndependent ℚ ℓ →
    AlgebraicIndependent qbar ℓ

end OAI.NumberTheory.Transcendence.Exponential
