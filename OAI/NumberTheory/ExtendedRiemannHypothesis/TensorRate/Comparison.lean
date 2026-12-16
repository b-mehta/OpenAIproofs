module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic

/-!
# Spectral comparison and uniform approximation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

/-- Proposition 3.1: compactness, strict comparison, and equality
of all possible joint evaluations after scalar extension. -/
class Spectral : Prop where
  compact (K S : Type) [Field K] [Finite S] [Nontrivial S] :
    CompactSpace (Point K S)

  strict {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (x y : Obj K S) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ φ : Point K S, φ x < φ y) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, ((Raw.label K id (Fin C)).obj * y^n).Res (x^n)

  extension {K F S : Type} [Field K] [Field F] [Finite S] [Nontrivial S]
    (σ : K →+* F) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ φ : Point F S, ∀ x, φ (Obj.base σ x) = f x

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
