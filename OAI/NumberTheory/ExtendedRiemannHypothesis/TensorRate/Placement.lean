module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic

/-!
# Sites and distances

Ordinary spectral functionals; prose of §3 and transport / width estimates.
Compare TensorPrice.Labels and also Tensor.Flat.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical
variable {K S T I J : Type} [Field K]

/-- Edges (a j,b j) meet every cut separating two vertices of f. -/
def Spans (f : I → S) (a b : J → S) : Prop :=
  ∀ c : Set S, (∀ j, a j ∈ c ↔ b j ∈ c) → ∀ i i', (f i ∈ c ↔ f i' ∈ c)

/-- Restriction content; besides the cost estimates. -/
structure Wiring (K S : Type) [Field K] : Prop where
  tree {I J : Type} [Finite I] [Fintype J]
    (f : I → S) (a b : J → S) (h : Spans f a b)
    (X : Type) [Finite X] [Nonempty X] :
    (∏ j, (Raw.edge K (a j) (b j) X).obj).Res (Raw.label K f X).obj

  join (a b c : S) (X : Type) [Finite X] [Nonempty X] :
    ((Raw.edge K a b X).obj * (Raw.edge K b c X).obj).Res
      (Raw.edge K a c X).obj

/-- Cost laws. -/
structure PlacementRules (p : Rates K S) : Prop where
  width_mono {I J : Type} [Finite I] [Finite J] (f : I → S) (g : J → S)
    (h : Set.range f ⊆ Set.range g) : p.width f ≤ p.width g
  width_pair (a b : S) : p.width (cond · a b) = p.d a b

class Placements : Prop where
  rules {K S : Type} [Field K] (p : Rates K S) : PlacementRules p

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
