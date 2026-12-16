module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic

/-!
# Spatial geometry

For ordinary prices; and modularity persisting where applicable.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice
open scoped Classical

def JointConvexity : Prop :=
  ∀ {K S T : Type} [Field K] (p : Rates K T)
    (x : Obj K S) (f g h : S → T) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
    (∀ i, p.d (f i) (h i) ≤ t * p.d (f i) (g i)) →
    (∀ i, p.d (h i) (g i) ≤ (1 - t) * p.d (f i) (g i)) →
    p (Obj.map h x) ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
