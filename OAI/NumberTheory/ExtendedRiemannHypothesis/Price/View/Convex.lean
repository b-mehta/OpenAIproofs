module

import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint.Convex
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API
public import Mathlib.Topology.Order.WithTop
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
# Convexity in site placement with views

Convenience API in terms of `Price.cost`, and the subadditive form
for cold prices.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K X : Type} [Field K] [Finite X] {v : AbsoluteValue K ℝ}

namespace Price

theorem convexOn_cost (p : PlanePrice v) (V : View S X) (T : X → K) :
    ConvexOn ℝ Set.univ (fun f => (p.cost (V.map f) T).unbotD 0) := by
  simp only [cost_map]
  exact p.convexOn_real ..

theorem cost_translation (p : PlanePrice v) (V : View Plane X) (T : X → K) (z : Plane) :
    p.cost (V.map (· + z)) T = p.cost V T := by
  rw [cost_map, p.val_translation]
  rfl

end Price

end OAI.NumberTheory.ExtendedRiemannHypothesis
