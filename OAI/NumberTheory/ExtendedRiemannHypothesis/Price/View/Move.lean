module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.API
public import Mathlib.Topology.Order.WithTop

/-!
# Movement with views

* Cost to copy locally held data to another site.
* Continuity of the general site map.
* Scaling site positions under a cold price.

More precise movement bounds for general site maps are available
directly via `Price.cost_map` and `Price.move`.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor View

variable {S K X Y : Type} [Field K] [Finite X]
  {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

theorem ColdPrice.cost_hom (p : ColdPrice K) (V : View Plane X) (T : X → K)
    {a : ℝ} (ha : 0 < a) :
    p.cost (V.map (a • ·)) T = scaleBot a (p.cost V T) := by
  rw [Price.cost_map, p.hom _ _ ha]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
