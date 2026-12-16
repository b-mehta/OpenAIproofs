module

public import OAI.NumberTheory.Transcendence.Arith.Local.Place

/-! # Places of the algebraic closure

When working at p-adic places of the algebraic closure, we usually use
embeddings. Here we make explicit the relation with normalized
absolute values, decomposition and inertia groups.

Normalization: value `1/p` at `p`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField

variable {p : ℕ} [Fact p.Prime]

variable (ι : qbar →+* Qpbar p)

/-- Under `resQ` (which is injective with range exactly the
decomposition group by `resQ_injective`, `mem_range_resQ`),
inertia agrees precisely with inertia for this absolute value:
the elements of the decomposition group acting trivially on the
residue field. -/
theorem mem_inertia_iff_global (g : GQp p) :
    g ∈ inertia p ↔ ∀ x, ‖ι x‖ ≤ 1 → ‖ι (resQ ι g x - x)‖ < 1 := by
  simp only [mem_inertia_iff_norm, map_sub, resQ_apply]
  refine ⟨fun h x => h _, fun h y => ?_⟩
  refine (denseRange_qbar ι).induction_on y (isClosed_imp ?_ ?_) h
  · simpa only [Metric.closedBall, dist_zero_right] using
      IsUltrametricDist.isOpen_closedBall (0 : Qpbar p) one_ne_zero
  · simpa only [Metric.ball, dist_zero_right] using!
      (IsUltrametricDist.isClosed_ball 0 1).preimage
        ((isometry_algHom g.toAlgHom).continuous.sub continuous_id)

end OAI.NumberTheory.Transcendence.Arith.Local
