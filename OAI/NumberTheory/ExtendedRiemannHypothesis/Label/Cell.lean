module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Base

/-!
# Holding a signal on a polytope

The convexity lemma in `Holds` means we can reason with the
`Cell` operations ignoring the particular choice of generating
set or the particular copies introduced.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View

variable {E X : Type} {V : View Plane E} {x : E → X}

lemma holdsOn_hull_iff {s : Finset Plane} :
    V.center.HoldsOn (Cell.hull s) x ↔ V.center.HoldsOn s x :=
  ⟨fun h => h.subset (fun _ => Cell.mem_hull), fun h => h.insert_zero.convexHull⟩

lemma holdsOn_vertices_iff {K : Cell} :
    V.HoldsOn K.vertices x ↔ V.HoldsOn K x := by
  refine ⟨fun h => ?_, fun h => h.subset K.vertices_subset⟩
  simpa only [K.convexHull_vertices] using h.convexHull

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
