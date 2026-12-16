module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological

/-!
# Points of projective space via line bundles

* `HasCoords` iff the sections evaluate to representative vectors at all local points
* An arbitrary ring point has a representative vector iff O(1) pulls back to a trivial line
* `Rep` corresponds exactly to `HasCoords` for the morphism from Spec
-/

public section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {T : Scheme.{0}} {f : T ⟶ PSpace ι} {s : ι → T.Raw}

section

variable {R : Type} [CommRing R] [IsLocalRing R]

theorem isUnit_eval_X (x : (PSpace ι).pt R) (i : ι) :
    IsUnit (x.eval (X i)) ↔ InChart x i := by
  rw [x.eval_def, isUnit_map_iff, isUnit_X, inChart_iff]

theorem rep_eval_X (x : (PSpace ι).pt R) :
    Rep x (fun i => x.eval (X i)) := by
  obtain ⟨i, hi⟩ := exists_inChart x
  refine hi.rep_iff.mpr ⟨(isUnit_eval_X x i).mpr hi, fun j => ?_⟩
  rw [hi.normVec_eq_eval]
  rw [← map_mul]
  apply x.eval_congr
  rw [Pi.mul_apply, (PSpace ι).rawOf_apply _ (inChart_iff.mp hi), X_mul_ratio]

theorem HasCoords.rep (h : HasCoords f s) (x : T.pt R) :
    Rep (f.pt x) (fun i => x.eval (s i)) := by
  obtain ⟨u, hu⟩ := h
  have : (fun i => x.eval (s i)) =
      (Units.map x.eval.toMonoidHom u) • (fun i => (f.pt x).eval (X i)) := by
    funext i
    change x.eval (s i) = x.eval u * (f.pt x).eval (X i)
    rw [x.eval_pt, ← hu, map_mul]
  rw [this]
  exact (rep_eval_X _).unit_smul _

end

theorem HasCoords.rep_ptOs (h : HasCoords f s) (x : T) :
    Rep (f.pt (T.ptOs x)) (fun i => s i x) := by
  simpa only [Scheme.pt.eval_ptOs] using h.rep (T.ptOs x)

end AlgebraicGeometry.PSpace
