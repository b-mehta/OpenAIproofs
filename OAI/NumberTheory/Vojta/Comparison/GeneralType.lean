module

public import OAI.NumberTheory.Vojta.Comparison.Variety
public import OAI.NumberTheory.Vojta.Geometry.Birational.Resolution
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BundleProperties
import OAI.NumberTheory.Vojta.KrullDimension

/-! # Resolution and general type -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (logMeaning)

variable {X Y : Scheme.{0}}

attribute [local instance] IsProjective.isProper

lemma projective_iff (f : Y ⟶ X) :
    OAI.NumberTheory.Vojta.Projective f ↔ IsProjective f := by
  unfold OAI.NumberTheory.Vojta.Projective
  have hr : IsProjective f ↔ ∃ (ι : Type) (_ : Finite ι) (g : Y ⟶ PSpace ι),
      IsClosedImmersion (Limits.prod.lift f g) :=
    ⟨fun h => h.embedding, fun h => ⟨h⟩⟩
  rw [hr]
  exact exists_congr fun ι => by rw [PSpace.eq_proj]

end OAI.NumberTheory.Vojta.Comparison
