module

public import OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # Excision pairs and valuation points -/
@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z X' Y' Z' : Scheme.{u}}
variable {i : Z ⟶ X} {f : Y ⟶ X}
variable {V : Type u} [CommRing V]

section Val

variable [IsDomain V] [ValuationRing V]

lemma Scheme.Hom.existsUnique_val (f : Y ⟶ X) [hf : IsProper f]
    {K : Type u} [Field K] [Algebra V K] [IsFractionRing V K]
    (x : X.pt V) (y : Y.pt K) (e : f.pt y = x.map (algebraMap V K)) :
    ∃! z, f.pt z = x ∧ z.map (algebraMap V K) = y := by
  let s : ValuativeCommSq f := { R := V, K := K, i₁ := y.hom, i₂ := x.hom,
                                  commSq := ⟨congrArg pt.hom e⟩ }
  rw [IsProper.eq_valuativeCriterion] at hf
  obtain ⟨u⟩ := hf.1.1.1 s
  let d : s.commSq.LiftStruct := u.default
  exact ⟨⟨d.l⟩, ⟨pt.ext d.fac_right, pt.ext d.fac_left⟩, fun z h =>
    pt.ext <| congrArg CommSq.LiftStruct.l <| u.uniq
      ⟨z.hom, congrArg pt.hom h.2, congrArg pt.hom h.1⟩⟩

end Val

end AlgebraicGeometry
