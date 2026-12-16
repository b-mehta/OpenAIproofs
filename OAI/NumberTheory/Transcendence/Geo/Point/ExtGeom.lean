module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Geometric points over fields

If `X` locally finite type over field `k`, then points over
any alg closed extension `K` surject onto closed points, so are
dense. If `X` reduced, morphisms to separated targets are determined
by their action on geometric points.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}} {k K : Type u} [Field k] [Field K]

namespace Scheme.Hom

variable [IsAlgClosed K]

set_option maxHeartbeats 800000 in
lemma exists_geom_of_locallyClosed (π : X ⟶ Sp k) [LocallyOfFiniteType π]
    (i : (Sp k).pt K) {U : Set X} (hne : U.Nonempty) (hc : IsLocallyClosed U) :
    ∃ p : π.fiberPt i, p.val.support ∈ U := by
  have := LocallyOfFiniteType.jacobsonSpace (pullback.snd π i.hom)
  have h : ((pullback.fst π i.hom) ⁻¹' U).Nonempty := by
    obtain ⟨x,hx⟩ := hne
    have : x ∈ Set.range (pullback.fst π i.hom) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨IsLocalRing.closedPoint K, Subsingleton.elim ..⟩
    obtain ⟨y,rfl⟩ := this
    exact ⟨y,hx⟩
  obtain ⟨y,hy,hy'⟩ := nonempty_inter_closedPoints h (hc.preimage (continuous _))
  refine ⟨⟨⟨pointOfClosedPoint (pullback.snd π i.hom) y hy' ≫ pullback.fst ..⟩,
    Scheme.pt.ext ?_⟩, ?_⟩
  · change (_ ≫ _) ≫ _ = _
    erw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp,
      Category.id_comp]
  · change (_ ≫ _ : Sp K ⟶ X) (IsLocalRing.closedPoint K) ∈ U
    erw [comp_apply, pointOfClosedPoint_apply]
    exact hy

end Scheme.Hom

end AlgebraicGeometry
