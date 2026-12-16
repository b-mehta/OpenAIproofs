module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-! # Smooth coordinates, charts and the tangent criterion

* Every partial coordinate system is finite and can be extended to a chart:
  `Coord.finite`, `Coord.exists_chart`. In particular a smooth morphism
  has étale coordinates locally: `SmoothAt.exists_chart`, `SmoothAt.exists_affineSpace`.
  Relative dimension is locally constant.
* At a smooth point, the coordinate property is equivalent to surjectivity
  on tangent spaces, the chart property to bijectivity. Similarly for
  smoothness and étaleness of any morphism between smooth schemes,
  `smoothAt_iff_surjective_relD`, `etaleAt_iff_bijective_relD`.
  These tests work even with points valued in a local ring.
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter Topology

namespace RingHom
open Function

variable {R A B K : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Field K]
    {f : R →+* A} {ι : Type*} {z : ι → A}

lemma formalCoord_iff_surjective_evalPi (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (x : A →+* B) [IsLocalHom x] :
    f.FormalCoord z ↔ Surjective (Tangent.evalPi f x z) := by
  refine ⟨fun h => h.surjective_evalPi x, fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom x›
  refine FormalCoord.of_linearMap (R := R) (S := B) hf fun v => ?_
  obtain ⟨d, hd⟩ := h v
  obtain ⟨l, rfl⟩ := (Tangent.cotangentEquiv R A B).surjective d
  exact ⟨l, fun i => (Tangent.cotangentEquiv_apply ..).symm.trans (congrFun hd i)⟩

lemma unramCoord_iff_injective_evalPi (ft : f.EssFiniteType)
    (x : A →+* K) [IsLocalHom x] :
    f.UnramCoord z ↔ Injective (Tangent.evalPi f x z) := by
  refine ⟨fun h _ _ e => h.ext_tangent (congrFun e), fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A K) := ‹IsLocalHom x›
  refine UnramCoord.of_linearMap (R := R) (K := K) fun l hl =>
    (Tangent.cotangentEquiv R A K).injective (h ?_)
  rw [map_zero, map_zero]
  exact funext fun i => (Tangent.cotangentEquiv_apply l (z i)).trans (hl i)

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {x : X}
  {ι : Type*} {z : ι → X.Os x}

lemma Coord.card_le (h : f.Coord x z) : Nat.card ι ≤ f.rdim x :=
  h.formal.card_le h.fpAt.essFiniteType

lemma Coord.exists_chart (h : f.Coord x z) :
    ∃ t : Fin (f.rdim x - Nat.card ι) → X.Os x, f.Chart x (Sum.elim z t) := by
  obtain ⟨t, ht⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨t, h.fpAt, ht⟩

lemma Chart.rdim_eq (h : f.Chart x z) : f.rdim x = Nat.card ι :=
  h.formal.rdim_eq

lemma SmoothAt.exists_chart (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Os x, f.Chart x z := by
  obtain ⟨z, hz⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨z, h.fpAt, hz⟩

lemma SmoothAt.exists_chart_raw (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Raw,
      (∀ i, X.RegAt x (z i)) ∧ f.Chart x (fun i => z i x) := by
  obtain ⟨z, hz⟩ := h.exists_chart
  choose t ht et using fun i => X.exists_regAt (z i)
  exact ⟨t, ht, by simpa only [et]⟩

lemma SmoothAt.eventually_rdim (h : f.SmoothAt x) :
    ∀ᶠ y in 𝓝 x, f.rdim y = f.rdim x := by
  obtain ⟨z, hz, hc⟩ := h.exists_chart_raw
  exact (hc.eventually z hz).mono fun y hy => hy.rdim.trans (Nat.card_fin _)

lemma isLocallyConstant_rdim (f : X ⟶ S) [Smooth f] :
    IsLocallyConstant f.rdim :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x => (f.smoothAt x).eventually_rdim

end AlgebraicGeometry.Scheme.Hom
