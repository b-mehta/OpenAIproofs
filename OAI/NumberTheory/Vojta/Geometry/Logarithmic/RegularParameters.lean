module

import OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.AlgebraicGeometry.OpenImmersion
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.AffineChart
import OAI.NumberTheory.Transcendence.Geo.Smooth.A1
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.ParameterProduct
public import OAI.NumberTheory.Vojta.Statements
public import OAI.NumberTheory.Transcendence.Geo.SmoothCharts

section
-- merged from OAI.NumberTheory.Vojta.Geometry.Logarithmic.PerfectField

/-!
# SNC over a perfect field, in customary local terms

For smooth finite type we give two equivalences:
* reduced closed subset locally cut out by products of parameters;
* Zariski locally, preimage of coordinate hyperplanes in an étale chart.

We use `SmoothID.local_iff_labels` for the passage from local parameters
to global labels.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Geo.SmoothID

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {D : Set X} {f : X ⟶ S}

open Scheme.IdealSheafData

section

variable {ι : Type} [Fintype ι]

lemma IsLogChart.of_open (p : Y ⟶ X) [IsOpenImmersion p] {y : Y}
    {z : ι → X.Os (p y)}
    (h : IsLogChart (p ≫ f) (p ⁻¹' D) y (p.mapOs y ∘ z)) :
    IsLogChart f D (p y) z := by
  constructor
  · exact (Scheme.Hom.chart_iff_open p y z).mpr h.chart
  · apply ideal_map_injective p y
    rw [← stalk_comap, ← boundaryIdeal_comap, h.eqn,
      Ideal.map_span, Set.image_singleton, map_prod]
    rfl

lemma exists_logChart_of_open (p : Y ⟶ X) [IsOpenImmersion p] {y : Y}
    {w : ι → Y.Os y}
    (h : IsLogChart (p ≫ f) (p ⁻¹' D) y w) :
    ∃ z : ι → X.Os (p y), IsLogChart f D (p y) z := by
  choose z e using fun i => (p.bijective_mapOs y).surjective (w i)
  exact ⟨_, IsLogChart.of_open p ((show p.mapOs y ∘ z = w from funext e).symm ▸ h)⟩

open IsLocalRing

lemma IsLogChart.parameters {x : X} {z : ι → X.Os x} (h : IsLogChart f D x z) :
    ∃ (n : ℕ) (t : Fin n → maximalIdeal (X.Os x)),
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (t i)) ∧
      (boundaryIdeal D).stalk x = Ideal.span {∏ i, (t i).val} := by
  classical
  let p := fun i => ¬ IsUnit (z i)
  let e := (Fintype.equivFin {i // p i}).symm
  let t := fun i => (⟨z (e i), (e i).prop⟩ : maximalIdeal (X.Os x))
  refine ⟨_, t, (h.chart.coord.restrict
    (Subtype.val_injective.comp e.injective)).linearIndependent_jet t, ?_⟩
  have hu : IsUnit (∏ i : {i // ¬ p i}, z i) :=
    Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun i _ => not_not.mp i.prop
  rw [h.eqn, ← Fintype.prod_subtype_mul_prod_subtype p z,
    Ideal.span_singleton_mul_right_unit hu,
    ← e.prod_comp (fun i => z i)]

end

lemma ZariskiLocallyCrossing.exists_logChart [IsReduced S]
    (h : ZariskiLocallyCrossing f D) (x : X) :
    ∃ (n : ℕ) (z : Fin n → X.Os x), IsLogChart f D x z := by
  obtain ⟨U, hx, _, _, _, ha⟩ := h x
  obtain ⟨z, hz⟩ := ha.snc.exists_logChart ⟨x, hx⟩ rfl
  exact ⟨_, exists_logChart_of_open U.ι hz⟩

variable {k : Type} [Field k] [PerfectField k] {π : X ⟶ Sp k} [CompactSpace X]

theorem snc_iff_localParameters :
    SNC π D ↔ Smooth π ∧ IsClosed D ∧ localParameters (boundaryIdeal D) := by
  constructor
  · intro h
    refine ⟨h.smooth, h.isClosed, ?_⟩
    intro x
    obtain ⟨_, hz⟩ := h.exists_logChart x rfl
    exact hz.parameters
  · rintro ⟨_, hD, hp⟩
    obtain ⟨_, _, hs, e⟩ := (local_iff_labels π _).mp hp
    refine ⟨_, _, hs, fun x => ?_⟩
    rw [← mem_support_boundaryIdeal hD, e]
    simp only [mem_support_prod, Finset.mem_univ, true_and]

theorem snc_iff_logChart :
    SNC π D ↔ IsClosed D ∧ ∀ x : X, ∃ (n : ℕ) (z : Fin n → X.Os x), IsLogChart π D x z := by
  refine ⟨fun h => ⟨h.isClosed, fun x => ⟨_, h.exists_logChart x rfl⟩⟩, ?_⟩
  rintro ⟨hD, h⟩
  choose n z hz using h
  exact snc_iff_localParameters.mpr
    ⟨Scheme.Hom.smooth_iff_forall_smoothAt.mpr (fun x => (hz x).chart.coord.smoothAt),
      hD, fun x => (hz x).parameters⟩

theorem snc_iff_zariskiLocallyCrossing :
    SNC π D ↔ ZariskiLocallyCrossing π D :=
  ⟨SNC.zariskiLocallyCrossing, fun h =>
    snc_iff_logChart.mpr ⟨h.etale.nc.isClosed, h.exists_logChart⟩⟩

end OAI.NumberTheory.Vojta.Geometry
end

end

/-!
# NC and SNC by products of parameters
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

section Ring

open Module IsLocalRing

variable {R : Type} [CommRing R] [IsRegularLocalRing R]

private lemma maximalImage :
    (maximalIdeal R).cotangentImage = ⊤ := by
  refine top_unique ?_
  intro v _
  obtain ⟨a, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
  exact Ideal.mem_cotangentImage.mpr ⟨a, a.property, rfl⟩

private lemma full_parameters {ι : Type}
    (b : Basis ι (ResidueField R) (CotangentSpace R))
    (z : ι → maximalIdeal R) (h : ∀ j, b j = jet R (z j))
    (n : ℕ) (i : Fin n → ι) (hi : Function.Injective i) :
    Crossing (Ideal.span {∏ j, (z (i j)).val}) := by
  have := b.linearIndependent.finite
  have hl : LinearIndependent (ResidueField R) (fun j => jet R (z j)) := by
    rw [← funext h]
    exact b.linearIndependent
  refine ⟨ι, inferInstance, fun j => (z j).val, fun _ _ e =>
    hl.injective (congrArg (jet R) (Subtype.ext e)), ?_, ?_, n, i, hi, rfl⟩
  · refine ker_residue.symm.trans (IsRegularLocalRing.ker_eq_span (residue R)
      residue_surjective z (fun i => ker_residue.ge (z i).property) hl ?_)
    rw [ker_residue, Ideal.cotangentRank, maximalImage, finrank_top, finrank_eq_nat_card_basis b]
  · rw [IsRegularLocalRing.dim_eq, embeddingDim, finrank_eq_nat_card_basis b]

lemma parameterEquation_iff (I : Ideal R) :
    Crossing I ↔
      ∃ (n : ℕ) (t : Fin n → maximalIdeal R),
        LinearIndependent (ResidueField R) (fun j => jet R (t j)) ∧
          I = Ideal.span {∏ j, (t j).val} := by
  constructor
  · rintro ⟨ι, _, z, _, hz, hd, n, i, hi, e⟩
    let t : ι → maximalIdeal R := fun j => ⟨z j, hz.ge (Ideal.subset_span ⟨j, rfl⟩)⟩
    let := Fintype.ofFinite ι
    have hl : LinearIndependent (ResidueField R) (fun j => jet R (t j)) := by
      apply linearIndependent_of_top_le_span_of_card_eq_finrank
      · rw [← Ideal.cotangentImage_span_range t]
        change ⊤ ≤ (Ideal.span (Set.range z)).cotangentImage
        rw [← hz, maximalImage]
      · rw [IsRegularLocalRing.dim_eq, embeddingDim, Nat.card_eq_fintype_card] at hd
        exact_mod_cast hd.symm
    exact ⟨n, t ∘ i, hl.comp i hi, e⟩
  · rintro ⟨n, t, h, rfl⟩
    let b := Basis.sumExtend h
    choose z e using fun j => (maximalIdeal R).toCotangent_surjective (b (.inr j))
    refine full_parameters b (Sum.elim t z) ?_ n Sum.inl Sum.inl_injective
    rintro (j|j)
    · unfold b
      rw [Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
      rfl
    · exact (e j).symm

end Ring

open Scheme.IdealSheafData

variable {X : Scheme.{0}}

private lemma shrink_eq {I J : X.IdealSheafData} [IsLocallyNoetherian X] {x : X}
    (e : I.stalk x = J.stalk x) :
    ∃ U : X.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := by
  obtain ⟨s, h, ho, hx⟩ := mem_nhds_iff.mp
    ((I.fg.fgAt x).eventually_eq (J.fg.fgAt x) e)
  let U : X.Opens := ⟨s, ho⟩
  refine ⟨U, hx, ext_stalk (fun y => ?_)⟩
  have : I.stalk (U.ι y) = J.stalk (U.ι y) := h y.property
  rw [stalk_comap, stalk_comap, this]

open AffineSpace

variable {k : Type} [Field k] [PerfectField k] {I : X.IdealSheafData} {D : Set X}

private lemma exists_prod (π : X ⟶ Sp k) [Smooth π] {x : X}
    (h : Crossing (I.stalk x)) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsOpenImmersion p ∧ x ∈ Set.range p ∧
      ∃ (n : ℕ) (J : Fin n → Y.IdealSheafData), (p ≫ π).SNC J ∧ I.comap p = ∏ j, J j := by
  have := π.isRegularLocalRing x
  obtain ⟨n, t, hl, e⟩ := (parameterEquation_iff _).mp h
  obtain ⟨U, hx, a, _, ha, ht⟩ := (((π.smoothAt x).coord_iff_jet t).mpr hl).exists_affineSpace
  let J := fun j : Fin n => (coordIdeal (Sp k) j).comap a
  have hs : (U.ι ≫ π).SNC J := ha ▸ ((snc_coordIdeal (Fin n) (Sp k)).precomp a)
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ π)
  let y : U.toScheme := ⟨x, hx⟩
  let φ : X.Os x →+* U.toScheme.Os y := U.ι.mapOs y
  obtain ⟨V, hy, eV⟩ := shrink_eq (I := I.comap U.ι) (J := ∏ j, J j) (x := y) (by
    rw [stalk_comap]
    change (I.stalk x).map φ = _
    rw [e, Ideal.map_span, Set.image_singleton, map_prod,
      ← Ideal.prod_span_singleton, stalk_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show J j = (coordIdeal (Sp k) j).comap a from rfl, stalk_comap_coordIdeal]
    exact congrArg (fun a : U.toScheme.Os y => Ideal.span {a}) (ht j).symm)
  refine ⟨_, V.ι ≫ U.ι, inferInstance, ⟨⟨_, hy⟩, rfl⟩, ?_⟩
  rw [Category.assoc, comap_comp, eV, comap_prod]
  exact ⟨_, _, hs.precomp _, rfl⟩

open OAI.NumberTheory.Transcendence.Geo.SmoothID

omit [PerfectField k] in
private lemma parameterSNC_iff_local (π : X ⟶ Sp k) [Smooth π] :
    ParameterSNC I ↔ localParameters I := by
  refine forall_congr' (fun x => ?_)
  have := π.isRegularLocalRing x
  exact parameterEquation_iff _

variable {π : X ⟶ Sp k}

omit [PerfectField k] in
lemma SNC.parameterSNC (h : SNC π D) : ParameterSNC (boundaryIdeal D) := by
  have := h.smooth
  rw [parameterSNC_iff_local π]
  intro x
  obtain ⟨_, hz⟩ := h.exists_logChart x rfl
  exact hz.parameters

omit [PerfectField k] in
lemma NC.parameterNC (h : NC π D) : ParameterNC (boundaryIdeal D) := by
  intro x
  obtain ⟨_, p, hp, ⟨y, rfl⟩, hs⟩ := h x
  refine ⟨_, p, hp, y, rfl, ?_⟩
  rw [← boundaryIdeal_comap]
  exact hs.parameterSNC y

lemma ParameterSNC.parameterNC (h : ParameterSNC I) : ParameterNC I := by
  intro x
  refine ⟨_, 𝟙 X, inferInstance, x, rfl, ?_⟩
  rw [comap_id]
  exact h x

lemma ParameterNC.exists_snc (π : X ⟶ Sp k) [Smooth π] (h : ParameterNC I) (x : X) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧ x ∈ Set.range p ∧
      SNC (p ≫ π) (p ⁻¹' I.support) ∧
      I.comap p = boundaryIdeal (p ⁻¹' I.support) := by
  obtain ⟨_, a, _, y, rfl, hy⟩ := h x
  obtain ⟨_, b, _, ⟨z, rfl⟩, _, J, hJ, e⟩ := exists_prod (a ≫ π) hy
  rw [← comap_comp] at e
  have hm : ∀ t, t ∈ (b ≫ a) ⁻¹' I.support ↔ ∃ j, t ∈ (J j).support := by
    intro t
    rw [Set.mem_preimage]
    change _ ∈ I.support ↔ _
    rw [← mem_support_comap, e, mem_support_prod]
    simp only [Finset.mem_univ, true_and]
  refine ⟨_, b ≫ a, inferInstance, ⟨z, rfl⟩, ?_, ?_⟩
  · rw [Category.assoc]
    exact ⟨_, _, hJ, hm⟩
  · rw [boundaryIdeal_eq_prod hJ hm]
    exact e

lemma ParameterNC.nc (π : X ⟶ Sp k) [Smooth π] (h : ParameterNC I) : NC π I.support := by
  intro x
  obtain ⟨_, _, hp, hx, hs, _⟩ := h.exists_snc π x
  exact ⟨_, _, hp, hx, hs⟩

lemma ParameterNC.eq (π : X ⟶ Sp k) [Smooth π] (h : ParameterNC I) :
    I = boundaryIdeal I.support := by
  apply ext_stalk
  intro x
  obtain ⟨_, p, _, ⟨y, rfl⟩, _, e⟩ := h.exists_snc π x
  apply ideal_map_injective p y
  rw [← stalk_comap, ← stalk_comap, ← boundaryIdeal_comap, e]

theorem parameterNC_iff (π : X ⟶ Sp k) [Smooth π] :
    ParameterNC I ↔ NC π I.support ∧ I = boundaryIdeal I.support :=
  ⟨fun h => ⟨h.nc π, h.eq π⟩, fun ⟨h, e⟩ => e.symm ▸ h.parameterNC⟩

theorem nc_iff_parameterNC [Smooth π] :
    NC π D ↔ IsClosed D ∧ ParameterNC (boundaryIdeal D) := by
  refine ⟨fun h => ⟨h.isClosed, h.parameterNC⟩, fun ⟨hD, h⟩ => ?_⟩
  simpa only [coe_support_boundaryIdeal, hD.closure_eq] using h.nc π

theorem snc_iff_parameterSNC [Smooth π] [CompactSpace X] :
    SNC π D ↔ IsClosed D ∧ ParameterSNC (boundaryIdeal D) := by
  rw [snc_iff_localParameters, parameterSNC_iff_local π,
    and_iff_right (inferInstance : Smooth π)]

theorem parameterSNC_iff (π : X ⟶ Sp k) [Smooth π] [CompactSpace X] :
    ParameterSNC I ↔ SNC π I.support ∧ I = boundaryIdeal I.support := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => e.symm ▸ h.parameterSNC⟩
  have e := h.parameterNC.eq π
  exact ⟨snc_iff_parameterSNC.mpr ⟨I.support.isClosed, e ▸ h⟩, e⟩

end OAI.NumberTheory.Vojta.Geometry
