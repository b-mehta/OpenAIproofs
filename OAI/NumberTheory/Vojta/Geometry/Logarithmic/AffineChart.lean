module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Determinant
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.NormalCrossings
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Coordinates
public import OAI.NumberTheory.Transcendence.Geo.Ideal.AffineSpace
import OAI.NumberTheory.Transcendence.Geo.Smooth.A1

section
-- merged from OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalGenerator

/-!
# Local generators of the log canonical bundle
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

/-- Étale coordinates whose product cuts out precisely the reduced boundary.
The coordinates other than those required for the boundary will be units at `x`. -/
structure IsLogChart (f : X ⟶ S) (D : Set X) (x : X) {ι : Type} [Fintype ι]
    (z : ι → X.Os x) : Prop where
  chart : f.Chart x z
  eqn : (boundaryIdeal D).stalk x = Ideal.span {∏ i, z i}

open KaehlerDifferential

/-- Dlog determinant gives a local generator, under a fixed choice of identification
of the generic line with the top exterior power of Kähler differentials. -/
def ChartGeneratorThm : Prop :=
  ∀ {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp k} {D : Set X}, SNC π D →
    letI := π.spFn.toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
      (∀ x : X, π.rdim x = n) ∧ c ≠ 0 ∧
      ∀ (x : X) (z : Fin n → X.Os x), IsLogChart π D x z →
      ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧
        X.atGen u.val = c * b.det (fun i =>
          (X.toFn x (z i))⁻¹ • KaehlerDifferential.D k X.Fn (X.toFn x (z i)))

end OAI.NumberTheory.Vojta.Geometry
end
end

end

section
-- merged from OAI.NumberTheory.Vojta.Geometry.Logarithmic.Chart

/-!
# Local boundary coordinate systems

We find log charts on relative SNC pairs over reduced bases.
Differential independence in all characteristics is built into the definitions.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {x : X} {ι : Type} [Fintype ι]

open Scheme.IdealSheafData
open scoped nonZeroDivisors

namespace IsLogChart

variable {z : ι → X.Os x}

lemma reindex {κ : Type} [Fintype κ] (h : IsLogChart f D x z) (e : κ ≃ ι) :
    IsLogChart f D x (z ∘ e) :=
  ⟨h.chart.reindex e, (e.prod_comp z).symm ▸ h.eqn⟩

lemma regular (h : IsLogChart f D x z) (i : ι) : z i ∈ (X.Os x)⁰ :=
  h.chart.coord.mem_nonZeroDivisors i

lemma ne_zero (h : IsLogChart f D x z) (i : ι) : z i ≠ 0 :=
  nonZeroDivisors.ne_zero (h.regular i)

lemma isUnit_off (h : IsLogChart f D x z) (hD : IsClosed D) (hx : x ∉ D) (i : ι) :
    IsUnit (z i) := by
  rw [← mem_support_boundaryIdeal hD, mem_support_iff_stalk_ne_top, not_ne_iff,
    h.eqn, Ideal.span_singleton_eq_top] at hx
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem z (Finset.mem_univ i)) hx

lemma associated (h : IsLogChart f D x z) (hc : (boundaryIdeal D).IsCartier) :
    Associated (boundarySection D x) (∏ i, z i) := by
  obtain ⟨u, hu, e⟩ := exists_unit_of_span_eq ((cuts_boundary hc).regular hc x)
    (((cuts_boundary hc).stalk x).symm.trans h.eqn)
  exact ⟨hu.unit, (mul_comm _ _).trans e⟩

open Filter Topology

lemma eventually (w : ι → X.Raw) (h : IsLogChart f D x fun i => w i x)
    (hw : ∀ i, X.RegAt x (w i)) (hc : (boundaryIdeal D).IsCartier) :
    ∀ᶠ y in 𝓝 x, IsLogChart f D y fun i => w i y := by
  have hr : X.RegAt x (∏ i, w i) := (X.regAtSubring x).prod_mem fun i _ => hw i
  filter_upwards [h.chart.eventually w hw,
    (hc.fg.fgAt x).eventually_eq (fgAt_span_singleton hr)
      (by rw [Finset.prod_apply]; exact h.eqn)] with y hy he
  exact ⟨hy, by rw [he, Finset.prod_apply]⟩

end IsLogChart

open KaehlerDifferential

omit [Fintype ι] in
private lemma exists_chart_unit {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    {φ : R →+* A} {κ : Type} {z : ι → A} {t : κ → A}
    (h : φ.FormalChart (Sum.elim z t)) :
    ∃ t' : κ → A, φ.FormalChart (Sum.elim z t') ∧ ∀ j, IsUnit (t' j) := by
  classical
  let := φ.toAlgebra
  have h' : (algebraMap R A).FormalChart (Sum.elim z t) := h
  have : ∀ j, ∃ a, IsUnit a ∧ KaehlerDifferential.D R A (t j) = KaehlerDifferential.D R A a := by
    intro j
    by_cases hu : IsUnit (t j)
    · exact ⟨_, hu, rfl⟩
    · have hv := IsLocalRing.isUnit_or_isUnit_of_add_one
        (show (t j + 1) + -(t j) = 1 by simp)
      exact ⟨_, hv.resolve_right (fun h' => hu (by simpa using h'.neg)), by simp⟩
  choose t' ht' hd using this
  refine ⟨t', RingHom.FormalChart.of_basis h'.formallySmooth h'.basis ?_, ht'⟩
  intro i
  rw [h'.basis_apply]
  cases i
  · rfl
  · exact hd _

open Scheme.Hom

lemma stalk_prod_active (I : ι → X.IdealSheafData) [Fintype (active x I)]
    {z : active x I → X.Os x} (hz : ∀ i : active x I, (I i).stalk x = Ideal.span {z i}) :
    (∏ i, I i).stalk x = Ideal.span {∏ i, z i} := by
  classical
  rw [stalk_prod, ← Ideal.prod_span_singleton]
  let s := Finset.univ.filter fun i => x ∈ (I i).support
  rw [← Finset.prod_subset (Finset.subset_univ s), Finset.prod_subtype s
    (p := fun i => x ∈ (I i).support) (by simp [s])]
  · exact Finset.prod_congr rfl fun i _ => hz i
  · intro i _ hi
    have : x ∉ (I i).support := fun h => hi (by simp [s, h])
    rw [mem_support_iff_stalk_ne_top, not_ne_iff] at this
    rw [this, Ideal.one_eq_top]

lemma extends_logChart {z : ι → X.Os x} (h : f.Coord x z)
    (he : (boundaryIdeal D).stalk x = Ideal.span {∏ i, z i}) :
    ∃ (κ : Type) (_ : Fintype κ) (t : κ → X.Os x), IsLogChart f D x (Sum.elim z t) := by
  obtain ⟨t0, h0⟩ := h.exists_chart
  obtain ⟨t, ht, hu⟩ := exists_chart_unit h0.formal
  have : IsUnit (∏ j, t j) :=
    Finset.prod_induction t IsUnit (fun _ _ => IsUnit.mul) isUnit_one (fun _ _ => hu _)
  refine ⟨_, inferInstance, t, ⟨h0.fpAt, ht⟩, ?_⟩
  rw [Fintype.prod_sum_type]
  exact he.trans (Ideal.span_singleton_mul_right_unit this _).symm

lemma SNC.exists_logChart [IsReduced S] {n : ℕ} (h : SNC f D) (x : X) (hn : f.rdim x = n) :
    ∃ z : Fin n → X.Os x, IsLogChart f D x z := by
  classical
  obtain ⟨ι, I, hs, hD⟩ := h
  have := hs.finite
  let := Fintype.ofFinite ι
  obtain ⟨z, hz, e⟩ := hs.coord x
  obtain ⟨κ, _, t, ht⟩ := extends_logChart (D := D) hz (by
    rw [boundaryIdeal_eq_prod hs hD]
    exact stalk_prod_active I e)
  exact ⟨_, ht.reindex (_root_.Finite.equivFinOfCardEq (ht.chart.rdim.symm.trans hn)).symm⟩

open Filter Topology OAI.NumberTheory.Transcendence LineBundle

lemma exists_unit_frame (L : X.Line) {a : X.Os x} (ha : IsUnit a) :
    ∃ u : X.Rawˣ, L.RegAt x u.val ∧ u.val x = a := by
  classical
  obtain ⟨s, hs, rfl⟩ := L.sheets.exists_regAt a
  let t : X.Raw := fun y => if IsUnit (s y) then s y else 1
  have ht : IsUnit t :=
    Pi.isUnit_iff.mpr fun y => by dsimp [t]; split <;> simp_all only [isUnit_one]
  exact ⟨ht.unit, RegAt.congr (L := L) hs ((RegAt.eventually_isUnit hs ha).mono
    fun _ hy => (ite_eq_left hy).symm), ite_eq_left ha⟩

lemma exists_raw_unit [IsIntegral X] {a : X.Os x} (ha : IsUnit a) :
    ∃ u : X.Rawˣ, X.RegAt x u.val ∧ X.atGen u.val = X.toFn x a := by
  obtain ⟨u, hu, rfl⟩ := exists_unit_frame 1 ha
  have hr : X.RegAt x u.val := RegAt.scheme hu
  exact ⟨u, hr, hr.toFn.symm⟩

variable [IsIntegral X]

lemma IsLogChart.toFn_ne_zero {z : ι → X.Os x} (h : IsLogChart f D x z) (i : ι) :
    X.toFn x (z i) ≠ 0 :=
  (map_ne_zero_iff _ (X.toFn_injective x)).mpr (h.ne_zero i)

end OAI.NumberTheory.Vojta.Geometry
end
end

end

/-!
# Normal crossings in terms of maps to affine space

* Crossing charts (in terms of coordinates) give SNC.
* SNC gives crossing charts Zariski locally.
* NC iff crossing charts étale locally.
* Product equation for the boundary in crossing charts.

Here we mostly work over any reduced base.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}} {f : X ⟶ S} {D : Set X} {ι : Type}

open Scheme.IdealSheafData AffineSpace

lemma coord_open_iff (i : ι) (x : 𝔸(ι; S)) :
    x ∈ 𝔸(ι; S).basicOpen (coord S i) ↔ IsUnit (raw S i x) := by
  rw [raw_apply]
  exact Scheme.mem_basicOpen _ (coord S i) x trivial

lemma coord_closed_iff (i : ι) (x : 𝔸(ι; S)) :
    x ∉ 𝔸(ι; S).basicOpen (coord S i) ↔ x ∈ (coordIdeal S i).support := by
  rw [coord_open_iff, mem_support_iff_stalk_ne_top, stalk_coordIdeal, Ne,
    Ideal.span_singleton_eq_top]

namespace CrossingChart

variable {a : X ⟶ 𝔸(ι; S)} {J : Set ι}

lemma labels (h : CrossingChart f D a J) :
    f.SNC fun i : J => (coordIdeal S i.val).comap a := by
  have := h.finite
  have := h.etale
  rw [← h.over]
  exact ((snc_coordIdeal ι S).precomp a).restrict Subtype.val_injective

lemma supports (h : CrossingChart f D a J) (x : X) :
    x ∈ D ↔ ∃ i : J, x ∈ ((coordIdeal S i.val).comap a).support := by
  simp only [h.mem_iff, coord_closed_iff, mem_support_comap, Subtype.exists,
    exists_prop]

lemma snc (h : CrossingChart f D a J) : SNC f D :=
  ⟨_, _, h.labels, h.supports⟩

lemma precomp (h : CrossingChart f D a J) (p : Y ⟶ X) [Etale p] :
    CrossingChart (p ≫ f) (p ⁻¹' D) (p ≫ a) J :=
  have := h.etale
  ⟨h.finite, inferInstance, by rw [Category.assoc, h.over], fun y => h.mem_iff (p y)⟩

end CrossingChart

open Filter Topology

section Charts

variable [Fintype ι] {x : X} {z : ι → X.Os x}

lemma IsLogChart.mem_iff (h : IsLogChart f D x z) (hD : IsClosed D) :
    x ∈ D ↔ ∃ i, ¬ IsUnit (z i) := by
  rw [← not_iff_not]
  push Not
  refine ⟨fun hx => h.isUnit_off hD hx, fun hu => ?_⟩
  rw [← mem_support_boundaryIdeal hD, mem_support_iff_stalk_ne_top, not_ne_iff,
    h.eqn, Ideal.span_singleton_eq_top]
  exact Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one (fun _ _ => hu _)

lemma exists_crossingChart_on (hD : IsClosed D) (U : X.Opens) (w : ι → X.Raw)
    (hw : ∀ i, X.RegOn U (w i))
    (h : ∀ y ∈ U, IsLogChart f D y (fun i => w i y)) :
    ∃ a, CrossingChart (U.ι ≫ f) (U.ι ⁻¹' D) a Set.univ ∧
      ∀ i, a.rawMap (raw S i) = U.ι.rawMap (w i) := by
  obtain ⟨a, ha, he, hm⟩ := Scheme.Hom.exists_affineSpace_on_of_chart U w hw
    (fun y hy => (h y hy).chart)
  refine ⟨a, ⟨inferInstance, ha, he, ?_⟩, hm⟩
  intro x
  rw [Set.mem_preimage, (h (U.ι x) x.prop).mem_iff hD]
  apply exists_congr
  intro i
  simp only [Set.mem_univ, true_and]
  rw [coord_open_iff, ← isUnit_map_iff (a.mapOs x),
    ← a.rawMap_apply, hm, U.ι.rawMap_apply, isUnit_map_iff]

lemma IsLogChart.exists_affine_open_raw (w : ι → X.Raw)
    (h : IsLogChart f D x (fun i => w i x)) (hw : ∀ i, X.RegAt x (w i))
    (hc : (boundaryIdeal D).IsCartier) {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ (U : Set X) ⊆ s ∧
      (∀ i, X.RegOn U (w i)) ∧
      ∀ y ∈ U, IsLogChart f D y (fun i => w i y) := by
  obtain ⟨V, hV, hVo, hx⟩ := mem_nhds_iff.mp
    (((h.eventually w hw hc).and (eventually_all.mpr (fun i => (hw i).eventually))).and
     (eventually_mem_set.mpr hs))
  obtain ⟨U, hU, hxU, e⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V, hVo⟩) hx
  exact ⟨U, hU, hxU, fun _ hy => (hV (e hy)).2,
    fun i _ hy => (hV (e hy)).1.2 i,
    fun _ hy => (hV (e hy)).1.1⟩

lemma IsLogChart.exists_crossingChart (h : IsLogChart f D x z) (hD : IsClosed D)
    (hc : (boundaryIdeal D).IsCartier) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a : U.toScheme ⟶ 𝔸(ι; S)),
      CrossingChart (U.ι ≫ f) (U.ι ⁻¹' D) a Set.univ ∧
      ∀ i, a.rawMap (raw S i) ⟨x, hx⟩ = (U.ι.mapOs ⟨x, hx⟩) (z i) := by
  choose w hw e using fun i => X.exists_regAt (z i)
  rw [← funext e] at h ⊢
  obtain ⟨U, _, hx, _, hw, hU⟩ := h.exists_affine_open_raw w hw hc univ_mem
  obtain ⟨a, ha, hm⟩ := exists_crossingChart_on hD U w hw hU
  exact ⟨U, hx, a, ha, fun i => congrFun (hm i) _⟩

end Charts

lemma SNC.zariskiLocallyCrossing [IsReduced S] (h : SNC f D) :
    ZariskiLocallyCrossing f D := by
  intro x
  obtain ⟨z, hz⟩ := h.exists_logChart x rfl
  obtain ⟨U, hx, a, ha, _⟩ := hz.exists_crossingChart h.isClosed h.isCartier
  exact ⟨U, hx, _, a, _, ha⟩

lemma EtaleLocallyCrossing.nc (h : EtaleLocallyCrossing f D) : NC f D := by
  intro x
  obtain ⟨_, _, hp, hx, _, _, _, ha⟩ := h x
  exact ⟨_, _, hp, hx, ha.snc⟩

lemma ZariskiLocallyCrossing.etale (h : ZariskiLocallyCrossing f D) :
    EtaleLocallyCrossing f D := by
  intro x
  obtain ⟨U, hx, ha⟩ := h x
  exact ⟨_, U.ι, inferInstance, ⟨⟨x, hx⟩, rfl⟩, ha⟩

theorem nc_iff_etaleLocallyCrossing [IsReduced S] :
    NC f D ↔ EtaleLocallyCrossing f D := by
  refine ⟨?_, EtaleLocallyCrossing.nc⟩
  intro h x
  obtain ⟨_, p, _, ⟨y, rfl⟩, hs⟩ := h x
  obtain ⟨U, hy, ha⟩ := hs.zariskiLocallyCrossing y
  refine ⟨_, U.ι ≫ p, inferInstance, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  rw [Category.assoc]
  exact ha

end OAI.NumberTheory.Vojta.Geometry
