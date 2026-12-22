module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Determinant
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.NormalCrossings
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Reduced

section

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
