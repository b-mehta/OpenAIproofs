module

import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Data.Nat.Factorial.Basic

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Limit.Rings

/-! # Direct limits of rings and corresponding towers -/

@[expose] public section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread
universe u
variable {I J : Type u} [Preorder I] [Preorder J]

/-- Covariant system of rings. -/
structure RingTower (I : Type u) [Preorder I] where
  obj : I → CommRingCat.{u}
  map : ∀ {i j : I}, i ≤ j → (obj i ⟶ obj j)
  map_refl (i : I) : map (le_refl i) = 𝟙 _
  map_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    map hij ≫ map hjk = map (hij.trans hjk)

namespace RingTower

attribute [simp] map_refl
attribute [reassoc (attr := simp)] map_comp

variable (R : RingTower I)

/-- Corresponding tower of spectra. -/
@[implicit_reducible] def spec : Tower I where
  obj i := Spec (R.obj i)
  map h := Spec.map (R.map h)
  map_refl _ := by simp
  map_comp _ _ := by rw [← Spec.map_comp, map_comp]

@[simp] lemma spec_obj (i : I) : R.spec.obj i = Spec (R.obj i) := rfl

instance (i : I) : IsAffine (R.spec.obj i) := by rw [spec_obj]; infer_instance

variable [OrderTop I]

/-- Elementwise conditions for colimit at apex. -/
class Good : Prop where
  surj (x : R.obj ⊤) : ∃ i ≠ ⊤, ∃ a : R.obj i, R.map le_top a = x
  inj {i : I} (hi : i ≠ ⊤) (a b : R.obj i)
    (h : R.map le_top a = R.map le_top b) :
    ∃ j ≠ ⊤, ∃ hij : i ≤ j, R.map hij a = R.map hij b

abbrev diagram : Stage I ⥤ CommRingCat where
  obj i := R.obj i
  map f := R.map (leOfHom f)
  map_id _ := R.map_refl _
  map_comp _ _ := (R.map_comp ..).symm

abbrev cocone : Cocone R.diagram where
  pt := R.obj ⊤
  ι := {
    app := fun _ => R.map le_top
    naturality := fun _ _ _ => (R.map_comp ..).trans (Category.comp_id _).symm
  }

variable [Stages I]

lemma good_iff : R.Good ↔ Nonempty (IsColimit R.cocone) := by
  constructor
  · intro h
    have := reflectsColimit_of_reflectsIsomorphisms R.diagram (forget _)
    refine ⟨isColimitOfReflects (forget _) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)⟩
    · intro x
      obtain ⟨i, hi, a, ha⟩ := Good.surj (R := R) x
      exact ⟨⟨i, hi⟩, a, ha.symm⟩
    · intro i a b e
      obtain ⟨j, hj, hij, ej⟩ := Good.inj (R := R) i.2 a b e
      exact ⟨⟨j, hj⟩, homOfLE hij, ej⟩
  · rintro ⟨h⟩
    let h' := isColimitOfPreserves (forget _) h
    constructor
    · intro x
      obtain ⟨i, a, e⟩ := Types.jointly_surjective_of_isColimit h' x
      exact ⟨i, i.2, a, e⟩
    · intro i hi a b e
      obtain ⟨j, f, ej⟩ :=
        (Types.FilteredColimit.isColimit_eq_iff' h' (i := ⟨i, hi⟩) a b).mp e
      exact ⟨j, j.2, leOfHom f, ej⟩

instance [R.Good] : R.spec.Good where
  qc _ := inferInstance
  qs _ := inferInstance
  affine _ := inferInstance
  limiting := by
    obtain ⟨h⟩ := R.good_iff.mp inferInstance
    exact ⟨isLimitOfPreserves Scheme.Spec h.op⟩

end RingTower

namespace RingTower

section
variable (R : RingTower I) {A : CommRingCat.{u}} (φ : ∀ i, R.obj i ⟶ A)

@[implicit_reducible] def withTopObj (A : CommRingCat.{u}) : WithTop I → CommRingCat.{u} :=
  WithTop.recTopCoe A R.obj

def withTopMap : ∀ i j, i ≤ j → (R.withTopObj A i ⟶ R.withTopObj A j) :=
  WithTop.recTopCoe
    (WithTop.recTopCoe (fun _ => 𝟙 A) (fun j h => (WithTop.not_top_le_coe j h).elim))
    (fun i => WithTop.recTopCoe (fun _ => φ i) (fun _ h => R.map (WithTop.coe_le_coe.mp h)))

variable (hφ : ∀ i j (h : i ≤ j), R.map h ≫ φ j = φ i)

/-- Adjoin apex. -/
@[implicit_reducible] def withTop : RingTower (WithTop I) where
  obj := R.withTopObj A
  map := R.withTopMap φ _ _
  map_refl i := by
    cases i using WithTop.recTopCoe
    · rfl
    · exact R.map_refl _
  map_comp {i j k} hij hjk := by
    cases j using WithTop.recTopCoe with
    | top =>
      cases k using WithTop.recTopCoe with
      | top => exact Category.comp_id _
      | coe k => exact (WithTop.not_top_le_coe k hjk).elim
    | coe j =>
      cases i using WithTop.recTopCoe with
      | top => exact (WithTop.not_top_le_coe j hij).elim
      | coe i =>
        cases k using WithTop.recTopCoe with
        | top => exact hφ i j (WithTop.coe_le_coe.mp hij)
        | coe k => exact R.map_comp (WithTop.coe_le_coe.mp hij) (WithTop.coe_le_coe.mp hjk)

lemma good_withTop
    (surj : ∀ x : A, ∃ i a, φ i a = x)
    (inj : ∀ i a b, φ i a = φ i b → ∃ j, ∃ h : i ≤ j, R.map h a = R.map h b) :
    (R.withTop φ hφ).Good where
  surj x := by
    obtain ⟨i, a, e⟩ := surj x
    exact ⟨↑i, WithTop.coe_ne_top, a, e⟩
  inj {i} hi := by
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    intro a b e
    obtain ⟨j, h, e'⟩ := inj i a b e
    exact ⟨↑j, WithTop.coe_ne_top, WithTop.coe_le_coe.mpr h, e'⟩

end

end RingTower

end OAI.NumberTheory.Transcendence.Spread
end
end

end

/-!
# Example towers

* `fg`: algebra as union of finitely generated subalgebras
* `alg`: field extension as union of intermediate fields, finite-dimensional
  in case of an algebraic extension (e.g. algebraic numbers from number fields)
* `localizeAlong`: sequence of localizations away from single elements
* `localize`: localization at a submonoid
* `factorial`: localize away from `n!` (e.g. approximating a number field
  by localizations of the ring of integers)
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Spread.RingTower

universe u

section Alg

variable {K : Type*} [Field K] {L : Type u} [Field L] [Algebra K L]
variable {I : Type u} [Preorder I] (s : I → IntermediateField K L) (hs : Monotone s)

@[implicit_reducible]
def intermediateFieldsStages : RingTower I where
  obj i := CommRingCat.of (s i)
  map h := CommRingCat.ofHom (IntermediateField.inclusion (hs h)).toRingHom
  map_refl _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[implicit_reducible]
def intermediateFields : RingTower (WithTop I) :=
  (intermediateFieldsStages s hs).withTop (A := CommRingCat.of L)
    (fun i => CommRingCat.ofHom (s i).val.toRingHom)
    (fun _ _ _ => by ext; rfl)

lemma good_intermediateFields (h : ∀ x : L, ∃ i, x ∈ s i) : (intermediateFields s hs).Good := by
  unfold intermediateFields
  apply good_withTop
  · intro x
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,(⟨x,hi⟩ : s i),rfl⟩
  · intro i a b e
    have : a = b := Subtype.ext e
    exact ⟨i, le_rfl, by rw [this]⟩

variable (K L)

@[implicit_reducible]
def alg : RingTower (WithTop (Finset L)) :=
  intermediateFields (fun i => IntermediateField.adjoin K (i : Set L)) (fun _ _ h => IntermediateField.adjoin.mono K _ _ h)

lemma finite_alg [Algebra.IsAlgebraic K L] (i : Finset L) :
    FiniteDimensional K (IntermediateField.adjoin K (i : Set L)) :=
  IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _

instance : (alg K L).Good :=
  good_intermediateFields _ _ (fun x => ⟨{x}, IntermediateField.subset_adjoin K _ (by simp)⟩)

end Alg

end OAI.NumberTheory.Transcendence.Spread.RingTower
