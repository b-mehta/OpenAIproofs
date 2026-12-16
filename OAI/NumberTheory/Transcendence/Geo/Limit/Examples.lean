module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Rings
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Data.Nat.Factorial.Basic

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
