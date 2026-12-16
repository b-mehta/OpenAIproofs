module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Formal spreading arguments

Consequences of spreading morphisms and equalities, notably:
* descend a factorization with properties
* isomorphisms spread
* diagonal criterion for spreading (monos, separated, formally unramified)
* projective spreads, given closed immersions; quasi-projective, given immersions
-/

@[expose] public section
noncomputable section

open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread

universe u

namespace Tower

variable {I : Type u} [Preorder I] [OrderTop I] [Stages I]
  {X Y Z : Tower I} [X.Good] [Y.Good]

lemma Cartesian.descends_with
    {f : ∀ i, Y.obj i ⟶ Z.obj i} (hf : Y.Cartesian Z f)
    (hf' : ∀ i, LocallyOfFinitePresentation (f i))
    {a : ∀ i, X.obj i ⟶ Z.obj i} (ha : X.Cartesian Z a)
    (ha' : ∀ i, LocallyOfFinitePresentation (a i))
    (b : X.obj ⊤ ⟶ Y.obj ⊤) (h : b ≫ f ⊤ = a ⊤)
    (P : MorphismProperty Scheme.{u}) [Spreads P] (hp : P b) :
    ∀ᶠ i in stages I, ∃ g : X.obj i ⟶ Y.obj i,
      g ≫ f i = a i ∧ IsPullback (X.map le_top) b g (Y.map le_top) ∧ P g := by
  obtain ⟨i,hi,hi'⟩ := (hf.descends_natural hf' ha.natural b h).exists_stage
  obtain ⟨g,hg,he,rfl⟩ := hi' hi
  have hc := hg.cartesian_of_comp_eq (hf.after hi) (ha.after hi) he
  have hg' (j) : LocallyOfFinitePresentation (g j) := by
    have : LocallyOfFinitePresentation (g j ≫ f j.val) := by rw [he]; exact ha' _
    exact IsFP.lfp_of_comp (g j) (f j.val)
  exact (eventually_after hi).mpr ((hc.spread P hg' hp).mono
    fun j hj => ⟨g j,he j,hc le_top,hj⟩)

lemma Cartesian.eventually_isIso
    {f : ∀ i, X.obj i ⟶ Y.obj i} (hf : X.Cartesian Y f)
    (hf' : ∀ i, LocallyOfFinitePresentation (f i)) (h : IsIso (f ⊤)) :
    ∀ᶠ i in stages I, IsIso (f i) := by
  obtain ⟨i,hi,hi'⟩ := (hf.descends_natural hf' (cartesian_id Y).natural (inv _)
    (IsIso.inv_hom_id _)).exists_stage
  obtain ⟨g,hg,he,ht⟩ := hi' hi
  refine (eventually_after hi).mpr (((hf.after hi).eventually_eq ?_
    ((hf.after hi).natural.comp hg) (cartesian_id _).natural ?_ ?_).mono
      fun j hj => ⟨g j, hj, he j⟩)
  · exact fun _ => inferInstance
  · intro j
    rw [Category.assoc, he, Category.id_comp]
    exact Category.comp_id (f j.val)
  · rw [ht]
    exact IsIso.hom_inv_id _

end Tower

instance : Spreads (@IsIso Scheme.{u} _) where
  eventually := Tower.Cartesian.eventually_isIso

instance : Spreads (MorphismProperty.isomorphisms Scheme.{u}) :=
  inferInstanceAs (Spreads (@IsIso Scheme.{u} _))

end OAI.NumberTheory.Transcendence.Spread
