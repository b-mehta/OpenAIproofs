module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.CategoryTheory.Limits.Comma
public import OAI.NumberTheory.Transcendence.Geo.Topos.OverSite


/-!
# Valuation pairs

Building blocks of the primitive comparison theorem used to construct
p-adic periods in the proof of G and of V-period in paper 1.
A valuation pair consists of two comparable valuations of one algebraically
closed field. The more refined valuation will model a 'closed' specialization,
the other one marks a characteristic zero generization (not necessarily the
generic point of the valuation ring). Recording this mark allows a direct
primitive comparison for open varieties; it also supplies the strict
functoriality on Godement cochains needed for comparison applied to pairs.

This file defines valuation pairs and their points in the algebraic geometry
setting. It also collects some facts about arrows of schemes, in particular
finiteness properties needed to set up the site.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local implicit_reducible] CategoryTheory.MorphismProperty in
lemma LocallyOfFinitePresentation.of_comp
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hfg : LocallyOfFinitePresentation (f ≫ g)] [hg : LocallyOfFiniteType g] :
    LocallyOfFinitePresentation f := by
  wlog h : IsAffine Z generalizing X Y Z
  · apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation)
        _ (g.iSup_preimage_eq_top (iSup_affineOpens_eq_top Z))).mpr
    intro U
    have H := IsZariskiLocalAtTarget.restrict (P := @LocallyOfFinitePresentation) hfg U.1
    rw [morphismRestrict_comp] at H
    exact @this _ _ _ _ _ H
      (IsZariskiLocalAtTarget.restrict (P := @LocallyOfFiniteType) hg U.1)
      inferInstance
  constructor
  intro U hU V hV e
  have hZ : IsAffineOpen (⊤ : Z.Opens) := isAffineOpen_top _
  apply RingHom.FinitePresentation.of_comp_finiteType (g.appLE ⊤ U le_top).hom
  · erw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
    exact LocallyOfFinitePresentation.finitePresentation_appLE _ hZ hV _
  · exact LocallyOfFiniteType.finiteType_appLE _ hZ hU _

end AlgebraicGeometry
