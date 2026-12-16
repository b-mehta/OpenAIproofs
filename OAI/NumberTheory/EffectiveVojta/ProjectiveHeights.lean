module

import OAI.NumberTheory.EffectiveVojta.InterpretingHeights
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
public import OAI.NumberTheory.EffectiveVojta.HeightPresentation
public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart

/-!
# Projective interpretation of heights

The generating sections determine a unique map to projective space by
their values on points over local rings. Local tuples defining this map
give a recipe for the height.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open PSpace (Rep)

namespace OAI.NumberTheory.EffectiveVojta

variable {Y : Scheme.{0}}

namespace Generator
variable (G : Generator Y)

/-- The morphism defined by the generating sections. -/
@[expose] def Defines (j : Y ⟶ PSpace (Fin G.n)) : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (y : Y.pt R) (v),
    Rep (j.pt y) v ↔ List.ofFn v ∈ G.valueLists y

theorem existsUnique_defines : ∃! j, G.Defines j := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp G.line
  obtain ⟨j, hj⟩ := PSpace.exists_hom (G.generates e)
  have h : G.Defines j := by
    intro R _ _ y v
    rw [G.valueLists_eq e]
    constructor
    · intro hv
      obtain ⟨u, rfl⟩ := (hj.rep y).exists_unit_smul hv
      exact ⟨u, rfl⟩
    · rintro ⟨u, hu⟩
      rw [List.ofFn_injective hu]
      exact (hj.rep y).unit_smul u
  refine ⟨j, h, fun k hk => ?_⟩
  exact k.ext_ptOs j fun y =>
    let rep := hj.rep (Y.ptOs y)
    ((hk _ _).mpr ((h _ _).mp rep)).unique rep

def map : Y ⟶ PSpace (Fin G.n) :=
  G.existsUnique_defines.exists.choose

theorem defines : G.Defines G.map :=
  G.existsUnique_defines.exists.choose_spec

end Generator

end OAI.NumberTheory.EffectiveVojta
