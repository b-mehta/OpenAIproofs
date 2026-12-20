module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Scheme-theoretic images
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem irreducibleSpace_of_isDominant [IrreducibleSpace X] [IsDominant f] :
    IrreducibleSpace Y := by
  rw [irreducibleSpace_def, Set.top_eq_univ, ← f.denseRange.closure_eq, ← Set.image_univ]
  exact (((irreducibleSpace_def X).mp inferInstance).image _ f.continuous.continuousOn).closure

end OAI.NumberTheory.Vojta.Geometry
