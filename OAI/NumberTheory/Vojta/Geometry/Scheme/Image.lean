module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import OAI.NumberTheory.Transcendence.Geo.Point.Density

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

theorem isIntegral_of_schemeDominant [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    [IsIntegral X] : IsIntegral Y := by
  have := IsSchemeTheoreticallyDominant.isReduced f
  have := irreducibleSpace_of_isDominant f
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end OAI.NumberTheory.Vojta.Geometry
