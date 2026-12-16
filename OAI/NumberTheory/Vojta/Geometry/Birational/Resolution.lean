module

public import OAI.NumberTheory.Vojta.Geometry.Birational.Morphism
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.NormalCrossings
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Restrict
public import OAI.NumberTheory.Transcendence.Geo.Proj.LinePull
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf

/-!
# Log resolutions
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- A projective birational resolution with simple normal crossings
(reduced) inverse image of the boundary. Here X is intended proper integral
and D a proper closed subset. `SNC` includes smoothness. -/
structure Resolves (π : X ⟶ Sp k) (D : Set X) (f : Y ⟶ X) : Prop where
  integral : IsIntegral Y
  projective : IsProjective (f ≫ π)
  birat : Birat f
  snc : SNC (f ≫ π) (f ⁻¹' D)

end OAI.NumberTheory.Vojta.Geometry
