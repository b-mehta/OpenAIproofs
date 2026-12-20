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
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.Vojta.Geometry.Birational.StrataInduction

/-!
# Normal crossings to simple normal crossings

A proper birational modification making a normal crossings boundary simple normal crossings,
by repeatedly blowing up the points with the most branches (`Strata.exists_snc_of_pair`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {X : Scheme.{0}} {k : Type} [Field k] [CharZero k]

public theorem exists_snc (π : X ⟶ Sp k) [IsIntegral X] [IsProper π] [Smooth π]
    {D : Set X} (hD : NC π D) :
    ∃ (Y : Scheme) (f : Y ⟶ X), IsIntegral Y ∧ IsProper (f ≫ π) ∧ Birat f ∧
      SNC (f ≫ π) (f ⁻¹' D) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have h := Strata.pair_of_nc hD
  obtain ⟨N, hN⟩ := h.exists_bound
  exact Strata.exists_snc_of_pair N π h hN (Set.nonempty_compl.mp hD.dense_compl.nonempty)

end OAI.NumberTheory.Vojta.Geometry
