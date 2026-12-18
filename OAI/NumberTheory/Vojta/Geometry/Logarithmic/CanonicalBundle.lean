module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Exterior
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.BoundaryLine
public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Smooth

section
-- merged from OAI.NumberTheory.Vojta.Geometry.Logarithmic.DeterminantLine

/-! # Determinant line -/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Scheme.{0}}

/-- A line bundle representing the top exterior power, for a vector bundle
of constant rank. (Arbitrary if the hypothesis isn't met.) -/
def detLine (M : ModSh X.𝒪) : X.Line :=
  Classical.epsilon fun L => ∀ n, M.VBOfRank n →
    Nonempty ((M.exterior n).Equiv L.toMod)

end OAI.NumberTheory.Transcendence.ModSh
end
end

end

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X S : Scheme.{0}}

/-- Relative Kähler differentials. -/
def cotangent (f : X ⟶ S) : ModSh.{0, 0, 0} X.𝒪 :=
  (DiffSh.rel (LogSch.unitsMap f).log).omega

/-- Relative canonical bundle. Intended hypothesis: smooth of constant
relative dimension. (For example smooth over field with X integral.) -/
def canonical (f : X ⟶ S) : X.Line :=
  (cotangent f).detLine

/-- The line `K_X + D` for a reduced boundary. -/
def logCanonical (f : X ⟶ S) (D : Set X) : X.Line :=
  canonical f * boundaryLine D

/-- Relative logarithmic differentials for the Zariski divisorial log structure.
For use principally with simple normal crossings over a field. -/
def logCotangent (f : X ⟶ S) (D : Set X) : ModSh.{0, 0, 0} X.𝒪 :=
  (DiffSh.rel ((LogSch.divisorial X Dᶜ).toUnits f).log).omega

end OAI.NumberTheory.Vojta.Geometry
