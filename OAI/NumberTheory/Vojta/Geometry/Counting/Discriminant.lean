module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory Limits AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}}

abbrev countingBase (S : Finset (FinPlace K)) := Set.integer (S : Set (FinPlace K)) K

/-- Data of an arbitrary proper model used in defining the counting function.
No flatness assumptions. -/
structure ReductionModel (π : X ⟶ Sp K) where
  S : Finset (FinPlace K)
  Y : Scheme.{0}
  model : Y ⟶ Sp (countingBase S)
  proper : IsProper model
  j : X ⟶ Y
  pb : IsPullback j π model (Sp.map (countingBase S).val.toRingHom)

attribute [instance] ReductionModel.proper

end OAI.NumberTheory.Vojta.Geometry
