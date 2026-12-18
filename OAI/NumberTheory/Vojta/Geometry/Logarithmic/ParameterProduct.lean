module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.KrullDimension.Basic
public import OAI.NumberTheory.Vojta.Statements

/-!
# Product-of-parameters definition of (simple) normal crossings

E.g. for comparison with [CV] §1.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

open IsLocalRing

def ParameterSNC {X : Scheme.{0}} (I : X.IdealSheafData) : Prop :=
  ∀ x, Crossing (I.stalk x)

def ParameterNC {X : Scheme.{0}} (I : X.IdealSheafData) : Prop :=
  ∀ x, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ Crossing ((I.comap p).stalk y)

end OAI.NumberTheory.Vojta.Geometry
