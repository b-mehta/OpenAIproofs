module

public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.Geo.Log.StrictBasis
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.RingTheory.LocalRing.Module
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs

/-! # Relative differentials of a strict smooth morphism

Stalkwise coordinate bases, rank bounds, and spanning by global
differentials on affines.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace LogFam

open Module

variable {S : LogSch} (A : LogFam S) {x : A.X}

/-- A coordinate basis for the strict relative differentials. -/
def strictBasis (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.Os x}
    (c : A.π.hom.Chart x z) : Basis ι (A.X.Os x) (A.diff.stalk x).Omega :=
  c.formal.relBasis s

lemma strictBasis_apply (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.Os x}
    (c : A.π.hom.Chart x z) (i) :
    A.strictBasis s c i = (A.diff.stalk x).dx (z i) :=
  c.formal.relBasis_apply s i

end LogFam
end OAI.NumberTheory.Transcendence
