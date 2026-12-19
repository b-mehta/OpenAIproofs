module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Lift
public import OAI.NumberTheory.Transcendence.Geo.Log.Diff
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations
public import OAI.NumberTheory.Transcendence.Deep.Frob.Free
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Localization.Basic
public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Sp
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import Mathlib.RingTheory.LocalRing.Module
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
public import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs
public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Topology.Compactness.Compact
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
public import OAI.NumberTheory.Transcendence.Deep.Frob.Scheme

/-!
# The log bundle for an SNC divisor

If the target prelog is trivial and there is a free chart in
coordinates on the source, the logarithmic differentials have
a basis made of dlog of those coordinates, supplemented by ordinary
dx on complementary coordinates.
-/

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter

namespace OAI.NumberTheory.Transcendence

open Module LogSch

namespace LogFam

variable {T : LogSch} (A : LogFam T)
variable {ι κ : Type} [_root_.Finite ι] [_root_.Finite κ]
variable {x : A.X}
variable (ht : T.TrivialAt (A.π.hom x))
variable {z : ι → A.total.M x} {y : κ → A.X.Os x}
variable (hz : (A.log.stalk x).IsFreeChart z)
variable (c : A.π.hom.Chart x (Sum.elim (A.total.α x ∘ z) y))

def freeBasis : Basis (ι ⊕ κ) (A.X.Os x) (A.diff.stalk x).Omega :=
  (A.π.isCoord_free ht hz c).basis (hz.isCancel (A.total.isLog x))

lemma freeBasis_apply (j) :
    A.freeBasis ht hz c j =
      Sum.elim ((A.diff.stalk x).dlog ∘ z) ((A.diff.stalk x).dx ∘ y) j := by
  refine ((A.π.isCoord_free ht hz c).basis_apply (hz.isCancel (A.total.isLog x)) j).trans ?_
  cases j <;> rfl

end LogFam

end OAI.NumberTheory.Transcendence
