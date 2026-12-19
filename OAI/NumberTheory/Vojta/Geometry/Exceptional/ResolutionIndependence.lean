module

public import OAI.NumberTheory.Vojta.Geometry.Birational.Resolution
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Deep.PBC.Chow
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Vojta.Geometry.Scheme.Image
public import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Data.ENat.Basic
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Ideal.Quotient.Defs
import OAI.NumberTheory.Transcendence.Deep.Frob.Lift
import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.FiveLemma
import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
import OAI.NumberTheory.Transcendence.Geo.Topos.Push
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.PicardGroup
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.RingTheory.Smooth.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.Basic
public import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalComparison
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
public import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs

/-!
# Independence of resolution

Comparing log canonical bundles (cf. [L] “Comparison on a resolved graph”,
and discussion of the definition of log general type).
For a proper birational morphism of smooth pairs with NC boundary and
reduced total-transform SNC upstairs, the log canonical upstairs differs from
the pullback of log canonical downstairs by an effective exceptional divisor.
Thus in the projective case log bigness is unchanged. Relate arbitrary resolutions
by a common resolution.

Also stability under base change by field extensions.
-/

public section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

variable {k K : Type} [Field k] [Field K] {X Y : Scheme.{0}}

lemma etaleAt_of_mem_isoLocus {f : Y ⟶ X} {y : Y} (h : f y ∈ isoLocus f) : f.EtaleAt y := by
  apply Scheme.Hom.EtaleAt.of_open (f := (f ⁻¹ᵁ isoLocus f).ι) (x := ⟨y, h⟩)
  rw [← morphismRestrict_ι]
  exact Scheme.Hom.etaleAt _ _

namespace CanonicalSpec

variable (canon : CanonicalSpec)
include canon

variable {π : X ⟶ Sp k} {D : Set X}

lemma discrepancy_effExceptional (f : Y ⟶ X)
    [Smooth π] [PreconnectedSpace X] [PreconnectedSpace Y]
    (h : NC π D) (h' : SNC (f ≫ π) (f ⁻¹' D)) :
    EffExceptional f (logCanonical (f ≫ π) (f ⁻¹' D) / f.lineMap (logCanonical π D)) := by
  have := h'.smooth
  obtain ⟨s, hs, hu⟩ := canon.discrepancy f h h' (constRdim _) (constRdim _)
  exact ⟨s, hs, fun y hy ↦ hu y (etaleAt_of_mem_isoLocus hy)⟩

end CanonicalSpec
end OAI.NumberTheory.Vojta.Geometry
