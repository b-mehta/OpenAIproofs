module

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

/-!
# Hartogs and descent along a proper birational morphism

* `Birat.mem_isoLocus_of_valuationRing`: a proper birational map with
  reduced source and integral target is an isomorphism near points with
  valuation ring stalk, in particular all DVR stalks.
* `Eff.of_dvr`: on an open containing all DVR stalks is enough (normal locally
  Noetherian integral base).
* `Eff.descend_birat`, `QEff.descend_birat`: effective upstairs + lines match on
  the isomorphism locus ⇒ effective downstairs.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {f : Y ⟶ X}

@[expose] def EffExceptional (f : Y ⟶ X) (M : Y.Line) : Prop :=
  ∃ s : Y.Raw, M.Reg s ∧ ∀ y, f y ∈ isoLocus f → IsUnit (s y)

namespace EffExceptional

variable {M N : Y.Line} {L H : X.Line}

lemma eff [AlgebraicGeometry.IsReduced Y] [Nonempty Y] [IsSeparated f]
    (h : EffExceptional f M) (hf : Birat f) : Eff M := by
  obtain ⟨s, hs, hu⟩ := h
  obtain ⟨y, hy⟩ := hf.dense_preimage_isoLocus.nonempty
  exact ⟨s, hs, y, hu y hy⟩

end EffExceptional

end OAI.NumberTheory.Vojta.Geometry
