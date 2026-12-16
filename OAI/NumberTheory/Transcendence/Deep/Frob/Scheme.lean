module

public import OAI.NumberTheory.Transcendence.Deep.Frob.LogStalk
public import OAI.NumberTheory.Transcendence.Deep.Frob.LiftChart
public import OAI.NumberTheory.Transcendence.Geo.Log.Chart
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Sp
public import OAI.NumberTheory.Transcendence.Deep.Frob.MainPD
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
import Mathlib.RingTheory.LocalRing.Module
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs

/-!
# Log schemes and Frobenius

Geometric ingredients for crystalline operations:

* The coordinate hypothesis `LogSch.Hom.HasCoord`, its stability under strict base
  change, and recognition of local models via ordinary smooth coordinates. Includes
  affine charts, étaleness of separable extensions of fields and of usual étale maps.
* Absolute log Frobenius, also for family diagrams, and a relative version.
* `IsReduction`: strict closed reduction cut out by an ideal from an affine chart.
  We give descriptions via base change, stalk equations, topology, and lifting.
* `Crys.Base`: the affine log PD bases used for operations. Morphisms must respect
  the chart but strictness isn't required.

-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

universe w u v

lemma AlgebraicGeometry.Scheme.Hom.Chart.nilCoord
    {X Y : Scheme.{u}} {f : X ⟶ Y} {x : X} {ι : Type*}
    [Finite ι] {z : ι → X.Os x} (h : f.Chart x z) :
    RingHom.NilCoord.{w} (f.mapOs x) z where
  lift hs hn := h.coord.lift_mapOs_nil hs (fun x hx => mem_nilradical.mpr (hn x hx))
  ext _ hn := h.ext_mapOs_nil (fun x hx => mem_nilradical.mpr (hn x hx))

namespace OAI.NumberTheory.Transcendence

variable {S T : LogSch} {f : S ⟶ T}

namespace LogSch.Hom

variable {ι κ : Type*} [Finite ι] [Finite κ] {x : S.X}

lemma isCoord_free (ht : T.TrivialAt (f.hom x)) {z : ι → S.M x} {y : κ → S.X.Os x}
    (hz : (S.log.stalk x).IsFreeChart z)
    (hc : f.hom.Chart x (Sum.elim (S.α x ∘ z) y)) :
    PLRing.Hom.IsCoord.{0} (f.stalkMap x) ((S.stalk x).logTerms z y) :=
  .of_free ht hz hc.nilCoord

end LogSch.Hom
end OAI.NumberTheory.Transcendence

open Scheme.IdealSheafData

namespace OAI.NumberTheory.Transcendence

variable {S T S₀ T₀ : LogSch} {A B : PLRing.{0, 0}}

namespace PLRingSh.Chart

variable (c : LogSch.Chart A S)

/-- Ideal induced by a chart. -/
def ideal (I : Ideal A.A) : S.X.IdealSheafData :=
  (Sp.ideal I).comap c.geom

/-- Closed reduction by an ideal coming from the chart. -/
structure IsReduction (I : Ideal A.A) (i : S₀ ⟶ S) : Prop where
  strict : i.IsStrict
  closed : IsClosedImmersion i.hom
  ker : i.hom.ker = c.ideal I

end PLRingSh.Chart

end OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Transcendence.Deep.Crys

/-- An affine log PD base with specified closed reduction. -/
structure Base where
  B : PLRing.{0, 0}
  S : LogSch
  chart : LogSch.Chart B S
  affine : chart.IsAffine
  log : B.log.IsLog
  cancel : IsCancelMul B.M
  pd : MainPD B.A
  nil : IsNilpotent pd.π
  safe : ∃ n : ℕ, 0 < n ∧ (n : B.A) = 0
  S₀ : LogSch
  ι : S₀ ⟶ S
  red : chart.IsReduction pd.ideal ι

namespace Base

/-- Morphism of such bases; includes the induced morphisms on schemes as data. -/
structure Hom (a b : Base) where
  scal : b.B.Hom a.B
  dp : b.pd.pd.IsDPMorphism a.pd.pd scal.ring
  hom : a.S ⟶ b.S
  pull : b.chart.pull hom = a.chart.pre scal
  sp : a.S₀ ⟶ b.S₀
  w : sp ≫ b.ι = a.ι ≫ hom

variable {a b c : Base}

attribute [reassoc (attr := simp)] Hom.w

end Base

end OAI.NumberTheory.Transcendence.Deep.Crys
