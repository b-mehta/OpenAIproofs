module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram
public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.BilinearMap
public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Geo.Topos.Linear
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagramGeom

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Log.Diagram

/-!
# Forms for diagrams

Over `P : PLRingCoeffs S`, `D : DiffCoeffs P` specifies differential
forms on each component compatible dot-to-dot. This yields
`D.cdga : CDGACoeffs S`, functorial for maps compatible with
differential forms (predicate `Allows`, checked componentwise, yielding
`.map`). Composition and identity hold also using the arrow API.

Everything reindexes strictly; `J` needn't be finite or even in the site's
universe. Thus one can work with all objects under consideration
and restrict for particular subdiagrams.

Also compatibility with scalar constants.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {J I : Type*} [Category* J] [Category* I]
variable {S : Sites J} {T : Sites J} {U : Sites J}

/-! ## Relative complexes for diagrams -/

namespace DiffSh

section

variable {X : Site} {Y : Site} {X' : Site} {Y' : Site}
variable {P : PLRingSh X} {Q : PLRingSh Y} {P' : PLRingSh X'} {Q' : PLRingSh Y'}
variable {f : Geom Y X} {f' : Geom Y' X'} {g : Geom X' X} {g' : Geom Y' Y}
variable {φ : P.Map Q f} {φ' : P'.Map Q' f'} {u : P.Map P' g} {v : Q.Map Q' g'}

lemma allows_rel_square (e : v.arrow.comp φ.arrow = φ'.arrow.comp u.arrow) :
    (rel φ.log).Allows (rel φ'.log) v.log := by
  apply allows_rel
  · intro s
    have e : v.ring.rawMap (φ.ring.rawMap s) = φ'.ring.rawMap (u.ring.rawMap s) :=
      congrArg (fun ψ => ψ.raw.ring s) e
    rw [e]
    exact rel_const _ _
  · intro s
    have e : v.log.rawMap (φ.log.rawMap s) = φ'.log.rawMap (u.log.rawMap s) :=
      congrArg (fun ψ => ψ.raw.map s) e
    rw [e]
    exact rel_logConst _ _

end

end DiffSh

end OAI.NumberTheory.Transcendence
end
end

end

/-!
# Relative de Rham complex on families

For a family `A : LogFam S`, `A.diff` gives the relative logarithmic
de Rham complex. We package mainly for diagrams `X : J ⥤ LogFam S`:

* `diffs X`; `forms X : CDGACoeffs (sites X)`, `coeffs X : Coeffs (sites X)`.
* `DMap.formsMap` and `DMap.coeffArrow` over any change of base.
* `constMap X α`: scalar constants given ring map `α : R →+* S.X.𝒪.Sections`.

Reindexing is definitional, though unification across reindexing of the
larger expressions here can cost tens of thousands of heartbeats; we
include lemmas below that may be used instead. Schemes small,
no other hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

variable {S T U : LogSch}

namespace LogFam

variable {A : LogFam S} {B : LogFam T}
variable {u : S ⟶ T} {v : T ⟶ U}

abbrev diff (A : LogFam S) : DiffSh A.total.log := .rel A.π.log

lemma Map.allows (f : A.Map B u) : B.diff.Allows A.diff f.hom.log :=
  DiffSh.allows_rel_square (φ := B.π.pl) (φ' := A.π.pl)
    (u := u.pl) (v := f.hom.pl) (by rw [← LogSch.comp_pl, f.w, LogSch.comp_pl])

end LogFam

end OAI.NumberTheory.Transcendence
