module

public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagram
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.BilinearMap
public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Geo.Topos.Linear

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
