module

public import OAI.NumberTheory.Transcendence.Geo.Log.Diagram
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagramGeom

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
