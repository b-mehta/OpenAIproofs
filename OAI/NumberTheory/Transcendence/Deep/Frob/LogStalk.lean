module

public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch

/-! # Stalks on log schemes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace LogSch

variable {S T U : LogSch}

/-- Stalk with pre-log ring API. Definitionally `S.PL.stalk x`.
The unfolded type name here can help synthesis of the `CommRing` instance. -/
abbrev stalk (S : LogSch) (x : S.X) : PLRing :=
  { A := S.X.Os x
    log := S.log.stalk x }

namespace Hom

abbrev stalkMap (f : S ⟶ T) (x : S.X) : (T.stalk (f.hom x)).Hom (S.stalk x) :=
  f.pl.stalk x

end Hom
end LogSch

end OAI.NumberTheory.Transcendence
