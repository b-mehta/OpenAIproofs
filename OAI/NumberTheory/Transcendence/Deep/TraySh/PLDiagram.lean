module
public import OAI.NumberTheory.Transcendence.Geo.Log.PrelogSh
public import OAI.NumberTheory.Transcendence.Geo.Topos.Diagram

/-!
# Diagram coefficients in pre-log rings

`PLRingCoeffs`: a sheaf of pre-log rings over each component of the sites
diagram, contravariant. `Map` over a fixed geometric base (same index diagram).
`Hom` for identity base. Composition laws phrased via `Arrow` (total arrows).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

attribute [local implicit_reducible] Geom.comp Geom.id

namespace PLRingSh

variable {S : Site} {T : Site} {U : Site} {V : Site}

/-- Arrow (geometric base bundled). -/
structure Arrow (A : PLRingSh S) (B : PLRingSh T) where
  base : Geom T S
  toMap : Map A B base

variable {f f' : Geom T S} {g : Geom U T}
variable {A : PLRingSh S} {B : PLRingSh T} {C : PLRingSh U} {D : PLRingSh V}
variable {A' : PLRingSh S} {B' : PLRingSh T}

namespace Map

@[implicit_reducible]
def arrow (u : Map A B f) : A.Arrow B := ⟨_, u⟩

end Map

namespace Arrow

@[implicit_reducible]
def comp (v : B.Arrow C) (u : A.Arrow B) : A.Arrow C :=
  (v.toMap.comp u.toMap).arrow

end Arrow

abbrev Arrow.raw (u : A.Arrow B) := u.toMap.raw

lemma Arrow.raw_ext {u v : A.Arrow B} (e : u.base = v.base) (h : u.raw = v.raw) : u = v := by
  cases u; cases v; cases e; cases Map.ext h; rfl

end PLRingSh

end OAI.NumberTheory.Transcendence
