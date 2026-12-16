module

public import OAI.NumberTheory.Transcendence.Geo.Log.LogSch
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Charts on log schemes

We use "chart" in a permissive sense: a morphism from a pre-log ring B
to global sections. In particular we reserve "strict chart" for when
this actually generates the log structure with no extra relations
(after logification).

`c : LogSch.Chart B S` has a classifying scheme morphism
`c.geom : S.X ⟶ Sp B.A`. We prove the universal property of
`LogSch.affine B`, or more generally any strict chart with
`c.geom` an isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry

namespace PLRingSh

-- Low-priority fallbacks for unification of iterated field projections.
variable {X : Site} {Y : Site} {Z : Site}

/-- A (not necessarily strict) chart: a map on pre-log structures
from a constant base. -/
@[ext]
structure Chart (B : PLRing) (P : PLRingSh X) where
  stalk (p : X.pt) : B.Hom (P.stalk p)
  global_ring (a : B.A) : P.A.sheets.Global (fun p => (stalk p).ring a)
  global_map (m : B.M) : P.log.sheets.Global (fun p => (stalk p).map m)

namespace Chart

variable {A : PLRing} {B : PLRing} {C : PLRing}
variable {P : PLRingSh X} {Q : PLRingSh Y} {R : PLRingSh Z}
variable {f : Geom Y X} {g : Geom Z Y}

def IsStrict (c : Chart B P) : Prop := ∀ p, (c.stalk p).log.IsStrict

def pre (c : Chart B P) (u : A.Hom B) : Chart A P where
  stalk p := (c.stalk p).comp u
  global_ring a := c.global_ring (u.ring a)
  global_map m := c.global_map (u.map m)

def post (c : Chart B P) (φ : P.Map Q f) : Chart B Q where
  stalk p := (φ.stalk p).comp (c.stalk (f p))
  global_ring a := φ.ring.good.global (f.pull_global (c.global_ring a))
  global_map m := φ.log.good.global (f.pull_global (c.global_map m))

variable (c : Chart B P)

def ring : B.A →+* P.A.Raw where
  toFun a p := (c.stalk p).ring a
  map_one' := funext fun p => map_one (c.stalk p).ring
  map_mul' _ _ := funext fun p => map_mul (c.stalk p).ring _ _
  map_zero' := funext fun p => map_zero (c.stalk p).ring
  map_add' _ _ := funext fun p => map_add (c.stalk p).ring _ _

end Chart

end PLRingSh

namespace LogSch

abbrev Chart (B : PLRing) (S : LogSch) := PLRingSh.Chart B S.PL

end LogSch

variable {S T U : LogSch}

namespace PLRingSh.Chart

section
variable {A : PLRing} {B : PLRing}

def pull (c : LogSch.Chart B T) (f : S ⟶ T) : LogSch.Chart B S :=
  c.post f.pl

end

universe u v
variable {A : PLRing.{0,u}} {B : PLRing.{0,v}}

/-- Underlying geometric morphism of a chart. -/
def geom (c : LogSch.Chart B S) : S.X ⟶ Sp B.A :=
  Scheme.Hom.ofSpCoord c.ring (fun a =>
    S.X.regOn_𝒪.mp ((c.global_ring a).regOn Set.univ))

variable {c : LogSch.Chart B T}

/-- An affine chart: the scheme itself presents the affine log scheme of B. -/
structure IsAffine (c : LogSch.Chart B T) : Prop where
  strict : c.IsStrict
  iso : IsIso c.geom

end PLRingSh.Chart

end OAI.NumberTheory.Transcendence
