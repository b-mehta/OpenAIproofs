module

public import OAI.NumberTheory.Transcendence.Geo.Topos.OverMap
public import OAI.NumberTheory.Transcendence.Deep.Et.Site
public import OAI.NumberTheory.Transcendence.Geo.Topos.Diagram

/-!
# Induced morphism of small étale sites

We write `EtSite.map f` for the geometric morphism
`etSites.map f`, induced by a scheme morphism `f`.
See `OverMap` for API.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}}

namespace EtSite

abbrev map (f : X ⟶ Y) : Geom (EtSite X) (EtSite Y) := OverSite.map _ _ f

end EtSite

end OAI.NumberTheory.Transcendence
