module

public import OAI.NumberTheory.Transcendence.ToposInterop.ChartMaps
public import Mathlib.Topology.Sheaves.Functors
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
public import Mathlib.Topology.Sheaves.Sheaf

/-! Identification with pull and push of TopCat sheaves.
For pullback at higher coefficient universes than the TopCat API,
apply the general `pullbackIso` / `pullbackAbIso` for site functors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TopSite

open CategoryTheory TopologicalSpace
open scoped ToposInterop

universe v

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

def model : (map f.hom).Models (Opens.map f) where
  sec _ := ⟨fun _ x => x, fun _ _ _ => trivial⟩
  bijective _ _ := Function.bijective_id
  natural _ _ _ := rfl

end OAI.NumberTheory.Transcendence.TopSite
