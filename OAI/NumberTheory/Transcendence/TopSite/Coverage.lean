module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
public import Mathlib.Topology.Sheaves.Sheaf
public import OAI.NumberTheory.Transcendence.ToposInterop.Sheaves
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbStep

/-! TopSite has the ordinary coverage. Comparison with ordinary sheaves. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TopSite
open CategoryTheory
universe v

theorem topology_eq (X : Type) [TopologicalSpace X] :
    (TopSite X).topology = Opens.grothendieckTopology X := by
  ext U R
  rw [(TopSite X).mem_topology_iff, Opens.mem_grothendieckTopology]
  constructor
  · intro h x hx
    obtain ⟨V,y,f,_,hf⟩ := h x ⟨hx⟩
    exact ⟨V,f,hf,y.down⟩
  · intro h x hx
    obtain ⟨V,f,hf,hx'⟩ := h x hx.down
    exact ⟨V,⟨hx'⟩,f,rfl,hf⟩

end OAI.NumberTheory.Transcendence.TopSite
