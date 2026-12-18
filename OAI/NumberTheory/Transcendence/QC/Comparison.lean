module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic
public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap
public import OAI.NumberTheory.Transcendence.ModSh.Comparison
public import OAI.NumberTheory.Transcendence.TopSite.Coverage
public import Mathlib.Topology.Sheaves.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.Sheaves.Functors
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Basic
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.RingSh.Restriction

section
-- merged from OAI.NumberTheory.Transcendence.QC.Presentations

/-!
# Generators and presentations are categorical

For comparison with Mathlib. We show that the concrete notions on an
open set (generators, presentations) admit categorical interpretations
on the subspace. Category instances are scoped.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Bridge

open CategoryTheory Limits

open ModSh

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0,u} (TopSite X)}

scoped instance : Category (ModSh.{0,u,u} R) where
  Hom := Hom
  id := Hom.id
  comp f g := g.comp f
  id_comp := Hom.comp_id
  comp_id := Hom.id_comp
  assoc _ _ _ := (Hom.comp_assoc ..).symm

end QC.Bridge
end OAI.NumberTheory.Transcendence
end
end

end

/-!
# Comparison of quasi-coherent sheaves and vector bundles

For the equivalence `RingSh.Realization.modEquivalence`, we show compatibility
with the predicates QC, FT, FP, VB: the first three correspond exactly to
Mathlib's quasi-coherence, finite-type and finite-presentation conditions;
VB corresponds to finite presentation plus local freeness.

See the `qc_iff`, `ft_iff`, `fp_iff`, `vb_iff` lemmas in namespace `QC.Bridge`.
They take an arbitrary identification, so can also be used for modules
constructed by the inverse functor, with `i` the counit.

We spell out the specialization to the equivalence for a scheme.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory Limits SheafOfModules

namespace QC.Bridge

universe u
variable {X : Type} [TopologicalSpace X] {R : RingSh.{0, u} (TopSite X)}
variable {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
variable (e : RingSh.Realization R R')
variable {M : ModSh.{0, u, u} R} {M' : SheafOfModules.{u} R'} (i : e.modFunctor.obj M ≅ M')

-- sheafification at universe u
open scoped ToposInterop

variable (U : Opens X) (I J : Type u)

/-- The corresponding identification on the open. -/
def onIso : (e.overEquivalence U).functor.obj (M.onSet U) ≅ M'.over U :=
  e.overIso U M ≪≫ (overFunctor R' U).mapIso i

lemma freeOn_iso_iff :
    M.FreeOn U I ↔ Nonempty (((R.free I).onSet U) ≅ M.onSet U) := by
  constructor
  · rintro ⟨g, hg, s⟩
    exact ⟨(ModSh.Equiv.ofBijective hg.onSet (fun x => s _ x.2)).toIso⟩
  · rintro ⟨g⟩
    obtain ⟨f, hf, a⟩ := ModSh.Hom.exists_extend g.hom U.isOpen
    refine ⟨f, hf, fun x hx => (funext (a ⟨x, hx⟩)).symm ▸ ?_⟩
    exact (ModSh.isIso_iff_bijective g.hom).mp g.isIso_hom ⟨x, hx⟩

end QC.Bridge
end OAI.NumberTheory.Transcendence
