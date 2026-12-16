module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic
public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap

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
