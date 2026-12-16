module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Defs

/-! Scalar extension and permutation actions as Artin representations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Artin
open TensorProduct Filter Topology

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Artin k G)

section

variable (L : Type) [Field L] [Algebra k L]

/-- Extend scalars to L. -/
@[implicit_reducible] def baseChange : Artin L G where
  V := L ⊗[k] A.V
  ρ :=
    { toFun := fun g => LinearMap.baseChange L (A.ρ g)
      map_one' := by rw [map_one, LinearMap.baseChange_one]
      map_mul' := fun g h => by rw [map_mul, LinearMap.baseChange_mul] }
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one] with g hg
    change LinearMap.baseChange L (A.ρ g) = 1
    rw [hg, LinearMap.baseChange_one]

lemma baseChange_ρ (g : G) :
    (A.baseChange L).ρ g = LinearMap.baseChange L (A.ρ g) := rfl

@[simp] lemma character_baseChange (g : G) :
    (A.baseChange L).character g = algebraMap k L (A.character g) :=
  LinearMap.trace_baseChange _ _

end

@[implicit_reducible] def onSubmodule (W : Submodule k A.V)
    (hW : ∀ g, W ≤ W.comap (A.ρ g)) : Artin k G where
  V := W
  ρ := A.ρ.subrepresentation W hW
  isOpen_ker := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    filter_upwards [A.eventually_one] with g hg
    change _ = (1 : Module.End k W)
    refine LinearMap.ext fun x => Subtype.ext ?_
    change A.ρ g x.val = x.val
    rw [hg]; rfl

end OAI.NumberTheory.Transcendence.Artin
