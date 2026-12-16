module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerRelative

/-!
# Brauer induction of prescribed parity

Relative Brauer induction tests d on subgroups containing the center.
Thus projection to a specified sign under a central involution tests
only characters of that sign.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin.Brauer
open Arith

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- Relative Brauer induction in subgroup form. -/
lemma span
    (N : Subgroup G) (hn : commutator G ≤ N)
    (S : AddSubgroup (G → qbar))
    (ht : ∀ H : Subgroup G, Subgroup.center G ≤ H → ∀ χ : CFT.Char H,
      (∃ t : H, t.val ∈ N ∧ χ t ≠ 1) →
      χ.toArtin.pushSub.character ∈ S)
    (A : Artin qbar G) (ha : A.Irred) (hk : ¬N ≤ A.ρ.ker) :
    A.character ∈ S := by
  let q := QuotientAddGroup.mk' S
  refine (QuotientAddGroup.eq_zero_iff _).mp
    (relative N hn (fun A => q A.character) ?_ ?_ A ha hk)
  · exact {
      base := by rw [character_null,map_zero]
      congr := fun he => congrArg q he
      prod := fun _ _ => by rw [character_prod,map_add]
    }
  · exact fun H hz χ hx => (QuotientAddGroup.eq_zero_iff _).mpr (ht H hz χ hx)


end Artin.Brauer

end OAI.NumberTheory.Transcendence
