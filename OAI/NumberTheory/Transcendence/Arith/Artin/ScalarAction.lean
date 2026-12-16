module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Character

/-!
# Scalar actions and kernels

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

/-- A specified element acts by a specified scalar. -/
def Acts (g : G) (c : k) : Prop := A.ρ g = c • 1

namespace Acts

variable {A B} {g : G} {c d : k}

lemma apply (h : A.Acts g c) (x : A.V) : A.ρ g x = c • x := by rw [h]; rfl

lemma character (h : A.Acts g c) : A.character g = c * A.dim := by
  rw [character_apply, h, map_smul, LinearMap.trace_one]; rfl

lemma mul_character (h : A.Acts g c) (t : G) : A.character (g*t) = c * A.character t := by
  rw [character_apply, map_mul, h, smul_mul_assoc, one_mul, map_smul]; rfl

end Acts

theorem acts_iff {g : G} {c : k} :
    A.Acts g c ↔ ∀ x, A.ρ g x = c • x :=
  ⟨fun h => h.apply, fun h => LinearMap.ext h⟩

@[simp] theorem acts_one {g : G} : A.Acts g 1 ↔ g ∈ A.ρ.ker := by
  rw [Acts, one_smul]; rfl

variable {A B} in
theorem ker_congr [IsTopologicalGroup G] [CompactSpace G] [CharZero k]
    (h : A.character = B.character) : A.ρ.ker = B.ρ.ker :=
  ker_iso (isoOfCharacter h)


theorem acts_of_dim_one (h : A.dim = 1) (g : G) : A.Acts g (A.character g) := by
  have := A.dim_pos_iff.mp (by omega)
  have e : Module.finrank k (Module.End k A.V) = 1 :=
    (Module.finrank_linearMap k k A.V A.V).trans (by change A.dim * A.dim = 1; rw [h, mul_one])
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' 1 one_ne_zero).mp e (A.ρ g)
  have ha : A.Acts g c := hc.symm
  rw [ha.character, h, Nat.cast_one, mul_one]; exact ha


namespace Irred

variable {A}

variable [IsAlgClosed k]


theorem exists_acts (h : A.Irred) {g : G} (hg : ∀ t, Commute (A.ρ g) (A.ρ t)) :
    ∃ c : k, A.Acts g c := by
  let f : A.Hom A := ⟨A.ρ g, fun t => hg t⟩
  obtain ⟨c,hc⟩ := h.scalar f
  exact ⟨c, congrArg IntertwiningMap.toLinearMap hc⟩

theorem exists_acts_center (h : A.Irred) {g : G} (hg : g ∈ Subgroup.center G) :
    ∃ c : k, A.Acts g c :=
  h.exists_acts (fun t => Commute.map ((Subgroup.mem_center_iff.mp hg t).symm) A.ρ)

theorem dim_of_rho_comm (h : A.Irred) (hc : ∀ g t, Commute (A.ρ g) (A.ρ t)) :
    A.dim = 1 := by
  have := h.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : A.V)
  let W : Subrepresentation A.ρ :=
    ⟨Submodule.span k {x}, fun g y hy => by
      obtain ⟨c,hc⟩ := h.exists_acts (hc g)
      rw [hc.apply]
      exact Submodule.smul_mem _ _ hy⟩
  obtain hb|ht := (A.irred_iff.mp h).2 W
  · exact (hx (Submodule.span_singleton_eq_bot.mp hb)).elim
  · exact (finrank_eq_one_iff_of_nonzero x hx).mpr ht

theorem dim_of_commutator_le (h : A.Irred) (hc : commutator G ≤ A.ρ.ker) : A.dim = 1 := by
  apply h.dim_of_rho_comm
  intro g t
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, MonoidHom.eq_iff]
  apply hc
  nth_rw 2 [← inv_inv g]
  nth_rw 2 [← inv_inv t]
  rw [mul_inv_rev, ← mul_assoc]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end Irred

end Artin

end OAI.NumberTheory.Transcendence
