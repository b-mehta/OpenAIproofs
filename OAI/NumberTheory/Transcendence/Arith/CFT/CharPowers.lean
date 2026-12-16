module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Char
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Powers of a character
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open scoped Classical

namespace Char

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

lemma ker_le_pow (χ : Char G) (i : ℕ) : χ.ker ≤ (χ ^ i).ker := by
  intro x hx
  rw [mem_ker, pow_apply, χ.mem_ker.mp hx, one_pow]

lemma exists_pow_of_ker_le {χ ψ : Char G} (hf : χ.ker.FiniteIndex) (h : χ.ker ≤ ψ.ker) :
    ∃ i < orderOf χ, χ ^ i = ψ := by
  let H := G ⧸ χ.ker
  let a : H →* qbar := QuotientGroup.lift χ.ker χ.toMonoidHom le_rfl
  let b : H →* qbar := QuotientGroup.lift χ.ker ψ.toMonoidHom h
  have inj : Function.Injective a := by
    refine (injective_iff_map_eq_one a).mpr fun x => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective χ.ker x
    exact fun h => (QuotientGroup.eq_one_iff g).mpr h
  have := χ.isCyclic_quotient hf
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have ho := orderOf_eq_card_of_forall_mem_zpowers hg
  have hroot := IsPrimitiveRoot.orderOf (a g)
  rw [orderOf_injective a inj, ho] at hroot
  obtain ⟨i, hi, he⟩ := hroot.eq_pow_of_pow_eq_one (ξ := b g)
    (by rw [← map_pow, pow_card_eq_one', map_one])
  rw [χ.orderOf_eq hf]
  refine ⟨i, hi, ext fun x => ?_⟩
  rw [pow_apply]
  change a (x : H) ^ i = b (x : H)
  obtain ⟨m, heq⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  rw [← heq, map_zpow, map_zpow, ← he, ← zpow_natCast, ← zpow_natCast _ i, ← zpow_mul, ← zpow_mul, mul_comm]

variable [CompactSpace G]

lemma ker_le_iff_pow (χ ψ : Char G) : χ.ker ≤ ψ.ker ↔ ∃ i : ℕ, χ ^ i = ψ :=
  ⟨fun h =>
      let ⟨i, _, hi⟩ := exists_pow_of_ker_le χ.finiteIndex_ker h
      ⟨i, hi⟩,
    by rintro ⟨i, rfl⟩; exact χ.ker_le_pow i⟩

/-- Enumerate all powers. -/
def powers (χ : Char G) : Finset (Char G) :=
  (Finset.range (orderOf χ)).image (χ ^ ·)

lemma mem_powers {χ ψ : Char G} : ψ ∈ χ.powers ↔ χ.ker ≤ ψ.ker := by
  simp only [powers, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, _, he⟩ => (ker_le_iff_pow ..).mpr ⟨i, he⟩,
    exists_pow_of_ker_le χ.finiteIndex_ker⟩

omit [CompactSpace G] in
lemma card_powers (χ : Char G) : χ.powers.card = orderOf χ := by
  rw [powers, Finset.card_image_of_injOn, Finset.card_range]
  simpa using pow_injOn_Iio_orderOf (x := χ)

end Char
end OAI.NumberTheory.Transcendence.Arith.CFT
