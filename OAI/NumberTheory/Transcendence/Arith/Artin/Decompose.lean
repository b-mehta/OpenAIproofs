module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Additive

/-!
# Decomposition by irreducible constituents

Over algebraically closed characteristic-zero coefficients.
An actual isomorphism is available by applying `isoOfCharacter` to
any of the character formulas and using `directSum`,
`sumOver`, `copies` and their character lemmas.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k] [IsAlgClosed k]

/-- Character decomposition, for any finite set covering the constituents. -/
theorem character_decomp (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    A.character = ∑ i ∈ s, A.mult i • i.character := by
  classical
  let D := sumOver s (fun i => i.rep.copies (A.mult i))
  suffices A.character = D.character by simpa [D] using this
  rw [character_eq_iff]
  intro i
  simp only [D, mult_sumOver, mult_copies, Irr.mult_rep, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split
  · rfl
  next hn =>
    exact Nat.eq_zero_of_not_pos fun hp => hn (h ((A.mem_constituents _).mpr hp))


variable {M : Type*} [CommMonoid M] {f : Artin k G → M} {P : Artin k G → Prop}


namespace IsMultiplicativeOn

variable {A} (hf : IsMultiplicativeOn P f)
include hf

@[to_additive (dont_translate := k G)]
theorem decomp (ha : P A) (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    f A = ∏ i ∈ s, f i.rep ^ A.mult i :=
  hf.of_sum_nsmul s Irr.rep _ ha
    (by simpa only [Irr.character_rep] using (character_decomp A s h))

end IsMultiplicativeOn


namespace IsMultiplicative

variable (hf : IsMultiplicative f)
include hf

@[to_additive (dont_translate := k G)]
theorem decomp (A : Artin k G) (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    f A = ∏ i ∈ s, f i.rep ^ A.mult i :=
  hf.all.decomp trivial s h

end IsMultiplicative

/-- Recognize an exact sum by lower bounds on distinct constituents. -/
theorem character_eq_sum_nsmul_of_le {ι : Type} [Fintype ι] (R : ι → Artin k G)
    (hr : ∀ i, (R i).Irred) (hi : Function.Injective (fun i => (R i).character))
    (n : ι → ℕ) (hm : ∀ i, n i ≤ (R i).pair A)
    (hd : A.dim ≤ ∑ i, n i * (R i).dim) :
    A.character = ∑ i, n i • (R i).character := by
  classical
  let B := directSum (fun i => (R i).copies (n i))
  suffices B.character = A.character by simpa [B] using this.symm
  rw [← iso_iff]
  apply iso_of_mult_le _ _ _ (by simpa [B] using hd)
  intro j
  simp only [B, pair_directSum, pair_copies, mult, j.irred.pair_eq (hr _)]
  by_cases he : ∃ i, j.rep.character = (R i).character
  · obtain ⟨i,h⟩ := he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [ite_eq_left h, mul_one, pair_congr_left A h]
      exact hm i
    · intro l _ hn
      rw [ite_eq_right (fun e => hn (hi (e.symm.trans h))), mul_zero]
  · push Not at he
    simp only [he, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    exact Nat.zero_le _


end Artin

end OAI.NumberTheory.Transcendence
