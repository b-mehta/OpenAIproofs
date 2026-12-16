module

public import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Hermite interpolation in characteristic zero

The confluent Vandermonde system has independent rows and columns:
a polynomial of degree less than the number of jet conditions
is uniquely determined by the data and any data is realized.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Hermite

open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι]

theorem sum_multiplicity_le (p : K[X]) {x : ι → K} (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _

end OAI.NumberTheory.Transcendence.Hermite
