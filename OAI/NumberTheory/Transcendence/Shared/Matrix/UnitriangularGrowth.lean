module

public import OAI.NumberTheory.Transcendence.Shared.Matrix.BlockUnitriangular
public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Polynomial growth of unitriangular products

An entrywise norm bound, with no need for an order on all blocks.
-/

public section

namespace Matrix

variable {R α ι : Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]

theorem entry_norm_prod_le (l : List (Matrix ι ι R)) {B : ℝ} (hB : 0 ≤ B)
    {grade : ι → α} (ht : ∀ A ∈ l, BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j : ι) :
    ‖l.prod i j‖ ≤ (1 + l.length * (Fintype.card ι * B)) ^ Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι * B
  have hC : 0 ≤ C := by positivity
  suffices ‖l.prod i j‖ ≤ (1 + l.length * C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil => by_cases hij : i = j <;> simp [hij]
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hx : 1 ≤ 1 + l.length * C := le_add_of_nonneg_right (by positivity)
    rw [List.prod_cons, ← add_sub_cancel l.prod (A * l.prod), ← sub_one_mul, Matrix.add_apply,
      List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hw (k : ι) : ‖(A - 1) i k * l.prod k j‖ ≤ B * (1 + l.length * C)^(D i) := by
      rcases eq_or_ne ((A - 1) i k) 0 with he | he
      · simpa [he] using mul_nonneg hB (pow_nonneg (by positivity) _)
      have hlt := (ht A (.head ..)).sub_one.lt he
      rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hlt.ne), sub_zero]
      exact (norm_mul_le ..).trans <| mul_le_mul (h A (.head ..) i k)
        ((ih k).trans (pow_le_pow_right₀ hx (blockDepth_lt hlt))) (norm_nonneg _) hB
    have hh := norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Matrix.mul_apply] at hh
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ', pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)

end Matrix
