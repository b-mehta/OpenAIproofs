module

public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Tape

/-!
# Composable chains of rectangular matrices, first acts first

`msteps A n` is `A (n-1) * ... * A 0`; the intermediate dimensions may vary.
See `Near.msteps` for approximation given size and precision budgets.

For the useful special case of square matrices we also give versions
for the product of a mapped list (first acts last).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

section
variable {m n : ℕ → Type} [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
variable [DecidableEq (m 0)] [DecidableEq (n 0)]
variable {K L : Type}

export MumfordTate.L (msteps)

end

section list

variable {K : Type*}

variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}

variable [NormedField K]

theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]

theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]

end list

end OAI.NumberTheory.Transcendence.MatrixApprox
