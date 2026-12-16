module

public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse

/-!
# Translation and triangularity

Binomial formula for translation matrices on monomials; top-degree
block depends only on the linear part.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial

variable {σ τ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}

section shift
variable [DecidableEq σ]

lemma bind₁_affine_shift (b : σ → R) : bind₁ (affine 1 b) = translate b := by
  ext i
  simp [affine, Matrix.one_apply, add_comm]

lemma coeff_monoEval_affine_shift (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) = (m.choose n : R) * monoEval (m - n) b := by
  rw [← bind₁_monomial_one, bind₁_affine_shift, coeff_translate, hasse_monomial,
    mul_one, eval_monomial]
  rfl

lemma coeff_monoEval_affine_shift_prod (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) =
      ∏ i, (((m i).choose (n i) : R) * b i ^ (m i - n i)) := by
  rw [coeff_monoEval_affine_shift, monoEval_prod, Finsupp.choose_fintype, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  simp [Finsupp.tsub_apply]

end shift

end OAI.NumberTheory.Transcendence.PolyAction
