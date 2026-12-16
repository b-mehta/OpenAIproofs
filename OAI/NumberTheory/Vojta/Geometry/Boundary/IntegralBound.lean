module

public import OAI.NumberTheory.Vojta.Geometry.Boundary.ChartBounds
public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerCriterion
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.NumberTheory.Transcendence.Exponential.Displacement.Interpolation

/-!
# The integral case

Given `IntegerJacobianBound`, prove the bound with full cost assuming the coordinates
are integers. This mainly involves moving between polynomial and field
representations. In particular, the polynomial Jacobians are equal to
the dlog Jacobians times the coordinate products times a common factor;
the common factor doesn't affect the argument, by product formula.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

/-! ## Jacobian calculations -/

section

variable {K : Type} [Field K] [CharZero K]


def diffMatrix (D : I → Derivation ℚ K K) (y : I → K) : Matrix I I K :=
  Matrix.of fun i j => D i (y j)

variable {D : I → Derivation ℚ K K} {x y : I → K}

lemma det_diffMatrix (h : jac D y ≠ 0) :
    (diffMatrix D y).det = (∏ i, y i) * jac D y := by
  rw [jac, ← Matrix.det_mul_row]
  congr 1
  ext i j
  exact (mul_div_cancel₀ _ (ne_zero_of_jac h j)).symm

lemma det_diffMatrix_ne (h : jac D y ≠ 0) : (diffMatrix D y).det ≠ 0 := by
  rw [det_diffMatrix h]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne_zero_of_jac h i) h

end


/-! ## Presenting the charts by polynomials -/

namespace Menu

variable {A S : Type} {μ : Scale S} (M : Menu μ I A)

open OAI.NumberTheory.Transcendence.Exponential.Displacement (clear_of_rat_adjoin)

/-! ## Applying the integer Jacobian bound -/

omit [DecidableEq I] in
lemma local_identity (v : Place ℚ) {z j r : ℚ} {y : I → ℚ} {t : I → ℤ}
    (ht : ∀ i, (t i : ℚ) = y i)
    (hz : z ≠ 0) (he : z = r * j * ∏ i, y i) :
    Real.log (v.abv z) - arch v (∑ i, Real.log |(t i : ℝ)|) =
    logv v r + (logv v j - full v y) := by
  rw [he, mul_ne_zero_iff] at hz
  obtain ⟨hr, hj⟩ := mul_ne_zero_iff.mp hz.1
  have hy i : y i ≠ 0 := Finset.prod_ne_zero_iff.mp hz.2 i (Finset.mem_univ i)
  rw [← logv, he, logv_mul _ hz.1 hz.2, logv_mul _ hr hj, logv_prod _ _ hy]
  cases v with
  | inf v =>
    simp_rw [← ht, logv_intCast]
    rw [full, arch_eq rfl, add_sub_cancel_right, sub_zero]
  | fin v =>
    have hn i : logv (.fin v) (y i) ≤ 0 := (isIntegral_iff _).mp
      (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, ht i⟩) v
    rw [arch_eq_zero (Place.not_isInf_fin v), sub_zero, full]
    simp only [abs_of_nonpos (hn _), Finset.sum_neg_distrib, sub_neg_eq_add, add_assoc]


end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary
