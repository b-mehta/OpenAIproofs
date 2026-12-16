module
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Basic
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Disc

/-!
# Exponential and logarithm

We verify the exponential series' exact convergence disc
(Cp, and normed extensions of Qp), and prove norm estimates
and the inverse relationship between exponential and logarithm.
-/

noncomputable section

namespace PadicComplex

open Filter NormedSpace Topology

variable (p : ℕ) [hp : Fact p.Prime]

include hp in
private lemma p_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

public lemma expRadius_pos : 0 < expRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (p_real p)) _

public lemma expRadius_lt_one : expRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p_real p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (p_real p)))

public lemma expRadius_pow : expRadius p ^ (p-1) = (p : ℝ)⁻¹ := by
  rw [expRadius, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hp.out.one_le,
    Nat.cast_one, div_mul_cancel₀ _ (sub_pos.mpr (p_real p)).ne', Real.rpow_neg_one]

namespace LogTheory
variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]

private lemma norm_factorial (n : ℕ) :
    ‖(n.factorial : K)‖ = expRadius p ^ ((p-1) * padicValNat p n.factorial) := by
  rw [norm_natCast p K n.factorial_pos, pow_mul, expRadius_pow, inv_pow]

public lemma le_norm_factorial (n : ℕ) :
    expRadius p ^ (n-1) ≤ ‖(n.factorial : K)‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [norm_factorial p]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.le_sub_one_of_lt (Nat.padicValNat_def ▸
      sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn))

public lemma le_radius :
    ENNReal.ofReal (expRadius p) ≤ (expSeries ℚ_[p] K).radius := by
  change ((expRadius p).toNNReal : ENNReal) ≤ _
  refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
  rw [expSeries_eq_ofScalars, FormalMultilinearSeries.ofScalars_norm, norm_inv,
    Real.coe_toNNReal _ (expRadius_pos p).le, ← div_eq_inv_mul]
  have hp' := expRadius_pos p
  exact div_le_one_of_le₀
    ((pow_le_pow_of_le_one hp'.le (expRadius_lt_one p).le
      (Nat.sub_le n 1)).trans (le_norm_factorial p _ n))
    (norm_nonneg _)

variable {p K}

public lemma mem_exp_ball {x : K} (hx : ‖x‖ < expRadius p) :
    x ∈ Metric.eball 0 (expSeries ℚ_[p] K).radius := by
  rw [Metric.mem_eball, edist_dist, dist_zero_right]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (expRadius_pos p)).mpr hx)
    (le_radius p K)

variable [CompleteSpace K]

public lemma hasSum_exp {x : K} (hx : ‖x‖ < expRadius p) :
    HasSum (fun n : ℕ => x^n / (n.factorial : K)) (exp x) :=
  expSeries_div_hasSum_exp_of_mem_ball _ x (mem_exp_ball hx)

public lemma exp_add {x y : K} (hx : ‖x‖ < expRadius p) (hy : ‖y‖ < expRadius p) :
    exp (x+y) = exp x * exp y :=
  exp_add_of_mem_ball (mem_exp_ball hx) (mem_exp_ball hy)
variable [IsUltrametricDist K]

omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K] hp in
private lemma nat_mul_close {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    ‖(m : K)*x‖ < expRadius p := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg x)
    (IsUltrametricDist.norm_natCast_le_one K m)).trans_lt hx

public lemma exp_nat_mul {x : K} (hx : ‖x‖ < expRadius p) (m : ℕ) :
    exp ((m : K)*x) = exp x ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, exp_add (nat_mul_close hx m) hx, ih, pow_succ]

section
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

public lemma norm_hasSum_le {f : ℕ → K} {y : K} (hf : HasSum f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖f n‖ ≤ r) : ‖y‖ ≤ r := by
  refine le_of_tendsto' hf.tendsto_sum_nat.norm fun n => ?_
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (hb n))

omit [IsUltrametricDist K] in
private lemma error_le {x : K} (hx : ‖x‖ < expRadius p)
    (n : ℕ) {d : K} (hd : expRadius p ^ (n+1) ≤ ‖d‖) :
    ‖x‖^(n+2) / ‖d‖ ≤ ‖x‖^2 / expRadius p := by
  have hp' := expRadius_pos p
  rw [div_le_div_iff₀ ((pow_pos hp' _).trans_le hd) hp', pow_add, mul_comm (‖x‖^n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hd) (sq_nonneg _)
  rw [pow_succ]
  gcongr

private lemma norm_of_quadratic {x z : K} (hx : ‖x‖ < expRadius p)
    (hz : ‖z-x‖ ≤ ‖x‖^2 / expRadius p) : ‖z‖ = ‖x‖ := by
  by_cases h : x = 0
  · simpa [h] using hz
  refine norm_eq_of_sub_lt (hz.trans_lt ?_)
  rw [div_lt_iff₀ (expRadius_pos p), sq]
  gcongr
end

public lemma norm_exp_error {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1 - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h0 := LogTheory.hasSum_exp hx
  have h := (hasSum_nat_add_iff' (f := fun n => x^n / (n.factorial : K)) 2).mpr h0
  simp [Finset.sum_range_succ, ← sub_sub] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_pow]
  exact error_le hx n (le_norm_factorial p K (n+2))

public lemma norm_exp_sub_one {x : K} (hx : ‖x‖ < expRadius p) :
    ‖exp x - 1‖ = ‖x‖ :=
  norm_of_quadratic hx (norm_exp_error hx)

section
omit [CompleteSpace K]
variable {f : K → K}

public lemma norm_log_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (1+x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h := (hasSum_nat_add_iff' 1).mpr (hf.series (hx.trans (expRadius_lt_one p)))
  simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_zero,
    div_one] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    ← Nat.cast_add_one]
  refine error_le hx n ((le_norm_factorial p K (n+2)).trans ?_)
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

public lemma norm_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    ‖f x‖ = ‖x-1‖ := by
  simpa only [add_sub_cancel] using norm_of_quadratic hx (norm_log_error hf hx)

public lemma norm_log_sub_log (hf : IsLog p f) {x y : K}
    (hx : ‖x-1‖ < expRadius p) (hy : ‖y-1‖ < expRadius p) :
    ‖f x - f y‖ = ‖x-y‖ := by
  have h := expRadius_lt_one p
  have hy' := close_inv h.le hy
  rw [sub_eq_add_neg, ← hf.inv, ← hf.mul (close_ne (hx.trans h)) (close_ne (hy'.trans h)),
    norm_log hf (close_mul h.le hx hy'), ← div_eq_mul_inv,
    div_sub_one (close_ne (hy.trans h)), norm_div, close_norm (hy.trans h), div_one]
end

variable {f : K → K}

private lemma norm_log_exp_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (exp x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have he := norm_exp_sub_one hx
  have h := norm_log_error hf (he.trans_lt hx)
  rw [add_sub_cancel, he] at h
  rw [← sub_add_sub_cancel (f (exp x)) (exp x - 1) x]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (norm_exp_error hx))

/-- Invert the series: the error bound at p^n ⋅ x divided by ‖p^n‖ tends to zero. -/
public lemma log_exp (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    f (exp x) = x := by
  have lim := (tendsto_pow_p p K).norm.mul_const (‖x‖^2 / expRadius p)
  rw [norm_zero, zero_mul] at lim
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto' lim fun n => ?_
  have h := norm_log_exp_error hf (nat_mul_close hx (p^n))
  rw [exp_nat_mul hx, hf.pow, ← mul_sub, Nat.cast_pow, norm_mul, norm_mul,
    mul_pow, mul_div_assoc, sq, mul_assoc] at h
  refine le_of_mul_le_mul_left h ?_
  rw [norm_pow, norm_p]
  have := hp.out.pos
  positivity

public lemma exp_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    exp (f x) = x := by
  have h := (norm_log hf hx).trans_lt hx
  have := norm_log_sub_log hf ((norm_exp_sub_one h).trans_lt h) hx
  rw [log_exp hf h, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at this
  exact this

end LogTheory

end PadicComplex
