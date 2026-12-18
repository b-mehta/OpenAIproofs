module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel

/-!
# Gaussian kernels

The real-space density and the contour-shift kernel for variance `v`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

variable {v : ℝ}

/-- Centered Gaussian density of variance `v` (for `v > 0`). -/
def density (v x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt (2 * π * v)

lemma density_nonneg (v x : ℝ) : 0 ≤ density v x := by
  unfold density
  positivity

lemma continuous_density (v : ℝ) : Continuous (density v) := by
  unfold density
  fun_prop

lemma integral_density (hv : 0 < v) : ∫ x, density v x = 1 := by
  unfold density
  rw [integral_div,
    show (fun x => Real.exp (-x ^ 2 / (2 * v))) =
      (fun x => Real.exp (-(1 / (2 * v)) * x ^ 2)) by funext; congr 1; ring,
    integral_gaussian, show π / (1 / (2 * v)) = 2 * π * v by field_simp,
    div_self (by positivity)]

lemma integrable_density (hv : 0 < v) : Integrable (density v) := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans (integral_density hv))

lemma density_le_exp (hv : 1 ≤ v) (x : ℝ) :
    density v x ≤ Real.exp (-x ^ 2 / (2 * v)) := by
  apply div_le_self (by positivity)
  rw [Real.one_le_sqrt]
  nlinarith [Real.two_le_pi]

lemma density_le_one (hv : 1 ≤ v) (x : ℝ) : density v x ≤ 1 := by
  refine (density_le_exp hv x).trans ?_
  exact Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by linarith)

/-- Kernel paired with the prime Dirichlet series. -/
def kernel (v t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z - 1) * t + (v : ℂ) / 2 * (z - 1) ^ 2)

lemma differentiable_kernel (v t : ℝ) : Differentiable ℂ (kernel v t) := by
  unfold kernel
  fun_prop

lemma norm_kernel (v t : ℝ) (z : ℂ) :
    ‖kernel v t z‖ = Real.exp ((z.re - 1) * t +
      v / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)) := by
  simp [kernel, Complex.norm_exp, pow_two]

open Complex (I)

private lemma normalization (hv : 0 < v) :
    ((π : ℂ) / -(- (v : ℂ) / 2)) ^ ((1 : ℂ) / 2) =
      (2 * π : ℂ) / Real.sqrt (2 * π * v) := by
  have h : Real.sqrt (π / -(-v / 2)) = (2 * π) / Real.sqrt (2 * π * v) := by
    rw [show π / -(-v / 2) = (2 * π) ^ 2 / (2 * π * v) by field_simp,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs := congrArg Complex.ofReal h
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by rw [neg_div, neg_neg]; positivity)] at hs
  push_cast at hs
  exact hs

/-- Inversion on `Re z = 2`, by completing the square. -/
lemma inversion (hv : 0 < v) (t x : ℝ) :
    (∫ y : ℝ, Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I)) =
      (2 * π : ℂ) * density v (x - t) := by
  have hexp (y : ℝ) :
      Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I) =
        Complex.exp ((-(v : ℂ) / 2) * y ^ 2 +
          ((t : ℂ) - x + v) * I * y + ((t : ℂ) - x + (v : ℂ) / 2)) := by
    rw [kernel, ← Complex.exp_add]
    congr 1
    linear_combination (v : ℂ) / 2 * (y : ℂ) ^ 2 * Complex.I_sq
  simp_rw [hexp]
  rw [integral_cexp_quadratic (by simp; linarith), normalization hv, density]
  push_cast
  rw [mul_pow, Complex.I_sq, div_mul_eq_mul_div, mul_div_assoc]
  congr 3
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring

/-! ## Smoothing an interval -/

def weight (b v x : ℝ) : ℝ := ∫ y in (0 : ℝ)..b, density v (x - y)

lemma weight_nonneg {b : ℝ} (hb : 0 ≤ b) (v x : ℝ) : 0 ≤ weight b v x :=
  intervalIntegral.integral_nonneg hb (fun _ _ => density_nonneg _ _)

lemma weight_eq (b v x : ℝ) :
    weight b v x = ∫ y in x - b..x, density v y := by
  simp [weight]

lemma weight_lipschitz (hv : 1 ≤ v) (b x y : ℝ) :
    |weight b v x - weight b v y| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  have hi := (continuous_density v).intervalIntegrable (μ := volume)
  have bound {s t : ℝ} (hst : s ≤ t) :
      (∫ u in s..t, density v u) ∈ Icc 0 (t - s) := by
    refine ⟨intervalIntegral.integral_nonneg hst (fun _ _ => density_nonneg _ _), ?_⟩
    simpa using intervalIntegral.integral_mono_on hst (hi _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => density_le_one hv _)
  rw [weight_eq, weight_eq,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    abs_of_nonpos (sub_nonpos.mpr h)]
  obtain ⟨h₁, h₂⟩ := bound h
  obtain ⟨h₃, h₄⟩ := bound (sub_le_sub_right h b)
  rw [abs_le]
  constructor <;> linarith

lemma weight_periodic_sum {b : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (x : ℝ) (s : Finset ℤ) :
    ∑ k ∈ s, weight b v (x + k * b) ≤ 1 := by
  let I (k : ℤ) := Ioc (x + k * b - b) (x + k * b)
  have hw (k : ℤ) : weight b v (x + k * b) = ∫ y in I k, density v y := by
    rw [weight_eq, intervalIntegral.integral_of_le (sub_le_self _ hb)]
  have hd {i j : ℤ} (hij : i < j) : Disjoint (I i) (I j) := by
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    linarith [hyi.2, hyj.1, mul_le_mul_of_nonneg_right h hb]
  have hi := integrable_density hv
  simp_rw [hw]
  rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) ?_
      (fun _ _ => hi.integrableOn), ← integral_density hv]
  · exact setIntegral_le_integral hi (Eventually.of_forall (density_nonneg v))
  · intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).elim hd fun h => (hd h).symm

def intervalFactor (b : ℝ) (z : ℂ) : ℂ := ∫ y : ℝ in 0..b, Complex.exp ((z - 1) * y)

lemma intervalFactor_one (b : ℝ) : intervalFactor b 1 = b := by
  simp [intervalFactor]

lemma intervalFactor_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.re < 1) :
    intervalFactor b z ≠ 0 := by
  have h : z - 1 ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at hz; simp at hz)
  rw [intervalFactor, integral_exp_mul_complex h, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  refine div_ne_zero (sub_ne_zero.mpr ?_) h
  have hlt : ‖Complex.exp ((z - 1) * b)‖ < 1 := by
    simpa [Complex.norm_exp] using mul_neg_of_neg_of_pos (sub_neg.mpr hz) hb
  intro e
  simp [e] at hlt

lemma intervalFactor_conj {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    intervalFactor b (conj z) = conj (intervalFactor b z) := by
  simp [intervalFactor, intervalIntegral.integral_of_le hb, ← integral_conj, ← Complex.exp_conj]

lemma intervalFactor_pos {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.im = 0) :
    0 < (intervalFactor b z).re := by
  change 0 < Complex.reCLM (intervalFactor b z)
  rw [intervalFactor, ← Complex.reCLM.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_pos hb (by fun_prop)
    · intro x _
      simpa [Complex.exp_re, hz] using (Real.exp_pos ((z.re - 1) * x)).le
    · exact ⟨0, left_mem_Icc.mpr hb.le, by simp⟩
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma integral_residue_kernel (b v t : ℝ) (z r : ℂ) :
    ∫ y in (0 : ℝ)..b, (r * kernel v (t + y) z).re =
      (r * intervalFactor b z * kernel v t z).re := by
  change ∫ y in (0 : ℝ)..b, Complex.reCLM (r * kernel v (t + y) z) = Complex.reCLM _
  rw [Complex.reCLM.intervalIntegral_comp_comm]
  · congr 1
    rw [intervalFactor, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [kernel, kernel, mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
    ring_nf
  · refine Continuous.intervalIntegrable ?_ _ _
    unfold kernel
    fun_prop

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Bounds

/-!
# Exponential rates for the Gaussian argument

`T` is the logarithm of the prime scale; variance is `c*T`.
We work uniformly for `t` close to `T`, within relative `2*δ`.

With variance parameter `c` sufficiently small compared to `δ^2`
and rectangle height sufficiently large compared to `1/√c`, we can
truncate **both** in prime-log space (outside a very narrow window)
and in frequency space (even at fixed height). Both tail estimates
are arranged so we can use absolute convergence on the line at 2.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

/-- A common (loose) rate for errors before summing over primes or contour pieces. -/
def err (δ T : ℝ) : ℝ := Real.exp ((-1 / 2 + 3 * δ) * T)

lemma err_nonneg (δ T : ℝ) : 0 ≤ err δ T := (Real.exp_pos _).le

structure Window (δ c T t : ℝ) : Prop where
  pos : 0 < δ
  small : δ < 1 / 1000
  cpos : 0 < c
  narrow : c ≤ δ ^ 2 / 10 ^ 12
  large : 2 ≤ c * T
  near : |t - T| ≤ 2 * δ * T

namespace Window

variable {δ c T t : ℝ} (h : Window δ c T t)
include h

lemma Tpos : 0 < T :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.large) h.cpos.le

lemma tpos : 0 < t := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).1]

lemma t_le : t ≤ 3 / 2 * T := by
  nlinarith [h.small, h.Tpos, (abs_le.mp h.near).2]

lemma thin : c ≤ δ := by nlinarith [h.narrow, h.pos, h.small]

lemma var_pos : 0 < c * T := mul_pos h.cpos h.Tpos

lemma density_tail (x : ℝ) (hx : δ * T / 20000 ≤ |x - t|) :
    density (c * T) (x - t) ≤ Real.exp (-x) * err δ T := by
  have hd : 0 ≤ δ * T := mul_nonneg h.pos.le h.Tpos.le
  have ha : 32 * c * T ^ 2 ≤ (x - t) ^ 2 := calc
    _ ≤ (δ * T / 20000) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right h.narrow (sq_nonneg T),
        mul_nonneg h.cpos.le (sq_nonneg T)]
    _ ≤ _ := by simpa using pow_le_pow_left₀ (by positivity) hx 2
  refine (density_le_exp (by linarith [h.large]) _).trans ?_
  rw [err, ← Real.exp_add, Real.exp_le_exp,
    div_le_iff₀ (mul_pos (by norm_num) h.var_pos)]
  have hc : c ≤ 1 := by linarith [h.thin, h.small]
  linarith only [ha, sq_nonneg (x - t - 2 * c * T),
    mul_le_mul_of_nonneg_left h.t_le h.var_pos.le,
    mul_le_mul_of_nonneg_right hc (mul_nonneg h.cpos.le (sq_nonneg T)),
    mul_nonneg hd h.var_pos.le, mul_nonneg h.cpos.le (sq_nonneg T)]

lemma left {z : ℂ} (hz : z.re ∈ Icc (1 / 2) (1 / 2 + δ)) :
    ‖kernel (c * T) t z‖ ≤ err δ T := by
  have hs : (z.re - 1) ^ 2 - z.im ^ 2 ≤ 1 := by
    nlinarith [hz.1, hz.2, h.small, sq_nonneg z.im]
  rw [norm_kernel, err, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    mul_le_mul_of_nonneg_left h.t_le h.pos.le, (abs_le.mp h.near).1]

lemma high {z : ℂ} (hz : z.re ∈ Icc (1 / 2) 2) (hi : 32 ≤ c * z.im ^ 2) :
    ‖kernel (c * T) t z‖ ≤ err δ T * Real.exp (-(1 / 2) * z.im ^ 2) := by
  have hs : (z.re - 1) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  rw [norm_kernel, err, ← Real.exp_add, Real.exp_le_exp]
  linarith only [
    mul_le_mul_of_nonneg_left hs h.var_pos.le,
    mul_le_mul_of_nonneg_right h.thin h.Tpos.le,
    mul_le_mul_of_nonneg_right hz.2 h.tpos.le,
    h.t_le,
    mul_le_mul_of_nonneg_right h.large (sq_nonneg z.im),
    mul_le_mul_of_nonneg_right hi h.Tpos.le,
    h.Tpos, mul_pos h.pos h.Tpos]

end Window
end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Mellin

/-!
# Gaussian inversion on a line of absolute convergence

Here `w` already includes the analog of `log p / p`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

open Complex (I)

/-- Integral along the full vertical line at 2. -/
def vertical (f : ℂ → ℂ) : ℂ := (∫ y : ℝ, f (2 + y * I)) / (2 * π)

lemma integrable_norm_kernel {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun y : ℝ => ‖kernel v t (2 + y * I)‖) := by
  have he (y : ℝ) : ‖kernel v t (2 + y * I)‖ =
      Real.exp (t + v / 2) * Real.exp (-(v / 2) * y ^ 2) := by
    rw [norm_kernel, ← Real.exp_add]
    congr 1
    simp
    ring
  simp_rw [he]
  exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

def AtTwo (F : ℂ → ℂ) (w : Nat.Primes → ℝ) : Prop :=
  ∀ z : ℂ, z.re = 2 →
    HasSum (fun p => w p * Complex.exp ((1 - z) * Real.log p.val)) (F z)

/-- Series of absolute values along the right edge. -/
def massTwo (w : Nat.Primes → ℝ) : ℝ :=
  ∑' p, |w p| * Real.exp (-Real.log p.val)

lemma massTwo_nonneg (w : Nat.Primes → ℝ) : 0 ≤ massTwo w :=
  tsum_nonneg (fun _ => by positivity)

variable {F : ℂ → ℂ} {w : Nat.Primes → ℝ}

private lemma norm_term (p : Nat.Primes) {z : ℂ} (hz : z.re = 2) :
    ‖(w p : ℂ) * Complex.exp ((1 - z) * Real.log p.val)‖ =
      |w p| * Real.exp (-Real.log p.val) := by
  generalize Real.log p.val = x
  norm_num [Complex.norm_exp, hz]

lemma AtTwo.mass (h : AtTwo F w) :
    HasSum (fun p => |w p| * Real.exp (-Real.log p.val)) (massTwo w) := by
  have hs := (h 2 (by norm_num)).summable.norm
  exact (hs.congr fun p => norm_term p (by norm_num)).hasSum

lemma AtTwo.bound (h : AtTwo F w) {z : ℂ} (hz : z.re = 2) :
    ‖F z‖ ≤ massTwo w :=
  (h z hz).norm_le_of_bounded h.mass fun p => (norm_term p hz).le

/-- Gaussian inversion, moving the series through the right-edge integral. -/
lemma AtTwo.hasSum_density (h : AtTwo F w) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    HasSum (fun p => w p * density v (Real.log p.val - t))
      (vertical (fun z => F z * kernel v t z)).re := by
  have rz (y : ℝ) : (2 + y * I).re = 2 := by simp
  have hs : HasSum
      (fun p : Nat.Primes => ∫ y : ℝ,
        (w p : ℂ) * Complex.exp ((1 - (2 + y * I)) * Real.log p.val) *
          kernel v t (2 + y * I))
      (∫ y : ℝ, F (2 + y * I) * kernel v t (2 + y * I)) := by
    apply hasSum_integral_of_dominated_convergence
      (fun p (y : ℝ) => |w p| * Real.exp (-Real.log p.val) * ‖kernel v t (2 + y * I)‖)
    · intro p
      unfold kernel
      fun_prop
    · intro p
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, norm_term _ (rz y)]
    · exact Eventually.of_forall fun _ => h.mass.summable.mul_right _
    · simp_rw [tsum_mul_right]
      exact (integrable_norm_kernel hv t).const_mul _
    · exact Eventually.of_forall fun y => (h _ (rz y)).mul_right _
  refine (Complex.hasSum_re (hs.div_const (2 * π))).congr_fun fun p => ?_
  simp_rw [mul_assoc, integral_const_mul, inversion hv]
  rw [mul_left_comm, mul_div_cancel_left₀ _
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

lemma AtTwo.integrable_vertical (h : AtTwo F w) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    Integrable (fun y : ℝ => F (2 + y * I) * kernel v t (2 + y * I)) := by
  have hc : Continuous (fun y : ℝ => F (2 + y * I)) := by
    have he (y : ℝ) := (h (2 + y * I) (by simp)).tsum_eq
    simp_rw [← he]
    exact continuous_tsum (fun _ => by fun_prop) h.mass.summable
      (fun p y => (norm_term p (by simp)).le)
  refine ((integrable_norm_kernel hv t).const_mul (massTwo w)).mono' ?_ ?_
  · unfold kernel
    exact (hc.mul (by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.bound (by simp)) (norm_nonneg _)

/-- Truncation error controlled by the same absolute series. -/
lemma AtTwo.vertical_le (h : AtTwo F w) {v t E : ℝ}
    (hv : 0 < v) (hE : 0 ≤ E) (s : Finset Nat.Primes)
    (hout : ∀ p ∉ s, density v (Real.log p.val - t) ≤ Real.exp (-Real.log p.val) * E) :
    (vertical (fun z => F z * kernel v t z)).re ≤
      (∑ p ∈ s, w p * density v (Real.log p.val - t)) + massTwo w * E := by
  let f (p : Nat.Primes) := w p * density v (Real.log p.val - t)
  have hs : HasSum (fun p => if p ∈ s then f p else 0) (∑ p ∈ s, f p) := by
    rw [show ∑ p ∈ s, f p = ∑ p ∈ s, if p ∈ s then f p else 0 from
      Finset.sum_congr rfl (fun _ hp => (ite_eq_left hp).symm)]
    exact hasSum_sum_of_ne_finset_zero (fun _ hp => ite_eq_right hp)
  refine hasSum_le ?_ (h.hasSum_density hv t) (hs.add (h.mass.mul_right E))
  intro p
  split
  · exact le_add_of_nonneg_right (by positivity)
  · rename_i hp
    rw [zero_add, mul_assoc]
    exact mul_le_mul (le_abs_self _) (hout p hp) (density_nonneg _ _) (abs_nonneg _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Contour

/-!
# Shift over a fixed finite rectangle

Uses `Rectangle.residues`. The only global bound on the
meromorphic input we use is on the line at 2, automatic from
absolute convergence there. On the compact rectangle boundary a
bound is also automatic, because we use pole-free edges.

The rectangle is chosen separately (common across a finite family
of prime weights). It does not vary with logarithmic scale `T`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

/-- The rectangle with left edge at `a`, right at 2, height from
`-H` to `H`. `S` includes all poles there with nonzero residue; we
also allow dummy points of zero residue. -/
structure GoodBox (F r : ℂ → ℂ) (S : Finset ℂ) (δ c a H : ℝ) : Prop where
  left : a ∈ Icc (1 / 2) (1 / 2 + δ)
  width : a < 2
  pos : 0 < H
  high : 32 ≤ c * H ^ 2
  interior (z : ℂ) (hz : z ∈ S) : z.re ∈ Ioo a 2 ∧ z.im ∈ Ioo (-H) H
  regular (z : ℂ) (hx : z.re ∈ Icc a 2) (hy : z.im ∈ Icc (-H) H) (hz : z ∉ S) :
    DifferentiableAt ℂ F z
  residue (z : ℂ) (hz : z ∈ S) :
    Tendsto (fun s => F s * (s - z)) (𝓝[≠] z) (𝓝 (r z))

open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle
open Complex (I)

variable {F r : ℂ → ℂ} {S : Finset ℂ} {δ c a H T t : ℝ}

private lemma GoodBox.eval (B : GoodBox F r S δ c a H) (v t : ℝ) :
    boundaryIntegral (fun z => F z * kernel v t z) a 2 (-H) H = ∑ z ∈ S, r z * kernel v t z := by
  apply residues
  · intro z hz
    exact Complex.mem_reProdIm.mpr (B.interior z hz)
  · intro z hz
    have hm := Complex.mem_reProdIm.mp hz.1
    rw [uIcc_of_le B.width.le, uIcc_of_le (by linarith [B.pos] : -H ≤ H)] at hm
    exact ((B.regular z hm.1 hm.2 hz.2).mul (differentiable_kernel _ _ z)).differentiableWithinAt
  · intro z hz
    refine ((B.residue z hz).mul
      ((differentiable_kernel _ _ z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
    exact Eventually.of_forall fun s => mul_right_comm (F s) _ _

private lemma edge {p q : ℝ} (hpq : p ≤ q) (z : ℝ → ℂ) (d : ℂ)
    (hz : Continuous z)
    (hF : ∀ x ∈ Icc p q, DifferentiableAt ℂ F (z x))
    (hk : ∀ T t : ℝ, Window δ c T t → ∀ x ∈ Icc p q,
      ‖kernel (c * T) t (z x)‖ ≤ err δ T) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖(∫ x in p..q, F (z x) * kernel (c * T) t (z x)) / d‖ ≤ C * err δ T := by
  have hc : ContinuousOn (fun x => F (z x)) (Icc p q) :=
    fun x hx => ((hF x hx).continuousAt.comp hz.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨M * |q - p| / ‖d‖, fun T t ht => ?_⟩
  rw [norm_div, div_mul_eq_mul_div, mul_right_comm M]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [uIoc_of_le hpq] at hx
  have hx' := Ioc_subset_Icc_self hx
  rw [norm_mul]
  exact mul_le_mul (hM x hx') (hk T t ht x hx') (norm_nonneg _)
    ((norm_nonneg _).trans (hM x hx'))

private lemma GoodBox.bound_verticalEdge (B : GoodBox F r S δ c a H) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖verticalEdge (fun z => F z * kernel (c * T) t z) a (-H) H‖ ≤ C * err δ T := by
  refine edge (by linarith [B.pos] : -H ≤ H) (xy a) _ (by unfold xy; fun_prop) ?_ ?_
  · intro y hy
    apply B.regular _ (by simp [B.width.le]) (by simpa)
    intro h
    simpa using (B.interior _ h).1.1
  · intro T t ht y _
    exact ht.left (by simpa using B.left)

private lemma GoodBox.bound_horizontalEdge (B : GoodBox F r S δ c a H) {y : ℝ} (hy : |y| = H) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖horizontalEdge (fun z => F z * kernel (c * T) t z) y a 2‖ ≤ C * err δ T := by
  refine edge B.width.le (fun x => xy x y) _ (by unfold xy; fun_prop) ?_ ?_
  · intro x hx
    apply B.regular _ (by simpa) (by simpa using abs_le.mp hy.le)
    intro h
    exact hy.not_lt (abs_lt.mpr (by simpa using (B.interior _ h).2))
  · intro T t ht x hx
    refine (ht.high ?_ ?_).trans (mul_le_of_le_one_right (err_nonneg _ _) ?_)
    · simpa using (show x ∈ Icc (1 / 2) 2 from ⟨B.left.1.trans hx.1, hx.2⟩)
    · rw [xy_im, ← sq_abs, hy]
      exact B.high
    · rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

variable {w : Nat.Primes → ℝ}

private lemma AtTwo.bound_tails (h : AtTwo F w) (hp : 0 < H) (hH : 32 ≤ c * H ^ 2) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖vertical (fun z => F z * kernel (c * T) t z) -
        verticalEdge (fun z => F z * kernel (c * T) t z) 2 (-H) H‖ ≤ C * err δ T := by
  refine ⟨(∫ y in (Ioc (-H) H)ᶜ, massTwo w * Real.exp (-(1 / 2) * y ^ 2)) /
    ‖(2 * π : ℂ)‖, fun T t ht => ?_⟩
  unfold vertical verticalEdge xy
  simp only [Complex.ofReal_ofNat]
  rw [intervalIntegral.integral_of_le (by linarith),
    ← integral_add_compl (measurableSet_Ioc (a := -H) (b := H))
      (h.integrable_vertical ht.var_pos t),
    ← sub_div, add_sub_cancel_left, norm_div, div_mul_eq_mul_div, ← integral_mul_const]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine norm_integral_le_of_norm_le
    (((integrable_exp_neg_mul_sq ?_).const_mul _).mul_const _).restrict ?_
  · norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with y hy
    have hy' : H ≤ |y| := le_of_not_gt (fun hlt =>
      hy (Ioo_subset_Ioc_self (abs_lt.mp hlt)))
    rw [norm_mul, mul_right_comm, mul_assoc]
    refine mul_le_mul (h.bound (by simp)) ?_ (norm_nonneg _) (massTwo_nonneg w)
    have hi : 32 ≤ c * y ^ 2 := hH.trans <|
      mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ hp.le hy' 2) ht.cpos.le
    simpa using ht.high (z := 2 + y * I) (by norm_num) (by simpa)

/-- Finite-height contour shift. -/
lemma GoodBox.shift (B : GoodBox F r S δ c a H) (h : AtTwo F w) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t →
      ‖(∑ z ∈ S, r z * kernel (c * T) t z) -
        vertical (fun z => F z * kernel (c * T) t z)‖ ≤ C * err δ T := by
  obtain ⟨L, hL⟩ := B.bound_verticalEdge
  obtain ⟨P, hP⟩ := B.bound_horizontalEdge (abs_of_pos B.pos)
  obtain ⟨N, hN⟩ := B.bound_horizontalEdge ((abs_neg H).trans (abs_of_pos B.pos))
  obtain ⟨R, hR⟩ := h.bound_tails (δ := δ) B.pos B.high
  refine ⟨(R + L) + (N + P), fun T t ht => ?_⟩
  rw [← B.eval, boundaryIntegral, add_sub_right_comm, sub_right_comm, add_mul, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ?_ (hL T t ht)))
    ((norm_sub_le _ _).trans (add_le_add (hN T t ht) (hP T t ht))))
  rw [norm_sub_rev]
  exact hR T t ht

/-- Pure Gaussian explicit formula, lower bound, allowing truncation
to any finite prime set containing the narrow log window. -/
lemma GoodBox.lower (B : GoodBox F r S δ c a H) (h : AtTwo F w) :
    ∃ C : ℝ, ∀ T t : ℝ, Window δ c T t → ∀ s : Finset Nat.Primes,
      (∀ p ∉ s, δ * T / 20000 ≤ |Real.log p.val - t|) →
      ∑ z ∈ S, (r z * kernel (c * T) t z).re ≤
        (∑ p ∈ s, w p * density (c * T) (Real.log p.val - t)) + C * err δ T := by
  obtain ⟨C, hC⟩ := B.shift h
  refine ⟨massTwo w + C, fun T t ht s hs => ?_⟩
  have hreal := (Complex.re_le_norm _).trans (hC T t ht)
  rw [Complex.sub_re, Complex.re_sum, sub_le_iff_le_add'] at hreal
  rw [add_mul, ← add_assoc]
  exact hreal.trans (add_le_add_left (h.vertical_le ht.var_pos (err_nonneg _ _) s
    (fun p hp => ht.density_tail _ (hs p hp))) _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
end
end

end

/-!
# Smoothing and truncation

Integrate the pure Gaussian estimate over an interval, using a
single finite prime cutoff throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

private lemma integrate {w : Nat.Primes → ℝ} {r : ℂ → ℂ}
    {S : Finset ℂ} {s : Finset Nat.Primes} {v t E b : ℝ}
    (hb : 0 ≤ b)
    (h : ∀ y ∈ Icc 0 b,
      ∑ z ∈ S, (r z * kernel v (t + y) z).re ≤
        (∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) + E) :
    ∑ z ∈ S, (r z * intervalFactor b z * kernel v t z).re ≤
      (∑ p ∈ s, w p * weight b v (Real.log p.val - t)) + b * E := by
  have hi (z : ℂ) : IntervalIntegrable (fun y => (r z * kernel v (t + y) z).re)
      volume 0 b := Continuous.intervalIntegrable (by unfold kernel; fun_prop) _ _
  have hd (p : Nat.Primes) : IntervalIntegrable
      (fun y => w p * density v (Real.log p.val - (t + y))) volume 0 b :=
    Continuous.intervalIntegrable
      (continuous_const.mul ((continuous_density v).comp' (by fun_prop))) _ _
  have his : IntervalIntegrable (fun y => ∑ z ∈ S, (r z * kernel v (t + y) z).re)
      volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum S (fun z _ => hi z)
  have hds : IntervalIntegrable
      (fun y => ∑ p ∈ s, w p * density v (Real.log p.val - (t + y))) volume 0 b := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (fun p _ => hd p)
  have hx := intervalIntegral.integral_mono_on hb his (hds.add intervalIntegrable_const) h
  rw [intervalIntegral.integral_finsetSum (fun z _ => hi z),
    intervalIntegral.integral_add hds intervalIntegrable_const,
    intervalIntegral.integral_finsetSum (fun p _ => hd p)] at hx
  simp_rw [integral_residue_kernel] at hx
  simpa only [intervalIntegral.integral_const_mul, ← sub_sub, weight,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hx

private lemma finite_cutoff (t R : ℝ) :
    ∃ s : Finset Nat.Primes, ∀ p, p ∈ s ↔ |Real.log p.val - t| ≤ R := by
  have hfin : {p : Nat.Primes | |Real.log p.val - t| ≤ R}.Finite := by
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    refine (finite_Iic ⌈Real.exp (R + t)⌉₊).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    have h : Real.log p.val ≤ R + t := sub_le_iff_le_add.mp (abs_le.mp hp).2
    exact mem_Iic.mpr (by exact_mod_cast (Real.le_exp_of_log_le h).trans (Nat.le_ceil _))
  exact ⟨hfin.toFinset, fun _ => hfin.mem_toFinset⟩

private lemma absorb {δ : ℝ} (hδ : 0 < δ) (b C : ℝ) :
    ∀ᶠ T : ℝ in atTop, b * (C * err δ T) ≤ Real.exp ((-1 / 2 + 5 * δ) * T) := by
  have ht : Tendsto (fun T => Real.exp (2 * δ * T)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop (b * C))] with T hT
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hT (err_nonneg _ _)).trans ?_
  rw [err, ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

lemma GoodBox.smoothed {F r : ℂ → ℂ} {w : Nat.Primes → ℝ}
    {S : Finset ℂ} {δ c a H : ℝ}
    (B : GoodBox F r S δ c a H)
    (h : AtTwo F w)
    (hδ : 0 < δ) (hδ' : δ < 1 / 1000)
    (hc : 0 < c) (hc' : c ≤ δ ^ 2 / 10 ^ 12)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ T : ℝ in atTop, ∀ u R : ℝ, |u| ≤ δ * T → δ * T / 10000 ≤ R →
      ∑ z ∈ S, (r z * intervalFactor b z * kernel (c * T) (T - u) z).re -
        Real.exp ((-1 / 2 + 5 * δ) * T) ≤
      ∑' p : Nat.Primes, w p * (if |Real.log p.val - T + u| ≤ R then
        weight b (c * T) (Real.log p.val - T + u) else 0) := by
  obtain ⟨C, hC⟩ := B.lower h
  filter_upwards [absorb hδ b C,
    (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop 2),
    (tendsto_id.const_mul_atTop hδ).eventually (eventually_ge_atTop (20000 * b))]
    with T hE hvar hbuf u R hu hR
  obtain ⟨s, hs⟩ := finite_cutoff (T - u) R
  simp only [id_eq] at hvar hbuf
  simp_rw [show ∀ x : ℝ, x - T + u = x - (T - u) by intro; ring]
  rw [tsum_eq_sum (s := s)]
  · simp_rw [← hs]
    apply sub_le_iff_le_add.mpr
    refine (integrate (s := s) (w := w) hb.le ?_).trans (add_le_add ?_ hE)
    · intro y hy
      have hw : Window δ c T (T - u + y) := by
        refine ⟨hδ, hδ', hc, hc', hvar, abs_le.mpr ?_⟩
        constructor <;> linarith [hy.1, hy.2, (abs_le.mp hu).1, (abs_le.mp hu).2]
      apply hC T _ hw
      intro p hp
      have hf : R < |Real.log p.val - (T - u)| := not_le.mp (mt (hs p).mpr hp)
      have ht := abs_sub_le (Real.log p.val) (T - u + y) (T - u)
      rw [add_sub_cancel_left, abs_of_nonneg hy.1] at ht
      linarith [hy.2]
    · exact Finset.sum_le_sum fun p hp => by rw [ite_eq_left hp]
  · intro p hp
    rw [ite_eq_right (mt (hs p).mpr hp), mul_zero]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian
