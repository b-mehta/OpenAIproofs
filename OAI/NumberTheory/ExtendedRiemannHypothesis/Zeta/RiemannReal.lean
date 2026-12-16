module

import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.MeasureTheory.Function.Floor
public import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Real nonvanishing for the Riemann zeta function

We use fractional parts in place of the alternating series. By partial summation
and analytic continuation,
`(s-1)ζ(s) = s * (1 + (1-s) * ∫_{1}^{∞} t^{-s-1} {t} dt)` for `Re(s)>0`,
using the removable value on the left at `s=1`.
Compare also the real-variable calculation at 1 in
`Mathlib.NumberTheory.Harmonic.ZetaAsymp`.
-/

noncomputable section

open Complex Filter Set Asymptotics Topology MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {s : ℂ}

private def integrand (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-s - 1) * (t - ⌊t⌋₊)

private def remainder (s : ℂ) := ∫ t in Ioi 1, integrand s t

private theorem regularity (hs : 0 < s.re) :
    IntegrableOn (integrand s) (Ioi 1) ∧ DifferentiableAt ℂ remainder s := by
  let f : ℝ → ℂ := (Ioi 1).indicator fun t => ((t - ⌊t⌋₊ : ℝ) : ℂ)
  have hb (t : ℝ) : ‖f t‖ ≤ 1 := by
    by_cases ht : t ∈ Ioi 1
    · rw [show f t = _ from indicator_of_mem ht _, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Nat.floor_le (zero_le_one.trans ht.out.le), Nat.lt_floor_add_one t]
    · simp [f, ht]
  have hc : LocallyIntegrableOn f (Ioi 0) := (locallyIntegrableOn_const (1 : ℝ)).mono
    (Measurable.indicator (by fun_prop) measurableSet_Ioi).aestronglyMeasurable
    (.of_forall fun t => by simpa using hb t)
  have top : f =O[atTop] fun x => x ^ (-(0 : ℝ)) :=
    .of_bound 1 (.of_forall fun t => by simpa using hb t)
  have bot : f =O[𝓝[>] 0] fun x => x ^ (-(-s.re - 1)) := .of_bound 0
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds zero_lt_one)).mono
      fun x hx => by simp [f, hx.not_gt])
  have key (z : ℂ) : remainder z = mellin f (-z) := by
    rw [mellin, remainder, show Ioi (1 : ℝ) = Ioi 0 ∩ Ioi 1 by simp,
      ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    by_cases ht : t ∈ Ioi 1 <;> simp [f, integrand, ht]
  refine ⟨?_, ?_⟩
  · refine ((mellinConvergent_of_isBigO_rpow (s := -s) hc top (by simpa using hs) bot
      (by simp)).mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp [f, integrand, indicator_of_mem ht]
  · rw [show remainder = fun z => mellin f (-z) from funext key]
    exact (mellin_differentiableAt_of_isBigO_rpow hc top (by simpa using hs) bot (by simp)).comp s
      differentiableAt_id.neg

private theorem formula_right (hs : 1 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * remainder s) := by
  have h : (-s).re < -1 := by simpa
  have hsum : riemannZeta s =
      s * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) - integrand s t := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' 1 zero_le_one hs]
    · refine congrArg (s * ·) (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_)
      have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have ht'' : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s - 1) * t := by
        rw [cpow_sub _ _ ht', cpow_one, div_mul_cancel₀ _ ht']
      rw [ht'', integrand, mul_sub, sub_sub_cancel, neg_add']
      simp [mul_comm]
    · simpa using isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop
  have hs' : s ≠ 1 := by rintro rfl; simp at hs
  rw [integral_sub (integrableOn_Ioi_cpow_of_lt h zero_lt_one)
    (regularity (zero_lt_one.trans hs)).1, integral_Ioi_cpow_of_lt h zero_lt_one,
    ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq,
    riemannZeta_eq_inv_sub_mul hs', inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.mpr hs')] at hsum
  rw [hsum, remainder]
  field_simp
  ring

private theorem formula (hs : 0 < s.re) :
    riemannZeta₁ s = s * (1 + (1 - s) * remainder s) := by
  have ha : AnalyticOnNhd ℂ (fun z ↦ z * (1 + (1 - z) * remainder z)) {z | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_)
      (isOpen_lt continuous_const continuous_re)
    have := (regularity hz).2
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z _ ↦ differentiable_riemannZeta₁.analyticAt z) ha
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num)
    (eventually_one_lt_re.mono fun _ ↦ formula_right) hs

/-- Nonvanishing on the real interval (0,1). -/
public theorem riemannZeta_real_ne_zero {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    riemannZeta x ≠ 0 := by
  let I := ∫ t in Ioi (1 : ℝ), t ^ (-x - 1) * (t - ⌊t⌋₊)
  have hI : 0 ≤ I := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht' : 0 ≤ t := zero_le_one.trans ht.le
    exact mul_nonneg (Real.rpow_nonneg ht' _) (sub_nonneg.mpr (Nat.floor_le ht'))
  have heq : (I : ℂ) = remainder x := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp [integrand, ofReal_cpow (zero_le_one.trans ht.le)]
  have h1 : (x : ℂ) ≠ 1 := by exact_mod_cast hx'.ne
  rw [riemannZeta_eq_inv_sub_mul h1, formula hx, ← heq]
  apply mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h1))
  have hpos : 0 < x * (1 + (1 - x) * I) :=
    mul_pos hx (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hx'.le) hI))
  exact_mod_cast hpos.ne'

end OAI.NumberTheory.ExtendedRiemannHypothesis
