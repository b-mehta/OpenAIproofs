module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.LabelBounds
import Mathlib.RingTheory.PrincipalIdealDomain
import OAI.NumberTheory.Transcendence.Arith.Scl
import OAI.NumberTheory.Vojta.Geometry.Boundary.ChartBounds

section
-- merged from OAI.NumberTheory.EffectiveVojta.Jacobian.TargetLabel

/-!
# The target label

Choose the auxiliary t tuple so that the linear combination of the
Jacobian powers divides them all.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open Finset

private lemma cancel_short {a b : ℤ} {r : ℝ} (ha : a ≠ 0) (h : Short r (a * b)) :
    Short r b := by
  refine le_trans ?_ h
  rw [norm_mul]
  apply le_mul_of_one_le_left (norm_nonneg _)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs ha

-- Reduce Bézout coefficients mod any nonzero entry and use the entry
-- itself to take care of the error.
private lemma bezout {I : Type} [Fintype I] {f : I → ℤ} {r : ℝ}
    {a : I} (ha : f a ≠ 0) (hr : 0 ≤ r) (hf : ∀ i, Short r (f i)) :
    ∃ t : I → ℤ, (∀ i, Short (Fintype.card I + (r + r) + 1 + 1) (t i)) ∧
      ∀ i, (∑ j, t j * f j) ∣ f i := by
  classical
  obtain ⟨g, hg⟩ := gcd_eq_sum_mul univ f
  have bs : Short r (univ.gcd f) := by
    obtain ⟨z, hz⟩ := gcd_dvd (f := f) (mem_univ a)
    exact cancel_short (right_ne_zero_of_mul (hz ▸ ha)) (by simpa only [hz, mul_comm] using hf a)
  let u i := g i % f a
  have bu i : Short r (u i) := by
    refine le_trans ?_ (hf a)
    rw [Int.norm_eq_abs, Int.norm_eq_abs]
    exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ ha)).trans_le (Int.emod_lt_abs _ ha).le
  obtain ⟨c, hc⟩ : f a ∣ (∑ i, u i * f i) - univ.gcd f := by
    rw [hg, ← sum_sub_distrib]
    exact dvd_sum fun i _ => by
      simpa only [mul_comm (f i), ← sub_mul] using dvd_mul_of_dvd_left Int.dvd_emod_sub_self (f i)
  have hb : r ≤ Fintype.card I + (r + r) := by linarith only [hr]
  have bc : Short (Fintype.card I + (r + r) + 1) c :=
    cancel_short ha (hc ▸ (Short.sum fun i => (bu i).mul (hf i)).sub (bs.mono hb))
  refine ⟨fun i => u i - if i = a then c else 0, fun i => ?_, fun i => ?_⟩
  · refine ((bu i).mono (hb.trans (le_add_of_nonneg_right zero_le_one))).sub ?_
    split_ifs
    exacts [bc, by simp [Short, Real.exp_nonneg]]
  · simp only [sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [mul_comm c, ← hc, sub_sub_cancel]
    exact gcd_dvd (mem_univ _)

open MvPolynomial

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ}
local notation "M" => (C.m : ℝ)

variable (C) in
/-- Target data including the gcd condition on t (all we use is divisibility). -/
public structure Target (H : ℝ) (u : LabelData I A) : Prop where
  valid : C.Valid u
  w : u.w = 1
  sx : ∀ i, Short H (u.x i)
  sy : ∀ a i, Short H (u.y a i)
  sz : Short (M ^ 20 * H) (C.z u.x)
  size : ∀ i, Short (M ^ 20 * H) (C.label u i)
  jac_ne : ∀ a, C.jac u.x a ≠ 0
  dvd : ∀ a, C.linear u ∣ C.j u.x a

public lemma exists_target (h : C.Bounds n H)
    (x : I → ℤ) (y : A → I → ℤ)
    (hx : ∀ i, Short H (x i)) (hy : ∀ a i, Short H (y a i))
    (hz : C.z x ≠ 0) (hj : ∀ a, C.jac x a ≠ 0)
    (hval : ∀ a i, eval x (C.N a i) = C.z x * y a i) :
    ∃ u, C.Target H u ∧ u.x = x ∧ u.y = y := by
  have hm : 1 ≤ M := by linarith only [h.n0, h.n_le]
  have h0 : 0 ≤ H := zero_le_one.trans h.one
  have grow (k : ℕ) : H ≤ M ^ k * H := le_mul_of_one_le_left h0 (one_le_pow₀ hm)
  have sx i := (hx i).mono (grow 2)
  have jne : C.j x C.star ≠ 0 := pow_ne_zero _ (hj _)
  obtain ⟨t, st, hd⟩ := bezout jne (h0.trans (grow 10)) (h.short_j sx)
  have room :
      Fintype.card A + (M ^ 10 * H + M ^ 10 * H) + 1 + 1 ≤ M ^ 12 * H := by
    scl only [h.n0, h.n_le, h.ca, h.one]
  let u : LabelData I A := ⟨x, 1, y, t⟩
  have valid : C.Valid u := ⟨hz, fun a i => (mul_one _).trans (hval a i)⟩
  have sw : Short (M ^ 12 * H) u.w := by
    change ‖(1 : ℤ)‖ ≤ _
    rw [norm_one]
    exact Real.one_le_exp (h0.trans (grow 12))
  obtain ⟨sz, size⟩ := h.short_label (u := u) sx sw
    (fun a i => (hy a i).mono (grow 12)) (fun a => (st a).mono room)
  exact ⟨u, ⟨valid, rfl, hx, hy, sz, size, hj, hd⟩, rfl, rfl⟩

namespace Target

variable {u : LabelData I A} (t : C.Target H u)
include t

public lemma j_ne (a : A) : C.j u.x a ≠ 0 := pow_ne_zero _ (t.jac_ne _)

public lemma linear_ne : C.linear u ≠ 0 :=
  ne_zero_of_dvd_ne_zero (t.j_ne C.star) (t.dvd _)

public lemma twist_ne : C.twist u.x ≠ 0 := pow_ne_zero _ t.valid.1

public lemma d_ne : C.label u .d ≠ 0 := mul_ne_zero (t.j_ne _) t.twist_ne

public lemma b_ne : C.label u .b ≠ 0 :=
  mul_ne_zero (mul_ne_zero t.linear_ne
    (mul_ne_zero (pow_ne_zero _ t.valid.1)
      (pow_ne_zero _ (t.w.trans_ne one_ne_zero)))) (t.j_ne _)

end Target

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

end

/-!
# Gain at infinity

The product formula for the common divisor of the Jacobian powers
gives a strict weighted degree inequality if the volume estimate fails.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Transcendence.Arith Gauge
open Real (log)

open OAI.NumberTheory.Vojta.Geometry.Boundary (logv hasMean_logv light_choice logv_intCast)

private lemma finite_le {a b : ℤ} (ha : a ≠ 0) (hb : b ∣ a) (v : FinPlace ℚ) :
    logv (.fin v) a ≤ logv (.fin v) b := by
  let w := Place.fin v
  refine Real.log_le_log (w.abv.pos (Int.cast_ne_zero.mpr ha)) ?_
  obtain ⟨c, rfl⟩ := hb
  rw [Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.abv.nonneg _)
    ((w.isNonarchimedean (Place.not_isInf_fin _)).apply_intCast_le_one
      (map_zero_le w.abv 1) (map_one w.abv) (map_neg_eq_map w.abv))

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable (C) in
/-- Mean appearing in the statement. -/
@[expose] public def score (x : I → ℤ) (y : A → I → ℤ) (c : Place ℚ → A) : ℝ :=
  mean (fun v =>
    log (v.abv (C.jac x (c v))) - arch v (∑ i, log |(y (c v) i : ℝ)|))

variable {n H : ℝ} {u : LabelData I A}

private theorem compare (t : C.Target H u)
    (c : Place ℚ → A) (hc : ∀ v, c (.inf v) = C.star) :
    C.T * C.score u.x u.y c ≤
      log (C.j u.x C.star) - log (C.linear u) - C.T * ∑ i, log (u.y C.star i) := by
  let L (a : A) := ∑ i, log (u.y a i)
  let f (a : A) (v : Place ℚ) := logv v (C.jac u.x a) - arch v (L a)
  have hf : HasMean (fun v => f (c v) v) (C.score u.x u.y c) := by
    unfold score
    simp_rw [Real.log_abs]
    exact (light_choice c (f := f)
      (fun a => (hasMean_logv _).light.sub (light_arch _))).hasMean
  let r := log (C.j u.x C.star) - log (C.linear u) - C.T * L C.star
  refine le_trans ((hf.const_mul _).le ((hasMean_logv (C.linear u)).add (hasMean_arch r)) ?_)
    (zero_add r).le
  intro v
  have hj a : logv v (C.j u.x a) = C.T * logv v (C.jac u.x a) := by
    rw [logv, Frame.j, Int.cast_pow, map_pow, Real.log_pow, logv]
  unfold f
  rw [mul_sub, ← hj]
  cases v with
  | inf v =>
    rw [hc, arch_eq (Place.isInf_inf _), arch_eq (Place.isInf_inf _),
      logv_intCast, logv_intCast, Real.log_abs, Real.log_abs]
    unfold r
    exact le_of_eq (by abel)
  | fin v =>
    rw [arch_eq_zero (Place.not_isInf_fin _), mul_zero, sub_zero,
      arch_eq_zero (Place.not_isInf_fin _), add_zero]
    exact finite_le (t.j_ne _) (t.dvd _) v

private lemma log_short {z : ℤ} (hH : 0 < H) (hz : Short H z) : log z / H ≤ 1 := by
  rw [div_le_one hH]
  by_cases h : (z : ℝ) = 0
  · rw [h, Real.log_zero]; exact hH.le
  · rw [← Real.log_abs, Real.log_le_iff_le_exp (abs_pos.mpr h)]
    exact hz.abs_le

local notation "M" => (C.m : ℝ)
local notation "δ" => (1 / n ^ 6)
local notation "K" => (M ^ 20)

/-- Failure of the volume estimate at the target implies the strict
weighted degree inequality in `DegreeBounds`. -/
public theorem degreeBounds_of_gain (h : C.Bounds n H) (t : C.Target H u)
    (c : Place ℚ → A) (hc : ∀ v, c (.inf v) = C.star)
    (gt : H / n < C.score u.x u.y c) :
    C.DegreeBounds n δ K (fun i => log (C.label u i) / H) := by
  have hH := zero_lt_one.trans_le h.one
  have hw : log (C.label u .w) / H = 0 := by simp [label, t.w]
  refine ⟨fun _ => div_nonneg (Real.log_intCast_nonneg _) hH.le,
    fun i => log_short hH (t.sx i), fun i => log_short hH (t.sy _ i),
    hw.trans_le zero_le_one, ?_, ?_, ?_⟩
  · rw [h.scale]
    scl only [h.n0, h.n_le, h.ci]
  · rw [weightedDegreeCost, homogenizingExponent, h.scale]
    scl only [h.n0, h.n_le, h.ci]
  let Y := ∑ i, log (u.y C.star i) / H
  have hy : Y ≤ n :=
    (Finset.sum_le_card_nsmul _ _ _ (fun i _ => log_short hH (t.sy _ i))).trans
      (by simpa using h.ci)
  have gain : C.T / n ≤ log (C.label u .d) / H - log (C.label u .r) / H - C.T * Y := by
    unfold Y
    rw [← Finset.sum_div, ← sub_div, ← mul_div_assoc, ← sub_div, le_div_iff₀ hH,
      label, label, Int.cast_mul, Int.cast_mul,
      Real.log_mul (Int.cast_ne_zero.mpr (t.j_ne _)) (Int.cast_ne_zero.mpr t.twist_ne),
      Real.log_mul (Int.cast_ne_zero.mpr t.linear_ne) (Int.cast_ne_zero.mpr t.twist_ne),
      add_sub_add_right_eq_sub, div_mul_eq_mul_div, mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left gt.le (Nat.cast_nonneg _)).trans (compare t c hc)
  have error : (δ + δ * n) * C.T + (M + 1) * (n + 1) + 1 / K ≤ C.T / n := by
    rw [h.scale]
    scl only [h.n0, h.long]
  change _ + weightedDegreeCost I n δ C.m C.T Y _ ≤ _
  beta_reduce
  rw [hw, weightedDegreeCost, mul_zero, add_zero]
  have hn : 0 < n := by linarith only [h.n0]
  linear_combination gain + error + δ * (C.T : ℝ) * hy

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
