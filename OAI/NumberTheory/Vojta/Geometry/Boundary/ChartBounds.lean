module

public import Mathlib.Order.Filter.FilterProduct
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.ABC.HeightBounds

/-!
# Setup of bounds for charts

Work in a rational ultraproduct field with distinguished height scale.
A `Menu` is a family of charts of rational coordinates, including a
base chart such that all the other coordinates are rational functions
in it. Heights are moderate; logarithmic Jacobians nonzero.

We will bound Jacobians in three steps: full cost assuming integer
coordinates; full cost in general; truncated cost.

## Also in this file

Height as half the mean absolute log; on integers, also as
the total of negative logs. Realization of prescribed orders at
finite places. The full (non-truncated) cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

/-! ## Arithmetic -/

/-- Local log size. As with other logs and orders here, the convention at zero
is zero; elements used as coordinates or Jacobians will be eventually nonzero. -/
def logv (v : Place ℚ) (x : ℚ) : ℝ := Real.log (v.abv x)


lemma logv_mul (v : Place ℚ) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logv v (x * y) = logv v x + logv v y := by
  unfold logv
  rw [map_mul, Real.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne']

lemma logv_zpow (v : Place ℚ) (x : ℚ) (n : ℤ) :
    logv v (x ^ n) = n * logv v x := by
  rw [logv, map_zpow₀, Real.log_zpow, logv]

lemma logv_prod (v : Place ℚ) {ι : Type} (s : Finset ι) {x : ι → ℚ}
    (hx : ∀ i, x i ≠ 0) :
    logv v (∏ i ∈ s, x i) = ∑ i ∈ s, logv v (x i) := by
  unfold logv
  rw [map_prod, Real.log_prod (f := fun i => v.abv (x i)) (fun i _ => (v.abv.pos (hx i)).ne')]

lemma hasMean_logv (x : ℚ) : HasMean (fun v => logv v x) 0 := hasMean_log x


lemma hasMean_pos_logv (x : ℚ) :
    HasMean (fun v => max (logv v x) 0) (height x) := by
  have h := OAI.NumberTheory.ABC.hasMean_height_div x 1
  simp only [div_one, map_one] at h
  refine (congrArg (HasMean · (height x)) (funext fun v => ?_)).mp h
  unfold logv
  rcases le_total (v.abv x) 1 with hx | hx
  · rw [max_eq_right hx, Real.log_one,
      max_eq_right (Real.log_nonpos (v.abv.nonneg _) hx)]
  · rw [max_eq_left hx, max_eq_left (Real.log_nonneg hx)]

lemma hasMean_neg_logv (x : ℚ) :
    HasMean (fun v => max (-(logv v x)) 0) (height x) := by
  simpa only [logv, height_inv, map_inv₀, Real.log_inv] using hasMean_pos_logv x⁻¹

lemma isIntegral_iff (x : ℚ) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace ℚ, logv (.fin v) x ≤ 0 := by
  simp only [FinPlace.isIntegral_iff, logv, Place.abv_fin,
    Real.log_nonpos_iff (AbsoluteValue.nonneg _ _)]

lemma exists_int {x : ℚ} (hx : IsIntegral ℤ x) : ∃ z : ℤ, z = x :=
  IsIntegrallyClosed.isIntegral_iff.mp hx

lemma logv_intCast (v : NumberField.InfinitePlace ℚ) (z : ℤ) :
    logv (.inf v) z = Real.log |(z : ℝ)| :=
  congrArg Real.log ((v.map_intCast z).trans (Int.norm_eq_abs _))

lemma logv_inf_nonneg (v : NumberField.InfinitePlace ℚ) {x : ℚ} (hx : IsIntegral ℤ x) :
    0 ≤ logv (.inf v) x := by
  obtain ⟨z, rfl⟩ := exists_int hx
  rw [logv_intCast]
  by_cases hz : z = 0
  · simp [hz]
  · apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs hz

/-! ## Realizing orders -/

def step (v : FinPlace ℚ) : ℝ := Real.log (v.resPrime.val : ℝ)

lemma step_pos (v : FinPlace ℚ) : 0 < step v :=
  Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt)


def ord (v : FinPlace ℚ) (x : ℚ) : ℤ := - (v.valuation ℚ x).log

lemma logv_fin (v : FinPlace ℚ) (x : ℚ) :
    logv (.fin v) x = -(ord v x * step v) := by
  by_cases hx : x = 0
  · simp [hx, ord, logv]
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right (show v.e * v.f = 1 from
      (Place.fin v).rat_deg)
  rw [logv, Place.abv_fin, v.abv_eq_step hx, Real.log_zpow, FinPlace.step, he]
  simp [ord, step]

private lemma prime_ne_zero (v : FinPlace ℚ) : (v.resPrime.val : ℚ) ≠ 0 := by
  exact_mod_cast v.resPrime.property.ne_zero

lemma logv_prime (v w : FinPlace ℚ) [Decidable (w = v)] :
    logv (.fin v) w.resPrime.val = if w = v then -step v else 0 := by
  rw [logv, Place.abv_fin]
  split_ifs with h
  · subst w
    rw [v.abv_resPrime, Real.log_inv, step]
  · have hw : (w.resPrime.val : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      rw [v.prime_mem_iff _ w.resPrime.property]
      exact fun he => h (FinPlace.rat_resPrime_injective (Subtype.ext he.symm))
    have : v.abv w.resPrime.val = 1 := by
      simpa using (v.abv_eq_one_iff _).mpr hw
    rw [this, Real.log_one]


/-- Realize finite-place targets. The input costs are nonnegative,
discrete at finite places. -/
lemma exists_prescribed {f : Place ℚ → ℝ} (hf : Light f) (hf0 : ∀ v, 0 ≤ f v)
    (hfq : ∀ v : FinPlace ℚ, ∃ n : ℤ, f (.fin v) = n * step v) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ mean f ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - f (.fin v) := by
  classical
  choose n hn using hfq
  have hf' := hf.hasFiniteSupport.comp_of_injective Place.fin_injective
  let t := hf'.toFinset
  let y (w : FinPlace ℚ) : ℚ := (w.resPrime.val : ℚ) ^ n w
  have hy w : y w ≠ 0 := zpow_ne_zero _ (prime_ne_zero w)
  let r := ∏ w ∈ t, y w
  have hr (v : FinPlace ℚ) : logv (.fin v) r = -f (.fin v) := by
    rw [logv_prod _ t hy, Finset.sum_eq_single v]
    · rw [logv_zpow, logv_prime, ite_eq_left rfl, mul_neg, hn]
    · intro w _ hne
      rw [logv_zpow, logv_prime, ite_eq_right hne, mul_zero]
    · intro h
      have h0 : f (.fin v) = 0 := by
        by_contra hn
        exact h (hf'.mem_toFinset.mpr hn)
      rw [logv_zpow, logv_prime, ite_eq_left rfl, mul_neg, ← hn, h0, neg_zero]

  have hi : IsIntegral ℤ r := (isIntegral_iff r).mpr fun v => by
    rw [hr, neg_nonpos]; exact hf0 _
  refine ⟨r, Finset.prod_ne_zero_iff.mpr (fun w _ => hy w), hi,
    (hasMean_neg_logv _).le hf.hasMean (fun v => max_le ?_ (hf0 v)), hr⟩
  cases v with
  | fin v => rw [hr, neg_neg]
  | inf v => exact (neg_nonpos.mpr (logv_inf_nonneg v hi)).trans (hf0 _)

/-- Choose a denominator with prescribed orders (the usual denominator up to sign). -/
lemma exists_den (x : ℚ) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ height x ∧ IsIntegral ℤ (x * r) ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - max (logv (.fin v) x) 0 := by
  rw [← (hasMean_pos_logv x).eq]
  obtain ⟨r, h0, hi, hh, he⟩ := exists_prescribed
    (hasMean_pos_logv x).light (fun v => le_max_right _ _) (by
      intro v
      rcases le_total (logv (.fin v) x) 0 with h | h
      · exact ⟨0, by rw [max_eq_right h, Int.cast_zero, zero_mul]⟩
      · exact ⟨-ord v x, by rw [max_eq_left h, logv_fin, Int.cast_neg, neg_mul]⟩)
  refine ⟨r, h0, hi, hh, ?_, he⟩
  by_cases hx : x = 0
  · rw [hx, zero_mul]; exact isIntegral_zero
  rw [isIntegral_iff]
  intro v
  rw [logv_mul _ hx h0, he, ← sub_eq_add_neg]
  exact sub_nonpos.mpr (le_max_left _ _)


/-! ## Costs -/

variable {A I : Type} [Fintype I]

lemma light_choice [Finite A] (c : Place ℚ → A)
    {f : A → Place ℚ → ℝ} (hf : ∀ a, Light (f a)) :
    Light fun v => f (c v) v :=
  light_iff_eventually.mpr ((eventually_all.mpr fun a => (hf a).eventually).mono
    (fun v h => h (c v)))

/-- Full cost at a finite place; zero at infinity. -/
def full (v : Place ℚ) (y : I → ℚ) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin _ => ∑ i, |logv v (y i)|

/-! ## Scaling and bounds -/

open Asymptotics

structure Scale (S : Type) where
  u : Ultrafilter S
  H : S → ℝ
  tends : Tendsto H (u : Filter S) atTop

variable {S : Type}

namespace Scale

abbrev l (μ : Scale S) : Filter S := μ.u
/-- Rational ultraproduct. Type synonym to avoid a module diamond. -/
def K (μ : Scale S) := Germ μ.l ℚ

instance (μ : Scale S) : Field μ.K := inferInstanceAs (Field (Germ μ.l ℚ))
instance (μ : Scale S) : CharZero μ.K := inferInstanceAs (CharZero (Germ μ.l ℚ))


def q (μ : Scale S) : (S → ℚ) →+* μ.K := Germ.coeRingHom μ.l

variable {μ : Scale S}

abbrev Moderate (μ : Scale S) (x : S → ℚ) : Prop := (fun s => height (x s)) =O[μ.l] μ.H

end Scale


/-! ## Logarithmic Jacobians -/

variable {I A : Type} [Fintype I] [DecidableEq I]

section

variable {K : Type} [Field K] [Algebra ℚ K]

def ld (D : Derivation ℚ K K) (x : K) : K := D x / x

def jac (D : I → Derivation ℚ K K) (y : I → K) : K :=
  Matrix.det (Matrix.of fun i j => ld (D i) (y j))

lemma ne_zero_of_jac {D : I → Derivation ℚ K K} {y : I → K}
    (h : jac D y ≠ 0) (i : I) : y i ≠ 0 := by
  intro he
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero i (fun j => by simp [he, ld])

end


/-- A menu of charts and their logarithmic Jacobians. -/
structure Menu (μ : Scale S) (I A : Type) [Fintype I] [DecidableEq I] where
  D : I → Derivation ℚ μ.K μ.K
  y : A → I → S → ℚ
  j : A → S → ℚ
  jacobian (a) : μ.q (j a) = jac D (fun i => μ.q (y a i))
  j_ne (a) : μ.q (j a) ≠ 0
  moderate (a i) : μ.Moderate (y a i)
  base : A
  generates (a i) : μ.q (y a i) ∈
    IntermediateField.adjoin ℚ (Set.range fun k => μ.q (y base k))

end OAI.NumberTheory.Vojta.Geometry.Boundary
