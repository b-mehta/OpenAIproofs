module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import OAI.NumberTheory.ABC.Witt.Defs
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.ABC.Residual.HassePower
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs

section
-- merged from OAI.NumberTheory.Vojta.Geometry.Jacobian.DigitScales

/-!
# The digit-scale interface

Internal form after extracting a common exceptional polynomial and a
fixed digit format on a hypothetical unbounded set.

We choose finite-obstruction parameters such as degree, radius and
saving factors in terms of `s`, `E`, `u` and `#α`, before the number
of variables, degree of `q`, weight bound factor `K`, etc. In
contrast the obstruction *list length* can depend on those data.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

/-- Prescribed factors `q` (with total degree used in the translation costs)
and weight budgets `K` for residuals. -/
structure Plan (σ α : Type) where
  q : α → MvPolynomial σ ℤ
  K : α → ℝ
  K_nn : ∀ a, 0 ≤ K a

namespace Plan
variable {σ α : Type} (g : Plan σ α)

/-- Modified charge (`r` models digit width). -/
def price (z : σ → ℤ) (r : ℝ) (a : α) (v : Place ℚ) : ℝ :=
  log (v.abv (eval z (g.q a) : ℚ)) + Gauge.arch v (r * g.K a)

/-- Point with controlled size and local savings.
Here `u` is a small positive parameter and `k` is a digit parameter. -/
structure Point (u k h : ℝ) (z : σ → ℤ) (r : ℝ) : Prop where
  floor : 1 ≤ u * h
  small : ∀ i, |(z i : ℝ)| ≤ exp (2 * h / k)
  nn : 0 ≤ r
  width : r ≤ h
  bound : ∀ i, |(z i : ℝ)| + 1 ≤ exp r
  width_deg : ∀ a, r * (g.q a).totalDegree ≤ h
  width_budget : ∀ a, r * g.K a ≤ h
  q_ne : ∀ a, eval z (g.q a) ≠ 0
  q_bound : ∀ a, ‖translate z (g.q a)‖ ≤ exp h
  saved : ∃ a : Place ℚ → α,
    (Gauge.mean fun v => g.price z r (a v) v) ≤ -(50 * u) * h

end Plan

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ α : Type}

/-- Column order. -/
def J (u : ℝ) (T : ℕ) : ℕ := ⌊2 * u * T⌋₊

namespace Plan

variable (g : Plan σ α)

def L (T j : ℕ) (a : α) : ℕ := ⌈g.K a * T + 2 * j * (g.q a).totalDegree⌉₊ + j

abbrev Row (T j : ℕ) := (a : α) × Mon σ (g.L T j a)

/-- Probe supported on the row block of its alternative. -/
def S [DecidableEq α] (T j : ℕ) (z : σ → ℤ) (a : α) : Matrix (g.Row T j) (Mon σ j) ℤ :=
  Matrix.of fun b m => if b.1 = a then
    coeff m.val (translate z (g.q a ^ (T - 2*j) * monomial b.2.val 1)) else 0

end Plan

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal

/-- Cost of translation of polynomials out of small inputs. -/
theorem norm_translate_le {r : ℝ} (hr : 0 ≤ r) {z : σ → ℤ}
    (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp r) (P : MvPolynomial σ ℤ) :
    ‖translate z P‖ ≤ ‖P‖ * exp (P.totalDegree * r) := by
  rw [exp_nat_mul]
  have hb (i : σ) : ‖C (z i) + X i‖ ≤ exp r := by
    refine (norm_add_le ..).trans ?_
    rw [norm_X, norm_C, Int.norm_eq_abs]
    exact hz i
  exact norm_bind₁_le_pow (one_le_exp hr) hb P

namespace Plan.Point

variable {g : Plan σ α} {u k h r : ℝ} {z : σ → ℤ} (pt : g.Point u k h z r)
include pt

omit pt in
private theorem dvd_S [DecidableEq α] (g : Plan σ α) (T j : ℕ) (z : σ → ℤ)
    (a : α) (b : g.Row T j) (m : Mon σ j) :
    eval z (g.q a) ^ (T - 3*j) ∣ g.S T j z a b m := by
  rw [S, Matrix.of_apply]
  split
  · rw [map_mul, map_pow]
    rw [show T - 3*j = T - 2*j - j by omega]
    simpa only [Finset.prod_singleton, constantCoeff_translate] using
      OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit) (fun _ => translate z (g.q a))
        (fun _ => T - 2*j) (translate z (monomial b.2.val 1)) m.val m.le
  · exact dvd_zero _

end Plan.Point

theorem J_le {u : ℝ} (hu : 0 ≤ u) (T : ℕ) : (J u T : ℝ) ≤ 2*u*T :=
  Nat.floor_le (by positivity)

theorem three_J_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    (3 : ℝ) * J u T ≤ T/2 := by
  linear_combination
    3 * J_le hu T + 6 * (T : ℝ) * hu' + 44/100 * (Nat.cast_nonneg (α := ℝ) T)

theorem three_J_le_nat {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    3 * J u T ≤ T := by
  exact_mod_cast (three_J_le hu hu' T).trans (half_le_self (by positivity))

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
