module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import OAI.NumberTheory.ABC.Witt.Defs
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF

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
