module

public import OAI.NumberTheory.Transcendence.Curves.Localization.Defs
public import OAI.NumberTheory.Transcendence.Shared.JetMat
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import OAI.NumberTheory.Transcendence.MatrixApprox.Defs
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
public import OAI.NumberTheory.Transcendence.Shared.TaylorShift

/-!
# Accuracy of scalar continuation

Our fixed schedule loses a factor two in Taylor length per step. There is an
error exponent gain at each step which makes propagation straightforward.
The estimate is uniform even in the number of steps.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Real (exp)
open Metric Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {x y : ℂ} {n : ℕ} {k : ℝ}

/-- Control for analytic data around a center. -/
structure OnDisk (k h : ℝ) (x : ℂ) (f : ℂ → E) : Prop where
  diff : DiffContOnCl ℂ f (ball x (exp (-k)))
  bound : ∀ z ∈ sphere x (exp (-k)), ‖f z‖ ≤ exp h

theorem OnDisk.tcoeff {f : ℂ → E} {h : ℝ}
    (hf : OnDisk k h x f) (i : ℕ) :
    ‖tcoeff f x i‖ ≤ exp (h + i*k) := by
  have := norm_tcoeff_le (Real.exp_pos _) hf.diff hf.bound i
  rwa [← Real.exp_nat_mul, mul_neg, ← Real.exp_sub, sub_neg_eq_add] at this

variable {h : ℝ} {t : ℕ} {z : ℕ → ℂ} {f : ℕ → ℂ → E}

end OAI.NumberTheory.Transcendence.Curves.Continuation
