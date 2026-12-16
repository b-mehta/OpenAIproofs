module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic

/-!
# Lambert sums for uniformization: interface

We use the recurrence and analyticity, which determine all finite jets.
For instance R(q,u) represents

  ∑ qⁿ / (1−uqⁿ)²,   n≥0.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Domain of use. -/
def LambertDomain (q u : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ∀ n : ℕ, u * q^n ≠ 1

structure LambertData where
  R : ℂ → ℂ → ℂ
  S : ℂ → ℂ → ℂ
  analytic_R {q u} : LambertDomain q u → AnalyticAt ℂ (Function.uncurry R) (q,u)
  analytic_S {q u} : LambertDomain q u → AnalyticAt ℂ (Function.uncurry S) (q,u)
  recur_R {q u} : LambertDomain q u → R q u = 1 / (1-u)^2 + q * R q (u*q)
  recur_S {q u} : LambertDomain q u → S q u = (1+u) / (1-u)^3 + q * S q (u*q)

def LambertData.X (L : LambertData) (q u v : ℂ) : ℂ :=
  1/12 + u * L.R q u + v * L.R q v - 2 * q * L.R q q

def LambertData.Y (L : LambertData) (q u v : ℂ) : ℂ :=
  u * L.S q u - v * L.S q v

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
