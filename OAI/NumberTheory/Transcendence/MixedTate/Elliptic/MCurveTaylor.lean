module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Integral Taylor series in families

Taylor coefficients in a subring, e.g. polynomial in a parameter.
We use an elementary fixed-point argument for Lambert sums
of the kind R(q,u) = 1/(1−u)^2 + q R(q,qu).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology

variable {ι : Type*}

variable {T : Subring (ι → ℂ)} {f g : ι → ℂ → ℂ}

/-! ## Padding the coordinates -/

def coord (k : ℕ) (x y : ℂ) : ℂ := if k = 2 then x else y

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
