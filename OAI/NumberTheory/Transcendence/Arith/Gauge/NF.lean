module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Minima

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

universe u v

variable {K : Type u} [Field K] [NumberField K]

instance : System (Place K) K where
  abv := Place.abv
  IsArch := Place.IsInf
  nonarch := Place.isNonarchimedean
  mean f := ∑ᶠ v, v.weight * f v
  light := Function.HasFiniteSupport

@[simp] theorem abv_place (w : Place K) : abv w = w.abv := rfl

@[simp] theorem isArch_place (w : Place K) : IsArch w ↔ w.IsInf := Iff.rfl

theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl

variable {V : Type v}

/-- Points in the adelic ball, with log dilation `t` at infinity. -/
def ball (g : Place K → V → ℝ) (t : ℝ) : Set V :=
  {x | ∀ w, g w x ≤ exp (arch w t)}

/-- `Rounds g E` budgets the possible loss from rounding finite norms **up**
to the value group. Examples: `E=0` for lattice norms. -/
structure Rounds (g : Place K → V → ℝ) (E : Place K → ℝ) : Prop where
  light : Light E
  nonneg (w) : 0 ≤ E w
  up (w : Place K) (hw : ¬ w.IsInf) (x : V) :
    ∃ a : K, g w x ≤ w.abv a ∧ w.abv a ≤ exp (E w) * g w x

variable [AddCommGroup V] [Module K V]

/-- Projective-height successive minimum (starting at index zero). -/
abbrev minHeight (g : Place K → V → ℝ) : ℕ → ℝ := minimum K Set.univ (height g)

variable (K)

/-- Cost of obtaining a bounded field basis of algebraic integers.
Can be bounded using any particular basis (the set in question is
nonempty). -/
def spanLoss : ℝ :=
  max 0 (sInf {t | 0 ≤ t ∧ ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    (∀ i, IsIntegral ℤ (b i)) ∧ ∀ w : NumberField.InfinitePlace K,
      (∑ i, w (b i)) ≤ exp t})

/-- A field-dependent bound; not optimized. -/
def fieldLoss : ℝ :=
  100 + |log (NumberField.discr K)| / finrank ℚ K + spanLoss K

theorem spanLoss_nonneg : 0 ≤ spanLoss K := le_max_left ..

variable {K}

/-- Error per dimension. -/
def loss (n : ℕ) (E : Place K → ℝ) : ℝ :=
  fieldLoss K + mean E + 4 * log ((n : ℝ) + 1)

end OAI.NumberTheory.Transcendence.Arith.Gauge
