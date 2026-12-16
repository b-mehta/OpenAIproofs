module

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.NumberTheory.Transcendence.Curves.ComparisonSpec

/-!
# Comparison with nested integrals

Smooth path representatives, and the identification with nested ordinary integrals
along piecewise-C¹ paths.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic Set Filter Topology


variable {X : Type*} [TopologicalSpace X] {x y z : X}

variable [Plots X]

open scoped unitInterval

open Real

/-! ### Differentiating branches along a real parameter -/

variable {T : Type*} [TopologicalSpace T]

/-! ### Specialization to regular forms -/

/-- The geometric input: charts given by regular functions. -/
class CurveCoord : Prop where
  coordinate {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {ι : k →+* ℂ} (x : Sol ι A) :
    ∃ e : Chart (Sol ι A) ℂ, x ∈ e.source ∧ ∃ a : A, ∀ y ∈ e.source, e y = y a

open KaehlerDifferential

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}

lemma CurveCoord.curve [CurveCoord] [SmoothCurve k A] :
    IsAnalyticCurve (Sol ι A) :=
  ⟨fun x => by obtain ⟨e, hx, -⟩ := CurveCoord.coordinate x; exact ⟨e, hx⟩⟩

end OAI.NumberTheory.Transcendence.Curves
