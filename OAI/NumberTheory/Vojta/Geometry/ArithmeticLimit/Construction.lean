module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Basic
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Density
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Budget

/-!
# Construction of an arithmetic limit GloballyValuedField

We put a probability density on places in each stage according to local cost sizes.
Taking a limit as in `Spot` gives a GloballyValuedField satisfying product formula for the limiting absolute
values. We also get an integral formula for limits of rescaled totals of other local costs
controlled by the same density.
All limiting places are nonarchimedean and trivial on naturals, by including suitable
controls in the density.
-/

noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

section NumberField

variable {K : Type} [Field K] [NumberField K]


public lemma abs_log_sum (x : K) :
    ∑ᶠ v : Place K, v.weight * |Real.log (v.abv x)| = 2 * height x := by
  rw [← add_zero (∑ᶠ _, _), ← Place.product_formula x, ← finsum_add_distrib,
    height, affineHeight_eq (Set.finite_range _), Place.logHeight_eq _ (Set.finite_range _),
    mul_finsum]
  · refine finsum_congr fun v ↦ ?_
    let f (o : Option Unit) := v.abv (o.elim 1 fun _ ↦ x)
    have hd : (⨆ o, f o) = max 1 (v.abv x) := by
      apply le_antisymm
      · apply ciSup_le
        rintro (_|_) <;> simp [f]
      · exact max_le
          (by simpa [f] using le_ciSup (Set.finite_range f).bddAbove none)
          (le_ciSup (Set.finite_range f).bddAbove (some ()))
    rw [hd]
    rcases le_total 1 (v.abv x) with h|h
    · rw [max_eq_right h, abs_of_nonneg (Real.log_nonneg h)]
      ring
    · rw [max_eq_left h, abs_of_nonpos (Real.log_nonpos (v.abv.nonneg _) h), Real.log_one]
      ring
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])
  · exact (Place.hasFiniteSupport_log x).subset fun v hv h ↦ hv (by simp [h])

end NumberField

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
