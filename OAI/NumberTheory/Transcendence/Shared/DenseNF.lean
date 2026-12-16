module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Complex.Basic

/-! Can always take dense extensions (e.g., adjoining i). -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex

theorem dense_of_I_mem {K : IntermediateField ℚ ℂ} (h : I ∈ K) : Dense (K : Set ℂ) := by
  have hxy (x y : ℝ) : (x : ℂ) + y * I ∈ closure (K : Set ℂ) := by
    induction x using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
    | hp => exact isClosed_closure.preimage (by fun_prop)
    | ih x =>
      induction y using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
      | hp => exact isClosed_closure.preimage (by fun_prop)
      | ih y =>
        simp only [ofReal_ratCast]
        apply subset_closure
        exact K.add_mem (K.algebraMap_mem x) (K.mul_mem (K.algebraMap_mem y) h)
  intro z
  simpa using hxy z.re z.im

end OAI.NumberTheory.Transcendence
