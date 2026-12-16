module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Product

/-!
# Arithmetic limit API: density and step prices
-/

public section
noncomputable section

open Filter MeasureTheory Topology OAI.NumberTheory.Transcendence.Arith
namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit

variable {ι : Type} {u : Ultrafilter ι}

/-- Multiplicity property (log of the absolute value is a multiple of the
local step where this is positive). -/
@[expose] def Ticks (d x : ℝ) : Prop :=
  0 < d → ∃ n : ℤ, Real.log x = n * d

namespace Ticks

variable {d x : ℝ}

lemma le_abs_log (h : Ticks d x) (hx : 0 < x) (hne : x ≠ 1) : d ≤ |Real.log x| := by
  by_cases hd : 0 < d
  · obtain ⟨n, hn⟩ := h hd
    have h0 : n ≠ 0 := by
      rintro rfl
      exact hne (by rw [← Real.exp_log hx, hn]; simp)
    rw [hn, abs_mul, abs_of_pos hd]
    refine le_mul_of_one_le_left hd.le ?_
    exact_mod_cast show (1 : ℤ) ≤ |n| from Int.add_one_le_iff.mpr (abs_pos.mpr h0)
  · exact (le_of_not_gt hd).trans (abs_nonneg _)

end Ticks

section NumberField
variable {K : Type} [Field K] [NumberField K]

lemma ticks_fin (w : FinPlace K) (x : K) :
    Ticks (Real.log w.resPrime.val / w.e) (w.abv x) := by
  intro _
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  have hp : 0 < (w.resPrime.val : ℝ) := by exact_mod_cast w.resPrime.prop.pos
  rw [w.abv_eq_step hx, Real.log_zpow, FinPlace.step, Real.log_rpow hp,
    mul_comm ((w.e : ℝ)⁻¹), ← div_eq_mul_inv]
  exact ⟨_, rfl⟩

end NumberField

end OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit
end
end
