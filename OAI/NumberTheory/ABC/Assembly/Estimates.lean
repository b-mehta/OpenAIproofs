module

public import OAI.NumberTheory.ABC.Assembly.Setup

public section

namespace OAI.NumberTheory.ABC

open Real

variable {σ : Scale}

namespace Scale

/-- Aperture at most one quarter. -/
theorem a_le (σ : Scale) : σ.a ≤ 1 / 4 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (le_trans (by norm_num) σ.hS).trans
    (le_self_pow₀ σ.S_gt_one.le (by decide))

theorem inv_a (σ : Scale) : 1 / σ.a = σ.S ^ 7 := by
  simp [a]

end Scale

end OAI.NumberTheory.ABC
