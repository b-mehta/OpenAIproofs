module

public import Mathlib.Data.Real.Basic

/-! # Casts from `ℕ` to `ℝ` and order on `ℝ`, as named lemmas for proof-producing tactics -/

@[expose] public section

namespace OAI.Algebra.RealCast

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
theorem natEq (a b : ℕ) (h : a = b) : (a : ℝ) = b := by rw [h]
theorem natOfLe (a b : ℕ) (h : (a : ℝ) ≤ b) : a ≤ b := by exact_mod_cast h
theorem natOfLt (a b : ℕ) (h : (a : ℝ) < b) : a < b := by exact_mod_cast h
theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
theorem eqLe (a b : ℝ) (h : a = b) : a ≤ b := h.le
theorem eqGe (a b : ℝ) (h : a = b) : b ≤ a := h.ge
theorem antisymm (a b : ℝ) (h : a ≤ b) (g : b ≤ a) : a = b := le_antisymm h g

end OAI.Algebra.RealCast
