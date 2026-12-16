module

public import OAI.RingTheory.LogValuation.Basic

/-!
# Trivial valuation

`LogValuation.trivialValuation A Γ` for a domain `A`, and criterion for a valuation on
a field to be trivial.
-/

@[expose] public section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A k Γ : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Trivial

open WithZero

variable [IsDomain A]

variable (A Γ) in
/-- The trivial valuation; zero on nonzero elements. -/
def trivialValuation : LogValuation A Γ := by
  classical
  exact ofValuation 1

theorem trivialValuation_apply_of_ne_zero {x : A} (hx : x ≠ 0) : trivialValuation A Γ x = 0 := by
  classical
  exact (Valuation.one_apply_eq_one_iff (Γ₀ := Γᵐ⁰)).mpr hx

@[simp] theorem trivialValuation_value (x : A) : (trivialValuation A Γ).value x = 0 := by
  by_cases hx : x = 0
  · rw [hx, value_zero]
  exact value_eq _ (trivialValuation_apply_of_ne_zero hx)

@[simp] theorem trivialValuation_nonpos (x : A) : trivialValuation A Γ x ≤ 0 := by
  simpa using (trivialValuation A Γ).le_value x

end Trivial

end

end OAI.RingTheory.LogValuation
