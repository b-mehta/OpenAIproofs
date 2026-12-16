module

public import OAI.NumberTheory.ABC.Rational.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# From finite lists to Theorem A -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational

/-- Reorder an abc triple. -/
theorem reorder {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = c) (hcop : a.Coprime b) :
    ∃ t : Triple, t.c = c ∧ t.a * t.b = a * b := by
  rcases le_total a b with h | h
  · exact ⟨⟨a, b, c, ha, h, hab, hcop⟩, rfl, rfl⟩
  · exact ⟨⟨b, a, c, hb, h, (add_comm ..).trans hab, hcop.symm⟩, rfl, mul_comm ..⟩

end OAI.NumberTheory.ABC.Rational
