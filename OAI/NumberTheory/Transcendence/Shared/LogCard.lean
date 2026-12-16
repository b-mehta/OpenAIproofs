module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Natural logarithm of a finite cardinality

Used to track dimensions and capacities in large circuits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-- Natural logarithm of a finite cardinality; returns zero on empty or infinite types. -/
def logCard (α : Type*) : ℝ := Real.log (Nat.card α)

variable (α β : Type*)

theorem logCard_nonneg : 0 ≤ logCard α := Real.log_natCast_nonneg _

theorem exp_logCard [Nonempty α] [Finite α] : Real.exp (logCard α) = Nat.card α :=
  Real.exp_log (Nat.cast_pos.mpr Nat.card_pos)

variable {α β}

theorem logCard_congr (e : α ≃ β) : logCard α = logCard β := by
  simp only [logCard, Nat.card_congr e]

theorem logCard_le_iff_le_exp [Nonempty α] [Finite α] {x : ℝ} :
    logCard α ≤ x ↔ (Nat.card α : ℝ) ≤ Real.exp x :=
  Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)

theorem logCard_fin (n : ℕ) : logCard (Fin n) = Real.log n := by
  rw [logCard, Nat.card_fin]

theorem logCard_zmod (n : ℕ) : logCard (ZMod n) = Real.log n := by
  rw [logCard, Nat.card_zmod]

theorem logCard_punit : logCard PUnit = 0 := by simp [logCard]

theorem logCard_unit : logCard Unit = 0 := logCard_punit

variable (α β)

theorem logCard_prod [Nonempty α] [Finite α] [Nonempty β] [Finite β] :
    logCard (α × β) = logCard α + logCard β := by
  unfold logCard
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne'

theorem logCard_fun [Finite α] :
    logCard (α → β) = Nat.card α * logCard β := by
  rw [logCard, Nat.card_fun, Nat.cast_pow, Real.log_pow]
  rfl

theorem logCard_pi {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, Nonempty (A i)] [∀ i, Finite (A i)] :
    logCard ((i : ι) → A i) = ∑ i, logCard (A i) := by
  unfold logCard
  rw [Nat.card_pi, Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'

theorem logCard_eq_log_fintype_card [Fintype α] :
    logCard α = Real.log (Fintype.card α) := by
  rw [logCard, Nat.card_eq_fintype_card]

end OAI.NumberTheory.Transcendence
