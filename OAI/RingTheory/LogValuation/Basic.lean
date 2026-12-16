module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.Monoid.ToMulBot

/-!
# Logarithmic valuations

A wrapper for Mathlib valuations with values in a linearly ordered additive group
adjoined a **bottom** element. Larger values mean larger norms.

* Use `v x : WithBot Γ` in estimates with possibly-zero elements.
* For nonzero elements prefer `v.value x : Γ` (zero if `v x = ⊥`).
* `[v.Faithful]`: kernel zero.
* `[v.Trivial k]`: trivial on coefficient field.
* `v.map` postcomposes with an ordered hom.
* `v.comap` precomposes with a ring hom.
* `v.toValuation` gives access to Mathlib's multiplicative API.
-/

@[expose] public section

namespace OAI.RingTheory

open WithZero

noncomputable section

variable {A B C k Γ Δ Ω : Type*}
  [CommRing A] [CommRing B] [CommRing C] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
  [AddCommGroup Ω] [LinearOrder Ω] [IsOrderedAddMonoid Ω]

/-- A valuation written additively like a logarithm of the absolute value. -/
structure LogValuation (A Γ : Type*) [CommRing A] [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ] where
  toFun : A → WithBot Γ
  map_zero' : toFun 0 = ⊥
  map_one' : toFun 1 = 0
  map_mul' : ∀ x y, toFun (x * y) = toFun x + toFun y
  map_add' : ∀ x y, toFun (x + y) ≤ max (toFun x) (toFun y)

namespace LogValuation

instance : FunLike (LogValuation A Γ) A (WithBot Γ) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ rfl; rfl

variable (v : LogValuation A Γ) {x y : A} {g : Γ} {b : WithBot Γ}

@[ext]
theorem ext {v w : LogValuation A Γ} : (∀ x, v x = w x) → v = w := DFunLike.ext _ _

instance : PartialOrder (LogValuation A Γ) := .lift (⇑) DFunLike.coe_injective

@[simp] protected theorem map_zero : v 0 = ⊥ := v.map_zero'
@[simp] protected theorem map_one : v 1 = 0 := v.map_one'
@[simp] protected theorem map_mul (x y) : v (x * y) = v x + v y := v.map_mul' x y
protected theorem map_add (x y) : v (x + y) ≤ max (v x) (v y) := v.map_add' x y

/-- Trivial kernel. -/
class Faithful : Prop where
  eq_bot_iff' {x : A} : v x = ⊥ ↔ x = 0

/-- Value in the ordered group, zero for kernel elements. -/
def value (x : A) : Γ := (v x).unbotD 0

/-- Write the valuation multiplicatively to leverage Mathlib's `Valuation` API. -/
def toValuation : Valuation A Γᵐ⁰ where
  toFun := v
  map_one' := v.map_one
  map_zero' := v.map_zero
  map_mul' := v.map_mul
  map_add_le_max' := v.map_add

def ofValuation (w : Valuation A Γᵐ⁰) : LogValuation A Γ where
  toFun := w
  map_zero' := w.map_zero
  map_one' := w.map_one
  map_mul' := w.map_mul
  map_add' := w.map_add

/-- Precompose with ring homomorphism. -/
def comap (f : B →+* A) : LogValuation B Γ where
  toFun := fun x => v (f x)
  map_zero' := by rw [map_zero, v.map_zero]
  map_one' := by rw [map_one, v.map_one]
  map_mul' x y := by rw [map_mul, v.map_mul]
  map_add' x y := by rw [map_add]; exact v.map_add _ _

@[simp] theorem comap_apply (f : B →+* A) (x : B) : (v.comap f) x = v (f x) := rfl

/-- Change log-value group functorially; includes coarsening. -/
def map (f : Γ →+o Δ) : LogValuation A Δ where
  toFun := fun x => WithBot.map f (v x)
  map_zero' := by rw [v.map_zero, WithBot.map_bot]
  map_one' := by rw [v.map_one, WithBot.map_zero, map_zero, WithBot.coe_zero]
  map_mul' x y := by rw [v.map_mul, WithBot.map_add]
  map_add' x y := by
    have h := (OrderHomClass.monotone f).withBot_map
    exact (h (v.map_add x y)).trans_eq (h.map_max)

@[simp] theorem map_apply (f : Γ →+o Δ) (x : A) : v.map f x = WithBot.map f (v x) := rfl

/-! ## Basic rules -/

@[simp] theorem eq_bot_iff [v.Faithful] : v x = ⊥ ↔ x = 0 := Faithful.eq_bot_iff'

theorem ne_bot_iff [v.Faithful] : v x ≠ ⊥ ↔ x ≠ 0 := v.eq_bot_iff.not

theorem ne_bot [v.Faithful] (h : x ≠ 0) : v x ≠ ⊥ := v.ne_bot_iff.mpr h

instance (w : LogValuation k Γ) : w.Faithful where
  eq_bot_iff' := w.toValuation.zero_iff

@[simp] protected theorem map_neg (x : A) : v (-x) = v x := v.toValuation.map_neg _

protected theorem map_sub (x y : A) : v (x - y) ≤ max (v x) (v y) :=
  v.toValuation.map_sub _ _

theorem map_add_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x + y) ≤ b :=
  v.toValuation.map_add_le hx hy

theorem map_sub_le (hx : v x ≤ b) (hy : v y ≤ b) : v (x - y) ≤ b :=
  v.toValuation.map_sub_le hx hy

@[simp] protected theorem map_pow (x : A) (n : ℕ) : v (x ^ n) = n • v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, succ_nsmul, v.map_mul, ih]

section
variable {ι : Type*} {s : Finset ι} {f : ι → A}

theorem map_sum_le (h : ∀ i ∈ s, v (f i) ≤ b) : v (∑ i ∈ s, f i) ≤ b :=
  v.toValuation.map_sum_le h

theorem map_sum_eq_of_lt {j : ι} (hj : j ∈ s) (h : ∀ i ∈ s, i ≠ j → v (f i) < v (f j)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  classical
  refine v.toValuation.map_sum_eq_of_lt hj fun i hi => ?_
  obtain ⟨hi, hj⟩ := Finset.mem_sdiff.mp hi
  exact h i hi (by simpa using hj)

protected theorem map_prod (f : ι → A) (s : Finset ι) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

end

/-! ## Group-valued interface -/

/-- Rewrite a nonzero input's value as an expression in the ordered group.
Use `v.eq_value` when `v` has faithful values and a nonzero proof is available. -/
theorem eq_value_of_ne_bot (h : v x ≠ ⊥) : v x = v.value x := by
  unfold value
  generalize v x = y at *
  cases y <;> simp_all

theorem le_value (x : A) : v x ≤ v.value x := by
  by_cases h : v x = ⊥
  · rw [h]; exact bot_le
  exact (v.eq_value_of_ne_bot h).le

theorem value_eq (h : v x = g) : v.value x = g := by
  unfold value
  rw [h]
  exact WithBot.unbotD_coe _ _

@[simp] theorem value_zero : v.value 0 = 0 := by simp [value]
end LogValuation

end

end OAI.RingTheory
