module

public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.API

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Series

/-!
# Polarized series

We use (multivariate) Hurwitz series to do ordered factorization of polarized exponentials
in the clock construction. This gives a compact way to handle the combinatorics
of labelled slots and their square-free variables. A coefficient corresponds to
the contribution for ONE choice of slots (not a sum over choices), and is indexed
by the multiset of slot colors. Thus multiplication carries binomial factors.
The ring works integrally, including over noncommutative rings.

For comparison the univariate polynomial variant is used elsewhere
(`OAI/NumberTheory/Transcendence/Deep/Hurwitz`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

/-- Polarized series in slots colored by `α`, with coefficients in `R`. -/
def Series (α R : Type*) := Multiset α → R

namespace Series

variable {α β R : Type*} [Ring R]

instance : AddCommGroup (Series α R) := inferInstanceAs (AddCommGroup (Multiset α → R))

/-- Read the coefficient on slots with the specified multiset of colors. -/
def coeff (s : Multiset α) : Series α R →+ R where
  toFun f := f s
  map_zero' := rfl
  map_add' _ _ := rfl

@[ext]
theorem ext {f g : Series α R} (h : ∀ s, coeff s f = coeff s g) : f = g :=
  funext h

/-- Construct a series given coefficients. -/
def ofCoeff (p : Multiset α → R) : Series α R := p

@[simp]
theorem coeff_ofCoeff (p : Multiset α → R) (s : Multiset α) : coeff s (ofCoeff p) = p s :=
  rfl

instance : Mul (Series α R) where
  mul f g := ofCoeff fun s => (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum

theorem coeff_mul (s : Multiset α) (f g : Series α R) :
    coeff s (f * g) = (s.antidiagonal.map fun p => coeff p.1 f * coeff p.2 g).sum :=
  rfl

@[simp]
theorem coeff_mul_empty (f g : Series α R) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_mul]

instance : NonUnitalNonAssocRing (Series α R) where
  zero_mul _ := by ext; simp [coeff_mul]
  mul_zero _ := by ext; simp [coeff_mul]
  left_distrib _ _ _ := by ext; simp [coeff_mul, mul_add, Multiset.sum_map_add]
  right_distrib _ _ _ := by ext; simp [coeff_mul, add_mul, Multiset.sum_map_add]

/-- Formal partial derivative: insert a new slot. -/
def D (x : α) : Series α R →+ Series α R where
  toFun f := ofCoeff (fun s => coeff (x ::ₘ s) f)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_D (x : α) (s : Multiset α) (f : Series α R) :
    coeff s (D x f) = coeff (x ::ₘ s) f :=
  rfl

theorem D_mul (x : α) (f g : Series α R) :
    D x (f * g) = D x f * g + f * D x g := by
  ext
  simp [coeff_mul, coeff_D, add_comm]

open Classical in
/-- Series concentrated at the empty multiset. -/
def const : R →+ Series α R where
  toFun r := ofCoeff fun s => if s = 0 then r else 0
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; split <;> simp

open Classical in
theorem coeff_const (s : Multiset α) (r : R) :
    coeff s (const r) = if s = 0 then r else 0 :=
  rfl

@[simp]
theorem coeff_const_empty (r : R) :
    coeff (0 : Multiset α) (const r) = r := by
  simp [coeff_const]

@[simp]
theorem D_const (x : α) (r : R) : D x (const r) = 0 := by
  ext
  simp [coeff_D, coeff_const]

theorem coeff_const_mul (s : Multiset α) (r : R) (f : Series α R) :
    coeff s (const r * f) = r * coeff s f := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, zero_mul, zero_add, ih]

theorem coeff_mul_const (s : Multiset α) (f : Series α R) (r : R) :
    coeff s (f * const r) = coeff s f * r := by
  induction s using Multiset.induction_on generalizing f with
  | empty => simp
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D, D_mul, D_const, mul_zero, add_zero, ih]

instance : Ring (Series α R) where
  mul_assoc f g h := by
    ext s
    induction s using Multiset.induction_on generalizing f g h with
    | empty => simp [mul_assoc]
    | cons x s ih =>
      rw [← coeff_D, ← coeff_D]
      simp only [D_mul, add_mul, mul_add, map_add, ih, add_assoc]
  one := const 1
  one_mul f := by ext; exact (coeff_const_mul _ _ _).trans (one_mul _)
  mul_one f := by ext; exact (coeff_mul_const _ _ _).trans (mul_one _)

open Classical in
theorem coeff_one (s : Multiset α) :
    coeff s (1 : Series α R) = if s = 0 then 1 else 0 :=
  rfl

@[simp]
theorem coeff_one_empty :
    coeff 0 (1 : Series α R) = 1 :=
  coeff_const_empty _

/-- Pull back the colors along a map. -/
def pull (σ : β → α) : Series α R →+ Series β R where
  toFun f := ofCoeff (fun s => coeff (s.map σ) f)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem coeff_pull (σ : β → α) (s : Multiset β) (f : Series α R) :
    coeff s (pull σ f) = coeff (s.map σ) f :=
  rfl

theorem D_pull (σ : β → α) (x : β) (f : Series α R) :
    D x (pull σ f) = pull σ (D (σ x) f) := by
  ext; simp [coeff_D, coeff_pull]

@[simp]
theorem pull_one (σ : β → α) : pull σ (1 : Series α R) = 1 := by
  ext
  rw [coeff_pull, coeff_one, coeff_one]
  classical
  exact if_congr Multiset.map_eq_zero rfl rfl

theorem pull_mul (σ : β → α) (f g : Series α R) :
    pull σ (f * g) = pull σ f * pull σ g := by
  ext s
  induction s using Multiset.induction_on generalizing f g with
  | empty => simp [coeff_pull]
  | cons x s ih =>
    rw [← coeff_D, ← coeff_D]
    simp only [D_pull, D_mul, map_add, ih]

/-- Polarized exponential. We will apply this to pairwise commuting letters `T`;
otherwise we simply multiply in one order (which can vary arbitrarily by coefficient). -/
def expo (T : α → R) : Series α R :=
  ofCoeff (fun s => (s.toList.map T).prod)

variable {T : α → R}

theorem coeff_expo (s : Multiset α) (T : α → R) :
    coeff s (expo T) = (s.toList.map T).prod :=
  rfl

@[simp]
theorem coeff_expo_empty (T : α → R) : coeff 0 (expo T) = 1 := by
  simp [coeff_expo]

theorem coeff_expo_list (hc : ∀ x y, Commute (T x) (T y)) (l : List α) :
    coeff (l : Multiset α) (expo T) = (l.map T).prod := by
  have h : List.Perm l (l : Multiset α).toList := Multiset.coe_eq_coe.mp (by simp)
  refine ((h.map T).prod_eq' ?_).symm
  rw [List.pairwise_map]
  exact List.pairwise_of_forall hc

theorem coeff_expo_cons (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = T x * coeff s (expo T) := by
  simpa only [coeff_expo, ← Multiset.cons_coe, Multiset.coe_toList, List.map_cons,
    List.prod_cons] using coeff_expo_list hc (x :: s.toList)

theorem coeff_expo_cons' (hc : ∀ x y, Commute (T x) (T y)) (x : α) (s : Multiset α) :
    coeff (x ::ₘ s) (expo T) = coeff s (expo T) * T x := by
  have e : ((s.toList ++ [x]) : Multiset α) = x ::ₘ s := by
    rw [← Multiset.coe_add, Multiset.coe_toList, add_comm, Multiset.coe_singleton,
      Multiset.singleton_add]
  rw [← e, coeff_expo_list hc]
  simp [coeff_expo]

theorem D_expo (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = expo T * const (T x) := by
  ext; rw [coeff_D, coeff_mul_const, coeff_expo_cons' hc]

theorem D_expo' (hc : ∀ x y, Commute (T x) (T y)) (x : α) :
    D x (expo T) = const (T x) * expo T := by
  ext; rw [coeff_D, coeff_const_mul, coeff_expo_cons hc]

theorem pull_expo (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α) :
    pull σ (expo T) = expo (T ∘ σ) := by
  ext s
  rw [coeff_pull]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih =>
    rw [Multiset.map_cons, coeff_expo_cons hc, coeff_expo_cons (T := T ∘ σ) (fun _ _ => hc _ _), ih]
    rfl

end Series

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

end

/-!
# Factorization algorithm and template terms

This file defines:
* The Newton iteration `iterate` computing the two inverse factors at a speed threshold.
* Inverse factors `fast` and `slow` as series (the limits of this iteration).
* The window series at a speed interval and `insertWindow`, the expression for one extra
  slot, with that slot projected to fast blocks (important for peeling).
* Terms `Term` in the clock correction template, evaluated from the above.

We define the algorithm even for noncommuting letters (but the validity statements later
will only be for commuting letters).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

/-- Which range of speeds. -/
inductive Side
  | fast
  | slow

/-- Displacement `d` in the specified range, with degree `n`. -/
def Side.allows : Side → (u : ℝ) → (n : ℕ) → (d : ℝ) → Prop
  | .fast, u, n, d => n * u ≤ d
  | .slow, u, n, d => d < n * u

/-- Keep the blocks on one side of the speed threshold `u`, counting `n` extra slots
(used with `n` zero or one). -/
def cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : Ser →+ Ser where
  toFun f := ofCoeff fun s =>
    mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem coeff_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : Ser) (s : Multiset α) :
    coeff s (cut side t u n f) =
      mask (fun i j => side.allows u (s.card + n) (t i - t j)) (coeff s f) :=
  rfl

variable (t : C → ℝ)

/-- Iterates approximating the pair `(fast, slow)` using only masks, sums/differences,
products and the polarized exponential. After `n` steps coefficients through degree
`2^n - 1` are correct.
-/
def iterate (u : ℝ) (T : α → Mat) : ℕ → Ser × Ser
  | 0 => (1, 1)
  | n + 1 =>
    let v := iterate u T n
    let err := v.1 * expo T * v.2 - 1
    ((1 - cut .fast t u 0 err) * v.1,
      v.2 * (1 - cut .slow t u 0 err))

theorem coeff_iterate_empty (u : ℝ) (T : α → Mat) (n : ℕ) :
    coeff 0 (iterate t u T n).1 = 1 ∧ coeff 0 (iterate t u T n).2 = 1 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, coeff_cut, ih]

/-- Inverse fast factor at speed threshold `u`. -/
def fast (u : ℝ) (T : α → Mat) : Ser :=
  ofCoeff fun s => coeff s (iterate t u T s.card).1

/-- Inverse slow factor at speed threshold `u`. -/
def slow (u : ℝ) (T : α → Mat) : Ser :=
  ofCoeff fun s => coeff s (iterate t u T s.card).2

/-- Window series at two thresholds `a,b`. -/
def window (a b : ℝ) (T : α → Mat) : Ser :=
  fast t a T * expo T * slow t b T

/-- Intermediate expression for the slot-insertion formula `insertWindow`,
with a constant matrix of degree one. -/
def mark (u : ℝ) (T : α → Mat) (L : Mat) : Ser :=
  cut .fast t u 1 (fast t u T * expo T * const L * slow t u T)

/-- Formula for inserting a slot into the window, using only blocks of that letter of
displacement `≥ a`. -/
def insertWindow (a b : ℝ) (T : α → Mat) (x : α) : Ser :=
  let L := mask (fun i j => a ≤ t i - t j) (T x)
  window t a b T * mark t b T L - mark t a T L * window t a b T

/-- A term in the correction template. It consists of:
* a window with the slots `slots` and one extra slot at a pad,
* followed (right multiplication) by a high factor with `high` bit slots,
* followed by an optional bit letter.
-/
@[ext]
structure Term (B : ℕ) where
  slots : Multiset (Letter B)
  pad : Fin B
  high : ℕ
  extra : Bool

variable {B : ℕ}

namespace Term

/-- Evaluate a term at the given letter matrices. -/
def eval (a b : ℝ) (T : Letter B → Mat) (e : Term B) : Mat :=
  coeff e.slots (insertWindow t a b T (.pad e.pad)) *
    coeff (Multiset.replicate e.high .bit) (fast t b T) *
    (if e.extra then T .bit else 1)

/-- Degree guarantees in the correction template.

The degree bound counts the extra bit factor unconditionally. The pad contributes `1`
to the scaled count but zero to the low count (`Letter.cost`). -/
structure Bounds (m k : ℕ) (e : Term B) : Prop where
  degree : e.slots.card + 1 + e.high + 1 ≤ 2 * k
  scaled : (e.slots.map Letter.scaled).sum + 1 = 2 * m * B
  cost : (e.slots.map Letter.cost).sum ≤ 2 * m * B - m

end Term

/-- The correction-template assertion.
An integral linear combination of terms with controlled count and weights,
realizing `Criterion` for all interpretations of the letters.
-/
def HasTemplate (B : ℕ) (a b : ℝ) (m k : ℕ) : Prop :=
  ∃ (s : Finset (Term B)) (c : Term B → ℤ),
    s.card ≤ (2 * k + 1) ^ (2 * B + 4) ∧
    (∀ e ∈ s, Term.Bounds m k e) ∧
    (∀ e, (c e).natAbs ≤ 2 ^ (12 * k)) ∧
    ∀ {R : Type*} [Ring R] (T : Letter B → Matrix C C R),
      Criterion t a b m k T (∑ e ∈ s, c e • e.eval t a b T)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
