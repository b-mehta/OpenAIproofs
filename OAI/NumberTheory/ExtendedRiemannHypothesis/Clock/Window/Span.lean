module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Newton
public import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Submonoid.BigOperators
public import Mathlib.Algebra.Group.Subgroup.Lattice

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Slope

/-!
# Slope support

We first record that a grading on a ring induces a grading on its polarized series, given
weights on the colors. We use two such gradings on matrices of cells:

* Here: slope support (on either side of a given threshold), graded by a degree
  which is just the number of slots.
* Later, for the Pot credit calculation: add a second grading by credits.

We prove slope support of the two inverse factors (`fast` and `slow`) and also of the
actual factors, defined here (`fastFactor` and `slowFactor`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {α R : Type*} [Ring R]

namespace Series

variable {ι : Type*} [AddCommMonoid ι]

/-- Given a grading of the coefficient ring and weights on the colors,
this says all the coefficients have grade equal to the total weight plus an offset. -/
def Graded (G : ι → AddSubgroup R) (w : Multiset α →+ ι) (d : ι) (f : Series α R) : Prop :=
  ∀ s, coeff s f ∈ G (w s + d)

variable {G : ι → AddSubgroup R} {w : Multiset α →+ ι} {d e : ι} {f g : Series α R}

theorem Graded.sub (hf : Graded G w d f) (hg : Graded G w d g) :
    Graded G w d (f - g) := by
  intro s
  rw [map_sub]
  exact sub_mem (hf s) (hg s)

theorem graded_const {r : R} (h : r ∈ G d) : Graded G w d (const r) := by
  intro s
  rw [coeff_const]
  split
  · subst s; rwa [map_zero, zero_add]
  · exact zero_mem _

variable [SetLike.GradedMonoid G]

theorem graded_one : Graded G w 0 1 :=
  graded_const (SetLike.one_mem_graded G)

theorem Graded.mul (hf : Graded G w d f) (hg : Graded G w e g) :
    Graded G w (d + e) (f * g) := by
  intro s
  rw [coeff_mul]
  apply multiset_sum_mem
  intro _ hx
  obtain ⟨p, h, rfl⟩ := Multiset.mem_map.mp hx
  rw [← Multiset.mem_antidiagonal.mp h, map_add, add_add_add_comm]
  exact SetLike.mul_mem_graded (hf _) (hg _)

theorem Graded.mul_left (hf : Graded G w 0 f) (hg : Graded G w d g) :
    Graded G w d (f * g) := by simpa only [zero_add] using hf.mul hg

theorem Graded.mul_right (hf : Graded G w d f) (hg : Graded G w 0 g) :
    Graded G w d (f * g) := by simpa only [add_zero] using hf.mul hg

/-- If `f` has grade 0 and constant coefficient 1, so does its inverse. -/
theorem Graded.inverse (hf : Graded G w 0 f) (h₁ : coeff 0 f = 1) (h : f * g = 1) :
    Graded G w 0 g := by
  have aux (n : ℕ) : ∃ p, Graded G w 0 p ∧ Vanishes n (g - p) := by
    induction n with
    | zero => exact ⟨_, graded_one, vanishes_zero _⟩
    | succ n ih =>
      obtain ⟨p, hp, hv⟩ := ih
      refine ⟨1 - (f - 1) * p, graded_one.sub ((hf.sub graded_one).mul_left hp), ?_⟩
      have e : g - (1 - (f - 1) * p) = (1 - f) * (g - p) := by
        rw [mul_sub, sub_mul _ _ g, one_mul, h, ← neg_sub f 1, neg_mul,
          sub_neg_eq_add, sub_add]
      rw [e, Nat.add_comm]
      exact (vanishes_one.mpr (by simp [h₁])).mul hv
  intro s
  obtain ⟨p, hp, hv⟩ := aux (s.card + 1)
  have he := hv s (Nat.lt_succ_self _)
  rw [map_sub, sub_eq_zero] at he
  rw [he]
  exact hp s

theorem graded_expo {T : α → R} (h : ∀ x, T x ∈ G (w {x})) :
    Graded G w 0 (expo T) := by
  have aux (l : List α) : (l.map T).prod ∈ G (w (l : Multiset α)) := by
    induction l with
    | nil => simpa using SetLike.one_mem_graded G
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add]
      exact SetLike.mul_mem_graded (h x) ih
  intro s
  rw [add_zero, coeff_expo]
  simpa using aux s.toList

end Series

variable {C : Type*}

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

/-- A displacement on the allowed side. To admit the unit we also allow zero displacement
at degree zero. -/
def Side.possible (side : Side) (u : ℝ) (n : ℕ) (d : ℝ) : Prop :=
  side.allows u n d ∨ (n = 0 ∧ d = 0)

theorem Side.possible.add {side : Side} {u d d' : ℝ} {n n' : ℕ}
    (h : side.possible u n d) (h' : side.possible u n' d') :
    side.possible u (n + n') (d + d') := by
  rcases h with h | ⟨rfl, rfl⟩
  · rcases h' with h' | ⟨rfl, rfl⟩
    · left
      cases side with
      | fast => simpa only [allows, Nat.cast_add, add_mul] using add_le_add h h'
      | slow => simpa only [allows, Nat.cast_add, add_mul] using add_lt_add h h'
    · rw [add_zero, add_zero]
      exact .inl h
  · simpa using h'

/-- The slope support grading. -/
def slope (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) : AddSubgroup Mat where
  carrier := {M | ∀ i j, M i j ≠ 0 → side.possible u n (t i - t j)}
  zero_mem' _ _ h := (h rfl).elim
  neg_mem' h i j hne := h i j (by simpa using hne)
  add_mem' := by
    intro M N h h' i j hne
    by_cases hM : M i j = 0
    · exact h' i j (by simpa [hM] using hne)
    · exact h i j hM

theorem allows_of_mem_slope {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ} {M : Mat}
    (h : M ∈ slope side t u n) (hn : n ≠ 0) {i j} (hij : M i j ≠ 0) :
    side.allows u n (t i - t j) :=
  (h i j hij).resolve_right (fun h' => hn h'.1)

variable [Fintype C] [DecidableEq C]

instance (side : Side) (t : C → ℝ) (u : ℝ) :
    SetLike.GradedMonoid (slope (R := R) side t u) where
  one_mem := by
    intro i j h
    have : i = j := by
      by_contra hij
      exact h (by rw [Matrix.one_apply, ite_eq_right hij])
    exact .inr ⟨rfl, by rw [this, sub_self]⟩
  mul_mem := by
    intro n n' M N h h' i j hij
    rw [Matrix.mul_apply] at hij
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    rw [← sub_add_sub_cancel (t i) (t k) (t j)]
    exact (h i k (left_ne_zero_of_mul hk)).add (h' k j (right_ne_zero_of_mul hk))

/-- Slope support of a series. -/
abbrev OnSide (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : Ser) : Prop :=
  Graded (slope side t u) Multiset.cardHom n f

theorem onSide_cut (side : Side) (t : C → ℝ) (u : ℝ) (n : ℕ) (f : Ser) :
    OnSide side t u n (cut side t u n f) := by
  intro s i j h
  rw [coeff_cut, mask_apply] at h
  split at h
  · exact .inl ‹_›
  · exact (h rfl).elim

theorem OnSide.derivative {side : Side} {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide side t u 0 f) (x : α) : OnSide side t u 1 (D x f) := by
  intro s
  rw [coeff_D]
  simpa using hf (x ::ₘ s)

theorem OnSide.cut_eq {side : Side} {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide side t u 1 f) : cut side t u 1 f = f := by
  ext s i j
  rw [coeff_cut, mask_apply]
  by_cases h : coeff s f i j = 0
  · simp [h]
  · exact ite_eq_left (allows_of_mem_slope (hf s) (Nat.succ_ne_zero _) h)

theorem OnSide.cut_fast {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide .slow t u 1 f) : cut .fast t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f

theorem OnSide.cut_slow {t : C → ℝ} {u : ℝ} {f : Ser}
    (hf : OnSide .fast t u 1 f) : cut .slow t u 1 f = 0 := by
  simpa [hf.cut_eq] using cut_fast_add_slow t u 1 f

variable (t : C → ℝ) (u : ℝ) (T : α → Matrix C C R)

/-- Actual fast factor (inverse of `fast`). -/
def fastFactor : Ser := expo T * slow t u T

/-- Actual slow factor (inverse of `slow`). -/
def slowFactor : Ser := fast t u T * expo T

theorem fast_mul_fastFactor : fast t u T * fastFactor t u T = 1 := by
  rw [fastFactor, ← mul_assoc, sandwich]

theorem fastFactor_mul_fast : fastFactor t u T * fast t u T = 1 :=
  leftRightInverse (fast_mul_fastFactor ..) (coeff_fast_empty ..)

theorem slowFactor_mul_slow : slowFactor t u T * slow t u T = 1 :=
  sandwich ..

theorem slow_mul_slowFactor : slow t u T * slowFactor t u T = 1 :=
  leftRightInverse (slowFactor_mul_slow ..) (by simp [slowFactor])

theorem factorization : expo T = fastFactor t u T * slowFactor t u T := by
  rw [slowFactor, ← mul_assoc, fastFactor_mul_fast, one_mul]

private theorem onSide_iterate (n : ℕ) :
    OnSide .fast t u 0 (iterate t u T n).1 ∧ OnSide .slow t u 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    exact ⟨(graded_one.sub (onSide_cut _ t u 0 _)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (onSide_cut _ t u 0 _))⟩

theorem onSide_fast : OnSide .fast t u 0 (fast t u T) :=
  fun s => (onSide_iterate t u T s.card).1 s

theorem onSide_slow : OnSide .slow t u 0 (slow t u T) :=
  fun s => (onSide_iterate t u T s.card).2 s

theorem onSide_fastFactor : OnSide .fast t u 0 (fastFactor t u T) :=
  (onSide_fast t u T).inverse (coeff_fast_empty ..) (fast_mul_fastFactor ..)

theorem onSide_slowFactor : OnSide .slow t u 0 (slowFactor t u T) :=
  (onSide_slow t u T).inverse (coeff_slow_empty ..) (slow_mul_slowFactor ..)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Cancellation

/-!
# Window cancellation

The cancellation theorem for a speed window, in an explicit form used to build a formula.

Here is the calculation in symbols. Write `E = F S` for the two-factor factorization of the
polarized exponential, at threshold `u`. Take the derivative for insertion of a slot at a
letter with matrix `L`. Assuming the letter matrices commute, we have

```
  F⁻¹ F' + S' S⁻¹ = F⁻¹ E' S⁻¹ = S L S⁻¹ = F⁻¹ L F.
```

The two summands have fast and slow slope support respectively, **counting** the extra slot.
Thus `X := F⁻¹ F'` is the fast projection of `S L S⁻¹`. The slow blocks of `L` make no
contribution because both `S` and `S⁻¹` have slow slope support. Now differentiate
`F_a W = F_b`, where `W` is the window on `[a,b)`:

```
  W' = W X_b - X_a W.
```

This expresses `W'` just using the blocks of `L` of displacement `≥ a`.
An analogous formula just uses the blocks of displacement `< b`.

This simplification of the cancellation argument has a further payoff. Since the fast
formula is *explicit* in the projected matrix of the marked slot, we can construct the
correction circuit already syntactically suitable for peeling; no need for a separate
cancellation argument there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u a b : ℝ) (T : α → Matrix C C R)

theorem window_eq_fast :
    window t a b T = fast t a T * fastFactor t b T := mul_assoc ..

theorem window_eq_slow :
    window t a b T = slowFactor t a T * slow t b T := rfl

theorem fastFactor_mul_window :
    fastFactor t a T * window t a b T = fastFactor t b T := by
  rw [window_eq_fast, ← mul_assoc, fastFactor_mul_fast, one_mul]

theorem window_mul_fast :
    window t a b T * fast t b T = fast t a T := by
  rw [window_eq_fast, mul_assoc, fastFactor_mul_fast, mul_one]

theorem window_mul_slowFactor :
    window t a b T * slowFactor t b T = slowFactor t a T := by
  rw [window_eq_slow, mul_assoc, slow_mul_slowFactor, mul_one]

theorem slow_mul_window :
    slow t a T * window t a b T = slow t b T := by
  rw [window_eq_slow, ← mul_assoc, slow_mul_slowFactor, one_mul]

/-- Fast projection term for slot insertion (also called `mark`). -/
def X : Mat →+ Ser where
  toFun L := cut .fast t u 1 (slowFactor t u T * const L * slow t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]

/-- Slow projection term for slot insertion. -/
def Y : Mat →+ Ser where
  toFun L := cut .slow t u 1 (fast t u T * const L * fastFactor t u T)
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add, add_mul]

theorem X_apply (L : Mat) :
    X t u T L = cut .fast t u 1 (slowFactor t u T * const L * slow t u T) := rfl

theorem Y_apply (L : Mat) :
    Y t u T L = cut .slow t u 1 (fast t u T * const L * fastFactor t u T) := rfl

variable {u a b}

theorem X_mask (h : a ≤ u) (L : Mat) :
    X t u T (mask (fun i j => a ≤ t i - t j) L) = X t u T L := by
  rw [← sub_eq_zero, ← map_sub, X_apply]
  refine OnSide.cut_fast (((onSide_slowFactor t u T).mul_left (graded_const ?_)).mul_right
    (onSide_slow t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using (lt_of_not_ge hn).trans_le h

theorem Y_mask (h : u ≤ b) (L : Mat) :
    Y t u T (mask (fun i j => t i - t j < b) L) = Y t u T L := by
  rw [← sub_eq_zero, ← map_sub, Y_apply]
  refine OnSide.cut_slow (((onSide_fast t u T).mul_left (graded_const ?_)).mul_right
    (onSide_fastFactor t u T))
  intro i j hij
  left
  rw [Matrix.sub_apply, mask_apply] at hij
  split at hij
  · exact (hij (sub_self _)).elim
  · rename_i hn
    simpa [Side.allows] using h.trans (le_of_not_gt hn)

variable (u a b) {T}
variable (hc : ∀ x y, Commute (T x) (T y)) (x : α)
include hc

/-- `X = F⁻¹ F'` and `Y = S' S⁻¹` for the marked slot. -/
theorem insertion :
    X t u T (T x) = fast t u T * D x (fastFactor t u T) ∧
    Y t u T (T x) = D x (slowFactor t u T) * slow t u T := by
  have hf : OnSide .fast t u 1 (fast t u T * D x (fastFactor t u T)) :=
    (onSide_fast t u T).mul_left ((onSide_fastFactor t u T).derivative x)
  have hs : OnSide .slow t u 1 (D x (slowFactor t u T) * slow t u T) :=
    ((onSide_slowFactor t u T).derivative x).mul_right (onSide_slow t u T)
  have h : fast t u T * D x (expo T) * slow t u T =
      fast t u T * D x (fastFactor t u T) + D x (slowFactor t u T) * slow t u T := by
    rw [factorization t u, D_mul, mul_add, add_mul, ← mul_assoc _ (fastFactor t u T),
      fast_mul_fastFactor, one_mul, mul_assoc, mul_assoc, slowFactor_mul_slow, mul_one]
  constructor
  · rw [X_apply, slowFactor, mul_assoc (fast t u T), ← D_expo hc, h, map_add, hf.cut_eq,
      hs.cut_fast, add_zero]
  · rw [Y_apply, fastFactor, ← mul_assoc, mul_assoc (fast t u T), ← D_expo' hc, h, map_add,
      hf.cut_slow, hs.cut_eq, zero_add]

theorem D_window_fast :
    D x (window t a b T) =
      window t a b T * X t b T (T x) - X t a T (T x) * window t a b T := by
  rw [(insertion t b hc x).1, (insertion t a hc x).1, ← mul_assoc, window_mul_fast,
    ← fastFactor_mul_window t a b T, D_mul, mul_add, ← mul_assoc, ← mul_assoc,
    fast_mul_fastFactor, one_mul, add_sub_cancel_left]

theorem D_window_slow :
    D x (window t a b T) =
      Y t a T (T x) * window t a b T - window t a b T * Y t b T (T x) := by
  rw [(insertion t a hc x).2, (insertion t b hc x).2, mul_assoc, slow_mul_window,
    ← window_mul_slowFactor t a b T, D_mul, add_mul, mul_assoc, mul_assoc,
    slowFactor_mul_slow, mul_one, add_sub_cancel_right]

/-- Inserting a slot into a window coefficient is additive in that letter matrix. -/
theorem window_multilinear (s : Multiset α) :
    ∃ h : Mat →+ Mat, ∀ x, coeff (x ::ₘ s) (window t a b T) = h (T x) := by
  let h : Mat →+ Ser :=
    { toFun := fun L => window t a b T * X t b T L - X t a T L * window t a b T
      map_zero' := by simp
      map_add' := by intro; simp [mul_add, add_mul, add_sub_add_comm] }
  exact ⟨(coeff s).comp h, fun x => congrArg (coeff s) (D_window_fast t a b hc x)⟩

variable {a b}

/-- The projection-based formula used in the correction template is correct. -/
theorem insertWindow_eq (hab : a ≤ b) :
    insertWindow t a b T x = D x (window t a b T) := by
  rw [D_window_fast t a b hc, ← X_mask t T hab, ← X_mask t T (le_refl a)]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Credit

/-!
# Path credits for window coefficients

A path grading (`Pot`) on matrices induces a grading on series. If each color's matrix
has the appropriate grade, all factors and windows are graded. Windows further enjoy
a special credit gain: to get credit from one slot it is enough to use only the blocks
of displacement `≥ a` (or alternatively only those of displacement `< b`).

Suppose a color `low` splits into `lo + mid + hi` as in `WindowTest`: the middle piece
gives one credit; each side piece gives `m` credits after one of the above projections.
If at least `m` slots of a window coefficient are low, the coefficient has full (`m`)
credit. Indeed, expand those slots by multilinearity. If some side piece occurs we
get full credit by the special credit gain. Otherwise we get one credit per mid.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R
local notation "Ser" => Series α Mat

variable (t : C → ℝ) (u a b : ℝ)

section

variable {T : α → Matrix C C R}

/-! ## Changing alphabet -/

section

variable {β : Type*} (hc : ∀ x y, Commute (T x) (T y)) (σ : β → α)

theorem pull_cut (side : Side) (n : ℕ) (f : Ser) :
    pull σ (cut side t u n f) = cut side t u n (pull σ f) := by
  ext; simp [coeff_cut, coeff_pull]

include hc

theorem pull_iterate (n : ℕ) :
    pull σ (iterate t u T n).1 = (iterate t u (T ∘ σ) n).1 ∧
    pull σ (iterate t u T n).2 = (iterate t u (T ∘ σ) n).2 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate, pull_mul, pull_cut, pull_expo hc, ih]

theorem pull_fast : pull σ (fast t u T) = fast t u (T ∘ σ) := by
  ext s : 1
  simp [coeff_pull, fast, ← (pull_iterate t u hc σ s.card).1]

theorem pull_slow : pull σ (slow t u T) = slow t u (T ∘ σ) := by
  ext s : 1
  simp [coeff_pull, slow, ← (pull_iterate t u hc σ s.card).2]

theorem pull_window : pull σ (window t a b T) = window t a b (T ∘ σ) := by
  simp [window, pull_mul, pull_fast t a hc, pull_slow t b hc, pull_expo hc]

end

/-! ## Path credits -/

/-- The grading from a `Pot`, reindexed. -/
def pathGrade (p : Pot C R) (d : ℕ × ℕ) : AddSubgroup Mat := p.grade d.1 d.2

instance (p : Pot C R) : SetLike.GradedMonoid (pathGrade p) where
  one_mem := p.one_mem
  mul_mem := fun _ _ => p.mul_mem

/-- Series graded according to the score `c` for the slots
(and number of slots for the degree). -/
abbrev Scored (p : Pot C R) (c : Multiset α →+ ℕ) (d : ℕ × ℕ) (f : Ser) : Prop :=
  Graded (pathGrade p) (Multiset.cardHom.prod c) d f

variable {p : Pot C R} {c : Multiset α →+ ℕ}

theorem scored_expo (h : ∀ x, T x ∈ p.grade 1 (c {x})) : Scored p c 0 (expo T) := by
  apply graded_expo
  intro x
  change T x ∈ p.grade (Multiset.card {x}) _
  rw [Multiset.card_singleton]
  exact h x

theorem scored_cut {f : Ser} {d : ℕ × ℕ} {side : Side} {t : C → ℝ} {u : ℝ} {n : ℕ}
    (hf : Scored p c d f) : Scored p c d (cut side t u n f) :=
  fun s => p.mask_mem _ (hf s)

variable (he : Scored p c 0 (expo T))
include he

private theorem scored_iterate (n : ℕ) :
    Scored p c 0 (iterate t u T n).1 ∧ Scored p c 0 (iterate t u T n).2 := by
  induction n with
  | zero =>
    rw [iterate]
    exact ⟨graded_one, graded_one⟩
  | succ n ih =>
    rw [iterate]
    have h := ((ih.1.mul_left he).mul_left ih.2).sub graded_one
    exact ⟨(graded_one.sub (scored_cut h)).mul_left ih.1,
      ih.2.mul_left (graded_one.sub (scored_cut h))⟩

theorem scored_fast : Scored p c 0 (fast t u T) :=
  fun s => (scored_iterate t u he s.card).1 s

theorem scored_slow : Scored p c 0 (slow t u T) :=
  fun s => (scored_iterate t u he s.card).2 s

theorem scored_fastFactor : Scored p c 0 (fastFactor t u T) :=
  he.mul_left (scored_slow t u he)

theorem scored_slowFactor : Scored p c 0 (slowFactor t u T) :=
  (scored_fast t u he).mul_left he

theorem scored_window : Scored p c 0 (window t a b T) :=
  (scored_slowFactor t a he).mul_left (scored_slow t b he)

variable {a b} (hc : ∀ x y, Commute (T x) (T y)) (hab : a ≤ b) {m : ℕ}
include hc hab

/-- Credit gain for one slot, using either of the two masks. -/
theorem scored_slot {x : α}
    (h : mask (fun i j => a ≤ t i - t j) (T x) ∈ p.grade 1 m ∨
         mask (fun i j => t i - t j < b) (T x) ∈ p.grade 1 m) :
    Scored p c (1, m) (D x (window t a b T)) := by
  have hw := scored_window t a b he
  rcases h with h | h
  · rw [D_window_fast t a b hc]
    have hX {u : ℝ} (hu : a ≤ u) : Scored p c (1, m) (X t u T (T x)) := by
      rw [← X_mask t T hu, X_apply]
      exact scored_cut (((scored_slowFactor t u he).mul_left (graded_const h)).mul_right
        (scored_slow t u he))
    exact (hw.mul_left (hX hab)).sub ((hX le_rfl).mul_right hw)
  · rw [D_window_slow t a b hc]
    have hY {u : ℝ} (hu : u ≤ b) : Scored p c (1, m) (Y t u T (T x)) := by
      rw [← Y_mask t T hu, Y_apply]
      exact scored_cut (((scored_fast t u he).mul_left (graded_const h)).mul_right
        (scored_fastFactor t u he))
    exact ((hY hab).mul_right hw).sub (hw.mul_left (hY le_rfl))

private theorem full_credit_aux {low lo mid hi : α}
    (split : T lo + T mid + T hi = T low)
    (hlo : mask (fun i j => a ≤ t i - t j) (T lo) ∈ p.grade 1 m)
    (hmid : c {mid} = 1)
    (hhi : mask (fun i j => t i - t j < b) (T hi) ∈ p.grade 1 m)
    (n : ℕ) (s : Multiset α) (hs : m ≤ n + c s) :
    coeff (Multiset.replicate n low + s) (window t a b T) ∈ p.grade (n + s.card) m := by
  induction n generalizing s with
  | zero =>
    rw [zero_add] at hs
    rw [Multiset.replicate_zero, zero_add, zero_add]
    exact p.mono le_rfl hs (scored_window t a b he s)
  | succ n ih =>
    obtain ⟨_, h⟩ := window_multilinear t a b hc (Multiset.replicate n low + s)
    rw [Multiset.replicate_succ, Multiset.cons_add, h, ← split, map_add, map_add, ← h, ← h, ← h]
    have side {x : α} (hx : Scored p c (1, m) (D x (window t a b T))) :
        coeff (x ::ₘ (Multiset.replicate n low + s)) (window t a b T) ∈
        p.grade (n + 1 + s.card) m :=
      p.mono (show (Multiset.replicate n low + s).card + 1 ≤ _ by
        rw [Multiset.card_add, Multiset.card_replicate, Nat.add_right_comm])
        (Nat.le_add_left _ _) (hx _)
    refine add_mem (add_mem (side (scored_slot t he hc hab (.inl hlo))) ?_)
      (side (scored_slot t he hc hab (.inr hhi)))
    rw [← Multiset.add_cons, Nat.add_right_comm, Nat.add_assoc, ← Multiset.card_cons mid]
    apply ih
    rwa [← Multiset.singleton_add, map_add, hmid, ← Nat.add_assoc]

end

/-! ## Application in a window test -/

/-- Expanded alphabet, to allow the three extra pieces. -/
private structure Color (p : Pot C R) (pool : Set Mat) where
  val : Mat
  score : ℕ
  mem : val ∈ p.grade 1 score
  pool_mem : val ∈ pool

variable {t a b} {p : Pot C R} {B m : ℕ} {T : Letter B → Matrix C C R}
variable (test : WindowTest t a b m T p)

/-- A window coefficient gets full credit if there are at least `m` low slots for the
chosen chunk. -/
theorem full_credit (hab : a ≤ b)
    {s : Multiset (Letter B)} (hs : m ≤ s.count (.low test.chunk)) :
    coeff s (window t a b T) ∈ p.grade s.card m := by
  -- Change alphabet.
  let σ (x : Letter B) : Color p test.pool := ⟨T x, 0, test.letter_mem x, test.letter_pool x⟩
  have hc (x y : Color p test.pool) : Commute x.val y.val := test.commute x.pool_mem y.pool_mem
  let c : Multiset (Color p test.pool) →+ ℕ :=
    Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom Color.score)
  have hscore x : c {x} = x.score := by simp [c]
  have he : Scored p c 0 (expo Color.val) :=
    scored_expo (fun x => by rw [hscore]; exact x.mem)
  change coeff s (window t a b (Color.val ∘ σ)) ∈ _
  obtain ⟨r, rfl⟩ := exists_add_of_le (Multiset.le_count_iff_replicate_le.mp hs)
  rw [← pull_window t a b hc, coeff_pull, Multiset.map_add,
      Multiset.map_replicate, Multiset.card_add, Multiset.card_replicate,
      ← Multiset.card_map σ r]
  exact full_credit_aux t he hc hab
    (lo := ⟨_, _, test.lo_mem, test.lo_pool⟩)
    (mid := ⟨_, _, test.mid_mem, test.mid_pool⟩)
    (hi := ⟨_, _, test.hi_mem, test.hi_pool⟩)
    test.split test.lo_mask_mem (hscore _) test.hi_mask_mem m _ (Nat.le_add_right ..)

include test in
theorem test_scored : Scored p 0 0 (expo T) :=
  scored_expo test.letter_mem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end

end

/-!
# Spanning by correction terms

Fix the parameters. We consider matrix expressions depending on a window test, i.e. a
matrix for every test. Our goal is an integral linear combination (with bounded coefficients)
of correction terms, representing the bit modulo a subgroup of errors (tagged + slow) for
every test. We work throughout with the predicate that such a representation exists. This
avoids any large explicit sums; it is easy to give bounds for the magnitudes of coefficients
during recursive expansions.

In this file we show that every fast coefficient of the relevant degrees is representable.
The bit identity will then complete the construction (`Template.lean`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

universe u v

open Series

/-- Parameters for the spanning proof. `d := 2 * m * B` slots will be assigned. -/
structure Problem (C : Type u) where
  t : C → ℝ
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a ≤ b
  B : ℕ
  m : ℕ
  k : ℕ
  hm : 0 < m
  hk : 0 < k
  hk' : k = 2 * (2 * m * B)
  span (i j : C) : t i - t j < ((2 * m * B : ℕ) : ℝ) * b
  terms : Finset (Term B)
  mem_terms (e) : e ∈ terms ↔ Term.Bounds m k e

namespace Series

variable {α R : Type*} [Ring R]

theorem coeff_empty_iterate_D (n : ℕ) (x : α) (f : Series α R) :
    coeff 0 ((D x)^[n] f) = coeff (Multiset.replicate n x) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coeff_D, Multiset.replicate_succ]

end Series

namespace Problem

variable {C : Type u} (q : Problem C)

/-- Number of slots to assign. -/
def d : ℕ := 2 * q.m * q.B

theorem k_eq : q.k = 2 * q.d := q.hk'

variable [Fintype C] [DecidableEq C]

/-- One window test for this problem, including the coefficient ring. -/
structure Test where
  R : Type v
  [ring : Ring R]
  T : Letter q.B → Matrix C C R
  p : Pot C R
  data : WindowTest q.t q.a q.b q.m T p

attribute [instance] Test.ring

/-- A matrix for each test. -/
abbrev Family := (x : q.Test) → Matrix C C x.R

/-- The error subgroup consists of matrices with full credit, plus matrices of slow
displacement (both of bounded degree). -/
def err (x : q.Test) : AddSubgroup (Matrix C C x.R) :=
  x.p.grade (2 * q.k) q.m ⊔
    (x.p.grade (2 * q.k) 0 ⊓ slope .slow q.t q.a (2 * q.k))

/-- A family has a representation by correction terms at a given log cost. -/
def Good (n : ℕ) (f : q.Family) : Prop :=
  ∃ c : Term q.B → ℤ, (∀ e, (c e).natAbs ≤ 2 ^ n) ∧
    ∀ x, f x - ∑ e ∈ q.terms, c e • e.eval q.t q.a q.b x.T ∈ q.err x

variable {q}
variable {f g : q.Family} {n : ℕ}

theorem Test.comm (x : q.Test) (l k : Letter q.B) : Commute (x.T l) (x.T k) :=
  x.data.commute (x.data.letter_pool _) (x.data.letter_pool _)

theorem good_of_err (hf : ∀ x, f x ∈ q.err x) : q.Good n f :=
  ⟨fun _ => 0, by simp, fun x => by simpa using hf x⟩

theorem good_of_term (e : Term q.B) (he : Term.Bounds q.m q.k e)
    (hf : ∀ x, f x = e.eval q.t q.a q.b x.T) : q.Good 0 f := by
  classical
  refine ⟨(fun t => if t = e then 1 else 0), ?_, ?_⟩
  · intro t
    by_cases t = e <;> simp [*]
  · intro x
    simp [ite_smul, (q.mem_terms e).mpr he, hf]

theorem Good.mono (hf : q.Good n f) {n' : ℕ} (h : n ≤ n') : q.Good n' f := by
  obtain ⟨c, hc, hcf⟩ := hf
  exact ⟨c, fun e => (hc e).trans (Nat.pow_le_pow_right (by decide) h), hcf⟩

theorem Good.congr (hf : q.Good n f) (h : ∀ x, f x = g x) : q.Good n g := by
  rwa [← funext h]

theorem Good.neg (hf : q.Good n f) : q.Good n (-f) := by
  obtain ⟨c, hc, hcf⟩ := hf
  refine ⟨(fun e => -c e), by simpa using hc, ?_⟩
  intro x
  simpa [neg_smul, sub_eq_add_neg, add_comm] using neg_mem (hcf x)

theorem Good.add (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f + g) := by
  obtain ⟨c, hc, hcf⟩ := hf
  obtain ⟨d, hd, hdg⟩ := hg
  refine ⟨(fun e => c e + d e), fun e => ?_, ?_⟩
  · rw [pow_succ, mul_two]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hc e) (hd e))
  · intro x
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem (hcf x) (hdg x)

theorem Good.sub (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-! ## Slot assignments -/

section

variable {B : ℕ}

/-- Window slots assigning chunks to low and pad respectively. -/
private def slots (r : ℕ) (l p : Multiset (Fin B)) : Multiset (Letter B) :=
  Multiset.replicate r Letter.bit + (l.map Letter.low + p.map Letter.pad)

variable (r : ℕ) (l p : Multiset (Fin B)) (i : Fin B)

private theorem card_slots : (slots r l p).card = r + (l.card + p.card) := by
  simp [slots]

private theorem slots_scaled : ((slots r l p).map Letter.scaled).sum = l.card + p.card := by
  simp [slots, Function.comp_def, Multiset.map_const']

private theorem slots_cost : ((slots r l p).map Letter.cost).sum = l.card := by
  simp [slots, Function.comp_def, Multiset.map_const']

private theorem count_le_slots : l.count i ≤ (slots r l p).count (.low i) := by
  have hinj : Function.Injective (@Letter.low B) := fun _ _ => Letter.low.inj
  rw [slots, Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ hinj]
  exact (Nat.le_add_right ..).trans (Nat.le_add_left ..)

private theorem slots_bit : slots (r + 1) l p = .bit ::ₘ slots r l p := by
  simp [slots, Multiset.replicate_succ]

private theorem slots_low : slots r (i ::ₘ l) p = .low i ::ₘ slots r l p := by
  simp [slots]

private theorem slots_pad : slots r l (i ::ₘ p) = .pad i ::ₘ slots r l p := by
  simp [slots]

end

variable (q)

/-- Assign `2*m` slots to every chunk. -/
private def batch : Multiset (Fin q.B) := (2 * q.m) • Finset.univ.val

omit [Fintype C] [DecidableEq C] in
private theorem card_batch : q.batch.card = q.d := by
  simp [batch, d, Multiset.card_nsmul]

omit [Fintype C] [DecidableEq C] in
private theorem count_batch (i : Fin q.B) : q.batch.count i = 2 * q.m := by
  simp [batch, Multiset.count_nsmul, Multiset.count_eq_of_nodup (Finset.nodup _)]

/-- Optional extra bit. -/
def tailBit (extra : Bool) : q.Family :=
  fun x => if extra then x.T .bit else 1

/-- The basic expression with a window coefficient. -/
private def block (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) : q.Family :=
  fun x =>
    coeff s (window q.t q.a q.b x.T) *
    coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) *
    q.tailBit extra x

private theorem block_bit (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) (i : Fin q.B) :
    q.block (.bit ::ₘ s) j extra =
      q.block (.low i ::ₘ s) j extra - q.block (.pad i ::ₘ s) j extra := by
  funext x
  obtain ⟨_, h⟩ := window_multilinear q.t q.a q.b x.comm s
  rw [Pi.sub_apply, block, block, block, h, h, h, ← sub_mul, ← sub_mul,
    ← map_sub, x.data.low_sub_pad]

private theorem block_assigned (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (l p : Multiset (Fin q.B)) (h : l + p = q.batch) :
    q.Good 0 (q.block (slots r l p) j extra) := by
  have hcard : l.card + p.card = q.d := by rw [← Multiset.card_add, h, card_batch]
  by_cases hp : q.m ≤ p.card
  · -- Correction case. We can mark a pad, and low cost is at most d - m.
    obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp (q.hm.trans_le hp)
    obtain ⟨p, rfl⟩ := Multiset.exists_cons_of_mem hi
    apply good_of_term ⟨slots r l p, i, j, extra⟩
    · rw [Multiset.card_cons] at hp hcard
      constructor
      · rw [card_slots, Nat.add_assoc r, Nat.add_assoc l.card, hcard]
        exact hdeg
      · rw [slots_scaled, Nat.add_assoc]
        exact hcard
      · rw [slots_cost]
        change l.card ≤ q.d - q.m
        omega
    · intro x
      rw [block, slots_pad, Term.eval, insertWindow_eq q.t x.comm _ q.hab]
      rfl
  · -- Kept terms have many lows for every chunk, so have full credit.
    have hlow (i) : q.m ≤ (slots r l p).count (.low i) := by
      apply le_trans _ (count_le_slots ..)
      have he := count_batch q i
      rw [← h, Multiset.count_add] at he
      have := p.count_le_card i
      omega
    apply good_of_err
    intro x
    have hlo := full_credit x.data q.hab (hlow _)
    rw [card_slots, hcard] at hlo
    have hfast :
        coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ x.p.grade j 0 := by
      have hf := scored_fast q.t q.b (test_scored x.data) (Multiset.replicate j .bit)
      simpa [pathGrade] using hf
    have htail : q.tailBit extra x ∈ x.p.grade 1 0 := by
      rw [tailBit]
      split
      · exact x.data.letter_mem _
      · exact x.p.mono (Nat.zero_le _) le_rfl x.p.one_mem
    exact AddSubgroup.mem_sup_left
      (x.p.mono hdeg le_rfl (x.p.mul_mem (x.p.mul_mem hlo hfast) htail))

private theorem assign (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (todo l p : Multiset (Fin q.B)) (h : todo + (l + p) = q.batch) :
    q.Good todo.card (q.block (slots (r + todo.card) l p) j extra) := by
  induction todo using Multiset.induction_on generalizing l p with
  | empty =>
    rw [zero_add] at h
    rw [Multiset.card_zero, Nat.add_zero]
    exact block_assigned q r j extra hdeg l p h
  | cons i todo ih =>
    rw [Multiset.card_cons, ← Nat.add_assoc, slots_bit, block_bit q _ _ _ i,
      ← slots_low, ← slots_pad]
    rw [Multiset.cons_add] at h
    apply Good.sub <;> apply ih <;> simpa using h

private theorem block_high (i j : ℕ) (extra : Bool)
    (h : q.k ≤ i + j) (hdeg : i + j + 1 ≤ 2 * q.k) :
    q.Good q.d (q.block (Multiset.replicate i .bit) j extra) := by
  by_cases hi : q.d ≤ i
  · -- Enough window slots for all the assignments.
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simpa [slots, card_batch] using assign q r j extra hdeg q.batch 0 0 (by simp)
  · -- Too many slots above speed b, so this term vanishes.
    rw [q.k_eq] at h
    have hj : q.d < j := by omega
    apply good_of_err
    intro x
    have hz : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) = 0 := by
      have hs : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ slope .fast q.t q.b j := by
        simpa using onSide_fast q.t q.b x.T (Multiset.replicate j .bit)
      ext u v
      rw [Matrix.zero_apply]
      by_contra hne
      have hle : (j : ℝ) * q.b ≤ q.t u - q.t v :=
        allows_of_mem_slope hs (by omega) hne
      have hlt : q.t u - q.t v < (j : ℝ) * q.b :=
        (q.span u v).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le)
          (q.ha.le.trans q.hab))
      exact hlt.not_ge hle
    rw [block, hz, mul_zero, zero_mul]
    exact zero_mem _

/-! ## Representability of the fast coefficients -/

/-- Split slots in the identity `U_a = W * U_b` (`U` denotes `fast`).
Assign `i` to the window, `j` to `U_b`, with `n` more slots. -/
private theorem split_fast (extra : Bool) (i j n : ℕ)
    (h : q.k ≤ i + j + n) (hdeg : i + j + n < 2 * q.k) :
    q.Good (q.d + n) fun x =>
      coeff (Multiset.replicate n .bit)
        ((D .bit)^[i] (window q.t q.a q.b x.T) * (D .bit)^[j] (fast q.t q.b x.T)) *
      q.tailBit extra x := by
  induction n generalizing i j with
  | zero =>
    simp only [Multiset.replicate_zero, coeff_mul_empty, coeff_empty_iterate_D]
    exact block_high q i j extra h hdeg
  | succ n ih =>
    apply ((ih (i + 1) j (by omega) (by omega)).add (ih i (j + 1) (by omega) (by omega))).congr
    intro x
    rw [Multiset.replicate_succ, ← coeff_D, D_mul, map_add, add_mul, Pi.add_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Fast coefficients of relevant degrees can be represented by the correction terms,
with or without a trailing bit. -/
theorem good_fast (extra : Bool) (n : ℕ) (h : q.k ≤ n) (hdeg : n < 2 * q.k) :
    q.Good (3 * q.k) fun x =>
      coeff (Multiset.replicate n .bit) (fast q.t q.a x.T) * q.tailBit extra x := by
  have hcost : q.d + n ≤ 3 * q.k := by have := q.k_eq; omega
  simpa [window_mul_fast] using (split_fast q extra 0 0 n (by omega) (by omega)).mono hcost

end Problem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
