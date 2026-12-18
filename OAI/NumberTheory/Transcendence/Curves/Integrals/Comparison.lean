module

public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Cast.Basic
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Basic
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsCore
public import OAI.NumberTheory.Transcendence.Curves.AlgebraDefs
public import OAI.NumberTheory.Transcendence.Curves.Paths.Matrices
public import OAI.NumberTheory.Transcendence.Curves.Paths.BasisSpec
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

section
-- merged from OAI.NumberTheory.Transcendence.Curves.Integrals.Holonomy

section
-- merged from OAI.NumberTheory.Transcendence.Curves.Integrals.Shuffle

/-!
# Word shuffles

Two words shuffle to a list of words (retaining multiplicities). A functional
respects shuffles if its value on these lists, extended by summation, is the
product of its values. Used for iterated integrals and multiple zeta values.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β M N R : Type*}

/-- Inner recursion for `shuffles`. -/
def shufflesStep (a : α) (u : List α) (tail : List α → List (List α)) :
    List α → List (List α)
  | [] => [a :: u]
  | b :: v => (tail (b :: v)).map (a :: ·) ++ (shufflesStep a u tail v).map (b :: ·)

/-- All shuffles of two lists, retaining multiplicities. -/
def shuffles : List α → List α → List (List α)
  | [] => fun v => [v]
  | a :: u => shufflesStep a u (shuffles u)

@[simp] theorem shuffles_nil_left (v : List α) : shuffles [] v = [v] := rfl

@[simp] theorem shuffles_nil_right (u : List α) : shuffles u [] = [u] := by cases u <;> rfl

theorem shuffles_cons_cons (a b : α) (u v : List α) : shuffles (a :: u) (b :: v) =
    ((shuffles u (b :: v)).map (a :: ·)) ++ ((shuffles (a :: u) v).map (b :: ·)) := rfl

variable {u v w : List α}

/-- Recursion on two words as for shuffles. -/
@[elab_as_elim]
theorem shuffles_induction {motive : List α → List β → Prop}
    (nil_left : ∀ v, motive [] v)
    (nil_right : ∀ u, motive u [])
    (cons : ∀ a u b v, motive u (b :: v) → motive (a :: u) v → motive (a :: u) (b :: v))
    (u v) : motive u v := by
  induction u generalizing v with
  | nil => exact nil_left _
  | cons a u hu =>
    induction v with
    | nil => exact nil_right _
    | cons b v hv => exact cons _ _ _ _ (hu _) hv

theorem shuffles_map (f : α → β) (u v : List α) :
    shuffles (u.map f) (v.map f) = (shuffles u v).map (List.map f) := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    simp only [List.map_cons] at h h' ⊢
    rw [shuffles_cons_cons, shuffles_cons_cons, h, h']
    simp [Function.comp_def]

theorem perm_of_mem_shuffles (h : w ∈ shuffles u v) : w.Perm (u ++ v) := by
  induction u, v using shuffles_induction generalizing w with
  | nil_left => simp_all
  | nil_right => simp_all
  | cons a u b v hu hv =>
    simp only [shuffles_cons_cons, List.mem_append, List.mem_map] at h
    rcases h with ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩
    · exact List.Perm.cons a (hu h)
    · exact (List.Perm.cons b (hv h)).trans List.perm_middle.symm

theorem length_shuffles (u v : List α) :
    (shuffles u v).length = (u.length + v.length).choose u.length := by
  induction u, v using shuffles_induction with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v h h' =>
    rw [shuffles_cons_cons, List.length_append, List.length_map, List.length_map, h, h']
    simp only [List.length_cons]
    rw [show u.length + (v.length + 1) = u.length + 1 + v.length by omega]
    exact (Nat.choose_succ_succ _ _).symm

theorem shuffles_replicate (a : α) (m n : ℕ) :
    shuffles (List.replicate m a) (List.replicate n a) =
    List.replicate ((m + n).choose m) (List.replicate (m + n) a) := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [length_shuffles], ?_⟩
  intro w hw
  have h := perm_of_mem_shuffles hw
  rw [← List.replicate_add] at h
  rw [List.eq_replicate_iff]
  simp [h.length_eq, h.mem_iff]

/-! ## Shuffle sums -/

section
variable [AddMonoid M] {f g : List α → M}

/-- Sum a function over shuffles. -/
def shuffleSum (f : List α → M) (u v : List α) : M :=
  ((shuffles u v).map f).sum

@[simp] theorem shuffleSum_nil_left (f : List α → M) (v : List α) :
    shuffleSum f [] v = f v := by simp [shuffleSum]

@[simp] theorem shuffleSum_nil_right (f : List α → M) (u : List α) :
    shuffleSum f u [] = f u := by simp [shuffleSum]

theorem shuffleSum_cons_cons (f : List α → M) (a b : α) (u v : List α) :
    shuffleSum f (a :: u) (b :: v) =
    shuffleSum (fun w => f (a :: w)) u (b :: v) +
    shuffleSum (fun w => f (b :: w)) (a :: u) v := by
  simp [shuffleSum, shuffles_cons_cons, Function.comp_def]

theorem shuffleSum_map (f : List β → M) (g : α → β) (u v : List α) :
    shuffleSum f (u.map g) (v.map g) = shuffleSum (fun w => f (w.map g)) u v := by
  simp [shuffleSum, shuffles_map, Function.comp_def]

@[simp] theorem shuffleSum_zero (u v : List α) : shuffleSum (fun _ => (0 : M)) u v = 0 :=
  List.sum_map_zero

theorem shuffleSum_replicate (f : List α → M) (a : α) (m n : ℕ) :
    shuffleSum f (List.replicate m a) (List.replicate n a) =
      (m + n).choose m • f (List.replicate (m + n) a) := by
  simp [shuffleSum, shuffles_replicate]

end

variable [Semiring R]

/-- A function respects shuffle products. -/
structure IsShuffle (f : List α → R) : Prop where
  nil : f [] = 1
  shuffle (u v : List α) : shuffleSum f u v = f u * f v

theorem IsShuffle.pull {f : List β → R} (hf : IsShuffle f) (g : α → β) :
    IsShuffle (fun w => f (w.map g)) where
  nil := hf.nil
  shuffle u v := by rw [← shuffleSum_map, hf.shuffle]

theorem IsShuffle.factorial_mul_replicate {f : List α → R} (hf : IsShuffle f) (a : α) (n : ℕ) :
    n.factorial * f (List.replicate n a) = f [a] ^ n := by
  induction n with
  | zero => simp [hf.nil]
  | succ n ih =>
    have h := hf.shuffle (List.replicate n a) (List.replicate 1 a)
    rw [shuffleSum_replicate, nsmul_eq_mul, Nat.choose_succ_self_right, List.replicate_one] at h
    rw [pow_succ, ← ih, Nat.factorial_succ, Nat.mul_comm, Nat.cast_mul, mul_assoc, h, mul_assoc]

end OAI.NumberTheory.Transcendence.Curves
end

end

/-!
# Iterated-integral holonomy

Using the differential equation we prove shuffle and concatenation formulas.
We also show how to reduce integrals to those in forms from a de Rham basis.
-/

@[expose] public section
noncomputable section

open Set Topology Filter

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic

variable {C α : Type*} [TopologicalSpace C] [Plots C] {x y z : C}

/-- Packaged iterated integrals for an alphabet of one-forms. -/
def holonomy (b : Bound) (ω : α → OneForm C) (γ : πpath x y) : Series ℂ α b :=
  .of (fun l => iteratedIntegral γ (l.map ω))

theorem holonomy_apply {b : Bound} (ω : α → OneForm C) (γ : πpath x y) {l : List α}
    (hl : b.Allows l.length) :
    holonomy b ω γ l = iteratedIntegral γ (l.map ω) :=
  Series.of_apply _ hl

variable [IsAnalyticCurve C]

/-! ## Shuffle -/

private theorem iteratedDeriv_multi (γ : πpath x y)
    (ω : OneForm C) (l : List (List (OneForm C))) :
    HasPathDerivAt
      (fun _ δ => (l.map fun w => iteratedIntegral δ (ω :: w)).sum) γ
      (fun p z => ω.eval p z * (l.map (iteratedIntegral γ)).sum) := by
  induction l with
  | nil => simp; exact .const ..
  | cons w l ih =>
    simpa only [List.map_cons, List.sum_cons, mul_add] using (iteratedIntegral_deriv_cons γ ω w).add ih

theorem iteratedIntegral_shuffle (γ : πpath x y) :
    IsShuffle (iteratedIntegral γ) := by
  refine ⟨iteratedIntegral_nil γ, ?_⟩
  intro u v
  induction u, v using shuffles_induction generalizing y with
  | nil_left => simp
  | nil_right => simp
  | cons a u b v ih₁ ih₂ =>
    rw [shuffleSum_cons_cons]
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, (iteratedIntegral_deriv_cons ..).mul (iteratedIntegral_deriv_cons ..)⟩
    refine ((iteratedDeriv_multi ..).add (iteratedDeriv_multi ..)).congr ?_
    intro p t _ _
    have h₁ := ih₁ γ
    have h₂ := ih₂ γ
    unfold shuffleSum at h₁ h₂
    rw [h₁, h₂]
    ring

theorem holonomy_shuffle (ω : α → OneForm C) (γ : πpath x y) :
    IsShuffle (holonomy .top ω γ) := by
  rw [show ⇑(holonomy .top ω γ) = fun w => iteratedIntegral γ (w.map ω) from
    funext (fun _ => holonomy_apply _ _ trivial)]
  exact (iteratedIntegral_shuffle γ).pull _

@[simp] theorem holonomy_nil (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    holonomy b ω γ [] = 1 := by simp [holonomy_apply]

@[simp] theorem aug_holonomy (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    Series.aug (holonomy b ω γ) = 1 :=
  holonomy_nil ..

@[simp] theorem holonomy_refl (b : Bound) (ω : α → OneForm C) (x : C) :
    holonomy b ω (.refl x) = 1 := by
  ext l hl
  rw [holonomy_apply _ _ hl]
  cases l <;> simp

variable {b : Bound} (ω : α → OneForm C)

theorem holonomy_deriv_cons (γ : πpath x y)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => holonomy b ω δ (a :: l)) γ
      (fun p z => (ω a).eval p z * holonomy b ω γ l) := by
  simp_rw [holonomy_apply _ _ hl,
    holonomy_apply _ _ (hl.mono (Nat.le_succ l.length))]
  exact iteratedIntegral_deriv_cons ..

/-! ## Concatenation -/

theorem holonomy_mul_deriv_cons (γ : πpath x y) (R : Series ℂ α b)
    (a : α) (l : List α) (hl : b.Allows (a :: l).length) :
    HasPathDerivAt (fun _ δ => (holonomy b ω δ * R) (a :: l)) γ
      (fun p z => (ω a).eval p z * (holonomy b ω γ * R) l) := by
  simp only [Series.mul_apply _ _ hl, Series.mul_apply _ _ (hl.mono (Nat.le_succ l.length)),
    Series.sum_splits_cons, holonomy_nil, one_mul, Finset.mul_sum, ← mul_assoc]
  refine ((HasPathDerivAt.const γ _).add (HasPathDerivAt.sum
    (ω := fun i p z => ((ω a).eval p z * holonomy b ω γ i.1) * R i.2) ?_)).congr ?_
  · intro i hi
    refine (holonomy_deriv_cons ω γ a i.1 ?_).mul_const _
    have := Series.split_lengths hi
    exact hl.mono (by simp only [List.length_cons]; omega)
  · intro _ _ _ _
    rw [zero_add]

/-- Uniqueness for the holonomy differential equation, with arbitrary initial value. -/
theorem holonomy_unique
    (F : PathFn x (Series ℂ α b))
    (hnil : ∀ ⦃y⦄ (γ : πpath x y), F γ [] = F (.refl x) [])
    (h : ∀ ⦃y⦄ (γ : πpath x y) a l, b.Allows (a :: l).length →
      HasPathDerivAt (fun _ δ => F δ (a :: l)) γ (fun p z => (ω a).eval p z * F γ l))
    (γ : πpath x y) :
    F γ = holonomy b ω γ * F (.refl x) := by
  ext l hl
  induction l generalizing y with
  | nil => simpa using hnil γ
  | cons a l ih =>
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      exact ⟨_, h γ a l hl, (holonomy_mul_deriv_cons ω γ _ a l hl).congr
        (fun _ _ _ _ => by rw [ih γ (hl.mono (Nat.le_succ l.length))])⟩

theorem holonomy_trans (b : Bound) (ω : α → OneForm C)
    (γ : πpath x y) (δ : πpath y z) :
    holonomy b ω (γ.trans δ) = holonomy b ω δ * holonomy b ω γ := by
  simpa using holonomy_unique ω (fun _ p => holonomy b ω (γ.trans p))
    (fun _ _ => by simp) (fun _ _ _ _ hl => (holonomy_deriv_cons ω _ _ _ hl).along) δ

theorem holonomy_isUnit (b : Bound) (ω : α → OneForm C) (γ : πpath x y) :
    IsUnit (holonomy b ω γ) := by
  exact ⟨⟨holonomy b ω γ, holonomy b ω γ.symm, by rw [← holonomy_trans]; simp,
    by rw [← holonomy_trans]; simp⟩, rfl⟩

theorem holonomy_map {D : Type*} [TopologicalSpace D] [Plots D] [IsAnalyticCurve D]
    (b : Bound) (ω : α → OneForm D)
    (γ : πpath x y) (f : C(C, D)) (hf : ∀ x, HolAt f x) :
    holonomy b ω (γ.map f) = holonomy b (fun i => OneForm.pull f hf (ω i)) γ := by
  ext _ hl
  rw [holonomy_apply _ _ hl, iteratedIntegral_map _ _ hf,
    List.map_map, holonomy_apply _ _ hl]
  rfl

/-! ## Integration by parts -/

open OneForm (d mul)

section

variable (f : C → ℂ) (hf : ∀ x, HolAt f x) (τ η : OneForm C)

theorem parts_head (γ : πpath x y) (l) :
    iteratedIntegral γ (d f hf :: η :: l) =
      f y * iteratedIntegral γ (η :: l) - iteratedIntegral γ (mul f hf η :: l) := by
  revert y
  apply PathFn.unique_all
  · simp
  · intro y γ
    refine ⟨_, iteratedIntegral_deriv_cons ..,
      (((pathDeriv_of_hol f hf _).mul (iteratedIntegral_deriv_cons ..)).sub
        (iteratedIntegral_deriv_cons ..)).congr ?_⟩
    intro p t e _
    rw [OneForm.mul_eval, e, mul_assoc]
    ring

theorem parts_tail (γ : πpath x y) (u) :
    iteratedIntegral γ (u ++ [τ, d f hf]) =
      iteratedIntegral γ (u ++ [mul f hf τ]) - f x * iteratedIntegral γ (u ++ [τ]) := by
  induction u generalizing y with
  | nil =>
    simp only [List.nil_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((single_deriv ..).sub ((single_deriv ..).const_mul _)).congr ?_⟩
      intro p t e _
      rw [OneForm.mul_eval, e, single_d]
      ring
  | cons a u ih =>
    simp only [List.cons_append]
    revert y
    apply PathFn.unique_all
    · simp
    · intro y γ
      refine ⟨_, iteratedIntegral_deriv_cons ..,
        ((iteratedIntegral_deriv_cons ..).sub ((iteratedIntegral_deriv_cons ..).const_mul _)).congr ?_⟩
      intro p t _ _
      rw [ih]
      ring

theorem parts_inner (γ : πpath x y) (u l) :
    iteratedIntegral γ (u ++ τ :: d f hf :: η :: l) =
      iteratedIntegral γ (u ++ mul f hf τ :: η :: l) -
        iteratedIntegral γ (u ++ τ :: mul f hf η :: l) := by
  induction u generalizing y with
  | nil | cons a u ih =>
    simp only [List.nil_append, List.cons_append]
    refine PathFn.unique_all (by simp) (fun y γ => ⟨_, iteratedIntegral_deriv_cons ..,
      ((iteratedIntegral_deriv_cons ..).sub (iteratedIntegral_deriv_cons ..)).congr
        fun p t e _ => ?_⟩) γ
    grind [OneForm.mul_eval, parts_head]

end
end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic KaehlerDifferential

/-! ## Reduction to a de Rham spanning set -/

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  {α : Type*} {ω : α → Ω[A⁄k]}

@[elab_as_elim]
theorem spanning_diff_induction
    (h : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    {motive : Ω[A⁄k] → Prop} (letter : ∀ a, motive (ω a)) (exactForm : ∀ a, motive (D k A a))
    (add : ∀ a b, motive a → motive b → motive (a + b))
    (smul : ∀ (c : k) a, motive a → motive (c • a))
    (η : Ω[A⁄k]) : motive η := by
  have choose (z : HdR k A) : ∃ a, classOf k A a = z ∧ motive a := by
    have hz : z ∈ Submodule.span k (Set.range (fun a => classOf k A (ω a))) := h.symm ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨a, rfl⟩ := e
      exact ⟨ω a, rfl, letter _⟩
    | zero => exact ⟨0, map_zero _, by simpa using exactForm 0⟩
    | add _ _ _ _ i j =>
      obtain ⟨a, rfl, ha⟩ := i; obtain ⟨b, rfl, hb⟩ := j
      exact ⟨_, map_add _ _ _, add _ _ ha hb⟩
    | smul c _ _ i =>
      obtain ⟨a, rfl, ha⟩ := i
      exact ⟨_, map_smul _ _ _, smul _ _ ha⟩
  obtain ⟨a, e, ha⟩ := choose (classOf k A η)
  obtain ⟨b, hb⟩ := (Submodule.Quotient.eq (LinearMap.range (D k A).toLinearMap)).mp e.symm
  change D k A b = η - a at hb
  simpa only [hb, sub_add_cancel] using add _ _ (exactForm b) ha

section
variable {ι : k →+* ℂ} [IsAnalyticCurve (Sol ι A)] {x y : Sol ι A}

/-- Iterated integrals of regular forms at fixed endpoints, retaining only
the path as argument. -/
def regularPathFn (x y : Sol ι A) (w : List Ω[A⁄k]) : πpath x y → ℂ :=
  fun γ => iteratedIntegral γ (w.map (oneForm ι))

private theorem shorter_exact
    (M : AddSubgroup (πpath x y → ℂ))
    (hx : ∀ a, ∀ z ∈ M, (x a : ℂ) • z ∈ M)
    (hy : ∀ a, ∀ z ∈ M, (y a : ℂ) • z ∈ M)
    (u v : List Ω[A⁄k])
    (h : ∀ w : List Ω[A⁄k], w.length ≤ u.length + v.length → regularPathFn x y w ∈ M)
    (a : A) :
    regularPathFn x y (u ++ D k A a :: v) ∈ M := by
  rcases u.eq_nil_or_concat with rfl | ⟨u, b, rfl⟩
  · cases v with
    | nil =>
      have := h [] (by simp)
      convert M.sub_mem (hy a _ this) (hx a _ this) using 1
      funext γ
      simp [regularPathFn, oneForm_D, single_d]
    | cons c v =>
      convert M.sub_mem (hy a _ (h (c :: v) (by simp))) (h (a • c :: v) (by simp)) using 1
      funext γ
      simp [regularPathFn, oneForm_D, oneForm_smul, parts_head]
  · cases v with
    | nil =>
      convert M.sub_mem (h (u ++ [a • b]) (by simp)) (hx a _ (h (u ++ [b]) (by simp))) using 1
      funext γ
      simp [List.concat_eq_append, regularPathFn, oneForm_D, oneForm_smul, parts_tail]
    | cons c v =>
      convert M.sub_mem (h (u ++ a • b :: c :: v) (by simp; omega))
        (h (u ++ b :: a • c :: v) (by simp; omega)) using 1
      funext γ
      simp [List.concat_eq_append, regularPathFn, oneForm_D, oneForm_smul, parts_inner]

theorem regularPathFn_mem
    (M : AddSubgroup (πpath x y → ℂ))
    (hx : ∀ a, ∀ z ∈ M, (x a : ℂ) • z ∈ M)
    (hy : ∀ a, ∀ z ∈ M, (y a : ℂ) • z ∈ M)
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ)
    (h : ∀ w : List α, w.length ≤ n → regularPathFn x y (w.map ω) ∈ M)
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) :
    regularPathFn x y l ∈ M := by
  induction n generalizing l with
  | zero =>
    obtain rfl : l = [] := by simpa using hl
    exact h [] hl
  | succ n ih =>
    suffices hs : ∀ w : List α, w.length + l.length ≤ n+1 →
        regularPathFn x y (w.map ω ++ l) ∈ M from hs [] (by simpa)
    clear hl
    induction l with
    | nil => intro w hw; simpa using h w hw
    | cons η v ihv =>
      intro w hw
      rw [List.length_cons] at hw
      induction η using spanning_diff_induction hω with
      | letter a => simpa using ihv (w ++ [a]) (by simp; omega)
      | exactForm a =>
        refine shorter_exact M hx hy _ _ (fun w' h' => ih
          (fun z hz => h z (Nat.le_succ_of_le hz)) w' ?_) a
        rw [List.length_map] at h'
        omega
      | add a b ha hb =>
        convert M.add_mem ha hb using 1
        funext
        simp [regularPathFn, iteratedIntegral_add]
      | smul c a ha =>
        convert hx (algebraMap k A c) _ ha using 1
        funext
        simp [regularPathFn, iteratedIntegral_smul, map_smulₛₗ]

/-- Iterated integrals of regular forms reduce over the ground field
to those on de Rham generators, without increasing the length. -/
theorem iteratedIntegral_reduction
    (hx : ∀ a, x a ∈ Set.range ι) (hy : ∀ a, y a ∈ Set.range ι)
    (hω : Submodule.span k (Set.range (fun a => classOf k A (ω a))) = ⊤)
    (n : ℕ) [Fintype (Word α n)]
    (l : List Ω[A⁄k]) (hl : l.length ≤ n) :
    ∃ c : Word α n → k, ∀ γ : πpath x y,
      iteratedIntegral γ (l.map (oneForm ι)) =
        ∑ w, ι (c w) * holonomy (.fin n) (fun a => oneForm ι (ω a)) γ w := by
  let H := holonomy (x := x) (y := y) (.fin n) (fun a => oneForm ι (ω a))
  let := ι.toAlgebra
  let g : (Word α n → k) →ₗ[k] (πpath x y → ℂ) :=
    { toFun := fun c γ => ∑ w, c w • H γ w
      map_add' := fun _ _ => by funext; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by funext; simp [Finset.smul_sum, mul_smul] }
  let M := (LinearMap.range g).toAddSubgroup
  have S (c : ℂ) (hc : c ∈ Set.range ι) : ∀ z ∈ M, c • z ∈ M := by
    obtain ⟨c, rfl⟩ := hc
    exact fun z hz => (LinearMap.range g).smul_mem c hz
  have : regularPathFn x y l ∈ M := by
    refine regularPathFn_mem M (fun a => S _ (hx a)) (fun a => S _ (hy a)) hω n ?_ l hl
    intro w hw
    classical
    refine ⟨fun v => if v = ⟨w, hw⟩ then 1 else 0, ?_⟩
    funext
    simp [g, ite_smul, H, holonomy_apply, regularPathFn, Function.comp_def]
  obtain ⟨c, h⟩ := this
  exact ⟨c, fun γ => congrFun h.symm γ⟩

end
end OAI.NumberTheory.Transcendence.Curves
end
end

end

/-!
# Iterated path comparison

The comparison is by actual iterated integrals of regular forms, reverse timeline
convention, from Magnus coordinates (Word) given by a free path basis. Intrinsic
identification of source with truncated path module: see `Paths.Quotient`.

Whenever the forms give a de Rham basis, this comparison is bijective. In fact it
is triangular with leading blocks the tensor powers of first comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Analytic Matrix Module Series

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {α : Type*}

/-- Forms giving a de Rham basis. -/
structure IsFormBasis (ω : α → Ω[A⁄k]) : Prop where
  independent : LinearIndependent k (fun i => classOf k A (ω i))
  span : Submodule.span k (Set.range (fun i => classOf k A (ω i))) = ⊤

namespace IsFormBasis

variable {ω : α → Ω[A⁄k]}

def basis (h : IsFormBasis ω) : Basis α k (HdR k A) :=
  Basis.mk h.independent (ge_of_eq h.span)

@[simp] theorem basis_apply (h : IsFormBasis ω) (i) : h.basis i = classOf k A (ω i) := by
  simp [basis]

theorem of_basis (b : Basis α k (HdR k A)) (h : ∀ i, b i = classOf k A (ω i)) : IsFormBasis ω :=
  ⟨by simpa only [funext h] using b.linearIndependent,
    by simpa only [funext h] using b.span_eq⟩

theorem exists_of_basis (b : Basis α k (HdR k A)) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  choose ω h using fun i => classOf_surjective k A (b i)
  exact ⟨ω, of_basis b (fun i => (h i).symm)⟩

theorem baseChange {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (h : IsFormBasis ω) (f : A →ₐ[k] B) (hf : IsBaseChange K (HdR.mapTo K f)) :
    IsFormBasis (fun i => omegaMapTo K f (ω i)) :=
  of_basis ((h.basis.baseChange K).map hf.equiv) (by intro; simp; rfl)

theorem tensor (K : Type) [Field K] [Algebra k K] (h : IsFormBasis ω) :
    IsFormBasis (fun i => omegaMapTo K (Algebra.TensorProduct.includeRight : A →ₐ[k] TensorProduct k K A) (ω i)) :=
  h.baseChange _ (HdR.isBaseChange_tensor ..)

end IsFormBasis

namespace PathBasis

theorem pathConnected {C : Type*} [TopologicalSpace C] [Nonempty C] (b : PathBasis C α) :
    PathConnectedSpace C :=
  ⟨inferInstance, b.joined⟩

theorem connectedOfPt {C : Type*} [TopologicalSpace C] (b : PathBasis C α)
    (x : C) : ConnectedSpace C := by
  have : Nonempty C := ⟨x⟩
  have := b.pathConnected
  infer_instance

theorem exists_isFormBasis [Perfect] [SmoothCurve k A] {ι : k →+* ℂ}
    [Finite α] [Nonempty (Sol ι A)] (b : PathBasis (Sol ι A) α) :
    ∃ ω : α → Ω[A⁄k], IsFormBasis ω := by
  have := b.pathConnected
  let c := Free.chooseBasis k (HdR k A)
  obtain ⟨e⟩ := b.indices_equiv c
  exact IsFormBasis.exists_of_basis (c.reindex e.symm)

end PathBasis
end

section

variable {C α β : Type*} [TopologicalSpace C] [Plots C] {x y : C}

/-- The holonomy path series (needs analytic curve). -/
def holonomySeries [IsAnalyticCurve C] (n : ℕ) (ω : α → OneForm C) :
    PathSeries C ℂ α n where
  app := holonomy (.fin n) ω
  aug_app := aug_holonomy _ _
  app_trans := holonomy_trans _ _

namespace PathBasis

variable [IsAnalyticCurve C] [Finite β] (b : PathBasis C β) (n : ℕ)

/-- Comparison from Betti to de Rham in coordinates.
An abbreviation of `lift`; use its API. -/
abbrev comparison (ω : α → OneForm C) (x y : C) :
    TWords ℂ β n →ₗ[ℂ] TWords ℂ α n :=
  b.lift (holonomySeries n ω) x y

variable (ω : α → OneForm C)

@[simp] theorem comparison_betti (γ : πpath x y) :
    b.comparison n ω x y (b.betti ℂ n γ) = holonomy (.fin n) ω γ :=
  b.lift_betti _ _

end PathBasis
end

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {α β : Type*} {x y : Sol ι A}

/-- Regular holonomy. -/
abbrev regularHolonomy (ω : α → Ω[A⁄k]) (b : Bound) (γ : πpath x y) :
    Series ℂ α b :=
  holonomy b (oneForm ι ∘ ω) γ

theorem regularHolonomy_apply {b : Bound} (ω : α → Ω[A⁄k]) (γ : πpath x y)
    {l} (hl : b.Allows l.length) :
    regularHolonomy ω b γ l = regularWord γ (l.map ω) := by
  rw [regularWord, List.map_map, regularHolonomy, holonomy_apply _ _ hl]

theorem regularHolonomy_coeff (ω : α → Ω[A⁄k]) (n : ℕ)
    (γ : πpath x y) (w : Word α n) :
    (regularHolonomy ω (.fin n) γ).coeff w = regularWord γ (w.val.map ω) := by
  rw [Series.coeff_eq, regularHolonomy_apply _ _ w.2]

namespace PathBasis

/-- The first period matrix. -/
def firstPeriod (b : PathBasis (Sol ι A) β) (ω : α → Ω[A⁄k])
    (x : Sol ι A) : Matrix α β ℂ :=
  Matrix.of (fun i j => regularWord (b.gen x j) [ω i])

section

variable (b : PathBasis (Sol ι A) β) [IsAnalyticCurve (Sol ι A)]

theorem firstMatrix_eq (ω : α → Ω[A⁄k]) (n : ℕ) (hn : 1 ≤ n) (x : Sol ι A) :
    b.firstMatrix (holonomySeries n (oneForm ι ∘ ω)) x = b.firstPeriod ω x := by
  ext
  exact regularHolonomy_apply _ _ (l := [_]) hn

end

section

variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) β) {ω : α → Ω[A⁄k]}

theorem bijective_firstPeriod [Fintype β] [Finite α]
    (h : IsFormBasis ω) (x : Sol ι A) :
    Function.Bijective (b.firstPeriod ω x).mulVec := by
  classical
  let := ι.toAlgebra
  let := Fintype.ofFinite α
  have := b.connectedOfPt x
  obtain ⟨e, he⟩ := Perfect.equiv_exists x
  let a := (h.basis.baseChange ℂ).map (e.trans (b.equivLoopChar x))
  let d := Pi.basisFun ℂ β
  have : b.firstPeriod ω x = (d.toMatrix a)ᵀ := by
    ext i j
    rw [transpose_apply, Basis.toMatrix_apply]
    simp only [d, Pi.basisFun_repr, a, Basis.map_apply, Basis.baseChange_apply,
      IsFormBasis.basis_apply, LinearEquiv.trans_apply, equivLoopChar_apply, he]
    rfl
  rw [this]
  refine Function.bijective_iff_has_inverse.mpr ⟨(a.toMatrix d)ᵀ.mulVec, ?_, ?_⟩ <;>
    intro <;> rw [mulVec_mulVec, ← transpose_mul, Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self,
      transpose_one, one_mulVec]

theorem bijective_comparison [IsAnalyticCurve (Sol ι A)] [Finite β] [Finite α]
    (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) :
    Function.Bijective (b.comparison n (oneForm ι ∘ ω) x y) := by
  let := Fintype.ofFinite β
  refine b.bijective_lift _ _ _ (fun hn => ?_)
  rw [firstMatrix_eq _ _ _ hn]
  exact b.bijective_firstPeriod h x

end

variable [Finite α] [DecidableEq α]

open Classical in
/-- Path comparison in word coordinates: the GL taking every Betti path to its
regular holonomy. Use for de Rham bases on smooth curves; guarded to return 1
if no such GL exists. -/
def compGL (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) : GL (Word α n) ℂ :=
  if h : ∃ P : GL (Word α n) ℂ, ∀ γ : πpath x y,
      P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff then
    h.choose
  else 1

theorem compGL_of_spec (b : PathBasis (Sol ι A) α) (ω : α → Ω[A⁄k]) (n : ℕ)
    (x y : Sol ι A) (P : GL (Word α n) ℂ)
    (h : ∀ γ : πpath x y, P.val *ᵥ (b.betti ℂ n γ).coeff = (regularHolonomy ω (.fin n) γ).coeff) :
    b.compGL ω n x y = P := by
  unfold compGL
  split
  next he => exact Units.ext (b.matrix_ext x y (fun γ => (he.choose_spec γ).trans (h γ).symm))
  next he => exact (he ⟨P, h⟩).elim

variable [SmoothCurve k A] [Perfect] (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]}

theorem compGL_val [IsAnalyticCurve (Sol ι A)] (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A) :
    (b.compGL ω n x y).val = Series.toMatrix (b.comparison n (oneForm ι ∘ ω) x y) := by
  obtain ⟨P, hP⟩ := (Series.isUnit_toMatrix _).mpr (b.bijective_comparison h n x y)
  rw [b.compGL_of_spec _ _ _ _ P, hP]
  intro γ
  rw [hP, Series.toMatrix_mulVec, comparison_betti]

attribute [local instance] analyticCurve

variable [CurveTopo]

theorem compGL_betti (h : IsFormBasis ω) (n : ℕ) (γ : πpath x y) :
    (b.compGL ω n x y).val *ᵥ (b.betti ℂ n γ).coeff =
      (regularHolonomy ω (.fin n) γ).coeff := by
  rw [b.compGL_val h, Series.toMatrix_mulVec, comparison_betti]

theorem compGL_transport (b' : PathBasis (Sol ι A) α) (h : IsFormBasis ω)
    (n : ℕ) (a : Sol ι A) (γ : πpath x y) :
    (b'.compGL ω n a y).val * (b.transportGL ℂ n b' a γ).val =
      leftMatrix (regularHolonomy ω (.fin n) γ) * (b.compGL ω n a x).val := by
  rw [b'.compGL_val h, b.compGL_val h]
  exact b.toMatrix_lift_mul_transportGL ..

theorem compGL_triangular (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (hlt : v.val.length < w.val.length) :
    b.compGL ω n x y v w = 0 := by
  rw [b.compGL_val h]
  exact b.toMatrix_lift_triangular _ _ _ _ _ hlt

theorem compGL_leading (h : IsFormBasis ω) (n : ℕ) (x y : Sol ι A)
    (v w : Word α n) (he : v.val.length = w.val.length) :
    b.compGL ω n x y v w = (List.zipWith (b.firstPeriod ω x) v.val w.val).prod := by
  rw [b.compGL_val h, comparison, b.toMatrix_lift_leading _ _ _ _ _ he]
  cases n with
  | zero =>
    have : v.val = [] := by
      have : v.val.length ≤ 0 := v.2
      simpa
    rw [this]
    rfl
  | succ n => rw [firstMatrix_eq _ _ _ (by omega)]

end PathBasis

namespace PathBasis

attribute [local instance] analyticCurve

section

variable [SmoothCurve k A] {B : Type} [CommRing B] [Algebra k B] [SmoothCurve k B]
  [Finite α] [Finite β] [DecidableEq α] [DecidableEq β] [CurveTopo] [Perfect]
  (b : PathBasis (Sol ι A) α) (c : PathBasis (Sol ι B) β)

/-- An algebraic map has pushforward matrix defined on the de Rham side
over the base field (including identity maps, for changing frames).
Endpoints must be rational. -/
theorem compGL_push {ω : α → Ω[A⁄k]} {η : β → Ω[B⁄k]}
    (hω : IsFormBasis ω) (hη : IsFormBasis η) (n : ℕ)
    (f : B →ₐ[k] A) (g : C(Sol ι A, Sol ι B)) (hg : ∀ p a, g p a = p (f a))
    (hx : ∀ a, x a ∈ Set.range ι) (hy : ∀ a, y a ∈ Set.range ι) :
    ∃ D : Matrix (Word β n) (Word α n) k,
      D.map ι * (b.compGL ω n x y).val =
        (c.compGL η n (g x) (g y)).val * Series.toMatrix (b.push ℂ n c g x y) := by
  choose D hD using (fun v : Word β n =>
    iteratedIntegral_reduction hx hy hω.span n ((v.val.map η).map (omegaMapTo k f))
      (by simp))
  refine ⟨Matrix.of D, b.matrix_ext x y (fun γ => ?_)⟩
  rw [← mulVec_mulVec, b.compGL_betti hω, ← mulVec_mulVec,
    Series.toMatrix_mulVec, push_betti, c.compGL_betti hη]
  funext v
  rw [regularHolonomy_coeff, regularWord.mapTo _ f g hg, regularWord, hD]
  simp only [mulVec, dotProduct, Series.coeff_eq]
  rfl

end

section

open Path.Homotopic.Quotient

variable {C D : Type*} [TopologicalSpace C] [TopologicalSpace D]
  (b : PathBasis D α) (e : C ≃ₜ D)

def viaHomeo (x y : C) : πpath x y ≃ πpath (e x) (e y) where
  toFun γ := γ.map (e : C(C, D))
  invFun γ := (γ.map (e.symm : C(D, C))).cast (by simp) (by simp)
  left_inv γ := cast_map_map_symm e.symm γ
  right_inv := by
    rintro ⟨γ⟩
    exact congrArg (fun p => Path.Homotopic.Quotient.mk p) (Path.ext <| funext fun t =>
      e.apply_symm_apply (γ t))

/-- Use a path basis through a homeomorphism. -/
def comapHomeo : PathBasis C α where
  equiv := (viaHomeo e _ _).trans b.equiv
  equiv_trans p q := by
    change b.equiv ((p.trans q).map e) = b.equiv (q.map e) * b.equiv (p.map e)
    simp

variable {x y : C}

theorem comapHomeo_equiv (γ : πpath x y) :
    (b.comapHomeo e).equiv γ = b.equiv (γ.map e) := rfl

theorem map_comapHomeo_gen (x : C) (i) :
    ((b.comapHomeo e).gen x i).map (e : C(C, D)) = b.gen (e x) i := by
  apply b.equiv.injective
  rw [← comapHomeo_equiv, equiv_gen]
  exact (b.equiv_gen _ _).symm

variable (R : Type*) [CommRing R]

theorem comapHomeo_push [Finite α] (n : ℕ) (x y : C) :
    (b.comapHomeo e).push R n b e x y = LinearMap.id :=
  (b.comapHomeo e).betti_ext x y (fun _ => push_betti ..)

end

theorem compGL_comapHomeo
    {K B : Type} [Field K] [CommRing B] [Algebra k K]
    [Algebra k B] [Algebra K B] [IsScalarTower k K B]
    [SmoothCurve k A] [SmoothCurve K B] {σ : K →+* ℂ}
    [Finite α] [DecidableEq α] [CurveTopo] [Perfect]
    (b : PathBasis (Sol ι A) α) {ω : α → Ω[A⁄k]} (h : IsFormBasis ω)
    (f : A →ₐ[k] B) (e : Sol σ B ≃ₜ Sol ι A)
    (he : ∀ p a, e p a = p (f a)) (n : ℕ) (x y : Sol σ B) :
    (b.comapHomeo e).compGL (fun i => omegaMapTo K f (ω i)) n x y =
      b.compGL ω n (e x) (e y) := by
  refine compGL_of_spec _ _ _ _ _ _ (fun γ => ?_)
  refine (b.compGL_betti h n (γ.map e)).trans ?_
  funext v
  rw [regularHolonomy_coeff, regularHolonomy_coeff,
    regularWord.mapTo _ f _ he, List.map_map]
  rfl

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
