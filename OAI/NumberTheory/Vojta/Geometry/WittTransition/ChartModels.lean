module

public import OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCriterion
public import OAI.NumberTheory.Vojta.Geometry.JetCounting.MonomialCosts
public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerCriterion
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Spreading the coefficient list

We plan to apply `ImplicitWittTransition` to rational coordinate changes, using the coefficient
field `Frac ((ZMod p)[x])`, with an appropriate finite set of cost generators. Here we
prepare those generators (including the entries for a Gaussian reduction). We need
uniformity of constants as p grows, so work first with fractions over the integers,
specializing all data at large p.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

section chart
variable (Z : MvPolynomial I ℤ) (N : I → MvPolynomial I ℤ)

@[expose] public def jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    Matrix I I R :=
  Matrix.of fun i j => (q ^ 2) * f (Z * pderiv j (N i) - N i * pderiv j Z)

public lemma det_jac {R : Type} [CommRing R] (f : MvPolynomial I ℤ →+* R) (q : R) :
    (jac Z N f q).det = q ^ (2 * Fintype.card I) * f (clearedJacobian Z N) := by
  rw [clearedJacobian, f.map_det, pow_mul, ← Matrix.det_smul]
  congr 1

/-- Small rational chart data at base f. -/
@[expose] public def GoodChart
    (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (f : MvPolynomial I ℤ →+* R) (G : Finset R) (b : ℝ) (l : ℕ) : Prop :=
  ∃ q : R, f Z * q = 1 ∧ q ∈ cost k G b ∧
    (∀ i, f (X i) ∈ cost k G b) ∧
    (∀ i, f (N i) * q ∈ cost k G b) ∧
    (∀ i j, jac Z N f q i j ∈ cost k G b) ∧
    (∃ B, jac Z N f q * B = 1 ∧ ∀ i j, B i j ∈ cost k G b) ∧
    ∃ ls : List (Matrix I I R), ls.length = l ∧ ls.prod = jac Z N f q ∧
      ∀ A ∈ ls, SmallMatrix k G b A

end chart

section clearing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R]

/-- All elements of bounded cost admit simultaneous clearing (from coefficient fractions
to polynomials) with linear degree loss. -/
@[expose] public def Clears (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ q : R, q ≠ 0 ∧ ∀ a ∈ cost k G t,
    ∃ P, u P = q * a ∧ (P.totalDegree : ℝ) ≤ d * t

omit [Fintype I] [DecidableEq I] in
open scoped Pointwise in
private lemma clears_of_gens [NoZeroDivisors R] (u : MvPolynomial I k →ₐ[k] R)
    (G : Finset R) (d : ℕ) (q : R) (hq : q ≠ 0)
    (h : ∀ a ∈ insert 1 (G : Set R), ∃ P, u P = q * a ∧ P.totalDegree ≤ d) :
    Clears u G d := by
  have prod (n : ℕ) (a) (ha : a ∈ (insert 1 (G : Set R)) ^ n) :
      ∃ P, u P = q ^ n * a ∧ P.totalDegree ≤ d * n := by
    induction n generalizing a with
    | zero =>
      rw [pow_zero, Set.mem_one] at ha
      exact ⟨1, by simp [ha], by simp⟩
    | succ n ih =>
      rw [pow_succ] at ha
      obtain ⟨x, hx, y, hy, rfl⟩ := ha
      obtain ⟨P, hu, hd⟩ := ih x hx
      obtain ⟨P', hu', hd'⟩ := h y hy
      refine ⟨P * P', ?_, ?_⟩
      · rw [map_mul, hu, hu', mul_mul_mul_comm, pow_succ]
      · rw [Nat.mul_succ]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add hd hd')
  intro t ht
  refine ⟨q ^ ⌊t⌋₊, pow_ne_zero _ hq, ?_⟩
  have le : cost k G t ≤
      ((restrictTotalDegree I k (d * ⌊t⌋₊)).map u.toLinearMap).comap
        (LinearMap.mulLeft k (q ^ ⌊t⌋₊)) := by
    rw [cost_eq_pow ht, Submodule.span_pow, Submodule.span_le]
    rintro a ha
    obtain ⟨P, hu, hd⟩ := prod _ a ha
    exact ⟨P, (mem_restrictTotalDegree ..).mpr hd, hu⟩
  intro a ha
  obtain ⟨P, hd, hu⟩ := le ha
  replace hd := (mem_restrictTotalDegree I (d * ⌊t⌋₊) P).mp hd
  exact ⟨P, hu, (Nat.cast_le.mpr hd).trans
    (by rw [Nat.cast_mul]; gcongr; exact Nat.floor_le ht)⟩

end clearing

open Filter

omit [Fintype I] [DecidableEq I] in
private lemma survives (P : MvPolynomial I ℤ) (h : P ≠ 0) :
    ∀ᶠ p : ℕ in atTop, map (Int.castRingHom (ZMod p)) P ≠ 0 := by
  have : ∃ e, P.coeff e ≠ 0 := by
    by_contra! hn
    exact h (MvPolynomial.ext _ _ (by simp [hn]))
  obtain ⟨e, he⟩ := this
  filter_upwards [eventually_gt_atTop (P.coeff e).natAbs] with p hp heq
  replace heq := congrArg (fun P => P.coeff e) heq
  rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at heq
  exact hp.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero heq he)

/-- The table of integral polynomials at the symbolic point. -/
@[expose] public def integral {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (u : MvPolynomial I k →ₐ[k] R) : MvPolynomial I ℤ →+* R :=
  u.toRingHom.comp (map (Int.castRingHom k))

public lemma map_totalDegree_le {σ R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial σ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Transition
