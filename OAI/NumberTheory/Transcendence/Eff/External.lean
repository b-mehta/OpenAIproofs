module

public import OAI.NumberTheory.Transcendence.Eff.ExternalDefs
public import Lean.Elab.Tactic.Basic
public import Lean.Elab.Tactic.Change
public import Lean.Elab.Tactic.ElabTerm
public import Lean.Meta.DiscrTree.Basic
public import Lean.Meta.ExprDefEq
public import Lean.Meta.SynthInstance
public import Lean.Meta.Tactic.Delta
public import Lean.Meta.Tactic.Subst
public import Lean.ScopedEnvExtension
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Option
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Fold
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.Transcendence.Eff.Search

/-!
# External codes: coverage and elementary algorithms

This includes the basic algorithms not requiring real decision. E.g.,
decoding a polynomial needs semiring operations on its coefficient type;
encoding doesn't (sparse representation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Function

def encodeRat (q : ℚ) : RatCode := (q.num, q.den)

@[simp] theorem decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = q := Rat.num_div_den q

theorem surjective_decodeRat : Surjective decodeRat := fun q => ⟨_, decodeRat_encodeRat q⟩

section
open Polynomial


theorem surjective_decodeCoeff : Surjective decodeCoeff := by
  intro p
  induction p using (InvImage.wf degree wellFounded_lt).induction with
  | h p ih =>
    by_cases h : p = 0
    · exact ⟨[], h.symm⟩
    obtain ⟨l, hl⟩ := ih p.divX (degree_divX_lt h)
    refine ⟨encodeRat (p.coeff 0) :: l, ?_⟩
    change C (decodeRat _) + X * decodeCoeff l = p
    rw [decodeRat_encodeRat, hl, add_comm, X_mul_divX_add]

end

/-! ## Multivariate polynomials -/

open MvPolynomial

section
variable {α : Type} {R : Type*} [CommSemiring R]
variable (dec : α → R) (n : ℕ)

@[simp] theorem decodePoly_const (z : α) :
    decodePoly dec n [([], z)] = C (dec z) := by
  simp [decodePoly]

@[simp] theorem decodePoly_append (l r : PolyCode α) :
    decodePoly dec n (l ++ r) = decodePoly dec n l + decodePoly dec n r := by
  simp [decodePoly]

theorem decodePoly_mul_X (l : PolyCode α) (i : Fin n) :
    decodePoly dec n (l.map fun t => (i.val :: t.1, t.2)) = decodePoly dec n l * X i := by
  unfold decodePoly
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, dite_eq_left i.isLt, Fin.eta]
    rw [ih, add_mul, mul_assoc, mul_comm (X i)]

theorem surjective_decodePoly (h : Surjective dec) :
    Surjective (decodePoly dec n) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨z,rfl⟩ := h a
    exact ⟨_, decodePoly_const dec n z⟩
  | add _ _ ih jj =>
    obtain ⟨l,rfl⟩ := ih
    obtain ⟨r,rfl⟩ := jj
    exact ⟨_, decodePoly_append dec n l r⟩
  | mul_X _ i ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨_, decodePoly_mul_X dec n l i⟩

end


end OAI.NumberTheory.Transcendence.Effective
