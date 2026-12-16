module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Basic

/-!
# Decoding through a shared label

A specialization of the sector kernel comparison with the degrees,
row/tap geometry and coefficients kept exactly unchanged. A site
decodes a new copy via a local map combined with contraction of an
auxiliary label, also allowing arbitrary coefficients at the center.
-/

open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {K L C X I J : Type} [Field K] [Finite L] [Fintype C] [Finite X] [Finite I]

/-- Decode a new copy of `g` at `s` by summing over an auxiliary label `c`.
`A` is used at the center, `D` at the copy site. -/
public theorem pressure_decode [Law]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v) (hp : ∀ x, v x ≤ 1)
    (a : Graded K (L × C) X I) (b : Graded K L X I)
    (hrow : a.row = b.row) (htap : a.tap = b.tap) (hscore : a.score = b.score)
    (hcoeff : ∀ l c, a.coeff (l, c) = b.coeff l)
    (V : View Plane L) (s : Plane) (g : L → J)
    (ha : V.comap Prod.fst ≤ a.label)
    (hb : b.label ≤ V ⊔ View.copy s g)
    (A : L × C → K) (D : L × C → J → K)
    (hD : a.label.Has s D)
    (hdecode : ∀ l j, ∑ c, A (l, c) * D (l, c) j = if g l = j then 1 else 0) :
    b.pressure p ≤ a.pressure p := by
  let U (x : L × C) (d e : Deg X I) (j : J) :=
    (if d = e then (1 : K) else 0) * (A x * D x j)
  refine le_trans ((Law.press p).kernel_copy a b (RingHom.id K) hp Prod.fst V.center
    ((V.comap_center_le _).trans (View.center_mono ha)) s g ?_ U ?_ ?_ ?_ (η := 0) ?_) (by simp)
  · rw [← View.center_sup_left]
    exact View.center_mono hb
  · have hdeg : a.degreeView = b.degreeView := by simp [degreeView, hrow, htap]
    rw [hdeg]
    exact .mul (View.pure_eq b.degreeView_separates (fun _ _ _ h => h.2.1) fun _ _ _ h => h.2.2.1)
      (.mul (View.Has.pure (s := 0) fun _ _ h => congrArg A (h.1.2 rfl))
        (View.Has.pure (s := s) fun _ _ h => congr (hD h.1.1) (h.2.2.2 rfl)))
  · exact fun x e j => (Set.finite_singleton e).subset fun d hd =>
      by_contra fun h => hd (by simp [U, Set.mem_singleton_iff.not.mp h])
  · intro l e j
    let F : C ≃ {x : L × C // x.1 = l} := ⟨fun c => ⟨(l, c), rfl⟩, fun x => x.1.2, fun _ => rfl,
      fun x => Subtype.ext (Prod.ext x.2.symm rfl)⟩
    rw [← finsum_comp_equiv F, finsum_eq_sum_of_fintype]
    simp only [F, U, hcoeff, RingHom.id_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [← mul_boole, ← hdecode, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [finsum_eq_single _ e fun d hd => by simp [hd]]
    simp [F]
  · intro x d e j h
    have : d = e := by_contra fun hd => h (by simp [U, hd])
    simp [this, hscore]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
