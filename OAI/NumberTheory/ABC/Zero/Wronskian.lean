module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import OAI.LinearAlgebra.Determinant.Jacobi

/-!
# A Wronskian over a domain

General algebra input for the elimination step in the high-index
projection estimate (§3). In particular no characteristic-zero hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.ABC.Zero

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If a square determinant of consecutive derivative rows vanishes,
all the (even higher) derivative rows admit a common annihilator. -/
theorem wronskian_kernel [IsDomain S] (D : Derivation R S S) {n : ℕ}
    (v : ℕ → Fin n → S) (hv : ∀ i j, D (v i j) = v (i + 1) j)
    (hzero : (Matrix.of (fun i : Fin n => v i.val)).det = 0) :
    ∃ x : Fin n → S, x ≠ 0 ∧ ∀ i : ℕ, v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i : Fin n => v i.val)
  obtain ⟨y, hy, hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff, Finset.Nonempty] using hy)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
  -- Row k depends (over the fraction field) on rows i<k.
  let ann (x : Fin n → S) := ∀ i : ℕ, i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x : Fin n → S) (h : ∀ i : ℕ, i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t : y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec, hyM, zero_dotProduct]
    change ∑ i : Fin n, y i * (v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k (fun i _ hi => ?_) (by simp)] at t
    · exact fun i hi => hi.eq_or_lt.elim (· ▸ (mul_eq_zero.mp t).resolve_left hk) (h i)
    by_cases hz : y i = 0
    · rw [hz, zero_mul]
    · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)), mul_zero]
  have leib (i : ℕ) (x : Fin n → S) :
      D (v i ⬝ᵥ x) = v i ⬝ᵥ (D ∘ x) + v (i + 1) ⬝ᵥ x := by
    simp [dotProduct, D.leibniz, hv, Finset.sum_add_distrib, mul_comm]
  -- Thus the joint annihilator is stable under D.
  have stable (x : Fin n → S) (h : ann x) : ann (D ∘ x) := dep _ fun i hi => by
    simpa [h i hi.le, h (i + 1) hi] using (leib i x).symm
  have all (i : ℕ) (x : Fin n → S) (h : ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih => simpa [ih x h, ih _ (stable x h)] using (leib i x).symm
  obtain ⟨x, hx, hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x, hx, fun i => all i x (fun j hj => congrFun hxM ⟨j, lt_of_le_of_lt hj k.isLt⟩)⟩

/-- A derivation killing all entries kills the determinant. -/
theorem killed_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation R S S) (M : Matrix ι ι S) (h : ∀ i j, D (M i j) = 0) :
    D M.det = 0 := by
  have : M.map D = 0 := by ext i j; exact h i j
  rw [OAI.LinearAlgebra.Determinant.jacobi, this, mul_zero, trace_zero]

/-- Using low iterates of the derivation `D` to eliminate a high (derivation)
iterate `Q` on an input `f` of bounded nilpotence order for `Q`.
This determinant instead of a determinant of polynomial coefficients lets
everything stay in the original ring. -/
theorem wronskian_kill [IsDomain S] (D Q : Derivation R S S) (p : ℕ)
    (hD : D^[p] = (Q : S → S)) (f : S) (d : ℕ)
    (hd : Q^[d] f ≠ 0) (hkill : ∀ j : ℕ, d < j → Q^[j] f = 0) :
    let w := (Matrix.of (fun i j : Fin (d + 1) => D^[i.val] (Q^[j.val] f))).det
    w ≠ 0 ∧ Q w = 0 := by
  let v (i : ℕ) (j : Fin (d + 1)) := D^[i] (Q^[j.val] f)
  let M := Matrix.of (fun i : Fin (d + 1) => v i.val)
  change M.det ≠ 0 ∧ Q M.det = 0
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, hx, hann⟩ := wronskian_kernel D v
      (fun i j => (Function.iterate_succ_apply' _ i _).symm) h
    -- Rows in orders divisible by p are triangular.
    refine hx (funext fun i => ?_)
    refine WellFoundedLT.induction (motive := fun i => x i = 0) i fun i ih => ?_
    specialize hann (p * (d - i.val))
    simp only [dotProduct, v, Function.iterate_mul, hD, ← Function.iterate_add_apply] at hann
    rw [Finset.sum_eq_single i (fun j _ ne => ?_) (by simp), Nat.sub_add_cancel (by omega)] at hann
    · exact (mul_eq_zero.mp hann).resolve_left hd
    rcases lt_or_gt_of_ne ne with lt | lt
    · rw [ih j lt, mul_zero]
    · rw [hkill _ (by omega), zero_mul]
  · rw [OAI.LinearAlgebra.Determinant.jacobi]
    change ∑ j, (M.adjugate *ᵥ fun i => Q (M i j)) j = 0
    have step (i j) : Q (M i j) = D^[i.val] (Q^[j.val + 1] f) := by
      rw [Function.iterate_succ_apply']
      exact (hD ▸ (Function.Commute.refl _).iterate_iterate p i.val :
        Function.Commute Q (D^[i.val])) _
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← cramer_eq_adjugate_mulVec, cramer_apply]
    by_cases h : j.val < d
    · have ne : j ≠ ⟨j.val + 1, by omega⟩ := by simp [Fin.ext_iff]
      exact Matrix.det_zero_of_column_eq ne fun i =>
        updateCol_self.trans ((step i j).trans (updateCol_ne (M := M) ne.symm).symm)
    · refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      rw [updateCol_self, step, hkill _ (by omega), Function.iterate_fixed (map_zero D)]

end OAI.NumberTheory.ABC.Zero
