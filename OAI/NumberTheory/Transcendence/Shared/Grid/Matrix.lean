module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Polynomial curves of matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix

variable {ι κ ν : Type*}

variable {d e : ℕ} {f : ℝ → ℝ} {F G : ℝ → Matrix ι κ ℝ}

theorem exp_of_pow_zero (K : Type*) {A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A]
    [TopologicalSpace A] [IsTopologicalRing A] {x : A} (h : x ^ d = 0) :
    NormedSpace.exp x = ∑ n ∈ range d, (n.factorial : K)⁻¹ • x ^ n := by
  rw [NormedSpace.exp_eq_tsum K]
  apply tsum_eq_sum
  intro n hn
  rw [pow_eq_zero_of_le (le_of_not_gt (mt mem_range.mpr hn)) h, smul_zero]

end OAI.NumberTheory.Transcendence.Grid
