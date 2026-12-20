module

public import OAI.NumberTheory.Transcendence.Curves.Localization.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Vector polynomials and extension costs

We use an unbundled degree condition `Poly` on vector-valued functions
so that API does not depend on bases or the choice of a coefficient array.
This is equivalent to ordinary polynomiality of the coordinates
in any basis. Here we give conversions, operations, and links to analysis.
Also some lemmas about `Extends`, including a coarse norm comparison.
-/

public noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Curves.Kernel

variable {M N T ι : Type*} {n m : ℕ}

/-! ## Seminorm estimates -/

lemma seminorm_sum_le [AddCommGroup M] [Module ℂ M] (p : Seminorm ℂ M)
    (s : Finset ι) (f : ι → M) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add p _ _).trans (by gcongr)

section

variable [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

lemma continuous_seminorm (p : Seminorm ℂ M) : Continuous p := by
  let b := Module.finBasis ℂ M
  let g x := ∑ i, ‖b.coord i x‖ * p (b i)
  have hg : Continuous g := continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.norm).mul continuous_const
  have he : g 0 = 0 := by simp [g]
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (he ▸ hg.tendsto 0) (apply_nonneg p) (fun x => calc
      p x = p (∑ i, b.repr x i • b i) := congrArg p (b.sum_repr x).symm
      _ ≤ _ := (seminorm_sum_le p _ _).trans_eq
        (Finset.sum_congr rfl fun _ _ => map_smul_eq_mul ..))

end

/-! ## Extension costs -/

/-! ## Approximation with point-dependent tolerances -/

end OAI.NumberTheory.Transcendence.Curves.Kernel
