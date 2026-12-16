module

public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.Localization.Ideal
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations

/-!
# Points and equations under localization

* Lifting matrices given descent of entries of matrix and inverse.
* Clearing denominators in polynomials.
* Localizing ideals of GL relations; in particular the generic fiber cut out by the
  integral equations really has ideal the rational equations.
-/

public section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial

variable {n : Type*} [DecidableEq n] [Fintype n]
variable {R S : Type*} [CommRing R] [CommRing S]

attribute [local instance] algebraMvPolynomial

variable {σ : Type*}

theorem clear_poly_denoms (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    (p : MvPolynomial σ S) :
    ∃ r ∈ M, ∃ q, MvPolynomial.map (algebraMap R S) q = C (algebraMap R S r) * p := by
  obtain ⟨⟨q, y, r, hr, rfl⟩, h⟩ := IsLocalization.surj (M.map <| C (σ := σ)) p
  refine ⟨r, hr, q, ?_⟩
  rw [mul_comm]
  simpa only [MvPolynomial.algebraMap_def, map_C] using h.symm

theorem clear_poly_denoms_int (p : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ q, MvPolynomial.map (algebraMap ℤ ℚ) q = (d : MvPolynomial σ ℚ) * p := by
  obtain ⟨d, hd, q, h⟩ := clear_poly_denoms (nonZeroDivisors ℤ) p
  exact ⟨d, nonZeroDivisors.ne_zero hd, q, by simpa using h⟩

end OAI.NumberTheory.Transcendence.Groups
