module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Resetting labels in D: occupancy and the potential function

We need the `sec:D.3` random-section argument only on average over conjugations,
not uniformly. Thus we don't use a concentration inequality; we prove a variant
of `lem:D-collision` sufficient for decreasing the mean density.

At a prime q the set of labels is an abelian group B of exponent q; it surjects onto
the group X of output bins. An output is occupied if there is at least one current
label in it. We can merge all labels over that output to any other single preimage. Then a
conjugation g acts on the new labels, scattering them over new outputs. If g moves
the kernel, randomizing the new representative over each occupied output results in
an occupancy problem with independent throws and diffuse probability vectors.

`reset`: Given a set of such primes define the potential as the fraction of outputs
occupied, averaged over primes. Fix small θ, with all q ≥ 1/θ. If at every prime
the kernel moves, we can choose representatives such that for a fraction at least θ²
of next conjugations:

* the potential drops by at least θ², or
* after this conjugation it is ≤ 32 θ.

The conjugations at the different primes need not be independent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

open Function Finset
open scoped BigOperators

section Estimation

-- We take u=T^D primes between u and u^3. No precise prime asymptotic needed.
private lemma prime_count (u : ℕ) (hu : 100 ≤ u) :
    2 * u ≤ Nat.primeCounting (u ^ 3) := by
  have h : (100 : ℝ) ≤ u := by exact_mod_cast hu
  have hu' : (1 : ℝ) < u := by linarith
  have hv : (1 : ℝ) < (u : ℝ) ^ 3 := one_lt_pow₀ hu' (by decide)
  have : (2 : ℝ) * u ≤ (Nat.primeCounting (u ^ 3) : ℝ) := by
    refine le_trans ?_ (Chebyshev.pi_ge (u ^ 3))
    rw [Nat.cast_pow]
    apply (le_div_iff₀ (Real.log_pos hv)).mpr
    rw [Real.log_pow]
    have hlarge : (u : ℝ) ^ 3 + 1 ≤ (u : ℝ) ^ 4 := by
      rw [pow_succ _ 3]
      nlinarith only [hv, h]
    have hlog := Real.log_le_log (by positivity) hlarge
    rw [Real.log_pow] at hlog
    push_cast at *
    linarith only [
      mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num))
        (show 0 ≤ (u : ℝ) ^ 3 by positivity),
      mul_le_mul_of_nonneg_left h (sq_nonneg (u : ℝ)),
      hlog,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (x := (u : ℝ)) (by linarith))
        (show 0 ≤ 6 * (u : ℝ) + 4 by positivity),
      sq_nonneg (u : ℝ), h]
  exact_mod_cast this

lemma exists_primes (u : ℕ) (hu : 100 ≤ u) :
    ∃ q : Fin u → ℕ, Injective q ∧ (∀ j, (q j).Prime) ∧
      (∀ j, u ≤ q j) ∧ (∀ j, q j ≤ u ^ 3) := by
  let S := Nat.primesLE (u ^ 3)
  have hcard : 2 * u ≤ #S := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact prime_count u hu
  have hm : u ≤ #(S \ range u) := by
    have h := card_le_card_sdiff_add_card (s := S) (t := range u)
    rw [card_range] at h
    omega
  obtain ⟨f⟩ : Nonempty (Fin u ↪ (S \ range u : Finset ℕ)) :=
    Embedding.nonempty_of_card_le (by simpa)
  have hmem (j : Fin u) :
      ((f j).val ≤ u ^ 3 ∧ (f j).val.Prime) ∧ u ≤ (f j).val := by
    have h := mem_sdiff.mp (f j).prop
    exact ⟨Nat.mem_primesLE.mp h.1, not_lt.mp (mt mem_range.mpr h.2)⟩
  exact ⟨fun j ↦ (f j).val, Subtype.val_injective.comp f.injective,
    fun j ↦ (hmem j).1.2, fun j ↦ (hmem j).2, fun j ↦ (hmem j).1.1⟩

end Estimation
end OAI.NumberTheory.Transcendence.MumfordTate.D
