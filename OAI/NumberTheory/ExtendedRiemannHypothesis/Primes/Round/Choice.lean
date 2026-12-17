module

public import Mathlib.Analysis.Complex.Exponential

/-!
An elementary exponential-moment method (the Hoeffding + union bound step). We include a
deterministic greedy proof, so no probability space formalization is needed. Choose one
option per cell, retaining a lower bound on total score for each of finitely many tests.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset Real

variable {ι κ τ : Type*}

-- Scores play the role of information gained in each round. A loss below is a *deficit*
-- against a prescribed baseline on one of the tests; it can be positive or negative.

/-- If today's losses are bounded and nonpositive on average for yesterday's weights
`exp u`, the sum of weights grows by at most a factor `exp (M^2)`. -/
private theorem potential_step (T : Finset τ) (u x : τ → ℝ) {M : ℝ} (hM : M ≤ 1)
    (hx : ∀ t ∈ T, |x t| ≤ M) (h : ∑ t ∈ T, exp (u t) * x t ≤ 0) :
    ∑ t ∈ T, exp (x t + u t) ≤ (∑ t ∈ T, exp (u t)) * exp (M ^ 2) := by
  calc
    _ ≤ ∑ t ∈ T, exp (u t) * (exp (M ^ 2) + x t) := by
      apply sum_le_sum
      intro t ht
      rw [add_comm, exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have hs : x t ^ 2 ≤ M ^ 2 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hx t ht) 2
      have hb := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hx t ht).trans hM))).2
      linarith [add_one_le_exp (M ^ 2)]
    _ ≤ _ := by
      simp_rw [mul_add]
      rwa [sum_add_distrib, ← sum_mul, add_le_iff_nonpos_right]

private theorem potential (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (loss : ι → κ → τ → ℝ) {M : ℝ} (hM : M ≤ 1)
    (hx : ∀ i, ∀ k ∈ K, ∀ t ∈ T, |loss i k t| ≤ M)
    (hresp : ∀ i (w : τ → ℝ), (∀ t, 0 ≤ w t) →
      ∃ k ∈ K, ∑ t ∈ T, w t * loss i k t ≤ 0)
    (I : Finset ι) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧
      ∑ t ∈ T, exp (∑ i ∈ I, loss i (a i) t) ≤ T.card * exp (I.card * M ^ 2) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨k, hk⟩ := hK
    exact ⟨fun _ ↦ k, fun _ ↦ hk, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨a, ha, h⟩ := ih
    let u t := ∑ j ∈ I, loss j (a j) t
    obtain ⟨k, hk, hresp'⟩ := hresp i (fun t ↦ exp (u t)) (fun _ ↦ (exp_pos _).le)
    let a' j := if j = i then k else a j
    refine ⟨a', ?_, ?_⟩
    · intro j
      dsimp [a']
      split
      · exact hk
      · exact ha j
    · have hsum (t : τ) :
          ∑ j ∈ insert i I, loss j (a' j) t = loss i k t + u t := by
        rw [sum_insert hi, show a' i = k by simp [a'], add_right_inj]
        refine sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := by rintro rfl; exact hi hj
        simp [a', hji]
      simp only [hsum, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      rw [add_mul, one_mul, exp_add, ← mul_assoc]
      apply (potential_step T u (loss i k) hM (hx i k hk) hresp').trans
      exact mul_le_mul_of_nonneg_right h (exp_pos _).le

private theorem average_le (K : Finset κ) {p f : κ → ℝ} {y : ℝ}
    (hp : ∀ k ∈ K, 0 ≤ p k) (hprob : ∑ k ∈ K, p k ≤ 1) (hy : 0 ≤ y)
    (hf : ∀ k ∈ K, f k ≤ y) :
    ∑ k ∈ K, p k * f k ≤ y :=
  calc
    _ ≤ ∑ k ∈ K, p k * y :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hf k hk) (hp k hk)
    _ ≤ y := by rw [← sum_mul]; exact mul_le_of_le_one_left hy hprob

/-- Choose one option `k ∈ K` per cell `i`, retaining the total expected score summed over
cells (up to `ε`) on every test `t ∈ T` simultaneously. The assumption
`#tests ≤ exp(θ ε - #cells · (θ M)^2)` expresses the union-bound criterion; optimize the
tilt `θ` for scores in `[0,M]`. The reference subprobabilities on options may depend on the
cell but must work for all tests. -/
public theorem choose_options [Fintype ι] (T : Finset τ) {K : Finset κ} (hK : K.Nonempty)
    (score : ι → κ → τ → ℝ) (p : ι → κ → ℝ)
    (hp : ∀ i, ∀ k ∈ K, 0 ≤ p i k)
    (hprob : ∀ i, ∑ k ∈ K, p i k ≤ 1)
    {M θ ε : ℝ} (hM : 0 ≤ M)
    (hs : ∀ i, ∀ k ∈ K, ∀ t ∈ T, score i k t ∈ Set.Icc 0 M)
    (hθ : 0 < θ) (hsmall : θ * M ≤ 1)
    (hunion : T.card ≤ exp (θ * ε - Fintype.card ι * (θ * M) ^ 2)) :
    ∃ a : ι → κ, (∀ i, a i ∈ K) ∧ ∀ t ∈ T,
      ∑ i, ∑ k ∈ K, p i k * score i k t ≤ (∑ i, score i (a i) t) + ε := by
  let base i t := ∑ k ∈ K, p i k * score i k t
  let loss i k t := θ * (base i t - score i k t)
  have hx i (k) (hk : k ∈ K) t (ht : t ∈ T) : |loss i k t| ≤ θ * M := by
    rw [abs_mul, abs_of_pos hθ]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_of_nonneg_of_le
      (sum_nonneg fun j hj ↦ mul_nonneg (hp i j hj) (hs i j hj t ht).1)
      (average_le K (hp i) (hprob i) hM fun j hj ↦ (hs i j hj t ht).2)
      (hs i k hk t ht).1 (hs i k hk t ht).2) hθ.le
  have resp (i : ι) (w : τ → ℝ) (hw : ∀ t, 0 ≤ w t) :
      ∃ k ∈ K, ∑ t ∈ T, w t * loss i k t ≤ 0 := by
    let total k := ∑ t ∈ T, w t * score i k t
    obtain ⟨k, hk, hk'⟩ := K.exists_max_image total hK
    have h := average_le K (hp i) (hprob i)
      (sum_nonneg fun t ht ↦ mul_nonneg (hw t) (hs i k hk t ht).1) hk'
    refine ⟨k, hk, ?_⟩
    have e : ∑ t ∈ T, w t * loss i k t = θ * (∑ j ∈ K, p i j * total j - total k) := by
      simp only [loss, base, total, mul_sub, mul_sum, sum_sub_distrib]
      rw [sum_comm]
      ac_rfl
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos hθ.le (sub_nonpos.mpr h)
  obtain ⟨a, ha, H⟩ := potential T hK loss hsmall hx resp univ
  refine ⟨a, ha, fun t ht ↦ ?_⟩
  have h := (single_le_sum (fun t _ ↦ (exp_pos _).le) ht).trans
    (H.trans (mul_le_mul_of_nonneg_right hunion (exp_pos _).le))
  rw [card_univ, ← exp_add, sub_add_cancel, exp_le_exp] at h
  simp only [loss, ← mul_sum, sum_sub_distrib] at h
  have := le_of_mul_le_mul_left h hθ
  linarith

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
