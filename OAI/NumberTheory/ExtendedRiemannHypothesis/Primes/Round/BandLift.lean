module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Order.Fin.Basic
public import Mathlib.Analysis.Complex.Exponential
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Choice
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh

/-!
A fine mesh on a logarithmic circle, used to realize approximate periodic partitions. In
preparation for trimming every lifted cell, we choose the cuts so as to disperse the boundary
losses for any translation of a given separated sample (here, shifted logarithms of primes).
This is a slight variant of the randomized cut perturbation in the manuscript. Only the lifts
of the cells have to be "random," and we can realize the bounds via exponential moments.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset

noncomputable section

@[expose] public section

/-- A near-uniform mesh on `[0, B]`. -/
structure Mesh (B : ℝ) (N : ℕ) where
  period_pos : 0 < B
  size_pos : 0 < N
  cut : ℕ → ℝ
  zero : cut 0 = 0
  last : cut N = B
  mono : Monotone cut
  width (i : Fin N) : cut (i.val + 1) - cut i.val ∈ Set.Icc (B / N / 2) (2 * (B / N))

namespace Mesh

variable {B : ℝ} {N : ℕ} (g : Mesh B N)

def left (i : Fin N) (k : ℤ) : ℝ := g.cut i.val + k * B

def right (i : Fin N) (k : ℤ) : ℝ := g.cut (i.val + 1) + k * B

theorem bounds (i : Fin N) (k : ℤ) :
    k * B ≤ g.left i k ∧ g.right i k ≤ k * B + B := by
  constructor
  · have : 0 ≤ g.cut i := g.zero ▸ g.mono (Nat.zero_le _)
    exact le_add_of_nonneg_left this
  · unfold right
    rw [add_comm _ B]
    exact add_le_add_left ((g.mono i.isLt).trans_eq g.last) _

theorem length (i : Fin N) (k : ℤ) :
    g.right i k - g.left i k ∈ Set.Icc (B / N / 2) (2 * (B / N)) := by
  simpa [left, right] using g.width i

private theorem ordered {k l : ℤ} (i j : Fin N) (h : k < l) :
    g.right i k ≤ g.left j l := by
  have : k * B + B ≤ l * B := by
    rw [← add_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ g.period_pos.le
    exact_mod_cast Int.add_one_le_iff.mpr h
  exact ((g.bounds i k).2.trans this).trans (g.bounds j l).1

theorem separated {i j : Fin N} (hne : i ≠ j) (k l : ℤ) :
    g.right i k ≤ g.left j l ∨ g.right j l ≤ g.left i k := by
  rcases lt_trichotomy k l with h | rfl | h
  · left; exact g.ordered _ _ h
  · rcases lt_or_gt_of_ne hne with h | h
    · left; exact add_le_add_left (g.mono h) _
    · right; exact add_le_add_left (g.mono h) _
  · right; exact g.ordered _ _ h

theorem right_eq_left (i : Fin N) (k : ℤ) :
    ∃ j l, (l = k ∨ l = k + 1) ∧ g.right i k = g.left j l := by
  rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
  · exact ⟨⟨_, h⟩, k, Or.inl rfl, rfl⟩
  · refine ⟨⟨0, g.size_pos⟩, k + 1, Or.inr rfl, ?_⟩
    simp [left, right, h, g.last, g.zero]
    ring

/-- Every real number lies in some lifted cell. -/
theorem cover (x : ℝ) : ∃ i k, g.left i k ≤ x ∧ x ≤ g.right i k := by
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico g.period_pos x 0
  rw [zero_add, zsmul_eq_mul] at hk
  -- Find first right endpoint after x.
  have H : ∃ n, x - k * B < g.cut n := ⟨N, by rw [g.last]; exact hk.2⟩
  have hright := Nat.find_spec H
  have hle : Nat.find H ≤ N := Nat.find_min' H (show x - k * B < g.cut N by
    rw [g.last]; exact hk.2)
  rcases Nat.eq_zero_or_pos (Nat.find H) with h | h
  · rw [h, g.zero] at hright
    exact False.elim (not_lt_of_ge hk.1 hright)
  · obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    have hleft := Nat.find_min H (m := i) (by omega)
    rw [hi] at hright hle
    exact ⟨⟨i, hle⟩, k, le_sub_iff_add_le.mp (not_lt.mp hleft),
      sub_le_iff_le_add.mp hright.le⟩

end Mesh

end

private theorem avoid {ι : Type*} (I : Finset ι) (f : ι → ℝ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ Set.Icc a (a + I.card * (3 * r)), ∀ i ∈ I, r < |x - f i| := by
  by_contra! h
  have h' (n : ℕ) : ∃ i ∈ I, n ≤ I.card → |a + n * (3 * r) - f i| ≤ r := by
    let j := min n I.card
    obtain ⟨i, hi, hij⟩ := h (a + j * (3 * r)) (by
      refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (min_le_right ..)) (by positivity)) _)
    refine ⟨i, hi, fun hn ↦ ?_⟩
    rwa [show j = n from min_eq_left hn] at hij
  choose k hk hk' using h'
  obtain ⟨n, hn, m, hm, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show I.card < (range (I.card + 1)).card by simp)
    (f := k) (fun j _ ↦ hk j)
  wlog hnm : n < m generalizing n m
  · exact this m hm n hn hne.symm he.symm ((not_lt.mp hnm).lt_of_ne hne.symm)
  have hu : n + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
  have hnk := (abs_le.mp (hk' n (Nat.le_of_lt_succ (mem_range.mp hn)))).1
  have hmk := (abs_le.mp (hk' m (Nat.le_of_lt_succ (mem_range.mp hm)))).2
  rw [he] at hnk
  linarith [mul_le_mul_of_nonneg_right hu hr.le]

variable {B : ℝ} {N : ℕ}

/-- All but the last cell have the same width `d`. -/
private theorem fixedWidthMesh (hB : 0 < B) (hN : 0 < N) (d : ℝ)
    (hd : B / N / 2 ≤ d) (hdef : B - B / N ≤ N * d) (hd' : d ≤ B / N) :
    ∃ g : Mesh B N, ∀ i : Fin N, g.cut i = i.val * d := by
  have hd0 : 0 ≤ d := (by positivity : 0 ≤ B / N / 2).trans hd
  have hNd : N * d ≤ B := (le_div_iff₀' (by positivity : 0 < (N : ℝ))).mp hd'
  let cut : ℕ → ℝ := fun i ↦ if i < N then i * d else B
  refine ⟨⟨hB, hN, cut, by simp [cut, hN], by simp [cut], ?_, ?_⟩,
    fun i ↦ ite_eq_left i.isLt⟩
  · intro i j hij
    unfold cut
    split_ifs with hi hj hj
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd0
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) hd0).trans hNd
    · omega
    · exact le_rfl
  · intro i
    have : cut i = i.val * d := ite_eq_left i.isLt
    rw [this]
    rcases (show i.val + 1 ≤ N from i.isLt).lt_or_eq with h | h
    · have : cut (i.val + 1) = (i.val + 1) * d := by simp [cut, h]
      rw [this]; constructor <;> linarith
    · rw [h, show cut N = B by simp [cut]]
      have he : (i.val : ℝ) = N - 1 := eq_sub_of_add_eq (by exact_mod_cast h)
      rw [he]
      constructor <;> linarith

/-- Every translate has at most one sample within `3 * δ` of a left endpoint in a
fixed period. -/
@[expose] public def Mesh.Disperses {ι : Type*} (g : Mesh B N)
    (P : Finset ι) (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ (t : ℝ) (k : ℤ), ∀ p ∈ P, ∀ q ∈ P, ∀ i j,
    |x p + t - g.left i k| ≤ 3 * δ → |x q + t - g.left j k| ≤ 3 * δ → p = q

/-- Disperse trim losses deterministically. Choose a common step `d` avoiding
`n * d ≈ x p - x q` for `0 < n < N`. Then on the copy of the mesh in any fixed
period, two near hits on distinct left endpoints are impossible for any translate.
Two near hits on the same endpoint are excluded by sample spacing alone. -/
public theorem exists_dispersing_mesh {ι : Type*} (hB : 0 < B) (hN : 0 < N)
    (P : Finset ι) (x : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 6 * δ < |x p - x q|)
    (hroom : (N * (P.card * P.card) : ℝ) * (18 * δ) ≤ (B / N / 2) / N) :
    ∃ g : Mesh B N, g.Disperses P x δ := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨d, ⟨hlo, hhi⟩, hd⟩ := avoid ((range N) ×ˢ (P ×ˢ P))
    (fun j ↦ (x j.2.1 - x j.2.2) / j.1) (B / N - B / N / 2 / N) (by positivity : 0 < 6 * δ)
  have hlo' : B / N / 2 ≤ d := by linarith only [hlo, div_le_self (by positivity : 0 ≤ B/N/2) hn]
  have hdef : B - B / N ≤ N * d := by
    have : (N : ℝ) * (B / N - B / N / 2 / N) = B - B / N / 2 := by field_simp
    linarith only [this, mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ N),
      show 0 ≤ B / N by positivity]
  have hhi' : d ≤ B / N := by
    simp only [card_product, card_range, Nat.cast_mul] at hhi
    linarith only [hhi, hroom]
  obtain ⟨g, hg⟩ := fixedWidthMesh hB hN d hlo' hdef hhi'
  refine ⟨g, fun t k p hp q hq i j hpi hqj => ?_⟩
  obtain rfl | hne := eq_or_ne i j
  · exact by_contra fun h => (hspace p hp q hq h).not_ge (abs_le.2
      ⟨by linarith [(abs_le.1 hpi).1, (abs_le.1 hqj).2],
        by linarith [(abs_le.1 hpi).2, (abs_le.1 hqj).1]⟩)
  wlog hji : j < i generalizing p q i j
  · exact (this q hq p hp j i hqj hpi hne.symm ((not_lt.mp hji).lt_of_ne hne)).symm
  let n := i.val - j.val
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hnear : |(n : ℝ) * d - (x p - x q)| ≤ 6 * δ := by
    rw [Nat.cast_sub hji.le, abs_le]
    simp only [Mesh.left, hg, abs_le] at hpi hqj
    constructor <;> linarith only [hpi.1, hpi.2, hqj.1, hqj.2]
  refine absurd (hd (n, p, q) (mem_product.mpr ⟨mem_range.mpr (by omega),
    mem_product.mpr ⟨hp, hq⟩⟩)) (not_lt.2 ?_)
  rw [← mul_div_cancel_left₀ d hn'.ne', ← sub_div, abs_div, abs_of_pos hn']
  exact (div_le_self (abs_nonneg _) hn1).trans hnear

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Sampling

/-!
Rounding smoothed excess for a finite separated sample. See manuscript lines 920–1011.

* Take a fine mesh on the log circle of circumference `B`, much finer than sample spacing.
* Choose one lift per mesh cell. Use probabilities suggested by `W`, so that a sample point
  with shifted log coordinate `y` in an inner window belongs to the chosen cells with
  probability at least `W y` up to a small Lipschitz error.
* We actually count membership in the **trimmed** cells. The mesh has been chosen to
  prevent simultaneous losses to boundary strips (in each period).
* With a fixed shift, each cell contributes at most the maximum sample weight. Use exponential
  moments to round the lift choices simultaneously for a net of shifts; this is only a loss
  logarithmic in the net size in the exponent of the concentration estimate.
* Transfer to all shifts by relaxing the trim.

The quantitative parameters differ slightly from the manuscript. In particular, our number
of cells will be closer to the sample size, so the crude score bound per cell already gives
the needed concentration (no extra argument for independence at spaced sample points).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset Real

variable {ι : Type*} {B R : ℝ} {N : ℕ}

public theorem sum_ite_le_unique {I : Finset ι} {p : ι → Prop} [DecidablePred p]
    {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ I, p i → f i ≤ M)
    (hu : ∀ i ∈ I, p i → ∀ j ∈ I, p j → i = j) :
    (∑ i ∈ I, if p i then f i else 0) ≤ M := by
  by_cases h : ∃ i ∈ I, p i
  · obtain ⟨i, hi, hpi⟩ := h
    rw [sum_eq_single_of_mem i hi]
    · simpa [hpi] using hf i hi hpi
    · intro j hj hne
      exact ite_eq_right (fun hpj ↦ hne (hu _ hj hpj _ hi hpi))
  · push Not at h
    rw [sum_eq_zero (fun i hi ↦ ite_eq_right (h i hi))]
    exact hM

/-! ## Periods available in the outer window -/

private def periods (B R : ℝ) : Finset ℤ :=
  Icc ⌈-R / B⌉ ⌊(R - B) / B⌋

private theorem mem_periods (hB : 0 < B) (k : ℤ) :
    k ∈ periods B R ↔ -R ≤ k * B ∧ k * B + B ≤ R := by
  rw [periods, mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ hB, le_div_iff₀ hB,
    le_sub_iff_add_le]

private theorem zero_mem_periods (hB : 0 < B) (hR : 4 * B ≤ R) : 0 ∈ periods B R := by
  rw [mem_periods hB]
  push_cast
  constructor <;> linarith

private theorem card_periods (hB : 0 < B) (hR : 4 * B ≤ R) :
    ((periods B R).card : ℝ) ≤ 2 * R / B := by
  have hlo := (mem_Icc.mp (zero_mem_periods hB hR))
  have h := congrArg (fun v : ℤ ↦ (v : ℝ)) (Int.card_Icc_of_le _ _ (show
    ⌈-R / B⌉ ≤ ⌊(R - B) / B⌋ + 1 by omega))
  push_cast at h
  rw [periods, h]
  have : (R - B) / B = R / B - 1 := by rw [sub_div, div_self hB.ne']
  calc
    _ ≤ (R - B) / B + 1 - -R / B :=
      sub_le_sub (add_le_add_left (Int.floor_le _) _) (Int.le_ceil _)
    _ = _ := by rw [this]; ring

namespace Mesh

/-! ## Expected score estimate -/

/-- Score in one lifted cell at trim `r` and shift `t`. -/
@[expose] public def score (g : Mesh B N) (P : Finset ι) (x w : ι → ℝ) (r : ℝ)
    (i : Fin N) (k : ℤ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, if g.left i k + r ≤ x p + t ∧ x p + t ≤ g.right i k - r then w p else 0

-- Pointwise expected inclusion score, before multiplying by the sample weight
private def inclusion (g : Mesh B N) (W : ℝ → ℝ) (R r y : ℝ) : ℝ :=
  ∑ i, ∑ k ∈ periods B R,
    if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0

private def boundaryCharge (g : Mesh B N) (R r y : ℝ) : ℝ :=
  ∑ k ∈ periods B R, if ∃ i, |y - g.left i k| ≤ r then 1 else 0

variable {P : Finset ι} {x w : ι → ℝ} {W : ℝ → ℝ} {δ M : ℝ}

private theorem inclusion_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a - b|) (r y : ℝ) :
    (if |y| ≤ R / 2 then W y else 0) ≤
      g.inclusion W R r y + (g.boundaryCharge R r y + 2 * (B / N)) := by
  have hB := g.period_pos
  have hw : 0 ≤ 2 * (B / N) := by positivity
  have hrow (i : Fin N) :
      0 ≤ ∑ k ∈ periods B R,
        if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0 :=
    sum_nonneg fun _ _ ↦ by split <;> [apply hW; exact le_rfl]
  have hi : 0 ≤ g.inclusion W R r y := sum_nonneg fun i _ ↦ hrow i
  have hc : 0 ≤ g.boundaryCharge R r y := sum_nonneg fun _ _ ↦ by split <;> norm_num
  by_cases hy : |y| ≤ R / 2
  swap
  · rw [ite_eq_right hy]
    exact add_nonneg hi (add_nonneg hc hw)
  rw [ite_eq_left hy]
  obtain ⟨i, k, hl, hr⟩ := g.cover y
  have hk : k ∈ periods B R := by
    rw [mem_periods hB]
    obtain ⟨hu, hv⟩ := abs_le.mp hy
    obtain ⟨hl', hr'⟩ := g.bounds i k
    constructor <;> linarith
  by_cases h : g.left i k + r ≤ y ∧ y ≤ g.right i k - r
  · have hcost : W (g.left i k) ≤ g.inclusion W R r y := by
      apply le_trans _ (single_le_sum (fun i _ ↦ hrow i) (mem_univ i))
      rw [← ite_eq_left h (t := W (g.left i k)) (e := 0)]
      exact single_le_sum (f := fun l : ℤ ↦
        if g.left i l + r ≤ y ∧ y ≤ g.right i l - r then W (g.left i l) else 0)
        (fun _ _ ↦ by split <;> [apply hW; exact le_rfl]) hk
    have hvalue := hlip y (g.left i k)
    rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hvalue
    linarith [(g.length i k).2]
  · obtain ⟨l, hlk, hl'⟩ : ∃ l ∈ periods B R, ∃ j, |y - g.left j l| ≤ r := by
      by_cases h' : g.left i k + r ≤ y
      · have : g.right i k - r < y := not_le.mp fun hn ↦ h ⟨h', hn⟩
        obtain ⟨j, l, hl', he⟩ := g.right_eq_left i k
        refine ⟨l, ?_, j, by rw [← he, abs_le]; constructor <;> linarith⟩
        rcases hl' with rfl | rfl
        · exact hk
        · rw [mem_periods hB]
          push_cast
          obtain ⟨hu, hv⟩ := abs_le.mp hy
          obtain ⟨hl'', hr''⟩ := g.bounds i k
          constructor <;> linarith
      · exact ⟨k, hk, i, by rw [abs_le]; constructor <;> linarith⟩
    have : 1 ≤ g.boundaryCharge R r y := by
      have := single_le_sum
        (f := fun l : ℤ ↦ if ∃ j, |y - g.left j l| ≤ r then (1 : ℝ) else 0)
        (fun _ _ ↦ by split <;> norm_num) hlk
      rwa [ite_eq_left hl'] at this
    linarith [hW' y]

private theorem expected_bound (g : Mesh B N) (hR : 4 * B ≤ R)
    (hW : ∀ z, 0 ≤ W z) (hW' : ∀ z, W z ≤ 1)
    (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    (hdisp : g.Disperses P x δ) (t : ℝ) :
    (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w (3 * δ) i k t)
        + (2 * R / B * M + P.card * (M * (2 * (B / N)))) := by
  have hB := g.period_pos
  -- Sum of pointwise inclusion terms equals expected score.
  have hexp : (∑ p ∈ P, w p * g.inclusion W R (3 * δ) (x p + t)) =
      (∑ i, ∑ k ∈ periods B R, W (g.left i k) * g.score P x w (3 * δ) i k t) := by
    simp only [inclusion, score, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun p _ ↦ ?_
    split <;> ring
  -- Each period charged a boundary loss at most M.
  have hbdry : (∑ p ∈ P, w p * g.boundaryCharge R (3 * δ) (x p + t)) ≤ 2 * R / B * M := by
    simp only [boundaryCharge, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_periods hB hR) hM)
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro k _
    refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
    rintro p hp ⟨i, hi⟩ q hq ⟨j, hj⟩
    exact hdisp t k p hp q hq i j hi hj
  calc
    _ ≤ ∑ p ∈ P, w p * (g.inclusion W R (3 * δ) (x p + t) +
        (g.boundaryCharge R (3 * δ) (x p + t) + 2 * (B / N))) :=
      sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
        (g.inclusion_bound hR hW hW' hlip _ _) (hw p hp).1
    _ ≤ _ := by
      simp only [mul_add, sum_add_distrib, hexp]
      refine add_le_add le_rfl (add_le_add hbdry ?_)
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p hp ↦
        mul_le_mul_of_nonneg_right (hw p hp).2 (by positivity)

/-! ## Rounding and transfer from a net -/

private theorem bounded_score (g : Mesh B N)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {r : ℝ} (hr : 0 ≤ r) (i : Fin N) (k : ℤ) (t : ℝ) :
    g.score P x w r i k t ∈ Set.Icc 0 M := by
  constructor
  · exact sum_nonneg fun p hp ↦ by split <;> [exact (hw p hp).1; exact le_rfl]
  refine sum_ite_le_unique hM (fun p hp _ ↦ (hw p hp).2) ?_
  rintro p hp ⟨hp₁, hp₂⟩ q hq ⟨hq₁, hq₂⟩
  by_contra h
  apply (hspace p hp q hq h).not_ge
  rw [abs_le]
  constructor <;> linarith [(g.length i k).2]

private theorem score_mono (g : Mesh B N) (hw : ∀ p ∈ P, 0 ≤ w p) (i : Fin N) (k : ℤ)
    {r r' t t' : ℝ} (h : |t - t'| ≤ r - r') :
    g.score P x w r i k t ≤ g.score P x w r' i k t' := by
  obtain ⟨ht, ht'⟩ := abs_le.mp h
  apply sum_le_sum
  intro p hp
  split
  · rename_i hh
    rw [ite_eq_left (by constructor <;> linarith [hh.1, hh.2])]
  · split <;> [exact hw p hp; exact le_rfl]

private theorem exists_net (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ T : Finset ℝ, T.card ≤ 2 * R / δ + 1 ∧
      ∀ t : ℝ, |t| ≤ R → ∃ y ∈ T, |t - y| ≤ δ := by
  refine ⟨(range (⌊2 * R / δ⌋₊ + 1)).image (fun i : ℕ ↦ i * δ - R), ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr card_image_le)
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro t ht
    obtain ⟨ht₀, ht₁⟩ := abs_le.mp ht
    refine ⟨⌊(t + R) / δ⌋₊ * δ - R, ?_, ?_⟩
    · apply mem_image_of_mem
      rw [mem_range, Nat.lt_succ_iff]
      exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
    · have h₀ := Nat.floor_le (div_nonneg (show 0 ≤ t + R by linarith) hδ.le)
      have h₁ := Nat.lt_floor_add_one ((t + R) / δ)
      rw [le_div_iff₀ hδ] at h₀
      rw [div_lt_iff₀ hδ] at h₁
      rw [abs_le]
      constructor <;> linarith

/-- Main finite sampling assertion. The selected lifts of cells, even trimmed by `δ`,
capture, simultaneously at every shift `|t| ≤ R`, the mass suggested by `W` on
an inner window (or more), up to three errors.
The sources of error are displayed on the right: Hoeffding (`ε`), boundary loss
(`2 * R / B * M`) and Lipschitz variation within a cell. The lifts lie in the larger
window `[-R, R]`. -/
public theorem sample (g : Mesh B N) (hdisp : g.Disperses P x δ)
    (hW : ∀ z, 0 ≤ W z) (hlip : ∀ a b, W a ≤ W b + |a - b|)
    (hprob : ∀ z (s : Finset ℤ), ∑ k ∈ s, W (z + k * B) ≤ 1)
    (hR : 4 * B ≤ R) (hδ : 0 < δ)
    (hspace : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * (B / N) < |x p - x q|)
    (hM : 0 ≤ M) (hw : ∀ p ∈ P, w p ∈ Set.Icc 0 M)
    {θ ε : ℝ} (hθ : 0 < θ) (hsmall : θ * M ≤ 1)
    (hunion : 2 * R / δ + 1 ≤ exp (θ * ε - N * (θ * M) ^ 2)) :
    ∃ a : Fin N → ℤ, (∀ i, -R ≤ g.left i (a i) ∧ g.right i (a i) ≤ R) ∧
      ∀ t : ℝ, |t| ≤ R →
        (∑ p ∈ P, w p * if |x p + t| ≤ R / 2 then W (x p + t) else 0) ≤
          ((∑ i, g.score P x w δ i (a i) t) + ε) +
          (2 * R / B * M + P.card * (M * (2 * (B / N)))) := by
  have hB := g.period_pos
  have hw' : ∀ p ∈ P, 0 ≤ w p := fun p hp ↦ (hw p hp).1
  have hW' : ∀ z, W z ≤ 1 := fun z ↦ by simpa using hprob z {0}
  obtain ⟨T, hcard, hnet⟩ := exists_net (show 0 ≤ R by linarith) hδ
  -- Lift cells with reference subprobabilities, using the scores on the net at trim `2δ`.
  obtain ⟨a, ha, hround⟩ := choose_options (ε := ε) T ⟨0, zero_mem_periods hB hR⟩
    (g.score P x w (2 * δ)) (fun i k ↦ W (g.left i k))
    (fun _ _ _ ↦ hW _) (fun _ ↦ hprob _ _) hM
    (fun _ _ _ _ _ ↦ g.bounded_score hspace hM hw (by positivity) _ _ _)
    hθ hsmall (by simpa using hcard.trans hunion)
  refine ⟨a, ?_, ?_⟩
  · intro i
    have ⟨h₀, h₁⟩ := (mem_periods hB _).mp (ha i)
    have ⟨h₀', h₁'⟩ := g.bounds i (a i)
    exact ⟨h₀.trans h₀', h₁'.trans h₁⟩
  · intro t ht
    obtain ⟨y, hy, hty⟩ := hnet t ht
    apply (g.expected_bound hR hW hW' hlip hM hw hdisp t).trans
    refine add_le_add ?_ le_rfl
    refine le_trans ?_ ((hround y hy).trans ?_)
    · -- trim 3δ at t → trim 2δ at y
      refine sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (g.score_mono hw' i k (by linarith)) (hW _)
    · -- trim 2δ at y → trim δ at t
      refine add_le_add ?_ le_rfl
      apply sum_le_sum
      intro i _
      exact g.score_mono hw' i (a i) (by rw [abs_sub_comm]; linarith)

end Mesh

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end

end

/-!
Exponentiate cells from the sampling argument to obtain bands. Before trimming the band
is fundamental. After trimming it lies buffered inside the fundamental band, retaining
almost all its length, and its prime weights dominate our scores.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh

open Finset Real

variable {B : ℝ} {N : ℕ}

private def Encodes (g : Mesh B N) (a : Fin N → ℤ) (r : ℝ) (L : Band) : Prop :=
  ∀ x, x ∈ L.carrier ↔ ∃ i,
    exp (g.left i (a i) + r) ≤ x ∧ x ≤ exp (g.right i (a i) - r)

private theorem exists_band (g : Mesh B N) (a : Fin N → ℤ) {r : ℝ} (hr : 0 ≤ r)
    (hsmall : 2 * r < B / N / 2) :
    ∃ L, g.Encodes a r L ∧ L.card ≤ N ∧ L.logLength = B - N * (2 * r) := by
  let I (i : Fin N) := (exp (g.left i (a i) + r), exp (g.right i (a i) - r))
  have hlt (i : Fin N) : (I i).1 < (I i).2 := exp_lt_exp.mpr (by linarith [(g.length i (a i)).1])
  have hsep (i j) (hne : i ≠ j) : (I i).2 ≤ (I j).1 ∨ (I j).2 ≤ (I i).1 :=
    (g.separated hne (a i) (a j)).imp (fun h => exp_le_exp.mpr (by linarith))
      fun h => exp_le_exp.mpr (by linarith)
  let L : Band := ⟨univ.image I, forall_mem_image.mpr fun _ _ => exp_pos _,
    forall_mem_image.mpr fun i _ => hlt i, forall_mem_image.mpr fun i _ => forall_mem_image.mpr
      fun j _ hne => hsep _ _ fun he => hne (congrArg I he)⟩
  have hinj : Function.Injective I := fun i j he => by_contra fun h => (hsep _ _ h).elim
    (fun hj => (hlt j).not_ge (by rwa [he] at hj)) fun hj => (hlt j).not_ge (by rwa [he] at hj)
  refine ⟨L, fun x => by simp [L.mem_carrier, L, I], card_image_le.trans (by simp), ?_⟩
  change ∑ J ∈ univ.image I, (log J.2 - log J.1) = _
  rw [sum_image hinj.injOn]
  calc
    _ = ∑ i : Fin N, ((g.cut (i.val + 1) - g.cut i.val) - 2 * r) := by
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [I, log_exp, left, right]
      ring
    _ = _ := by
      rw [sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun n ↦ g.cut (n + 1) - g.cut n),
        sum_range_sub, g.last, g.zero]
      simp

private theorem covers {q : ℝ} (hq : 0 < q) {g : Mesh (log q) N} {a : Fin N → ℤ} {L : Band}
    (h : g.Encodes a 0 L) : L.Covers q := by
  intro x hx
  obtain ⟨i, k, hl, hr⟩ := g.cover (log x)
  refine ⟨a i - k, (h _).mpr ⟨i, ?_, ?_⟩⟩
  · rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
      log_mul hx.ne' (by positivity), log_zpow]
    push_cast
    unfold left at hl ⊢
    linarith
  · rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp,
      log_mul hx.ne' (by positivity), log_zpow]
    push_cast
    unfold right at hr ⊢
    linarith

private theorem exp_gap {r : ℝ} (hr : 0 ≤ r) {c s : ℝ} (hs : c ≤ exp s) :
    r * c ≤ exp (s + r) - exp s := by
  rw [exp_add]
  calc
    _ ≤ r * exp s := mul_le_mul_of_nonneg_left hs hr
    _ ≤ _ := by
      linarith [mul_le_mul_of_nonneg_left (add_one_le_exp r) (exp_pos s).le]

private theorem buffer {g : Mesh B N} {a : Fin N → ℤ} {L core : Band} {δ c : ℝ}
    (hδ : 0 ≤ δ) (hL : g.Encodes a 0 L) (hcore : g.Encodes a δ core)
    (hleft : ∀ i, c ≤ exp (g.left i (a i)))
    {x y : ℝ} (hx : x ∈ core.carrier) (hy : |y - x| < δ * c) :
    y ∈ interior L.carrier := by
  obtain ⟨i, hl, hr⟩ := (hcore x).mp hx
  have hright : c ≤ exp (g.right i (a i) - δ) := by
    apply (hleft i).trans
    exact le_trans (exp_le_exp.mpr (le_add_of_nonneg_right hδ)) (hl.trans hr)
  have hgap := exp_gap hδ hright
  rw [sub_add_cancel] at hgap
  have hint : Set.Icc (exp (g.left i (a i))) (exp (g.right i (a i))) ⊆ L.carrier := by
    intro z hz
    exact (hL z).mpr ⟨i, by rw [add_zero, sub_zero]; exact hz⟩
  apply interior_mono hint
  rw [interior_Icc]
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
  constructor <;> linarith [exp_gap hδ (hleft i)]

private theorem score_le_weight {g : Mesh B N} {a : Fin N → ℤ}
    {core : Band} {δ : ℝ} (hδ : 0 < δ) (hcore : g.Encodes a δ core)
    (P : Finset Nat.Primes) {w : Nat.Primes → ℝ} (hw : ∀ p, 0 ≤ w p)
    {s X : ℝ} (hs : 0 < s) (hX : 0 < X) :
    (∑ i, g.score P (fun p ↦ log p.val - log X) w δ i (a i) (log s)) ≤
      core.weight (s / X) w := by
  unfold score
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ P, if p ∈ core.primes (s / X) then w p else 0 := by
      apply sum_le_sum
      intro p _
      refine sum_ite_le_unique ?_ ?_ ?_
      · split <;> [apply hw; exact le_rfl]
      · rintro i _ ⟨hl, hr⟩
        have he : (s / X) * p.val = exp (log p.val - log X + log s) := by
          rw [exp_add, exp_sub, exp_log (by exact_mod_cast p.property.pos), exp_log hX, exp_log hs]
          ring
        have : p ∈ core.primes (s / X) := by
          rw [core.mem_primes, he]
          exact (hcore _).mpr ⟨i, exp_le_exp.mpr hl, exp_le_exp.mpr hr⟩
        rw [ite_eq_left this]
      · rintro i _ ⟨hil, hir⟩ j _ ⟨hjl, hjr⟩
        by_contra h
        rcases g.separated h (a i) (a j) with h | h <;> linarith
    _ ≤ _ := by
      rw [← sum_filter]
      unfold Band.weight
      exact sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ (mem_filter.mp hp).2)
        (fun p _ _ ↦ hw p)

/-- Make a regular band and its core from lifted mesh cells; the band weights on the core
bound all our prime scores at trim `δ`. -/
public theorem realize {b m q : ℕ} (hb : 0 < (b : ℝ)) (hq : 0 < (q : ℝ))
    (g : Mesh (log q) N) {a : Fin N → ℤ}
    (ha : ∀ i, -log b ≤ g.left i (a i) ∧ g.right i (a i) ≤ log b)
    (hN : N ≤ m ^ 100) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : 2 * δ < log q / N / 2)
    (hbuffer : 1 / (m : ℝ) ^ 100 < δ * (1 / (b : ℝ)))
    (hloss : N * (2 * δ) ≤ 1 / (m : ℝ) ^ 3) :
    ∃ L core, RegularL b m q L core ∧
      ∀ (P : Finset Nat.Primes) {w : Nat.Primes → ℝ}, (∀ p, 0 ≤ w p) →
        ∀ {s X : ℝ}, 0 < s → 0 < X →
          (∑ i, g.score P (fun p ↦ log p.val - log X) w δ i (a i) (log s)) ≤
            core.weight (s / X) w := by
  obtain ⟨L, hL, hc, hl⟩ := g.exists_band a (show 0 ≤ (0 : ℝ) from le_rfl) (by linarith)
  obtain ⟨core, hcore, -, hcl⟩ := g.exists_band a hδ.le hsmall
  have hleft (i) : 1 / (b : ℝ) ≤ exp (g.left i (a i)) := by
    simpa [exp_neg, exp_log hb] using exp_le_exp.mpr (ha i).1
  refine ⟨L, core, ?_, ?_⟩
  · refine {
      subset := ?_
      card_le := hc.trans hN
      fundamental := ⟨covers hq hL, by simpa using hl⟩
      core_subset := ?_
      buffer := fun _ hx _ hy ↦ buffer hδ.le hL hcore hleft hx (hy.trans_lt hbuffer)
      core_length := by rw [hcl]; exact sub_le_sub_left hloss _
    }
    · intro x hx
      obtain ⟨i, hx₀, hx₁⟩ := (hL x).mp hx
      rw [add_zero] at hx₀
      rw [sub_zero] at hx₁
      exact ⟨(hleft i).trans hx₀,
        hx₁.trans ((exp_le_exp.mpr (ha i).2).trans_eq (exp_log hb))⟩
    · intro x hx
      apply interior_subset
      refine buffer hδ.le hL hcore hleft hx ?_
      rw [sub_self, abs_zero]
      positivity
  · intro P w hw s X hs hX
    exact score_le_weight hδ hcore P hw hs hX

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
