module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Near
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.LowSignal

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Net

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Tune

/-!
# Choosing the low sensor resolution

Two errors must be kept small: one from the finite resolution of the tents,
and one (entropy) per installed sensor. The latter decays exponentially in
the parameter used to pay archimedean expenses.

For convenience we take archimedean parameter `3 * b`, and tune the resolution
using `η = exp (-b)`. There will be only `O(1 / η²)` sensors per low signal,
up to polynomial factors in `b`. This variant of the choice in the paper
uses our *polynomial* bounds on the parameters of the low signals.

Here we record sufficient inequalities as `Tuned`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors

open Filter Real
open scoped Topology

/-- Sensor resolution parameter. -/
structure Resolution where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1 / 16

/-- Sufficient inequalities on `η` at scale `b`, given the common log-length
`L` of the bands and the polynomial bound `B`. The rate of mesh refinement has
to overcome even the number of signals in the cost analysis; but its spacing
should not be so small that the entropy costs per installed sensor would add
up to too much. -/
structure Resolution.Tuned (r : Resolution) (L B b : ℝ) : Prop where
  large : 2 ≤ b
  bound_pos : 0 < B
  cost_error : (L + B * (8 * r.η)) * (4 * r.η * B) + (B * (8 * r.η)) * B ≤ 1 / B
  entropy : 4 * (L / r.η ^ 2 + B) * (exp (-(3 * b)) * (2 * B)) ≤ 1 / B
  length : (L + B * (8 * r.η)) * 12 ≤ b

lemma Resolution.eventually_tuned (L : ℝ) (d : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∃ r : Resolution, r.Tuned L (b ^ d) b := by
  have base (k : ℕ) : Tendsto (fun b => exp (-b) * (b ^ d) ^ k) atTop (𝓝 0) := by
    simpa only [pow_mul, mul_comm] using tendsto_pow_mul_exp_neg_atTop_nhds_zero (d * k)
  have lengths : Tendsto (fun b => L + 8 * (exp (-b) * (b ^ d) ^ 1)) atTop (𝓝 L) := by
    simpa only [mul_zero, add_zero] using ((base 1).const_mul 8).const_add L
  -- After multiplying both errors by the count bound B = b^d and
  -- substituting η, the terms are polynomials times decaying exponentials.
  have cost := (lengths.mul ((base 2).const_mul 4)).add ((base 3).const_mul 8)
  have fee := ((base 2).const_mul (8 * L)).add
    (((tendsto_exp_neg_atTop_nhds_zero.pow 2).mul (base 3)).const_mul 8)
  simp only [mul_zero, add_zero] at cost fee
  filter_upwards [eventually_ge_atTop 2, tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
    (show (0 : ℝ) < 1 / 16 by norm_num), cost.eventually_le_const zero_lt_one,
    fee.eventually_le_const zero_lt_one, (lengths.mul_const 12).eventually_le_const
      (lt_add_one (L * 12)), eventually_ge_atTop (L * 12 + 1)]
    with b hb hsmall hcost hfee hlen hb'
  have hB : 0 < b ^ d := pow_pos (by linarith only [hb]) _
  refine ⟨⟨exp (-b), exp_pos _, hsmall⟩, hb, hB, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hcost
    dsimp
    ring
  · apply (le_div_iff₀ hB).mpr
    refine le_of_eq_of_le ?_ hfee
    dsimp
    rw [show -(3 * b) = ((3 : ℕ) : ℝ) * (-b) by norm_num, exp_nat_mul]
    field_simp
    ring
  · refine le_of_eq_of_le ?_ (hlen.trans hb')
    dsimp; ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors
end

end

/-!
# Low sensors: the profiles

Place straight tents along a logarithmic net in the frequency band. Some
tent reaches the required depth at each point near the band. Conversely a
tent is positive only in a slight enlargement of its corresponding interval.

Here we use a mesh of size `η²` and a relative slope increase of `4η`.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open Primes Real Set

variable (r : Resolution)

private lemma mesh_pos : 0 < r.η ^ 2 := pow_pos r.pos _

/-! ### Logarithmic net -/

private lemma grid {a b x d : ℝ} (hd : 0 < d) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ i : Fin (⌊(b - a) / d⌋₊ + 1), |x - (a + i.val * d)| ≤ d := by
  have hb' := Nat.floor_mono
    (div_le_div_of_nonneg_right (sub_le_sub_right hb a) hd.le)
  refine ⟨⟨_, Nat.lt_succ_of_le hb'⟩, ?_⟩
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hd.le))
  have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((x - a) / d))
  dsimp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- One sensor index per grid point per interval. -/
def Index (B : Band) : Type :=
  Σ I : B.intervals, Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)

@[no_expose]
instance (B : Band) : Fintype (r.Index B) := by unfold Index; infer_instance

private lemma ratio_nonneg {B : Band} (I : ℝ × ℝ) (hI : I ∈ B.intervals) :
    0 ≤ (log I.2 - log I.1) / r.η ^ 2 :=
  div_nonneg (sub_nonneg.mpr (log_le_log (B.pos I hI) (B.lt I hI).le)) r.mesh_pos.le

lemma index_card_le (B : Band) :
    Fintype.card (r.Index B) ≤ B.logLength / r.η ^ 2 + B.card := by
  have hcard : Fintype.card (r.Index B) = ∑ I : B.intervals,
      Fintype.card (Fin (⌊(log I.val.2 - log I.val.1) / r.η ^ 2⌋₊ + 1)) :=
    Fintype.card_sigma
  simp only [hcard, Fintype.card_fin, Nat.cast_sum, Nat.cast_add, Nat.cast_one]
  calc
    _ ≤ ∑ I : B.intervals, ((log I.val.2 - log I.val.1) / r.η ^ 2 + 1) :=
      Finset.sum_le_sum fun I _ => add_le_add_left (Nat.floor_le (r.ratio_nonneg _ I.property)) _
    _ = _ := by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_coe_sort B.intervals (fun I => log I.2 - log I.1)]
      simp [Band.logLength, Band.card]

variable {B : Band} {x : ℝ}

private def center (j : r.Index B) : ℝ := exp (log j.1.val.1 + j.2.val * r.η ^ 2)

private lemma center_pos (j : r.Index B) : 0 < r.center j := exp_pos _

private lemma center_mem (j : r.Index B) : r.center j ∈ B.carrier := by
  obtain ⟨⟨I, hI⟩, ⟨n, hn⟩⟩ := j
  apply B.interval_subset hI
  have hp := B.pos I hI
  change exp (log I.1 + n * r.η ^ 2) ∈ Icc I.1 I.2
  constructor
  · rw [← log_le_iff_le_exp hp]
    exact le_add_of_nonneg_right (by positivity)
  · rw [← le_log_iff_exp_le (hp.trans (B.lt I hI))]
    exact add_le_of_le_sub_left ((le_div_iff₀ r.mesh_pos).mp
      ((Nat.le_floor_iff (r.ratio_nonneg I hI)).mp (Nat.le_of_lt_succ hn)))

private lemma net (hx : x ∈ B.carrier) :
    ∃ j : r.Index B, |log x - log (r.center j)| ≤ r.η ^ 2 := by
  obtain ⟨I, hI, hlo, hhi⟩ := B.mem_carrier.mp hx
  obtain ⟨i, hi⟩ := grid r.mesh_pos (log_le_log (B.pos I hI) hlo)
    (log_le_log (B.pos_of_mem hx) hhi)
  exact ⟨⟨⟨I, hI⟩, i⟩, by simpa only [center, log_exp] using hi⟩

/-! ### Low sensor tents -/

variable {v s : ℝ}

lemma factor_le : 1 + 4 * r.η ≤ 3 / 2 := by linarith [r.small]

private lemma slope_lt (hv : 0 < v) : (1 + 4 * r.η) * v < v / r.η := by
  rw [lt_div_iff₀ r.pos, mul_right_comm]
  apply mul_lt_of_lt_one_left hv
  nlinarith [r.pos, r.small]

/-- Tent centered at the grid point indexed by `j`. -/
def tent (hv : 0 < v) (j : r.Index B) : Tent :=
  Tent.near (mul_pos (by have := r.pos; positivity) hv) (r.slope_lt hv) (r.center_pos j)

variable (hv : 0 < v)

lemma validCut {f : ℝ} (hf : 0 < f) (hf' : ∀ y ∈ B.carrier, f ≤ y) (j : r.Index B) :
    (r.tent hv j).ValidCut (f / 2) :=
  Tent.near_validCut _ _ _ (half_pos hf) (by gcongr; exact hf' _ (r.center_mem j))

lemma ceiling (j : r.Index B) (s : ℝ) :
    (r.tent hv j).W s ≤ (1 + 4 * r.η) * v * s := by
  rw [tent, Tent.W_near]
  exact sub_le_self _ (mul_nonneg (div_pos hv r.pos).le (abs_nonneg _))

/-- Low sensor coverage persists across a neighborhood of the band. -/
lemma reach (hx : x ∈ B.carrier) (hs : 0 < s) (h : |log s - log x| ≤ r.η ^ 2) :
    ∃ j : r.Index B, v * s ≤ (r.tent hv j).W s := by
  obtain ⟨j, hj⟩ := r.net hx
  have he : (1 + 4 * r.η) * v - v / r.η * (2 * (r.η ^ 2 + r.η ^ 2)) = v := by
    field_simp [r.pos.ne']
    ring
  exact ⟨j, le_trans (le_of_eq (congrArg (· * s) he.symm)) (Tent.near_reach _ _ _ hs
    (by nlinarith [r.pos, r.small]) ((abs_sub_le _ _ _).trans (add_le_add h hj)))⟩

lemma support (j : r.Index B) (h : 0 ≤ (r.tent hv j).W s) :
    0 < s ∧ ∃ x ∈ B.carrier, |log s - log x| ≤ 4 * r.η := by
  rw [tent] at h
  have hsteep : 2 * ((1 + 4 * r.η) * v) < v / r.η * (4 * r.η) := by
    rw [show v / r.η * (4 * r.η) = 4 * v by field_simp [r.pos.ne'], ← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith [r.small]) hv
  obtain ⟨hs, hd⟩ := Tent.near_support _ _ _ (by linarith [r.small]) hsteep h
  exact ⟨hs, _, r.center_mem j, hd.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
end

end

/-!
# Reach of installed low sensors

`Reaches` expresses coverage of a neighborhood of the low signal's band.
This will be used both to extract low residue copies and to apply the tag
test at eligible places.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter Real NumberField

/-- At sufficiently large scales, a covering band is reached by dividing
by a natural (rather than integer) power. -/
lemma Primes.Band.Covers.eventually {B : Primes.Band} {q : ℝ} (h : B.Covers q) (hq : 1 ≤ q) :
    ∀ᶠ x in atTop, ∃ n : ℕ, x / q ^ n ∈ B.carrier := by
  obtain ⟨c, hc⟩ := B.isCompact.bddAbove
  filter_upwards [eventually_gt_atTop c, eventually_gt_atTop 0] with x hx hx'
  obtain ⟨n, hn⟩ := h x hx'
  cases n with
  | ofNat n =>
    have hm : x ≤ x * q ^ n := le_mul_of_one_le_right hx'.le (one_le_pow₀ hq)
    exact False.elim (hx.not_ge (hm.trans (hc hn)))
  | negSucc n =>
    exact ⟨n + 1, by rw [div_eq_mul_inv]; exact hn⟩

namespace Activation.LowSensors

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E ι : Type}

/-- Sensors reach a low signal's required depth near its band. -/
def Reaches (S : Sensors (𝓞 K) E) (a : Low Q E) (ρ : ℝ) : Prop :=
  ∀ x ∈ a.S.carrier, ∀ y : ℝ, 0 < y → |log y - log x| ≤ ρ →
    ∃ t, S.Has a.x t ∧ a.v * y ≤ t.W y

variable {S T : Sensors (𝓞 K) E} {a : Low Q E} {ρ : ℝ}

lemma Reaches.mono (h : Reaches S a ρ)
    (hST : ∀ ⦃z t⦄, S.Has z t → T.Has z t) : Reaches T a ρ := by
  intro x hx y hy hd
  obtain ⟨t, ht, hw⟩ := h x hx y hy hd
  exact ⟨t, hST ht, hw⟩

lemma Reaches.covers (h : Reaches S a ρ) (hρ : 0 ≤ ρ) : S.Covers a.x Q.q a.v := by
  have hq : (1 : ℝ) ≤ Q.q := by exact_mod_cast Q.prime_q.one_lt.le
  filter_upwards [a.fundamental.covers.eventually hq] with x hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, h _ hn _ (a.S.pos_of_mem hn) (by simpa using hρ)⟩

namespace Resolution

variable (r : Resolution) [Fintype ι] (lows : ι → Low Q E)

/-- The low sensors. -/
def sensors : Sensors (𝓞 K) E where
  I := Σ i, r.Index (lows i).S
  tent ij := r.tent (lows ij.1).v_pos ij.2
  z ij := (lows ij.1).x

lemma reaches (i : ι) : Reaches (r.sensors lows) (lows i) (r.η ^ 2) := by
  intro x hx y hy hd
  obtain ⟨j, hj⟩ := r.reach (lows i).v_pos hx hy hd
  exact ⟨_, ⟨⟨i, j⟩, rfl, rfl⟩, hj⟩

end Resolution
end Activation.LowSensors
end OAI.NumberTheory.ExtendedRiemannHypothesis
