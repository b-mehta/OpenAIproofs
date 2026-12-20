module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WienerIkehara

/-!
# Chebotarev lower bound from the prime-weight analytic input

Mathlib's Wiener–Ikehara theorem `WienerIkehara.tendsto_sum_div` gives
the asymptotic for partial sums with weight `p * w p`. We need only the
lower-bound consequence of partial summation, so we subdivide into
short logarithmic intervals and estimate the factor `1 / p` from below.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter Real
open scoped Topology

namespace ChebAux

variable {w : Nat.Primes → ℝ} {a b t s : ℝ}

/-- The primes `p` with `s * p ≤ a`. -/
def segment (s a : ℝ) : Finset Nat.Primes :=
  (Finset.Icc 0 ⌊a / s⌋₊).subtype Nat.Prime

lemma mem_segment {p : Nat.Primes} (hs : 0 < s) :
    p ∈ segment s a ↔ s * (p.val : ℝ) ≤ a := by
  refine Finset.mem_subtype.trans ?_
  rw [Finset.mem_Icc, Nat.le_floor_iff' p.prop.ne_zero, le_div_iff₀' hs]
  exact and_iff_right (Nat.zero_le _)

lemma segment_mono (hs : 0 < s) (h : a ≤ b) :
    segment s a ⊆ segment s b :=
  fun _ hp ↦ (mem_segment hs).mpr (((mem_segment hs).mp hp).trans h)

structure DensityOne (w : Nat.Primes → ℝ) : Prop where
  nn : ∀ p, 0 ≤ w p
  limit {a : ℝ} : 0 < a →
    Tendsto (fun s ↦ ∑ p ∈ segment s a, s * p.val * w p) (𝓝[>] 0) (𝓝 a)

/-- On a short interval, use `sp ≤ b` to pass to the logarithmic weight. -/
lemma DensityOne.short (hw : DensityOne w) (ha : 0 < a) (hab : a < b) (ht : b * t ≤ a) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b, w p - ∑ p ∈ segment s a, w p := by
  have hb := ha.trans hab
  have hlog : b * (t * (log b - log a)) < b - a := by
    rw [← mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht
      (sub_nonneg.mpr (log_le_log ha hab.le)))
    rw [← log_div hb.ne' ha.ne', ← lt_div_iff₀' ha, sub_div, div_self ha.ne']
    exact log_lt_sub_one_of_pos (div_pos hb ha) ((one_lt_div ha).mpr hab).ne'
  filter_upwards [self_mem_nhdsWithin, ((hw.limit hb).sub (hw.limit ha)).eventually
    (lt_mem_nhds hlog)] with s hs hs'
  rw [← mul_le_mul_iff_right₀ hb]
  apply le_trans (le_of_lt hs')
  rw [← Finset.sum_sdiff_eq_sub (segment_mono hs hab.le),
    ← Finset.sum_sdiff_eq_sub (segment_mono hs hab.le), Finset.mul_sum]
  exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right
    ((mem_segment hs).mp (Finset.mem_sdiff.mp hp).1) (hw.nn p)

/-- Subdivide into short intervals with endpoint ratio `≤ 1/t` (for positive `t`). -/
lemma DensityOne.interval (hw : DensityOne w) (ha : 0 < a) (hab : a < b) (ht : t < 1) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), t * (log b - log a) ≤
      ∑ p ∈ segment s b, w p - ∑ p ∈ segment s a, w p := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha (ha.trans hab)) ht
  rw [lt_div_iff₀' (ha.trans hab)] at hn
  induction n generalizing b with
  | zero => simp [not_lt_of_ge hab.le] at hn
  | succ n ih =>
    rcases le_or_gt (b * t) a with h | h
    · exact hw.short ha hab h
    have h' : b * t < b := mul_lt_of_lt_one_right (ha.trans hab) ht
    rw [pow_succ', ← mul_assoc] at hn
    filter_upwards [ih h hn, hw.short (ha.trans h) h' le_rfl] with _ h1 h2
    linarith only [h1, h2]

variable {d : ℕ} {r : ℂ → ℂ}

/-- Mathlib's Wiener–Ikehara theorem for the weight `p * (d * w p)`, extended by zero
from the primes to `ℕ`. Our `w` includes the `log p / p` scale. -/
lemma densityOne (hd : 0 < d) (hw : PrimeAnalytic w r d) :
    DensityOne (fun p ↦ d * w p) := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have pp (p : Nat.Primes) : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  have nn (p : Nat.Primes) : 0 ≤ d * w p := mul_nonneg dp.le (hw.nonneg _)
  let f (n : ℕ) : ℝ := if h : n.Prime then n * (d * w ⟨n, h⟩) else 0
  have fp (p : Nat.Primes) : f p = p.val * (d * w p) := dite_eq_left p.prop
  have f0 {n : ℕ} (h : ¬ n.Prime) : f n = 0 := dite_eq_right h
  have hpos : 0 ≤ f := fun n ↦ by
    by_cases h : n.Prime
    · exact (fp ⟨n, h⟩).trans_ge (mul_nonneg (pp _).le (nn _))
    · exact (f0 h).ge
  have sum_eq (N : ℕ) : ∑ n ∈ .Icc 0 N, f n = ∑ p ∈ (Finset.Icc 0 N).subtype Nat.Prime,
      p.val * (d * w p) := by
    rw [← Finset.sum_filter_of_ne fun n _ h ↦ by_contra fun hn ↦ h (f0 hn),
      ← Finset.subtype_map, Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ ↦ fp p
  have bound (n : ℕ) : ∑ i ∈ .range n, f i ≤ d * log 4 * n := by
    calc ∑ i ∈ .range n, f i ≤ ∑ i ∈ .Icc 0 n, f i :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by simp at hi ⊢; omega)
            fun i _ _ ↦ hpos i
      _ ≤ d * Chebyshev.theta n := by
        rw [sum_eq, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast, Finset.mul_sum,
          ← Finset.subtype_map, Finset.sum_map]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (pp p)).mp (hw.le p)) dp.le
      _ ≤ d * log 4 * n := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x n.cast_nonneg) dp.le
  obtain ⟨F, hF, hsum⟩ := hw.hasResidues
  have hG : ContinuousOn (fun z ↦ d * (F z - r 1 / (z - 1))) {z | 1 ≤ z.re} := fun z hz ↦ by
    have h := (hF z ((by norm_num : (1 : ℝ) / 2 < 1).trans_le hz)).continuousAt
    refine ContinuousAt.continuousWithinAt (.const_mul ?_ _)
    by_cases e : z = 1
    · exact e ▸ h
    have rz : r z = 0 := hz.eq_or_lt.elim
      (fun hz => (hw.boundary z hz.symm).trans (ite_eq_right e)) fun hz => (hsum z hz).1
    exact (show ContinuousAt F z by simpa only [rz, zero_div, sub_zero] using h).sub
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr e))
  have hG' : Set.EqOn (fun z ↦ d * (F z - r 1 / (z - 1)))
      (fun z ↦ LSeries (fun n ↦ (f n : ℂ)) z - 1 / (z - 1)) {z | 1 < z.re} := fun z hz ↦ by
    dsimp only
    rw [mul_sub, ← mul_div_assoc, (hw.boundary 1 rfl).trans (ite_eq_left rfl),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne')]
    congr 1
    refine (((Subtype.val_injective.hasSum_iff fun n hn ↦ ?_).mp
      (((hsum z hz).2.mul_left (d : ℂ)).congr_fun fun p ↦ ?_)).tsum_eq).symm
    · rw [LSeries.term_def, f0 fun h ↦ hn ⟨⟨n, h⟩, rfl⟩]
      simp
    · change LSeries.term _ z p.val = _
      rw [LSeries.term_of_ne_zero p.prop.ne_zero, fp,
        Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr p.prop.ne_zero),
        ← Complex.natCast_log, mul_comm _ z, sub_mul, one_mul, Complex.exp_sub,
        ← Complex.ofReal_exp, Real.exp_log (pp p)]
      push_cast
      ring
  have h := WienerIkehara.tendsto_sum_div (A := 1) bound hG
    (by simpa only [Complex.ofReal_one] using hG') hpos
  refine ⟨nn, fun {a} ha ↦ ?_⟩
  have := (h.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop ha)).const_mul a
  rw [mul_one] at this
  refine this.congr' (Eventually.of_forall fun s ↦ ?_)
  simp only [Function.comp_apply, sum_eq, segment, mul_assoc]
  field_simp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma exists_aux_prime (hd : 0 < d) (hw : PrimeAnalytic w r d) :
    ∀ᶠ x in atTop, ∃ p : Nat.Primes, x ≤ log p.val ∧ log p.val ≤ 2 * x ∧ w p ≠ 0 := by
  have he := one_lt_exp_iff.mpr (show (0 : ℝ) < 1 from zero_lt_one)
  have hint := (densityOne hd hw).interval zero_lt_one he
    (show (1 : ℝ) / 2 < 1 from one_half_lt_one)
  have ht : Tendsto (fun x ↦ exp (-x)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero,
      .of_forall fun _ ↦ exp_pos _⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually hint] with x hx h
  have hs := exp_pos (-x)
  rw [log_exp, log_one, ← Finset.sum_sdiff_eq_sub (segment_mono hs he.le)] at h
  obtain ⟨p, hp, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((lt_of_lt_of_le (by norm_num) h).ne')
  rw [Finset.mem_sdiff, mem_segment hs, mem_segment hs, not_le] at hp
  have lower := log_pos hp.2
  have upper := log_le_log (zero_lt_one.trans hp.2) hp.1
  rw [log_mul hs.ne' (Nat.cast_ne_zero.mpr p.prop.ne_zero), log_exp] at lower upper
  rw [log_exp] at upper
  exact ⟨p, by linarith, by linarith, right_ne_zero_of_mul hw⟩

lemma band (hd : 0 < d) (hw : PrimeAnalytic w r d) (B : Band)
    {c : ℝ} (hc : c < B.logLength / d) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ B.weight s w := by
  have dp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨t, ht, hct⟩ := ((eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Set.Iio 1)).and
    ((((continuous_mul_const B.logLength).tendsto' 1 _ (one_mul _)).mono_left
      nhdsWithin_le_nhds).eventually (lt_mem_nhds ((lt_div_iff₀' dp).mp hc)))).exists
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset B.intervals).mpr
    fun i hi ↦ (densityOne hd hw).interval (B.pos i hi) (B.lt i hi) ht] with s hs h
  let U (i : ℝ × ℝ) := segment s i.2 \ segment s i.1
  have mem {i} {p} (hp : p ∈ U i) : s * p.val ∈ Set.Ioc i.1 i.2 :=
    ⟨lt_of_not_ge (fun h ↦ (Finset.mem_sdiff.mp hp).2 ((mem_segment hs).mpr h)),
      (mem_segment hs).mp (Finset.mem_sdiff.mp hp).1⟩
  have disj : (B.intervals : Set _).PairwiseDisjoint U := fun i hi j hj hij ↦
    Finset.disjoint_left.mpr fun p hpi hpj ↦ (B.separated i hi j hj hij).elim
      (fun h ↦ (mem hpj).1.not_ge ((mem hpi).2.trans h))
      fun h ↦ (mem hpi).1.not_ge ((mem hpj).2.trans h)
  apply (mul_le_mul_iff_right₀ dp).mp
  calc
    d * c ≤ ∑ p ∈ B.intervals.biUnion U, d * w p := hct.le.trans <| by
      rw [Band.logLength, Finset.mul_sum, Finset.sum_biUnion disj]
      exact Finset.sum_le_sum fun i hi ↦
        (h i hi).trans_eq (Finset.sum_sdiff_eq_sub (segment_mono hs (B.lt i hi).le)).symm
    _ ≤ d * B.weight s w := by
      rw [Band.weight, Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ (Finset.mem_biUnion.mp hp).elim
        fun i ⟨hi, hp⟩ ↦ B.mem_primes.mpr (B.interval_subset hi (Set.Ioc_subset_Icc_self (mem hp))))
        fun p _ _ ↦ (densityOne hd hw).nn p

end ChebAux

/-- Chebotarev input for activation. -/
public theorem chebotarev (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : FrobAnalytic K) : Chebotarev K where
  band g B := by
    obtain ⟨r, hr⟩ := h g
    exact ChebAux.band Module.finrank_pos hr B
  auxPrime := by
    obtain ⟨r, hr⟩ := h 1
    filter_upwards [(tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).eventually
      (ChebAux.exists_aux_prime Module.finrank_pos hr)] with m hm
    obtain ⟨p, h₁, h₂, hp⟩ := hm
    refine ⟨p, h₁, h₂, ?_⟩
    by_contra hsplit
    exact hp (by rw [primeWeight, mass_one, ite_eq_right hsplit, zero_mul])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
