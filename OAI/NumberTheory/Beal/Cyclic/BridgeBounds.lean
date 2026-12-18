module

public import OAI.NumberTheory.Beal.Cyclic.BridgeFrame
public import OAI.NumberTheory.Beal.Cyclic.Global
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cyclic.Cover
public import OAI.NumberTheory.Beal.Cyclic.LocalBridge
public import OAI.NumberTheory.Beal.Jets
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.Spectral.Basic
public import OAI.NumberTheory.Beal.Weighted
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.FixedEmbedding
public import OAI.NumberTheory.Beal.Cyclic.Local
public import OAI.NumberTheory.Beal.Cyclic.Shape
public import OAI.NumberTheory.Transcendence.Arith.Place.Value

section
-- merged from OAI.NumberTheory.Beal.Cyclic.BridgeStability

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

private lemma log_step {x : ℝ} (hx : 0 < x) :
    log (x+1) - log x ≤ (x⁻¹ + (x+1)⁻¹) / 2 := by
  rw [← log_div (by positivity) hx.ne']
  refine (self_le_sinh_iff.mpr (log_nonneg ((one_le_div hx).mpr (by linarith)))).trans ?_
  rw [sinh_log (by positivity)]
  exact le_of_eq (by field_simp; ring)

private lemma euler_lower : 0.57713 ≤ eulerMascheroniConstant := by
  let f (n : ℕ) := (harmonic n : ℝ) - log n - (n:ℝ)⁻¹/2
  have h : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    simpa using tendsto_harmonic_sub_log.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).div_const 2)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 32] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hh : 4.058495 ≤ (harmonic 32 : ℝ) := by norm_num
    have hl := log_pow (2:ℝ) 5
    norm_num at hl
    dsimp only [f]; rw [Nat.cast_ofNat]
    linarith only [hh, hl, log_two_lt_d9]
  | succ n hn ih =>
    refine ih.trans ?_
    have hn' : 0 < n := by omega
    dsimp only [f]
    rw [harmonic_succ]
    push_cast
    linear_combination log_step (x := n) (by positivity)

private lemma log_lower : 1.83787 ≤ log (2 * π) := by
  have h : log ((2:ℝ)^37 * (1+0.08743)) ≤ log ((2 * π)^14) :=
    log_le_log (by positivity)
      ((show _ ≤ (6.28318:ℝ)^14 by norm_num).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [pi_gt_d6]) _))
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  linarith only [h, log_two_gt_d9, le_log_one_add_of_nonneg (x := 0.08743) (by norm_num)]

private lemma budget_lower {q : ℝ} (hq : 1 < q) :
    2 * (freq q hq).len + 4 * theta (freq q hq) ≤ budget q := by
  simp [freq, Band.len, theta, budget]
  rw [log_mul (by positivity) (by positivity), log_exp]
  linarith only [log_lower, euler_lower]

private lemma width_eq {q : ℝ} (hq : 1 < q) : (freq q hq).width = q - 1 := by
  simp [freq, Band.width]

private def depth (A : Flag) (y : Fin 2 → K) (v : FinPlace K) : ℝ :=
  -log (v.abv (A.cross y)) - delta v y

variable {y : Fin 2 → K}

private lemma depth_nonneg (A : Flag) (hA : A.cross y ≠ 0) (v : FinPlace K) :
    0 ≤ depth A y v :=
  sub_nonneg.mpr (neg_le_neg (log_le_log (v.abv.pos hA) (A.abv_cross_le ..)))

private lemma total_depth (s : Shape) (A : Flag) (hA : A.cross y ≠ 0) (hy : y ≠ 0) :
    ∃ D, Weighted.Total (depth A y) D ∧ D ≤ ht s y / 2 + s.penalty A := by
  refine ⟨_, (total_log (A.cross y)).neg.sub (total_wsum (finite_delta y)), ?_⟩
  have h (σ : K →+* ℂ) : log ‖σ (A.cross y)‖ ≤ log (size s σ y) / 2 + s.penalty A := by
    have hw : ‖σ (A.cross y)‖^2 ≤ s.Q (fun k ↦ A.α k) * size s σ y := by
      rw [A.map_cross]
      exact s.wedge_le (fun i ↦ A.α i) (fun i ↦ σ (y i))
    have hl := log_le_log (pow_pos (norm_pos_iff.mpr ((map_ne_zero σ).mpr hA)) 2) hw
    rw [log_pow, log_mul (s.Q_pos A.α_ne_zero).ne' (size_pos s σ hy).ne'] at hl
    rw [s.penalty_eq]
    rw [Nat.cast_ofNat] at hl; linear_combination hl / 2
  have he := Finset.expect_le_expect (s := Finset.univ) (fun σ _ ↦ h σ)
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div] at he
  unfold ht
  linarith only [he]

private lemma depth_ge (A B : Flag) (hA : A.cross y ≠ 0)
    {z : Fin 2 → K} (hz : z ≠ 0) (ha : A.cross z = 0) (hb : B.cross z = 0)
    (v : FinPlace K) (hf : B.Fits v y) :
    B.c ≤ depth A y v := by
  let a : Fin 2 → K := fun i ↦ A.α i
  have hz' : z = A.pivot z • a := funext fun i ↦ by
    simpa only [ha, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, a] using A.coords z i
  have hp : A.pivot z ≠ 0 := fun he ↦ hz (by rw [hz', he, zero_smul])
  rw [hz', B.cross_smul] at hb
  have hu (i) : (A.α i : K) = B.pivot a * B.α i := by
    simpa only [show B.cross a = 0 from (mul_eq_zero.mp hb).resolve_left hp,
      zero_mul, add_zero] using B.coords a i
  have he : A.cross y = B.pivot a * B.cross y := by
    rw [Flag.cross, hu, hu, mul_assoc, mul_assoc, ← mul_sub, Flag.cross]
  have hx : v.abv (A.cross y) ≤ v.abv (B.cross y) := by
    have hc (i) : v.abv (a i) ≤ 1 := (v.isNonarchimedean.apply_intCast_le_one (map_zero_le v.abv 1) (map_one v.abv) v.abv.map_neg)
    rw [he, map_mul]
    exact mul_le_of_le_one_left (v.abv.nonneg _)
      ((B.abv_pivot_le ..).trans (max_le (hc _) (hc _)))
  have hl := log_le_log (v.abv.pos hA) (hx.trans hf.abv_cross)
  rw [log_mul (by positivity) (v.abv.pos hf.1).ne', log_exp] at hl
  rw [depth, hf.delta_eq]
  linear_combination hl

structure Admissible (s : Shape) (q : ℝ) (hq : 1 < q)
    (y : Fin 2 → K) (F : FinPlace K → Flag) (g : FinPlace K → ℝ) : Prop where
  fits : ∀ v, (F v).Fits v y
  cross : ∀ v, 0 < (F v).w → (F v).cross y ≠ 0
  credible : ∀ v, Credible (F v) (s.penalty (F v)) q hq (g v)
  finite : ∀ᶠ v in cofinite, (F v).Null

namespace Admissible

variable {s : Shape} {q : ℝ} {hq : 1 < q} {F : FinPlace K → Flag} {g : FinPlace K → ℝ}

private lemma exp_factor {H σ : ℝ} (hH : 8 ≤ H) (hσ : 0 ≤ σ) :
    exp (-σ / 2) * (H / 2 + σ) ≤ H / 2 := by
  have hH' : 4 ≤ H := by linarith
  have hH'' : 0 ≤ H := by linarith
  rw [neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  linear_combination (σ / 4) * hH' + (H / 2) * add_one_le_exp (σ / 2)

open scoped Classical

private lemma line_le (h : Admissible s q hq y F g)
    (hy : y ≠ 0) {H : ℝ} (hH : 8 ≤ H) (hh : ht s y ≤ H)
    (z : Fin 2 → K) (hz : z ≠ 0) :
    ∃ l ≤ sqrt q * (H / 2), Weighted.Total
      (fun v ↦ if (F v).cross z = 0 then (F v).w else 0) l := by
  let f v := if (F v).cross z = 0 then (F v).w else 0
  have ht : Weighted.Total f (wsum f) := total_wsum' (by
    filter_upwards [h.finite] with v hv
    simp [f, hv.1])
  refine ⟨_, ?_, ht⟩
  let S : Set (FinPlace K) := {v | (F v).cross z = 0 ∧ 0 < (F v).w}
  have ho (v) (hv : v ∉ S) : f v ≤ 0 := by
    dsimp only [f]
    split
    · exact not_lt.mp (fun hp ↦ hv ⟨by assumption, hp⟩)
    · exact le_rfl
  by_cases hem : ¬S.Nonempty
  · have hH' : 0 ≤ H := by linarith
    exact (ht.le total_zero (fun v ↦ ho v (fun hv ↦ hem ⟨v, hv⟩))).trans (by positivity)
  have hf : S.Finite :=
    (eventually_cofinite.mp h.finite).subset (fun v hv hn ↦ hv.2.ne' hn.1)
  obtain ⟨w, ⟨hw, hp⟩, hw'⟩ :=
    Set.exists_min_image S (fun v ↦ s.penalty (F v)) hf (not_not.mp hem)
  obtain ⟨D, hD, hle⟩ := total_depth s (F w) (h.cross w hp) hy
  let σ := s.penalty (F w)
  refine (ht.le (hD.mul (sqrt q * exp (-σ / 2))) ?_).trans ?_
  · intro v
    have hd := depth_nonneg (F w) (h.cross w hp) v
    by_cases hv : v ∈ S
    · simp only [f, ite_eq_left hv.1]
      refine (h.credible v).bound_w.trans ?_
      have := (F v).c_nonneg
      gcongr
      · exact hw' v hv
      · exact depth_ge _ _ (h.cross w hp) hz hw hv.1 v (h.fits v)
    exact (ho v hv).trans (by positivity)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply le_trans _ (exp_factor hH ((h.credible w).nonneg hp))
    exact mul_le_mul_of_nonneg_left (hle.trans (by gcongr)) (exp_pos _).le

private lemma stable_of_large (h : Admissible s q hq y F g) (hy : y ≠ 0)
    {H W : ℝ} (hH : 8 ≤ H) (hh : ht s y ≤ H)
    (hw : Weighted.Total (fun v ↦ (F v).w) W)
    (hl : sqrt q * H + 2 * (q - 1) < W) :
    Stable (freq q hq) F := by
  refine ⟨W / 2 - sqrt q * (H / 2), ?_, fun z hz ↦ ?_⟩
  · rw [width_eq]; linarith only [hl]
  obtain ⟨l, hle, ht⟩ := h.line_le hy hH hh z hz
  apply (sub_le_sub_left hle (W / 2)).trans
  apply le_of_eq
  rw [← ((hw.div 2).sub ht).eq]
  exact finsum_congr fun v ↦ by dsimp only; split <;> ring

private lemma small_bound {q H W : ℝ} (hq : 1 < q) (hH : 8 ≤ H)
    (hW : W ≤ sqrt q * H + 2 * (q - 1)) :
    2 * (1 - 1 / sqrt q) * W ≤ (q - 1) * H := by
  obtain ⟨r, hr, hr', hrq⟩ : ∃ r : ℝ, r = sqrt q ∧ 1 < r ∧ q = r^2 :=
    ⟨_, rfl, (lt_sqrt zero_le_one).mpr (by linarith), (sq_sqrt (by linarith)).symm⟩
  have hr0 : 0 < r := by linarith
  rw [← hr, hrq] at hW ⊢
  rw [one_sub_div hr0.ne', ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hr0]
  have : 0 < r - 1 := by linarith
  linear_combination 2 * (r - 1) * hW + (r - 1)^2 * r * hH + 4 * (r - 1)^2 * hr'.le

/-- Global bound for admissible frame data with no stability hypothesis. -/
theorem bound [IsGalois ℚ K] [IsTotallyComplex K]
    (h : Admissible s q hq y F g) (hsi : SpectralInequality)
    {H L G : ℝ} (hy : Framed s y L) (hH : 8 ≤ H) (hh : ht s y ≤ H)
    (hg : Weighted.Total g G) :
    G ≤ H + max 0 (log L + budget q) := by
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  let W := wsum (fun v ↦ (F v).w)
  have hw : Weighted.Total (fun v ↦ (F v).w) W :=
    total_wsum' (h.finite.mono fun v hv ↦ hv.1)
  rcases le_or_gt W (sqrt q * H + 2 * (q - 1)) with hW | hW
  · apply le_trans _ (le_add_of_nonneg_right (le_max_left ..))
    exact le_of_mul_le_mul_left
      (((hg.mul _).le (hw.mul _) (fun v ↦ (h.credible v).bound_g)).trans
        (small_bound hq hH hW)) hq'
  have hu := stable_le hsi (freq q hq) F hy
    (h.stable_of_large hy.ne_zero hH hh hw hW) h.finite h.fits
  rw [width_eq] at hu
  apply le_of_mul_le_mul_left _ hq'
  refine (((hg.mul _).le (total_wsum' ?_) (fun v ↦ (h.credible v).gain)).trans hu).trans ?_
  · filter_upwards [h.finite] with v hv
    simp [hv.1, hv.psi_eq_zero]
  · apply mul_le_mul_of_nonneg_left _ hq'.le
    linear_combination hh + budget_lower hq + le_max_right 0 (log L + budget q)

end Admissible
end OAI.NumberTheory.Beal.Cyclic.Bridge
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

private def lp (v : FinPlace K) := log v.resPrime.val

private lemma lp_pos (v : FinPlace K) : 0 < lp v :=
  log_pos (by exact_mod_cast v.resPrime.property.one_lt)

private lemma total_primes (K : Type) [Field K] [NumberField K]
    {g : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) :
    Weighted.Total (fun v : FinPlace K ↦ g v.resPrime * lp v) (primeSum g) :=
  total_resPrime K (hg.mul_left (fun p ↦ log p.val))

private lemma total_vd (K : Type) [Field K] [NumberField K] (s : Shape) :
    Weighted.Total (fun v : FinPlace K ↦ s.vd v.resPrime.val * lp v) s.delta := by
  let p : Nat.Primes := ⟨s.n, s.n_prime⟩
  have he (q : Nat.Primes) (h : q ≠ p) : s.vd q.val = 0 := by
    have h' : q.val ≠ s.n := fun he ↦ h (Subtype.ext he)
    cases s <;> simp [Shape.vd, Shape.wild, h']
  have hf : Function.HasFiniteSupport (fun q : Nat.Primes ↦ s.vd q.val) :=
    (Set.finite_singleton p).subset (fun q h ↦ not_not.mp (fun hn ↦ h (he q hn)))
  have h := total_primes K hf
  rw [primeSum, finsum_eq_single _ p (fun q h ↦ by rw [he q h, zero_mul])] at h
  have hv : s.vd p.val * log p.val = s.delta := by
    change s.vd s.n * log s.n = s.delta
    cases s
    · norm_num [Shape.vd, Shape.wild, Shape.n, Shape.delta, Shape.e]
      rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num)]
    · norm_num [Shape.vd, Shape.wild, Shape.n, Shape.delta, Shape.e]
      rw [log_sqrt (by norm_num)]
      ring
  rwa [hv] at h

private lemma delta_le_one (s : Shape) : s.delta ≤ 1 := by
  rw [s.delta_eq]
  refine (log_le_log s.D_pos (show _ ≤ 2 from ?_)).trans (by linarith [log_two_lt_d9])
  nlinarith [s.D_sq, sq_nonneg (s.e:ℝ)]

private def content (s : Shape) (a b : K) (v : FinPlace K) : ℝ :=
  s.padMin (v.embedding a) (v.embedding b)

private def corr (s : Shape) (w z : K) (v : FinPlace K) : ℝ :=
  s.corr (v.embedding w) (v.embedding z)

variable {s : Shape} {w z a b : K}

private lemma corr_eq (s : Shape) (w z : K) (v : FinPlace K) :
    corr s w z v = log (max 1 (v.abv z)) + delta v (s.row w z) := by
  rw [corr, Shape.corr, ← s.map_row, ← s.map_row]
  simp [delta, sub_eq_add_neg]

private lemma content_eq (hb : b ≠ 0) (hz : z ≠ 0) (ha : z^s.n * b = a) (v : FinPlace K) :
    content s a b v * lp v =
      -(2 / s.n * log (v.abv b)) - 2 * log (max 1 (v.abv z)) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.n_pos
  have hp : 0 < log (v.resPrime.val:ℝ) := lp_pos v
  rw [← ha, content, Shape.padMin, padVal, padVal, lp, v.norm_embedding, v.norm_embedding,
    map_mul, map_pow, log_mul (pow_ne_zero _ (v.abv.pos hz).ne') (v.abv.pos hb).ne', log_pow]
  rcases le_total 1 (v.abv z) with h | h
  · rw [max_eq_right h, min_eq_left, mul_assoc, div_mul_cancel₀ _ hp.ne']
    · field_simp; ring
    · gcongr; exact le_add_of_nonneg_left (mul_nonneg hn.le (log_nonneg h))
  · rw [max_eq_left h, log_one, min_eq_right, mul_assoc, div_mul_cancel₀ _ hp.ne']
    · ring
    · gcongr
      exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hn.le
        (log_nonpos (v.abv.nonneg _) h))

omit [NumberField K] in
private lemma arch_eq (hw : s.Root w) (hb : b ≠ 0) (ha : z^s.n * b = a)
    (σ : K →+* ℂ) :
    log (size s σ (s.row w z)) + 2 / s.n * log ‖σ b‖ =
      s.delta + log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) := by
  have hn : 0 < (s.n:ℝ) := by exact_mod_cast s.n_pos
  have hp : 0 < ‖σ b‖ := by simp [hb]
  have he : ‖σ a‖ ^ ((2:ℝ)/s.n) = ‖σ z‖^2 * ‖σ b‖ ^ ((2:ℝ)/s.n) := by
    rw [← ha, map_mul, map_pow, norm_mul, norm_pow, mul_rpow (by positivity) hp.le,
      ← rpow_natCast_mul (norm_nonneg _), mul_div_cancel₀ _ hn.ne', rpow_two]
  simp only [size, Shape.map_row]
  rw [s.Q_row (hw.map σ), he,
    show ‖σ z‖^2 * ‖σ b‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n) =
      (1 + ‖σ z‖^2) * ‖σ b‖ ^ ((2:ℝ)/s.n) by ring,
    log_mul s.D_pos.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_rpow hp, s.delta_eq]
  ring

private lemma total_correction (hw : s.Root w) (hb : b ≠ 0) (hz : z ≠ 0)
    (ha : z^s.n * b = a)
    {A : ℝ} (hA : ∀ σ : K →+* ℂ,
      log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) ≤ A) :
    ∃ C, Weighted.Total (fun v ↦ content s a b v * lp v + 2 * corr s w z v) C ∧
      ht s (s.row w z) ≤ A + s.delta - C := by
  have hd := (total_wsum (finite_delta (s.row w z))).mul 2
  refine ⟨_, (hd.sub ((total_log b).mul (2 / s.n))).congr ?_, ?_⟩
  · intro v
    rw [content_eq hb hz ha, corr_eq]
    ring
  · have he : (𝔼 σ : K →+* ℂ, (log (size s σ (s.row w z)) + 2 / s.n * log ‖σ b‖)) ≤
        s.delta + A :=
      Finset.expect_le Finset.univ_nonempty fun σ _ ↦ by rw [arch_eq hw hb ha]; gcongr; apply hA
    rw [Finset.expect_add_distrib, ← Finset.mul_expect] at he
    unfold ht
    linear_combination he

private def payment (s : Shape) (a b : K) (d : FinPlace K → ℝ) (v : FinPlace K) : ℝ :=
  (d v + content s a b v) * lp v

private lemma eventually_norm (x : K) (hx : x ≠ 0) :
    ∀ᶠ v : FinPlace K in cofinite, ‖v.embedding x‖ = 1 := by
  simpa using Place.eventually_iff_fin.mp (Place.eventually_one hx)

private lemma choose_flags (hlb : LocalBridge) {q : ℝ} (hq : 1 < q)
    (hw : s.Root w) (hz : z^s.n = a/b) (hr : a/b ≠ 0 ∧ a/b ≠ 1 ∧ a/b ≠ -1)
    {d : FinPlace K → ℝ}
    (hd : ∀ v : FinPlace K, s.Local v.resPrime q (v.embedding a / v.embedding b) (d v)) :
    (∀ v, corr s w z v ≤ s.vd v.resPrime.val * lp v) ∧
    (∀ᶠ v in cofinite, payment s a b d v ≤ 0) ∧
    ((∀ᶠ v in cofinite, payment s a b d v = 0) →
      ∃ F, Admissible s q hq (s.row w z) F (fun v ↦ d v * lp v - 2 * corr s w z v)) := by
  have hh (v : FinPlace K) :=
    hlb s v.resPrime q hq (v.embedding w) (v.embedding z) (v.embedding (a/b)) (d v)
      (hw.map _) (by rw [← map_pow, hz]) ((map_ne_zero _).mpr hr.1)
      (by rw [← map_one v.embedding]; exact v.embedding.injective.ne hr.2.1)
      (by simpa using v.embedding.injective.ne hr.2.2)
      (by rw [map_div₀]; exact hd v)
  refine ⟨fun v ↦ (hh v).1, ?_⟩
  choose F hfits hc hn he using fun v ↦ (hh v).2
  have hf : ∀ᶠ v in cofinite, payment s a b d v ≤ 0 ∧
      (payment s a b d v = 0 → (F v).Null) := by
    obtain ⟨ha, hb⟩ := div_ne_zero_iff.mp hr.1
    have hp : ∀ᶠ v : FinPlace K in cofinite, v.resPrime.val ≠ s.n := by
      simpa [eventually_cofinite] using FinPlace.finite_resPrime K s.n
    filter_upwards [hp, eventually_norm a ha, eventually_norm b hb,
      eventually_norm (a/b - 1) (sub_ne_zero.mpr hr.2.1),
      eventually_norm (a/b + 1) (by simpa only [← sub_neg_eq_add, ne_eq, sub_eq_zero]
        using hr.2.2)] with v hv hva hvb h₁ h₂
    rw [map_sub, map_one] at h₁
    rw [map_add, map_one] at h₂
    have hx : content s a b v = 0 := by
      rw [content, Shape.padMin, padVal, padVal, hva, hvb]
      simp
    rw [payment, hx, add_zero]
    obtain ⟨hd', hn'⟩ := he v hv h₁ h₂
    exact ⟨mul_nonpos_of_nonpos_of_nonneg hd' (lp_pos v).le, fun he ↦
      hn' ((mul_eq_zero.mp he).resolve_right (lp_pos v).ne')⟩
  refine ⟨hf.mono (fun v hv ↦ hv.1), fun hp ↦ ⟨F, ?_, ?_, hc, ?_⟩⟩
  · intro v
    rw [Flag.fits_iff]
    simpa only [s.map_row v.embedding] using hfits v
  · intro v hv he
    apply hn v hv
    simpa only [Flag.map_cross, s.map_row v.embedding, map_zero] using congrArg v.embedding he
  · filter_upwards [hf, hp] with v hv he
    exact hv.2 he

private def JetBounds (f : FinPlace K → ℝ) (B : ℝ) : Prop :=
  (∀ᶠ v in cofinite, f v ≤ 0) ∧ (∀ G, Weighted.Total f G → G ≤ B)

private lemma single_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge) {q : ℝ} (hq : 1 < q)
    (hw : s.Root w) (hz : z^s.n = a/b) (hr : a/b ≠ 0 ∧ a/b ≠ 1 ∧ a/b ≠ -1)
    {L : ℝ} (hf : Framed s (s.row w z) L)
    {A : ℝ} (hA : ∀ σ : K →+* ℂ,
      log (‖σ a‖ ^ ((2:ℝ)/s.n) + ‖σ b‖ ^ ((2:ℝ)/s.n)) ≤ A)
    {d : FinPlace K → ℝ} {cap : Nat.Primes → ℝ}
    (hd : ∀ v : FinPlace K, s.Local v.resPrime q (v.embedding a / v.embedding b) (d v) ∧
      content s a b v ≤ cap v.resPrime)
    (hc : cap.HasFiniteSupport) (hcap : 9 + primeSum cap ≤ A) :
    JetBounds (payment s a b d) (A + s.delta + max 0 (log L + budget q)) := by
  obtain ⟨hd', hn, he⟩ := choose_flags hlb hq hw hz hr (fun v ↦ (hd v).1)
  refine ⟨hn, fun G hG ↦ ?_⟩
  obtain ⟨F, hF⟩ := he hG.eventually
  have hb := (div_ne_zero_iff.mp hr.1).2
  have hz' : z ≠ 0 := fun h ↦ hr.1 (by rw [← hz, h, zero_pow s.n_pos.ne'])
  obtain ⟨C, hC, hht⟩ := total_correction hw hb hz' ((eq_div_iff hb).mp hz) hA
  have hcle : C ≤ primeSum cap + 2 * s.delta := hC.le
    ((total_primes K hc).add ((total_vd K s).mul 2)) fun v ↦
      add_le_add (mul_le_mul_of_nonneg_right (hd v).2 (lp_pos v).le)
        (mul_le_mul_of_nonneg_left (hd' v) (by norm_num))
  have hH : 8 ≤ A + s.delta - C := by linarith only [hcle, hcap, delta_le_one s]
  have h := hF.bound hsi hf hH hht ((hG.sub hC).congr (fun v ↦ by unfold payment; ring))
  linear_combination h

variable {ι : Type} [Fintype ι] [Nonempty ι]

private lemma combine {f : ι → FinPlace K → ℝ} {g : FinPlace K → ℝ} {G B : ℝ}
    (hu : ∀ i, JetBounds (f i) B) (hg : Weighted.Total g G)
    (h : ∀ v, Fintype.card ι * g v ≤ ∑ i, f i v) :
    G ≤ B := by
  have he (i) : ∀ᶠ v in cofinite, f i v = 0 := by
    filter_upwards [hg.eventually, eventually_all.mpr (fun j ↦ (hu j).1)] with v hv hn
    have hpos := h v
    rw [hv, mul_zero] at hpos
    have hs : ∑ j, f j v = 0 :=
      le_antisymm (Finset.sum_nonpos (fun j _ ↦ hn j)) hpos
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ ↦ hn j)).mp hs i (Finset.mem_univ i)
  have ht (i) := total_wsum' (he i)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card ι:ℝ))
  refine ((hg.mul _).le (Weighted.Total.sum (fun i _ ↦ ht i)) h).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (hu i).2 _ (ht i))

/-- Version of the global bound over a finite number field, with given frames. -/
theorem field_bound [IsGalois ℚ K] [IsTotallyComplex K]
    (hsi : SpectralInequality) (hlb : LocalBridge) {q A L : ℝ} (hq : 1 < q)
    (a b z : ι → K)
    (hw : s.Root w) (hz : ∀ i, z i ^ s.n = a i / b i)
    (hr : ∀ i, a i / b i ≠ 0 ∧ a i / b i ≠ 1 ∧ a i / b i ≠ -1)
    (hf : ∀ i, Framed s (s.row w (z i)) L)
    {g cap : Nat.Primes → ℝ} (hg : g.HasFiniteSupport) (hc : cap.HasFiniteSupport)
    (hA : ∀ i (σ : K →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/s.n) + ‖σ (b i)‖ ^ ((2:ℝ)/s.n)) ≤ A)
    (hl : ∀ (p : Nat.Primes) (σ : K →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ,
        (∀ i, s.Local p q (σ (a i) / σ (b i)) (d i) ∧
          s.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + s.padMin (σ (a i)) (σ (b i))))
    (hcap : 9 + primeSum cap ≤ A) :
    primeSum g ≤ A + s.delta + max 0 (log L + budget q) := by
  choose d hd hd' using fun v : FinPlace K ↦ hl v.resPrime v.embedding
  apply combine (fun i ↦ single_bound hsi hlb hq hw (hz i) (hr i) (hf i) (hA i)
    (d := fun v ↦ d v i) (fun v ↦ hd v i) hc hcap) (total_primes K hg)
  intro v
  simp only [payment, ← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd' v) (lp_pos v).le

end OAI.NumberTheory.Beal.Cyclic.Bridge
