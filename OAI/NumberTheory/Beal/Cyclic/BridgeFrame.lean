module

public import OAI.NumberTheory.Beal.Cyclic.LocalBridge
public import OAI.NumberTheory.Beal.Spectral.Basic
public import OAI.NumberTheory.Beal.Cyclic.Cover
public import OAI.NumberTheory.Beal.Spectral
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.LinearCombination
public import OAI.NumberTheory.Beal.Weighted
import OAI.NumberTheory.Beal.Cyclic.BridgeInterpolate
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section
-- merged from OAI.NumberTheory.Beal.Cyclic.BridgeMetric

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral
open scoped ComplexConjugate Matrix

variable (s : Shape)

/-- Unscaled discriminant length. -/
def D : ℝ := sqrt (4 - (s.e : ℝ)^2)

lemma D_pos : 0 < s.D := by cases s <;> norm_num [D, e]

lemma D_sq : s.D^2 = 4 - (s.e : ℝ)^2 := sq_sqrt (by cases s <;> norm_num [e])

lemma delta_eq : s.delta = log s.D := rfl

/-- Squared norm of a complex row. -/
def Q (y : Fin 2 → ℂ) : ℝ :=
  ((s.D * ‖y 0‖)^2 + ‖2 * y 1 + s.e * y 0‖^2) / (2 * s.D)

lemma Q_pos {y : Fin 2 → ℂ} (hy : y ≠ 0) : 0 < s.Q y := by
  have := s.D_pos
  unfold Q
  by_cases h : y 0 = 0
  · have h' : y 1 ≠ 0 := by
      intro h1
      apply hy; funext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption
    rw [h, mul_zero, add_zero, norm_mul, Complex.norm_ofNat]
    positivity
  positivity

lemma Q_smul (a : ℂ) (y : Fin 2 → ℂ) :
    s.Q (a • y) = ‖a‖^2 * s.Q y := by
  simp only [Q, Pi.smul_apply, smul_eq_mul]
  rw [show 2 * (a * y 1) + s.e * (a * y 0) = a * (2 * y 1 + s.e * y 0) by ring,
    norm_mul, norm_mul a]
  ring

lemma Q_conj (y : Fin 2 → ℂ) :
    s.Q (fun i ↦ conj (y i)) = s.Q y := by
  have h : 2 * conj (y 1) + s.e * conj (y 0) = conj (2 * y 1 + s.e * y 0) := by simp [map_ofNat]
  rw [Q, Q, h, Complex.norm_conj, Complex.norm_conj]

lemma Q_row {w : ℂ} (hw : s.Root w) (z : ℂ) :
    s.Q (s.row w z) = s.D * (1 + ‖z‖^2) := by
  have he : (2 * w + s.e)^2 = -((s.D:ℂ)^2) := by
    rw [← Complex.ofReal_pow, D_sq]
    push_cast
    unfold Root at hw
    linear_combination 4 * hw
  have hn : ‖2 * w + s.e‖^2 = s.D^2 := by
    simpa using congrArg (‖·‖) he
  have hl : 2 * s.row w z 1 + s.e * s.row w z 0 =
      (2 * w + s.e) * (1 + z) := by simp [row]; ring
  rw [Q, hl, norm_mul, mul_pow, mul_pow, hn]
  rw [show s.row w z 0 = 1 - z from rfl]
  apply (div_eq_iff (by have := s.D_pos; positivity)).mpr
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_add, map_one]
  ring

lemma Q_alpha (F : Flag) :
    s.Q (fun i ↦ F.α i) =
      (2 * ((F.α 0:ℝ)^2 + s.e * (F.α 0:ℝ) * F.α 1 + (F.α 1:ℝ)^2)) / s.D := by
  simp only [Q, mul_pow, s.D_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma penalty_eq (F : Flag) :
    s.penalty F = log (s.Q (fun i ↦ F.α i)) / 2 := by
  have hp := s.Q_pos (F.α_ne_zero (R := ℂ))
  rw [Q_alpha, lt_div_iff₀ s.D_pos, zero_mul, mul_pos_iff_of_pos_left zero_lt_two] at hp
  rw [Q_alpha, log_div (mul_ne_zero (by norm_num) hp.ne') s.D_pos.ne',
    log_mul (by norm_num) hp.ne', penalty, delta_eq]
  ring

lemma wedge_le (x y : Fin 2 → ℂ) :
    ‖x 0 * y 1 - x 1 * y 0‖^2 ≤ s.Q x * s.Q y := by
  let a := s.D * ‖x 0‖
  let b := ‖2 * x 1 + s.e * x 0‖
  let c := s.D * ‖y 0‖
  let d := ‖2 * y 1 + s.e * y 0‖
  have h : 2 * ‖x 0 * y 1 - x 1 * y 0‖ ≤ ‖x 0‖ * d + b * ‖y 0‖ := by
    have e : 2 * (x 0 * y 1 - x 1 * y 0) =
        x 0 * (2 * y 1 + s.e * y 0) - (2 * x 1 + s.e * x 0) * y 0 := by ring
    rw [← Complex.norm_ofNat 2, ← norm_mul, e]
    simpa only [norm_mul] using norm_sub_le (x 0 * (2 * y 1 + s.e * y 0))
      ((2 * x 1 + s.e * x 0) * y 0)
  have := s.D_pos
  rw [Q, Q, div_mul_div_comm, ← sq, le_div_iff₀ (by positivity), ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ a*d + b*c from ?_) _).trans ?_
  · dsimp only [a,c]
    linear_combination s.D * h
  · change _ ≤ (a^2 + b^2) * (c^2 + d^2)
    linear_combination sq_nonneg (a*c - b*d)

/-- The target graph matrix after normalization to determinant one. -/
def target : Matrix (Fin 2) (Fin 2) ℂ :=
  ((s.D : ℂ)⁻¹) • !![2, -(s.e : ℂ); -(s.e : ℂ), 2]

lemma det_target : s.target.det = 1 := by
  have h : (s.D : ℂ) ≠ 0 := by exact_mod_cast s.D_pos.ne'
  rw [target, Matrix.det_smul, Fintype.card_fin, inv_pow,
    inv_mul_eq_one₀ (pow_ne_zero _ h), Matrix.det_fin_two]
  rw [← Complex.ofReal_pow, D_sq]
  simp; ring

private def adjQuad (F : Flag) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  (a ᵥ* M.adjugate) ⬝ᵥ a

private lemma adjQuad_target (F : Flag) :
    adjQuad F s.target = s.Q (fun i ↦ F.α i) := by
  dsimp only [adjQuad]
  rw [Q_alpha, Matrix.adjugate_fin_two]
  simp [target, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private lemma adjQuad_smul (F : Flag) (r : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    adjQuad F (r • M) = r * adjQuad F M := by
  dsimp only [adjQuad]
  rw [Matrix.adjugate_smul, Matrix.vecMul_smul, smul_dotProduct]
  simp

private lemma logdet_smul (r : ℝ) (hr : 0 < r) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ‖((r : ℂ) • M).det‖ ≠ 0) :
    log ‖((r : ℂ) • M).det‖ = 2 * log r + log ‖M.det‖ := by
  rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr] at h ⊢
  rw [log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), log_pow]
  norm_num

private lemma fee_eq (F : Flag) (r : ℝ) (hr : 0 < r) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ‖((r : ℂ) • M).det‖ ≠ 0)
    (ha : ‖adjQuad F ((r : ℂ) • M)‖ ≠ 0) :
    F.fee M = log ‖adjQuad F ((r : ℂ) • M)‖ / 2 - log ‖((r : ℂ) • M).det‖ / 4 := by
  rw [logdet_smul _ hr M hd]
  rw [Matrix.det_smul, norm_mul] at hd
  rw [adjQuad_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at ha ⊢
  dsimp only [Flag.fee]
  dsimp only [adjQuad] at ha ⊢
  rw [log_mul hr.ne' (right_ne_zero_of_mul ha), Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, norm_mul, norm_inv,
    log_mul (inv_ne_zero (right_ne_zero_of_mul hd)) (right_ne_zero_of_mul ha), log_inv]
  ring

open Filter Topology

lemma tendsto_fees {ι : Type*} {l : Filter ι} {M : ι → Matrix (Fin 2) (Fin 2) ℂ} {r : ι → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i)
    (hc : Tendsto (fun i ↦ (r i : ℂ) • M i) l (𝓝 s.target)) :
    Tendsto (fun i ↦ log ‖(M i).det‖ / 2 + log (r i)) l (𝓝 0) ∧
      ∀ F : Flag, Tendsto (fun i ↦ F.fee (M i)) l (𝓝 (s.penalty F)) := by
  let P := fun i ↦ (r i : ℂ) • M i
  have hd : Tendsto (fun i ↦ ‖(P i).det‖) l (𝓝 1) := by
    simpa only [id_eq, norm_one, Function.comp_def, det_target] using
      (continuous_id.matrix_det.continuousAt.tendsto.comp hc).norm
  constructor
  · simpa using ((hd.log one_ne_zero).div_const 2).congr'
      (show (fun i ↦ log ‖(P i).det‖ / 2) =ᶠ[l]
          (fun i ↦ log ‖(M i).det‖ / 2 + log (r i)) by
        filter_upwards [hr, hd.eventually_ne one_ne_zero] with i hp hn
        dsimp only [P]
        rw [logdet_smul _ hp _ hn]; ring)
  · intro F
    rw [s.penalty_eq]
    let b := s.Q (fun i ↦ F.α i)
    have hb : 0 < b := s.Q_pos F.α_ne_zero
    have ha : Tendsto (fun i ↦ ‖adjQuad F (P i)‖) l (𝓝 b) := by
      have hcon : Continuous (adjQuad F) :=
        (continuous_const.matrix_vecMul continuous_id.matrix_adjugate).dotProduct continuous_const
      have h := (hcon.continuousAt.tendsto.comp hc).norm
      rw [adjQuad_target, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at h
      exact h
    have h := ((ha.log hb.ne').div_const 2).sub ((hd.log one_ne_zero).div_const 4)
    rw [log_one, zero_div, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hr, hd.eventually_ne one_ne_zero, ha.eventually_ne hb.ne'] with i hp h₁ h₂
    exact (fee_eq _ _ hp _ h₁ h₂).symm

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

variable (s : Shape)

def size (σ : K →+* ℂ) (y : Fin 2 → K) : ℝ :=
  s.Q (fun i ↦ σ (y i))

omit [NumberField K] in
lemma size_pos (σ : K →+* ℂ) {y : Fin 2 → K} (hy : y ≠ 0) :
    0 < size s σ y := by
  apply s.Q_pos
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr ⟨i, (map_ne_zero σ).mpr hi⟩

omit [NumberField K] in
lemma size_smul (σ : K →+* ℂ) (a : K) (y : Fin 2 → K) :
    size s σ (a • y) = ‖σ a‖^2 * size s σ y := by
  simp only [size, Pi.smul_apply, smul_eq_mul, map_mul]
  exact s.Q_smul _ _

/-- Double logarithmic height with chosen metric. -/
def ht (y : Fin 2 → K) : ℝ :=
  (𝔼 σ : K →+* ℂ, log (size s σ y)) - 2 * wsum (fun v ↦ delta v y)

lemma ht_smul {a : K} (ha : a ≠ 0) {y : Fin 2 → K} (hy : y ≠ 0) :
    ht s (a • y) = ht s y := by
  have he (σ : K →+* ℂ) : log (size s σ (a • y)) =
      2 * log ‖σ a‖ + log (size s σ y) := by
    rw [size_smul, log_mul (by simp [ha]) (size_pos s σ hy).ne', log_pow]
    norm_num
  have hd := (total_log a).neg.add (total_wsum (finite_delta y))
  rw [neg_neg] at hd
  unfold ht
  rw [(hd.congr (fun v ↦ (delta_smul v hy ha).symm)).eq]
  simp only [he, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring

/-- A row included, together with all conjugates up to scale, in a
family of rows forming a tight frame in each complex embedding. -/
def Framed (y : Fin 2 → K) (L : ℝ) : Prop :=
  0 < L ∧ ∃ (ι : Type) (_ : Fintype ι) (z : ι → Fin 2 → K),
    (∃ i, y = z i) ∧
    (∀ i, z i 0 ≠ 0) ∧
    (∀ τ : Gal(K/ℚ), ∃ i, τ (y 1 / y 0) = z i 1 / z i 0) ∧
    ∀ (σ : K →+* ℂ) r t,
      ∑ i, conj (σ (z i r)) * σ (z i t) / (size s σ (z i) : ℂ) =
        L * s.target r t

variable {s}

lemma Framed.ne_zero {y : Fin 2 → K} {L : ℝ} (h : Framed s y L) : y ≠ 0 := by
  obtain ⟨-, ι, _, _, ⟨i, rfl⟩, hz, -⟩ := h
  exact Function.ne_iff.mpr ⟨0, hz i⟩

variable {ι : Type} [Fintype ι]

private def lift (x : Fin 2 → 𝓞 K) : Fin 2 → K :=
  fun i ↦ x i

private def orbit (v : ι → Fin 2 → 𝓞 K) (i : ι) : Prop :=
  ∀ τ : Gal(K/ℚ), ∃ j, ∀ k, (v j k : K) = τ (v i k)

private lemma exists_balanced (s : Shape) (z : ι → Fin 2 → K)
    (hz : ∀ j, z j 0 ≠ 0) (i : ι)
    (hor : ∀ τ : Gal(K/ℚ), ∃ j, τ (z i 1 / z i 0) = z j 1 / z j 0) :
    ∃ v : ℕ → ι → Fin 2 → 𝓞 K, (∀ n, orbit (v n) i) ∧
      (∀ n j, ∃ a : K, lift (v n j) = a • z j) ∧
      ∀ j (σ : K →+* ℂ), Tendsto (fun n : ℕ ↦ size s σ (lift (v n j)) / (n:ℝ)^2)
        atTop (𝓝 1) := by
  let t (j : ι) := z j 1 / z j 0
  let u (j : ι) := ![1, t j]
  let f (x : ℂ) := (sqrt (s.Q ![1, x]))⁻¹
  have hf (x : ℂ) : f (conj x) = f x := by
    have h : ![1, conj x] = fun k ↦ conj (![1, x] k) := by
      funext k; fin_cases k <;> simp
    simp only [f, h, Shape.Q_conj]
  obtain ⟨h, v, hv, hm, hc⟩ := exists_balancing t u f hf
  have he (n : ℕ) (j : ι) : lift (v n j) = h n (t j) • u j := funext (hv n j)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro n τ
    obtain ⟨j, hj : τ (t i) = t j⟩ := hor τ
    refine ⟨j, fun k ↦ ?_⟩
    rw [hv, hv, map_mul, hm, hj]
    fin_cases k <;> simp [u, hj]
  · intro n j
    use h n (t j) * (z j 0)⁻¹
    rw [he, mul_smul]
    congr 1
    funext k
    fin_cases k <;> simp [u, t, hz, div_eq_inv_mul]
  · intro j σ
    let B := size s σ (u j)
    have hp : 0 < B := size_pos _ _ (Function.ne_iff.mpr ⟨0, one_ne_zero⟩)
    have hf' : f (σ (t j)) = (sqrt B)⁻¹ := by
      have hu : ![1, σ (t j)] = fun k ↦ σ (u j k) := by
        funext k; fin_cases k <;> simp [u]
      dsimp only [f]; rw [hu]
      rfl
    have h' := ((hc j σ).norm.pow 2).mul_const B
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hf', inv_pow,
      sq_sqrt hp.le, inv_mul_cancel₀ hp.ne'] at h'
    refine h'.congr fun n ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_natCast, he, size_smul]
    dsimp only [B]
    ring

private def outer (σ : K →+* ℂ) (y : Fin 2 → K) (r t : Fin 2) : ℂ :=
  conj (σ (y r)) * σ (y t)

omit [NumberField K] in
private lemma outer_eq (s : Shape) (σ : K →+* ℂ) {y z : Fin 2 → K} (hy : y ≠ 0)
    (h : ∃ a : K, z = a • y) (r t : Fin 2) :
    outer σ z r t = (size s σ z:ℂ) * (outer σ y r t / (size s σ y:ℂ)) := by
  obtain ⟨a, rfl⟩ := h
  have hn : (size s σ y:ℂ) ≠ 0 := by exact_mod_cast (size_pos s σ hy).ne'
  rw [size_smul, Complex.ofReal_mul, mul_assoc, mul_div_cancel₀ _ hn,
    Complex.ofReal_pow, ← Complex.conj_mul']
  simp only [outer, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

private def gram (σ : K →+* ℂ) (v : ι → Fin 2 → 𝓞 K) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + Matrix.of (fun r t ↦ ∑ j, outer σ (lift (v j)) r t)

private def scale (L : ℝ) (n : ℕ) := L⁻¹ * ((n:ℝ)^2)⁻¹

omit [NumberField K] in
private lemma tendsto_gram (σ : K →+* ℂ) {L : ℝ} (hL : 0 < L)
    {z : ι → Fin 2 → K} {v : ℕ → ι → Fin 2 → 𝓞 K} (hz : ∀ j, z j ≠ 0)
    (hs : ∀ r t, ∑ j, outer σ (z j) r t / (size s σ (z j):ℂ) = L * s.target r t)
    (hv : ∀ n j, ∃ a : K, lift (v n j) = a • z j)
    (hc : ∀ j, Tendsto (fun n : ℕ ↦ size s σ (lift (v n j)) / (n:ℝ)^2) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (scale L n:ℂ) • gram σ (v n)) atTop (𝓝 s.target) := by
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun t ↦ ?_
  have hi : Tendsto (fun n : ℕ ↦ ((n:ℂ)^2)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using (h.pow 2).ofReal
  have ho (j : ι) :
      Tendsto (fun n : ℕ ↦ ((n:ℂ)^2)⁻¹ * outer σ (lift (v n j)) r t) atTop
        (𝓝 (outer σ (z j) r t / (size s σ (z j):ℂ))) := by
    rw [← one_mul (_ / _), ← Complex.ofReal_one]
    refine (((hc j).ofReal).mul_const _).congr fun n ↦ ?_
    rw [outer_eq s σ (hz j) (hv n j)]
    push_cast; ring
  have h := ((hi.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) r t)).add
    (tendsto_finsetSum Finset.univ (fun j _ ↦ ho j))).const_mul (L:ℂ)⁻¹
  rw [zero_mul, zero_add, hs, inv_mul_cancel_left₀ (by exact_mod_cast hL.ne')] at h
  simpa only [← Finset.mul_sum, ← mul_add, Matrix.smul_apply, scale, gram, Matrix.add_apply,
    Matrix.of_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_assoc] using h

private def rebate (s : Shape) (y : Fin 2 → K) (σ : K →+* ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  log ‖M.det‖ / 2 - log (size s σ y)

private def charge (band : Band) (F : Flag) (c : ℝ) : ℝ :=
  F.psi band - F.w * c

private lemma charge_null {F : Flag} (h : F.Null) (band : Band) (c : ℝ) :
    charge band F c = 0 := by simp [charge, h.psi_eq_zero, h.1]

private lemma input_le (s : Shape) (b : Input K) (hb : b.Bound) :
    wsum (fun v ↦ charge b.band (b.flag v) (b.S v)) ≤
      b.band.width * (ht s (lift b.x) + (𝔼 σ, rebate s (lift b.x) σ (b.Xi σ))
        + 2 * b.band.len + 4 * theta b.band) := by
  have hc := total_wsum (f := fun v ↦ charge b.band (b.flag v) (b.S v))
    (b.finite_psi.sub (b.finite_w.mul_left b.S))
  have h := hc.add ((total_wsum b.finite_δ).mul (2 * b.band.width))
  have he (v) : charge b.band (b.flag v) (b.S v) + 2 * b.band.width * b.δ v =
      (b.flag v).psi b.band + 2 * b.band.width * b.δ v - (b.flag v).w * b.S v := by
    unfold charge; ring
  have he' := (h.congr he).eq
  rw [wsum] at he'
  rw [Input.Bound, he'] at hb
  unfold rebate ht
  rw [Finset.expect_sub_distrib]
  change _ + 2 * b.band.width * wsum (fun v ↦ delta v (lift b.x)) ≤ _ at hb
  unfold Input.j at hb
  linear_combination hb

private lemma padded_le [IsGalois ℚ K] [IsTotallyComplex K] (hsi : SpectralInequality)
    (s : Shape) (band : Band) (F : FinPlace K → Flag) (u : ι → Fin 2 → 𝓞 K) (i : ι)
    (hstable : Stable band F) (hf : ∀ᶠ v in cofinite, (F v).Null)
    (hor : orbit u i)
    (hu : lift (u i) ≠ 0)
    (hfits : ∀ v, (F v).Fits v (lift (u i))) :
    wsum (fun v ↦ charge band (F v) (𝔼 σ, (F v).fee (gram σ u))) ≤
      band.width * (ht s (lift (u i)) + (𝔼 σ, rebate s (lift (u i)) σ (gram σ u))
        + 2 * band.len + 4 * theta band) := by
  choose j hj using hor
  let e := Fintype.equivFin ι
  let L := Matrix.of (Sum.elim (u ∘ ⇑e.symm) (fun _ : Fin 2 ↦ 0))
  let b : Input K := {
    band
    x := u i
    x_ne_zero := fun h ↦ hu (by rw [h]; rfl)
    flag := F
    fits := hfits
    stable := hstable
    finite := eventually_cofinite.mp hf
    m := Fintype.card ι
    L
    slot := fun τ ↦ .inl (e (j τ))
    slot_eq := fun τ k ↦ by simpa [L] using hj τ k
    Ldummy := fun _ _ ↦ rfl
  }
  have hXi (σ) : b.Xi σ = gram σ u := by
    unfold Input.Xi gram
    dsimp only
    congr 1
    ext r t
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simpa [b, L, outer, lift] using e.symm.sum_comp (fun i ↦ outer σ (lift (u i)) r t)
  simpa only [Input.S, hXi] using input_le s b (hsi b)

omit [NumberField K] in
private lemma tendsto_rebate {L : ℝ} (hL : 0 < L) (σ : K →+* ℂ)
    {y : ℕ → Fin 2 → K} {M : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : Tendsto (fun n ↦ log ‖(M n).det‖ / 2 + log (scale L n)) atTop (𝓝 0))
    (hy : Tendsto (fun n ↦ size s σ (y n) / (n:ℝ)^2) atTop (𝓝 1)) :
    Tendsto (fun n ↦ rebate s (y n) σ (M n)) atTop (𝓝 (log L)) := by
  have h' := (h.sub (hy.log one_ne_zero)).add_const (log L)
  rw [log_one, sub_zero, zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [hy.eventually_ne one_ne_zero] with n hn
  rw [div_ne_zero_iff] at hn
  rw [rebate, scale, log_div hn.1 hn.2, log_mul (inv_ne_zero hL.ne') (inv_ne_zero hn.2),
    log_inv, log_inv]
  ring

private lemma tendsto_mean {ι : Type} [Fintype ι] [Nonempty ι] {f : ℕ → ι → ℝ} {a : ℝ}
    (h : ∀ i, Tendsto (fun n ↦ f n i) atTop (𝓝 a)) :
    Tendsto (fun n ↦ 𝔼 i, f n i) atTop (𝓝 a) := by
  suffices Tendsto (fun n ↦ 𝔼 i, f n i) atTop (𝓝 (𝔼 _i : ι, a)) by
    rwa [Finset.expect_const Finset.univ_nonempty] at this
  simp only [Finset.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun i _ ↦ h i)).div_const _

private lemma eventually_ne {y : ℕ → Fin 2 → K}
    (h : ∀ σ : K →+* ℂ, Tendsto (fun n ↦ size s σ (y n) / (n:ℝ)^2) atTop (𝓝 1)) :
    ∀ᶠ n in atTop, y n ≠ 0 := by
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  filter_upwards [(h σ).eventually_ne one_ne_zero] with n hn he
  exact hn (by simp [he, size, Shape.Q])

/-- Stable frame bound. -/
theorem stable_le [IsGalois ℚ K] [IsTotallyComplex K] (hsi : SpectralInequality)
    (band : Band) (F : FinPlace K → Flag) {y : Fin 2 → K} {L : ℝ}
    (hy : Framed s y L)
    (hstable : Stable band F) (hf : ∀ᶠ v in cofinite, (F v).Null)
    (hfits : ∀ v, (F v).Fits v y) :
    wsum (fun v ↦ (F v).psi band - (F v).w * s.penalty (F v)) ≤
      band.width * (ht s y + log L + 2 * band.len + 4 * theta band) := by
  obtain ⟨hL, ι, _, z, ⟨i, rfl⟩, hz, hor, hs⟩ := hy
  have hz' (j) : z j ≠ 0 := Function.ne_iff.mpr ⟨0, hz j⟩
  obtain ⟨u, hor', hu, hc⟩ := exists_balanced s z hz i hor
  have hpos : ∀ᶠ n in atTop, 0 < scale L n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold scale; positivity
  have hh (σ) := s.tendsto_fees hpos
    (tendsto_gram σ hL hz' (hs σ) hu (fun j ↦ hc j σ))
  have hl :
      Tendsto (fun n ↦ wsum (fun v ↦ charge band (F v) (𝔼 σ, (F v).fee (gram σ (u n)))))
        atTop (𝓝 (wsum fun v ↦ charge band (F v) (s.penalty (F v)))) := by
    refine tendsto_wsum (fun v ↦ ?_) ?_
    · exact tendsto_const_nhds.sub ((tendsto_mean (fun σ ↦ (hh σ).2 (F v))).const_mul _)
    filter_upwards [hf] with v hv
    simp [charge_null hv]
  have hr :
      Tendsto (fun n ↦ 𝔼 σ, rebate s (lift (u n i)) σ (gram σ (u n))) atTop (𝓝 (log L)) :=
    tendsto_mean (fun σ ↦ tendsto_rebate hL σ (hh σ).1 (hc i σ))
  refine le_of_tendsto_of_tendsto hl
    ((((hr.const_add _).add_const _).add_const _).const_mul _) ?_
  filter_upwards [eventually_ne (hc i)] with n hn
  obtain ⟨a, ha⟩ := hu n i
  have ha' : a ≠ 0 := fun he ↦ hn (by rw [ha, he, zero_smul])
  have hht : ht s (lift (u n i)) = ht s (z i) := by rw [ha, ht_smul s ha' (hz' i)]
  rw [← hht]
  apply padded_le hsi s band F _ _ hstable hf (hor' n) hn
  rw [ha]
  exact fun v ↦ (hfits v).smul ha'

end OAI.NumberTheory.Beal.Cyclic.Bridge
