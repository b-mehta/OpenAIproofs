module

public import OAI.NumberTheory.Beal.Cyclic.LocalRoot
public import OAI.NumberTheory.Beal.Cyclic.Cover
public import OAI.NumberTheory.Beal.Cyclic.Local
public import OAI.NumberTheory.Beal.Cyclic.Shape
public import OAI.NumberTheory.Beal.Jets
public import OAI.NumberTheory.Beal.Jets.Peel
public import OAI.NumberTheory.Beal.Cyclic.LocalBridge
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.Cyclic.Score
public import OAI.NumberTheory.Beal.Spectral.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.LinearCombination

section
-- merged from OAI.NumberTheory.Beal.Cyclic.LocalNearest

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Finset

variable {p : ℕ} [Fact p.Prime] {s : Shape} {w z x : PadicAlgCl p} {b : Bool}

theorem Root.rotate_pow (hw : s.Root w) : (w^2) ^ s.n = 1 := by
  cases s <;> simp [n, Root, e] at * <;> grind

private def geom (s : Shape) (z y : PadicAlgCl p) :=
  ∑ j ∈ range s.n, z ^ j * y ^ (s.n - 1 - j)

private theorem sum_geom (hw : s.Root w) (z x : PadicAlgCl p) :
    ∑ i ∈ range s.n, geom s z (x * (w^2)^i) = s.n * z ^ (s.n - 1) := by
  cases s <;> norm_num [geom, n, sum_range_succ, Root, e] at * <;> grind

theorem exact_target (hx : x ^ s.n = ε b) : JExact x 0 (0 - 1) := by
  have h : JExact (x ^ s.n) 0 (0 - 0) := by
    rw [hx, sub_self]
    exact exact_eps p b
  have h' := h.of_pow (s.val_n p)
  rw [zero_div, sub_zero] at h'
  exact h'.mono (by linarith [s.wild_le p])

theorem nearest (hw : s.Root w) (hx : x ^ s.n = ε b)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1)) (hm : s.wild p < m) :
    ∃ i : ℕ, JBound (z - x * (w^2)^i) (m - s.wild p) (m - s.wild p - 1) := by
  have ht := (exact_eps p b).val.add_of_lt hz.val ((s.wild_nonneg p).trans_lt hm)
  rw [add_sub_cancel] at ht
  have hunit := ht.of_pow s.n_pos.ne'
  rw [zero_div] at hunit
  have hn : (range s.n).Nonempty := ⟨0, mem_range.mpr s.n_pos⟩
  obtain ⟨i, _, hi⟩ := (le_sup'_iff hn).mp
    (hn.norm_sum_le_sup'_norm (fun j ↦ geom s z (x * (w^2)^j)))
  rw [sum_geom hw] at hi
  have hx' : (x * (w^2)^i) ^ s.n = ε b := by
    rw [mul_pow, hx, pow_right_comm, hw.rotate_pow, one_pow, mul_one]
  rw [← hx'] at hz
  refine ⟨i, hz.peel (exact_target hx') (s.val_n p) (s.wild_le p) ?_ hm⟩
  have hv := (s.val_n p).mul (hunit.pow (s.n - 1))
  rw [mul_zero, add_zero] at hv
  apply hv.cancel_left
  rw [add_sub_cancel]
  apply hz.val.of_norm_le
  rw [norm_mul, ← geom_sum₂_mul, norm_mul (∑ _ ∈ _, _)]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Cyclic.Gain

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Spectral MeasureTheory Set

variable {q : ℝ}

/-- Use logarithmic frequency `t = log u`. -/
theorem psi_freq (F : Flag) (hq : 1 < q) :
    F.psi (freq q hq) = ∫ t in -log q..0,
      min F.w (min (2 * F.c * exp (-t) - F.w) (F.d * exp (-t))) := by
  have hpre : exp ⁻¹' (freq q hq) = Set.Ico (-log q) 0 := by
    ext t
    change (q⁻¹ ≤ exp t ∧ exp t < 1) ↔ -log q ≤ t ∧ t < 0
    rw [← exp_le_exp (x := -log q), ← exp_lt_exp (x := t),
      exp_neg, exp_log (zero_lt_one.trans hq), exp_zero]
  rw [Flag.psi, setIntegral_map (by rw [Band.coe_eq]; exact measurableSet_Ico)
    (by fun_prop) (by fun_prop), hpre, integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [log_pos hq])]
  simp only [div_eq_mul_inv, exp_neg]

private theorem integral_exp_neg (x a b : ℝ) :
    (∫ t in a..b, x * exp (-t)) = x * (exp (-a) - exp (-b)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, integral_exp]

/-- Oriented integral comparison: `g` minorizes `f` up to the crossing,
majorizes it afterwards. -/
private theorem up_to_crossing (a b : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t ≤ b, g t ≤ f t) (h₂ : ∀ t ≥ b, f t ≤ g t) :
    (∫ t in a..b, g t) ≤ ∫ t in a..b, f t := by
  rcases le_total a b with h | h
  · exact intervalIntegral.integral_mono_on h (hg.intervalIntegrable ..)
      (hf.intervalIntegrable ..) (fun t ht ↦ h₁ t ht.2)
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a,
      neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on h (hf.intervalIntegrable ..)
      (hg.intervalIntegrable ..) (fun t ht ↦ h₂ t ht.1)

private theorem integral_min (a : ℝ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    (log x - log w - a)*w + w - x ≤ ∫ t in a..0, min w (x * exp (-t)) := by
  let b := log x - log w
  have hcross : x * exp (-b) = w := by
    dsimp [b]
    rw [neg_sub, exp_sub, exp_log hx, exp_log hw, mul_div_cancel₀ _ hx.ne']
  let f := fun t ↦ min w (x * exp (-t))
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ := up_to_crossing a b f (fun _ ↦ w) hf continuous_const
    (fun _ ht ↦ le_min le_rfl (hcross.ge.trans (by gcongr))) (fun _ _ ↦ min_le_left ..)
  have h₂ := up_to_crossing 0 b (fun t ↦ x * exp (-t)) f (by fun_prop) hf
    (fun _ _ ↦ min_le_right ..)
    (fun _ ht ↦ le_min ((by gcongr : _ ≤ x * exp (-b)).trans hcross.le) le_rfl)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  rw [integral_exp_neg, mul_sub, hcross, neg_zero, exp_zero, mul_one] at h₂
  change (b - a)*w + w - x ≤ ∫ t in a..0, f t
  linear_combination h₁ + h₂ -
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable a 0) (hf.intervalIntegrable 0 b)

theorem Credible.zero {F : Flag} (hq : 1 < q) (σ : ℝ)
    (hw : F.w = 0) (hd : F.d ≤ 0)
    {g : ℝ} (hg : g ≤ F.d) :
    Credible F σ q hq g := by
  have hc := F.c_nonneg
  constructor
  · rw [psi_freq, hw, zero_mul, sub_zero]
    have h (t : ℝ) : min 0 (min (2 * F.c * exp (-t) - 0) (F.d * exp (-t))) =
        F.d * exp (-t) := by
      have hn := mul_nonpos_of_nonpos_of_nonneg hd (exp_pos (-t)).le
      rw [sub_zero, min_eq_right (hn.trans (by positivity)), min_eq_right hn]
    simp_rw [h]
    rw [integral_exp_neg, neg_neg, exp_log (zero_lt_one.trans hq), neg_zero, exp_zero,
      mul_comm F.d]
    exact mul_le_mul_of_nonneg_left hg (by linarith)
  · intro h
    exact (ne_of_gt h hw).elim
  · rw [hw]
    positivity
  · rw [hw, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hg.trans hd)

private theorem psi_split (F : Flag) (hq : 1 < q) :
    F.psi (freq q hq) = ((∫ t in -log q..0, min F.w (F.d * exp (-t))) +
      ∫ t in -log q..0, min F.w ((2 * F.c - F.d) * exp (-t))) - log q * F.w := by
  have hi (x : ℝ) : IntervalIntegrable (fun t ↦ min F.w (x * exp (-t))) volume (-log q) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [psi_freq, ← intervalIntegral.integral_add (hi _) (hi _),
    show log q * F.w = ∫ _t in -log q..0, F.w by simp,
    ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [sub_mul]
  have h := mul_le_mul_of_nonneg_right F.d_le (exp_pos (-t)).le
  grind

def chosenW (q σ c d : ℝ) : ℝ :=
  exp (-σ / 2) * sqrt q * sqrt (d * (2*c-d))

theorem chosenW_nonneg (q σ c d : ℝ) : 0 ≤ chosenW q σ c d := by
  unfold chosenW; positivity

theorem Credible.chosen {F : Flag} (hq : 1 < q) {σ : ℝ} (hσ : 0 ≤ σ)
    (hw : F.w = chosenW q σ F.c F.d) (hd : 0 ≤ F.d)
    {g : ℝ} (hg : g ≤ Shape.score q σ F.c F.d) :
    Credible F σ q hq g := by
  have hq' : 0 < q := zero_lt_one.trans hq
  change g ≤ 2 * (chosenW q σ F.c F.d - F.c) / (q - 1) at hg
  rw [← hw, le_div_iff₀' (sub_pos.mpr hq)] at hg
  have hc := F.c_nonneg
  rcases hd.eq_or_lt with hd | hd
  · have hw' : F.w = 0 := by simp [hw, chosenW, ← hd]
    exact Credible.zero hq σ hw' hd.ge (by nlinarith)
  have hd' : 0 < 2 * F.c - F.d := by linarith [F.d_le]
  have hw' : 0 < F.w := by rw [hw]; unfold chosenW; positivity
  have hupper : F.w ≤ sqrt q * exp (-σ / 2) * F.c := by
    rw [hw, chosenW, mul_comm (sqrt q)]
    gcongr
    rw [Real.sqrt_le_left hc]
    nlinarith [sq_nonneg (F.c - F.d)]
  constructor
  · apply hg.trans
    have hlog : log F.w =
        -σ / 2 + log q / 2 + (log F.d + log (2 * F.c - F.d)) / 2 := by
      rw [hw, chosenW, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_exp, log_sqrt hq'.le,
        log_sqrt (by positivity), log_mul hd.ne' hd'.ne']
    rw [psi_split]
    linear_combination integral_min (-log q) hd hw' + integral_min (-log q) hd' hw' +
      2 * F.w * hlog
  · exact fun _ ↦ hσ
  · exact hupper
  · apply hg.trans
    have hlow : (1 / sqrt q) * F.w ≤ F.c := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact hupper.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (by linarith))) hc)
    linear_combination 2 * hlow

end OAI.NumberTheory.Beal.Cyclic
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Cyclic.LocalWitness

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

/-- A spectral flag with only its matrix specified. -/
def bare (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1) : Flag where
  mat := M
  det := hM
  w := 0
  c := 0
  d := 0
  w_nonneg := le_rfl
  c_nonneg := le_rfl
  d_le := le_rfl

theorem log_prime_pos (p : ℕ) [Fact p.Prime] : 0 < log p :=
  log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- Given a pivot-valid flag, the pivot controls the matrix-row norm. -/
private theorem norm_pivot (F : Flag) (z : Fin 2 → PadicAlgCl p)
    (h : ‖F.cross z‖ ≤ ‖F.pivot z‖) :
    max ‖z 0‖ ‖z 1‖ = ‖F.pivot z‖ := by
  have aux (x : PadicAlgCl p) (i : ℤ) : ‖x * i‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by simpa [VBound] using (JBound.intCast (p:=p) i).val)
  have hh (i) : ‖z i‖ ≤ ‖F.pivot z‖ := by
    conv_lhs => rw [F.coords z i]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (aux ..) ((aux ..).trans h))
  apply le_antisymm (max_le (hh 0) (hh 1))
  rw [Flag.pivot, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le_max (aux ..) (aux ..)

def Witness (s : Shape) {q : ℝ} (hq : 1 < q) (w z : PadicAlgCl p) (g : ℝ) : Prop :=
  s.corr w z ≤ s.vd p * log p ∧
    ∃ F : Flag,
      F.FitsLocal (s.row w z) ∧
      Credible F (s.penalty F) q hq (g * log p - 2 * s.corr w z) ∧
      (0 < F.w → F.cross (s.row w z) ≠ 0) ∧
      (p ≠ s.n → ‖z ^ s.n - 1‖ = 1 → ‖z ^ s.n + 1‖ = 1 →
        g ≤ 0 ∧ (g = 0 → F.Null))

variable {s : Shape} {q : ℝ} {w z : PadicAlgCl p} {g a : ℝ}

theorem corr_eq {t b : ℝ} {F : Flag} (hz : VExact p z t)
    (hp : VExact p (F.pivot (s.row w z)) b)
    (hc : VBound p (F.cross (s.row w z)) b) :
    s.corr w z = (b - min 0 t) * log p := by
  have h := hp.log_eq
  have h' := hz.log_eq
  rw [div_eq_iff (log_prime_pos p).ne'] at h h'
  rw [corr, norm_pivot F _ (hc.trans hp.ge)]
  rcases le_total ‖z‖ 1 with hz' | hz'
  · have ht := hz.bound_iff.mp (by simpa [VBound] using hz' : VBound p z 0)
    rw [max_eq_left hz', min_eq_left ht, log_one]
    linear_combination h
  · have ht := (VExact.one (K := PadicAlgCl p) (p:=p)).bound_iff.mp
      (hz.bound.of_norm_le (by simpa using hz'))
    rw [max_eq_right hz', min_eq_right ht]
    linear_combination h - h'

theorem Witness.zero (hq : 1 < q)
    (hcorr : s.corr w z = a * log p) (ha : a ≤ s.vd p)
    (F : Flag) (hp : F.pivot (s.row w z) ≠ 0)
    (hd : g - 2*a ≤ 0) (hs : JBound (F.slope (s.row w z)) 0 (g - 2*a)) :
    s.Witness hq w z g := by
  have hl := log_prime_pos p
  let F' : Flag := { bare F.mat F.det with
    d := (g - 2*a) * log p
    d_le := mul_nonpos_of_nonpos_of_nonneg hd hl.le }
  refine ⟨by rw [hcorr]; gcongr, F', ⟨hp, ?_⟩, ?_, fun h ↦ (lt_irrefl 0 h).elim, ?_⟩
  · change JBound (F.slope _) (0 / _) ((g - 2*a) * _ / _)
    rwa [zero_div, mul_div_cancel_right₀ _ hl.ne']
  · exact Credible.zero hq _ rfl F'.d_le (by rw [hcorr]; dsimp [F']; exact le_of_eq (by ring))
  · intro hn _ _
    have h : s.vd p = 0 := by cases s <;> simp [vd, wild, hn]
    exact ⟨by linarith, fun hg ↦ ⟨rfl, rfl, mul_eq_zero_of_left (by linarith) _⟩⟩

theorem Witness.mark (hq : 1 < q)
    (hcorr : s.corr w z = a * log p) (ha : a ≤ s.vd p)
    (F : Flag) (hp : F.pivot (s.row w z) ≠ 0)
    (hn : F.cross (s.row w z) ≠ 0) (hσ : 0 ≤ s.penalty F)
    {c d : ℝ} (hd : 0 ≤ d) (hc : d ≤ c)
    (hs : JBound (F.slope (s.row w z)) c d)
    (hg : g ≤ 2*a + score q (s.penalty F) c d)
    (b : Bool) (hclose : ‖z ^ s.n - ε b‖ < 1) :
    s.Witness hq w z g := by
  have hl := log_prime_pos p
  let F' : Flag := { F with
    c := log p * c
    d := log p * d
    w := chosenW q (s.penalty F) (log p * c) (log p * d)
    w_nonneg := chosenW_nonneg ..
    c_nonneg := mul_nonneg hl.le (hd.trans hc)
    d_le := by gcongr }
  refine ⟨by rw [hcorr]; gcongr, F', ⟨hp, ?_⟩, ?_, fun _ ↦ hn, ?_⟩
  · change JBound (F.slope _) (_ * c / _) (_ * d / _)
    rwa [mul_div_cancel_left₀ _ hl.ne', mul_div_cancel_left₀ _ hl.ne']
  · apply Credible.chosen hq hσ rfl (mul_nonneg hl.le hd)
    change _ ≤ score q (s.penalty F) (log p * c) (log p * d)
    rw [hcorr, score_scale _ _ _ _ hl.le]
    linear_combination (log p) * hg
  · intro _ h₁ h₂
    exact (hclose.ne (by cases b <;> simpa [ε])).elim

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Cyclic.Directions

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

/-- Square of the content has good jet bounds even at a square long
flag at `p = 2`. -/
structure Content (M : PadicAlgCl p) (r δ : ℝ) : Prop where
  jet : JExact M r (2*r - δ - 1)
  sq : JExact (M^2) (2*r) (2*r - 1)

theorem Content.of_loss {M : PadicAlgCl p} {r δ : ℝ}
    (h : JExact M r (r - 1)) (hr : r ≤ δ) : Content M r δ := by
  refine ⟨h.mono (by linarith), ?_⟩
  exact_mod_cast h.pow_loss 2

theorem Content.rotate {M w : PadicAlgCl p} {r δ : ℝ}
    (h : Content M r δ) (hw : JExact w 0 (0 - 1)) (hr : r ≤ δ) :
    Content (w*M) r δ := by
  constructor
  · have hm := hw.mul h.jet
    rw [zero_add] at hm
    exact hm.mono (le_min (by linarith) (by linarith))
  · rw [mul_pow]
    simpa only [mul_zero, zero_add] using (hw.pow_loss 2).mul_loss h.sq

structure TargetRow (s : Shape) (w x : PadicAlgCl p) (b : Bool)
    (F : Flag) (M : PadicAlgCl p) : Prop where
  pow : x ^ s.n = ε b
  penalty : s.penalty F = s.weightLog b
  left : 1 - x = M * F.α 0
  right : w + s.vel w * x = M * F.α 1
  content : Content M (s.vf p b) (s.vd p)

def HasTarget (s : Shape) (w x : PadicAlgCl p) (b : Bool) : Prop :=
  ∃ F M, s.TargetRow w x b F M

variable {s : Shape} {w x : PadicAlgCl p} {b : Bool}

theorem HasTarget.step (h : s.HasTarget w x b) (hw : s.Root w) :
    s.HasTarget w (x * w^2) b := by
  obtain ⟨F, M, h⟩ := h
  let F' := bare (F.mat * !![-(s.e : ℤ), 1; -1, 0]) (by rw [Matrix.det_mul, F.det]; simp [Matrix.det_fin_two])
  have ha : F'.α 0 = F.α 0 * -s.e - F.α 1 := by
    simp [F', Flag.α, bare, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hb : F'.α 1 = F.α 0 := by
    simp [F', Flag.α, bare, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨F', w*M, ?_, ?_, ?_, ?_, h.content.rotate hw.loss (s.vf_le p b)⟩
  · rw [mul_pow, h.pow, hw.rotate_pow, mul_one]
  · rw [← h.penalty]
    simp only [penalty, ha, hb]
    push_cast
    ring_nf
  · rw [ha]
    push_cast
    have hr := h.right
    unfold vel at hr
    unfold Root at hw
    linear_combination hw - w * (s.e : PadicAlgCl p) * h.left - w * hr
  · rw [hb]
    unfold vel
    unfold Root at hw
    linear_combination w * h.left + x*w * hw

theorem HasTarget.rotate (h : s.HasTarget w x b) (hw : s.Root w) (i : ℕ) :
    s.HasTarget w (x * (w^2)^i) b := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.step hw

private theorem short (hw : s.Root w) : s.HasTarget w 1 true := by
  refine ⟨bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two]), s.det w,
    by rw [one_pow]; rfl, ?_, ?_, ?_, Content.of_loss hw.jet_det le_rfl⟩
  · cases s <;> norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    · rw [log_sqrt (by norm_num), Real.log_four_eq]
      ring
    · rw [log_div (by norm_num) (by norm_num), Real.log_four_eq, log_sqrt (by norm_num)]
      ring
  · simp [Flag.α, bare]
  · simp [Flag.α, bare, det]

private theorem long_hex (w : PadicAlgCl p) : hex.HasTarget w (-1) false := by
  refine ⟨bare !![2, -1; 1, 0] (by simp [Matrix.det_fin_two]), 1,
    by norm_num [n, ε], ?_, ?_, ?_,
    Content.of_loss (JExact.one.mono (by show (0:ℝ) - 1 ≤ 0; norm_num)) (hex.vd_nonneg p)⟩
  · norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    rw [show (12:ℝ) = 4*3 by norm_num, log_mul (by norm_num) (by norm_num), Real.log_four_eq,
      log_sqrt (by norm_num)]
    ring
  · norm_num [Flag.α, bare]
  · simp [Flag.α, bare, vel, e]

private theorem long_square (hw : square.Root w) : square.HasTarget w w false := by
  have hh := hw
  simp [Root, e] at hh
  refine ⟨bare !![1, -1; 0, 1] (by simp [Matrix.det_fin_two]), 1 - w,
    by simp [n, ε]; linear_combination hh, ?_, ?_, ?_, ?_⟩
  · norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    rw [log_sqrt (by norm_num), Real.log_four_eq]
    ring
  · simp [Flag.α, bare]
  · simp [Flag.α, bare, vel, e]
    linear_combination hh
  · have hs : JExact ((1-w)^2) (square.vd p) (square.vd p - 1) := by
      have hi : (1-w)^2 = -(square.det w) := by
        simp [det, vel, e]; linear_combination hh
      rw [hi]
      exact hw.jet_det.neg
    change Content _ (square.vd p / 2) _
    constructor
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_self]
      apply (((JExact.one.mono (by norm_num)).bound).sub hw.loss.bound).exact
      simpa using hs.val.of_pow (by decide)
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hs

theorem exists_target (hw : s.Root w) (b : Bool) : ∃ x, s.HasTarget w x b := by
  cases b
  · cases s
    · exact ⟨_, long_square hw⟩
    · exact ⟨_, long_hex w⟩
  · exact ⟨_, short hw⟩

theorem exists_near_target {z : PadicAlgCl p} (hw : s.Root w)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1)) (hm : s.wild p < m) :
    ∃ x F M, s.TargetRow w x b F M ∧
      JBound (z - x) (m - s.wild p) (m - s.wild p - 1) := by
  obtain ⟨x, hx⟩ := exists_target hw b
  have hp : x ^ s.n = ε b := by obtain ⟨_, _, ht⟩ := hx; exact ht.pow
  obtain ⟨i, hi⟩ := nearest hw hp hz hm
  obtain ⟨F, M, ht⟩ := hx.rotate hw i
  exact ⟨_, F, M, ht, hi⟩

theorem weightLog_nonneg (s : Shape) (b : Bool) : 0 ≤ s.weightLog b := by
  cases s <;> cases b <;> simp only [weightLog] <;>
    first | exact le_rfl | exact div_nonneg (log_nonneg (by norm_num)) (by norm_num)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Cyclic.LocalInactive

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

/-- Slope estimate from the jet Wronskian. -/
theorem JBound.of_wronskian {x y : PadicAlgCl p} {b d : ℝ}
    (hx : VExact p x b) (hy : VBound p y b)
    (hd : d ≤ 0)
    (h : ∀ j : Jet p, VBound p (x * j.D y - y * j.D x) (2*b+d)) :
    JBound (y / x) 0 d := by
  rw [div_eq_mul_inv]
  refine ⟨by simpa using hy.mul hx.inv.bound, fun j ↦ ?_⟩
  have hh := (j.proxy hy).mul ((j.proxy hx.bound).inv hx)
  rw [add_neg_cancel] at hh
  rw [hh.der_iff hd]
  have hf := (hx.coe.inv.pow 2).bound.mul (h j)
  rw [Nat.cast_ofNat, mul_neg, neg_add_cancel_left] at hf
  apply hf.congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := hx.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring

namespace Cyclic.Shape

open Spectral

variable {s : Shape} {w z : PadicAlgCl p} {t D g : ℝ}

private theorem wronskian (hw : s.Root w)
    (hz : JExact z t (t - D))
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|)
    (j : Jet p) :
    VBound p (s.row w z 0 * j.D (s.row w z 1) -
      s.row w z 1 * j.D (s.row w z 0)) (2 * min 0 t + g) := by
  rw [row_zero, row_one]
  have hn := s.vd_nonneg p
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy w 0 (-s.vd p) :=
    ⟨hw.jet.bound.der_val, by rw [sub_zero]; exact hw.jet.der j⟩
  have hvlock : j.Proxy (s.vel w) 0 (-s.vd p) :=
    ⟨hw.jet_vel.der_val, by rw [sub_zero]; exact hw.jet_vel.der j⟩
  have hz' := j.proxy hz.val.bound
  have hx := (Jet.Proxy.one.mono hmin).sub (hz'.mono hmin')
  have hy := (hwlock.mono (show -s.vd p + min 0 t ≤ _ by linarith)).add
    (hvlock.mul (hz'.mono hmin'))
  have herr := (hx.val.coe.mul hy.err).sub_min (hy.val.coe.mul hx.err)
  have hmain := hw.val_det.coe.bound.mul (hz.der j)
  apply ((herr.mono (show 2 * min 0 t + g ≤ _ from le_min (by linarith) (by linarith))).add
    (hmain.mono ?_)).congr
  · simp only [det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hg'
      linarith
    · rw [abs_of_nonpos h] at hg'
      linarith

private theorem row_depth (hw : s.Root w) (hz : VExact p z t) (hne : z ^ s.n ≠ 1) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ s.vd p ∧
      VBound p (s.row w z 0) b ∧ VBound p (s.row w z 1) b ∧
      (VExact p (s.row w z 0) b ∨ VExact p (s.row w z 1) b) := by
  rw [row_zero, row_one]
  have hw' := hw.jet.val.bound
  have hv := hw.jet_vel.val
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hv.mul hz.bound)
  rw [zero_add] at h₁
  have hx : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hne)
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1-z) b ∧ VBound p (w + s.vel w * z) b ∧
      (VExact p (1-z) b ∨ VExact p (w + s.vel w * z) b) := by
    rcases le_total ‖w + s.vel w * z‖ ‖1-z‖ with h | h
    · obtain ⟨b, hb⟩ := VExact.exists (p:=p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · obtain ⟨b, hb⟩ := VExact.exists (p:=p)
        (norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h))
      exact ⟨b, hb.bound_iff.mp h₁, hb.bound.of_norm_le h, hb.bound, Or.inr hb⟩
  refine ⟨b, hb, ?_, hb₀, hb₁, he⟩
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff]
  constructor
  · rw [← hw.val_det.bound_iff]
    have h := hv.mul hb₀
    rw [zero_add] at h
    exact (hb₁.add h).congr (by unfold det; ring)
  · rw [← (hw.val_det.mul hz).bound_iff]
    have h := hw'.mul hb₀
    rw [zero_add] at h
    exact (hb₁.sub h).congr (by unfold det; ring)

private theorem inactive_aux {q : ℝ} (hq : 1 < q) (hw : s.Root w)
    (hz : JExact z t (t - D)) (hne : z ^ s.n ≠ 1)
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|) :
    s.Witness hq w z g := by
  obtain ⟨b, blo, bhi, hx, hy, he⟩ := row_depth hw hz.val hne
  have hd : g - 2*(b - min 0 t) ≤ 0 := by linarith [s.vd_nonneg p]
  have h (j : Jet p) := (wronskian hw hz hg hg' j).mono
    (show 2*b + (g - 2*(b - min 0 t)) ≤ _ by linarith)
  rcases he with he | he
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (s.row w z) = s.row w z 0 := by simp [F, bare, Flag.pivot, Flag.β]
    have hc : F.cross (s.row w z) = s.row w z 1 := by simp [F, bare, Flag.cross, Flag.α]
    have he' : VExact p (F.pivot (s.row w z)) b := by rwa [hp]
    apply Witness.zero hq (corr_eq hz.val he' (by rwa [hc])) bhi F he'.ne hd
    rw [Flag.slope, hc, hp]
    exact JBound.of_wronskian he hy hd h
  · let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (s.row w z) = s.row w z 1 := by simp [F, bare, Flag.pivot, Flag.β]
    have hc : F.cross (s.row w z) = -(s.row w z 0) := by simp [F, bare, Flag.cross, Flag.α]
    have he' : VExact p (F.pivot (s.row w z)) b := by rwa [hp]
    apply Witness.zero hq (corr_eq hz.val he' (by rw [hc]; exact hx.neg)) bhi F he'.ne hd
    rw [Flag.slope, hc, hp, neg_div]
    exact (JBound.of_wronskian he hx hd (fun j ↦ by simpa using (h j).neg)).neg

theorem witness_inactive {q m : ℝ} (hq : 1 < q) (hw : s.Root w) (hne : z ^ s.n ≠ 1)
    (hz : JExact (z ^ s.n) m (m - D))
    (hg : g ≤ min (-s.vd p) (s.vd p - s.wild p - D + |m| / s.n)) :
    s.Witness hq w z g := by
  have h := hz.of_pow (s.val_n p)
  rw [sub_sub] at h
  obtain ⟨hg, hg'⟩ := le_min_iff.mp hg
  apply inactive_aux hq hw h hne hg
  rw [abs_div, Nat.abs_cast]
  linarith

end Cyclic.Shape
end OAI.NumberTheory.Beal
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

namespace Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime] {s : Shape} {b : Bool}
  {w x z M : PadicAlgCl p} {F : Flag}

namespace TargetRow

theorem cross_eq (h : s.TargetRow w x b F M) (z : PadicAlgCl p) :
    M * F.cross (s.row w z) = s.det w * (z - x) := by
  rw [Flag.cross, row_zero, row_one, det, mul_sub, ← mul_assoc, ← mul_assoc M,
    ← h.left, ← h.right]
  ring

theorem pivot_err (h : s.TargetRow w x b F M) (hw : s.Root w)
    {t : ℝ} (hz : JBound (z - x) t (t - 1)) :
    JBound (F.pivot (s.row w z) - M) t (t - 1) := by
  have he : F.pivot (s.row w z) - M =
      (z - x) * (-(F.β 1 : PadicAlgCl p) - s.vel w * F.β 0) := by
    rw [Flag.pivot, row_zero, row_one]
    linear_combination (F.β 1 : PadicAlgCl p)*h.left - (F.β 0 : PadicAlgCl p)*h.right +
      M * F.det_cast (R := PadicAlgCl p)
  have hi (i) : JBound (F.β i : PadicAlgCl p) 0 (0 - 1) :=
    (JBound.intCast _).mono le_rfl (by norm_num)
  have hv : JBound (s.vel w) 0 (0 - 1) :=
    hw.jet_vel.mono le_rfl (by linarith [s.vd_le p])
  have hr := hv.mul_loss (hi 0)
  rw [add_zero] at hr
  rw [he]
  simpa only [add_zero] using hz.mul_loss ((hi 1).neg.sub hr)

private theorem denom {P : PadicAlgCl p} {t r δ : ℝ}
    (h : Content M r δ) (he : JBound (P - M) t (t - 1)) (hr : r ≤ δ) (ht : δ < t) :
    JExact (M * P) (2*r) (2*r - 1) := by
  rw [show M * P = M^2 + M * (P - M) by ring]
  exact (h.sq.add_of_lt (h.jet.bound.mul he) (by linarith)).mono
    (le_min le_rfl (le_min (by linarith) (by linarith)))

theorem slope (h : s.TargetRow w x b F M) (hw : s.Root w)
    {m : ℝ} (hz : JBound (z - x) (m - s.wild p) (m - s.wild p - 1))
    (ht : s.vd p < m - s.wild p) :
    JBound (F.slope (s.row w z)) (s.depth p b m) (s.depth p b m - 1) := by
  have hd := denom h.content (h.pivot_err hw hz) (s.vf_le p b) ht
  rw [Flag.slope, ← mul_div_mul_left _ _ h.content.jet.val.ne, h.cross_eq, mul_comm (s.det w)]
  exact (hz.mul_loss hw.jet_det.bound).div_loss hd

end TargetRow

private theorem active_slope (hw : s.Root w)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1))
    (ht : s.vd p < m - s.wild p) (hne : z ^ s.n ≠ ε b) :
    s.corr w z = s.vf p b * log p ∧ ‖z ^ s.n - ε b‖ < 1 ∧
    ∃ F : Flag, s.penalty F = s.weightLog b ∧
      F.pivot (s.row w z) ≠ 0 ∧ F.cross (s.row w z) ≠ 0 ∧
      JBound (F.slope (s.row w z)) (s.depth p b m) (s.depth p b m - 1) := by
  have ht' := (s.vd_nonneg p).trans_lt ht
  obtain ⟨x', F', M', h, hx⟩ := exists_near_target hw hz (sub_pos.mp ht')
  have hs := h.slope hw hx ht
  have hp := h.content.jet.val.add_of_lt (h.pivot_err hw hx).val ((s.vf_le p b).trans_lt ht)
  have hu := (exact_target h.pow).val.add_of_lt hx.val ht'
  rw [add_sub_cancel] at hp hu
  refine ⟨?_, ?_, F', h.penalty, hp.ne, ?_, hs⟩
  · have hc := (hs.val.mono (s.depth_pos p b ht).le).mul hp.bound
    rw [Flag.slope, div_mul_cancel₀ _ hp.ne, zero_add] at hc
    simpa using corr_eq hu hp hc
  · simpa using VExact.one.norm_lt hz.val (by linarith [s.wild_nonneg p])
  · intro he
    have he' := h.cross_eq z
    rw [he, mul_zero] at he'
    exact (mul_ne_zero hw.val_det.ne (sub_ne_zero.mpr (by rintro rfl; exact hne h.pow))) he'.symm

end Shape

open Shape

theorem localBridge : LocalBridge := by
  intro s p q hq w z t g hw he _ h₁ h₂ h
  subst t
  change s.Witness hq w z g
  have hn (b : Bool) : z ^ s.n ≠ ε b := by cases b <;> assumption
  cases h with
  | inactive hz _ hg => exact witness_inactive hq hw h₁ hz hg
  | active b c d hz ht hc hd hd₀ hdc hg =>
    obtain ⟨hcorr, hcl, F, hσ, hp, hne, hs⟩ := active_slope hw hz ht (hn b)
    rw [← hσ] at hg
    exact Witness.mark hq hcorr (s.vf_le p.val b) F hp hne
      (hσ.ge.trans' (s.weightLog_nonneg b)) hd₀ hdc (hs.mono hc hd) hg b hcl
  | light b hz ht hg =>
    obtain ⟨hcorr, _, F, _, hp, _, hs⟩ := active_slope hw hz ht (hn b)
    rw [← sub_le_iff_le_add', le_min_iff] at hg
    exact Witness.zero hq hcorr (s.vf_le p.val b) F hp hg.1
      (hs.mono (s.depth_pos p.val b ht).le hg.2)

end OAI.NumberTheory.Beal.Cyclic
