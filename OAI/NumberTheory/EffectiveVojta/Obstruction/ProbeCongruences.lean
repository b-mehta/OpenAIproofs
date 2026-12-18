module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TaylorProbes
import all OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerProbes
import OAI.NumberTheory.Transcendence.Arith.Scl
public import OAI.NumberTheory.EffectiveVojta.Obstruction.CertifiedProbes
public import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeScales
import OAI.NumberTheory.EffectiveVojta.Obstruction.SimulationPrimes
import OAI.NumberTheory.EffectiveVojta.Obstruction.TaylorTranslation

section
-- merged from OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeBounds

/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

private lemma column_norm {σ : Type} [Finite σ] (J : ℕ) (p : MvPolynomial σ ℤ) :
    ∑ c : Mon σ J, ‖coeff c.val p‖ ≤ ‖p‖ := by
  classical
  let e : Mon σ J ↪ (σ →₀ ℕ) := ⟨Mon.val, fun _ _ ↦ Mon.ext⟩
  rw [norm_eq_sum_of_support_subset
    (show p.support ⊆ p.support ∪ Finset.univ.map e from Finset.subset_union_left)]
  exact (Finset.sum_map Finset.univ e (fun d ↦ ‖coeff d p‖)).symm.le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ norm_nonneg _)

variable (g : JetAgreement)

private lemma R_nn : 0 ≤ g.R := (Real.exp_pos _).le

private lemma q_norm (a : Bool) : ‖g.plan.q a‖ ≤ exp g.R := by
  cases a
  · rw [show g.plan.q false = 1 from rfl, norm_one]
    exact Real.one_le_exp g.R_nn
  · exact g.norm

variable (T : ℕ)

private lemma row_bound (hT : 0 < T)
    {z : g.σ → ℤ} {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp r)
    (a : Bool) {A : ℝ} (hA : ((g.plan.q a).totalDegree : ℝ) ≤ A * g.K) (b : g.Row T) :
    ∑ c, ‖g.full T z a b c‖ ≤
      exp (T * g.R + ((A + g.rate a + g.margin / 2) * g.K * T) * r) := by
  obtain ⟨a', i⟩ := b
  simp only [full, Plan.S, Matrix.of_apply]
  by_cases ha : a' = a
  swap
  · simp only [ite_eq_right ha, norm_zero, Finset.sum_const_zero]
    exact (Real.exp_pos _).le
  subst a'
  simp only [↓reduceIte]
  let t := T - 2 * g.depth T
  have ht : t ≤ T := Nat.sub_le ..
  refine (column_norm ..).trans ((norm_translate_le hr hz _).trans ?_)
  rw [Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hr))
    (Real.exp_pos _).le (Real.exp_pos _).le
  · refine (norm_mul_le ..).trans ?_
    rw [norm_monomial, norm_one, mul_one, Real.exp_nat_mul]
    exact (norm_pow_le _ t).trans ((pow_le_pow_left₀ (norm_nonneg _) (g.q_norm a) t).trans
      (pow_le_pow_right₀ (Real.one_le_exp g.R_nn) ht))
  · refine (Nat.cast_le.mpr ((totalDegree_mul ..).trans (add_le_add
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_right _ ht))
      ((totalDegree_monomial_le ..).trans i.le)))).trans ?_
    rw [Nat.cast_add, Nat.cast_mul]
    linear_combination (T : ℝ) * hA + g.L_le T hT a

private lemma target_bound (hT : 0 < T)
    (a : Bool) {A : ℝ} (hA : ((g.plan.q a).totalDegree : ℝ) ≤ A * g.K) (hAC : A ≤ g.C)
    (b : g.Row T) (c : g.Deep T) :
    |(g.full T g.z₀ a b c : ℝ)| ≤ exp ((A + g.rate a + g.margin) * T * g.H) := by
  have := g.K_pos
  have := g.H_pos
  have hz (i) : |(g.z₀ i : ℝ)| + 1 ≤ exp (g.H / g.K + 2) := by
    rw [Real.exp_add]
    linear_combination g.small i + Real.one_le_exp (div_nonneg g.H_pos.le g.K_pos.le)
      + exp (g.H / g.K) * Real.add_one_le_exp 2
  rw [← Int.norm_eq_abs]
  refine (Finset.single_le_sum (f := fun c ↦ ‖g.full T g.z₀ a b c‖) (by intros; positivity)
    (Finset.mem_univ c)).trans ((g.row_bound T hT (by positivity) hz a hA b).trans
      (Real.exp_le_exp.mpr ?_))
  have he : g.R + 2 * (A + g.rate a + g.margin / 2) * g.K ≤ g.margin / 2 * g.H := by
    scl unfold [margin] only [hAC, g.rate_le a, g.hC, g.CK_order, g.KR_order, g.R_size, g.H_big]
  linear_combination (T : ℝ) * he +
    (A + g.rate a + g.margin / 2) * (T : ℝ) * div_mul_cancel₀ g.H g.K_pos.ne'

/-- Helper rows are much smaller. -/
public lemma tiny (hT : 0 < T) {z : g.σ → ℤ}
    (hz : ∀ i, |(z i : ℝ)| ≤ exp (exp (-390 * g.size) * g.height))
    (a : Bool) (b : g.Row T) :
    ∑ c, ‖g.full T z a b c‖ ≤ exp (exp (-300 * g.size) * T * g.height) := by
  have := g.height_pos
  have hz' (i) : |(z i : ℝ)| + 1 ≤ exp (exp (-390 * g.size) * g.height + 1) := by
    rw [Real.exp_add]
    linear_combination hz i + Real.one_le_exp (show 0 ≤ exp (-390 * g.size) * g.height
      by positivity) + exp (exp (-390 * g.size) * g.height) * Real.add_one_le_exp 1
  refine (g.row_bound T hT (by positivity) hz' a (g.q_deg a) b).trans (Real.exp_le_exp.mpr ?_)
  scl unfold [margin] only [hT, g.rate_le a, g.hC, g.CK_order, g.KR_order, g.R_size, g.height_big]

public lemma small_target (hT : 0 < T) (a : Bool) (b : g.Row T) (c : g.Deep T) :
    |(g.full T g.z₀ a b c : ℝ)| ≤ exp (3 * T * g.height) := by
  refine (g.target_bound T hT a (g.q_deg a) le_rfl b c).trans (Real.exp_le_exp.mpr ?_)
  have hm : g.margin ≤ 10 * g.C := by scl unfold [margin] only [g.hC]
  unfold height
  have := g.H_pos
  linear_combination (T : ℝ) * g.H * (g.rate_le a + hm)

/-- Gain via first probe at infinity and second probe at finite places. -/
public lemma gain (hT : 0 < T) :
    ∃ (e : ℝ) (d : ℤ), d ≠ 0 ∧
      (∀ b c, |(g.full T g.z₀ false b c : ℝ)| ≤ exp e) ∧
      (∀ b c, d ∣ g.full T g.z₀ true b c) ∧
      e + g.scale.zeta * T * g.height ≤ log |(d : ℝ)| := by
  refine ⟨_, eval g.z₀ g.m₀ ^ (T - 3 * g.depth T), pow_ne_zero _ g.nonvanishing,
    g.target_bound T hT false ?_ g.C_pos.le,
    Plan.Point.dvd_S g.plan T _ _ true, ?_⟩
  · rw [show g.plan.q false = 1 from rfl, totalDegree_one, Nat.cast_zero, zero_mul]
  rw [Int.cast_pow, abs_pow, Real.log_pow, g.value, Nat.cast_sub (g.three_depth_le T),
    Nat.cast_mul, Nat.cast_ofNat, rate, zero_add]
  have hcharge : 3 * (g.depth T : ℝ) * g.d * g.H + g.scale.zeta * T * g.height ≤
      2 * g.margin * T * g.H := by
    scl unfold [margin, OAI.NumberTheory.ABC.Scale.zeta, OAI.NumberTheory.ABC.Scale.rho, height] only
      [hT, g.depth_le T, g.scale_S, g.hd', g.hC, g.H_pos]
  linear_combination hcharge + (T : ℝ) * g.H * g.low_plus

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Obstruction.CongruentLabels

/-!
# Choosing helpers

Construction of the fixed inputs for the obstruction. The helpers are chosen only once:
there is no dependence here on the probe degree parameter or on the auxiliary Witt prime.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)

variable (g : JetAgreement)

@[expose] public section

/-- The scale, with distinguished and helper vectors. Choose even an extra simulation
prime at the distinguished label (this prime will never be used). -/
structure Labels where
  star : Fin g.scale.N
  prime : Fin g.scale.N → ℕ
  prime_prime : ∀ i, (prime i).Prime
  prime_inj : Function.Injective prime
  prime_lo : ∀ i, exp (-400 * g.size) * g.height ≤ log (prime i)
  prime_hi : ∀ i, log (prime i) ≤ exp (-399 * g.size) * g.height
  z : Fin g.scale.N → g.σ → ℤ
  label : ∀ i, g.label (z i)
  at_star : z star = g.z₀
  sim : ∀ i t, (prime i : ℤ) ^ g.s ∣ z i t - g.z₀ t
  tiny : ∀ i, i ≠ star → ∀ t, |(z i t : ℝ)| ≤ exp (exp (-390 * g.size) * g.height)

end

private lemma helper {ℓ : ℕ} (pr : ℓ.Prime) (good : ¬ (ℓ : ℤ) ∣ g.e)
    (hi : log ℓ ≤ exp (-399 * g.size) * g.height) :
    ∃ z, g.label z ∧
      (∀ t, (ℓ : ℤ) ^ g.s ∣ z t - g.z₀ t) ∧
      (∀ t, |(z t : ℝ)| ≤ exp (exp (-390 * g.size) * g.height)) := by
  obtain ⟨z, hz, dvd, le⟩ := g.lift ℓ pr good
  refine ⟨z, hz, dvd, fun t ↦ (le t).trans (Real.exp_le_exp.mpr ?_)⟩
  change g.R * _ ≤ _
  scl only [g.R_large, g.R_size, g.tower_big, g.H_le, g.H_pos, hi]

private lemma count_le :
    (g.scale.N : ℝ) + 2 * (g.C * g.H) ≤ exp (exp (-400 * g.size) * g.height) := by
  have hN : g.scale.N = ⌈exp (1000 * g.size)⌉₊ := by
    unfold OAI.NumberTheory.ABC.Scale.N size
    rw [← mul_assoc]
  have hCH : g.C * g.H = g.height / 4 := by unfold height; ring
  rw [hN, hCH]
  scl only [g.size_large, g.height_big]

public theorem labels : Nonempty g.Labels := by
  let star : Fin g.scale.N := ⟨0, by unfold OAI.NumberTheory.ABC.Scale.N; positivity⟩
  have hL : 10 ≤ exp (-400 * g.size) * g.height := by scl only [g.size_large, g.height_big]
  obtain ⟨f, inj, hf⟩ := Probe.helper_primes hL g.e_ne g.e_le g.count_le
  have hi (i) : log (f i) ≤ exp (-399 * g.size) * g.height := by
    refine (hf i).2.2.2.trans ?_
    scl only [g.size_large, g.height_pos]
  choose z hz dvd tiny using fun i ↦ g.helper (hf i).1 (hf i).2.1 (hi i)
  refine ⟨{
    star := star
    prime := f
    prime_prime := fun i ↦ (hf i).1
    prime_inj := inj
    prime_lo := fun i ↦ (hf i).2.2.1
    prime_hi := hi
    z := fun i ↦ if i = star then g.z₀ else z i
    label := ?_
    at_star := ite_eq_left rfl
    sim := ?_
    tiny := ?_
  }⟩
  · intro i
    split
    · exact g.good
    · exact hz i
  · intro i t
    split
    · rw [sub_self]; exact dvd_zero _
    · exact dvd i t
  · intro i hne
    rw [ite_eq_right hne]
    exact tiny i

namespace Labels

variable {g} (v : g.Labels)

@[expose] public section

/-- The obstruction parameters. -/
def params : ProbeParameters where
  σ := g.scale
  s := g.s
  s_lo := g.hs
  s_hi := g.hs'.trans (by rw [g.scale_S]; scl only [g.hC])
  K := g.K
  K_lo := g.K_lo
  n_lo := g.n_lo
  H := g.height
  H_lo := g.H_lo
  star := v.star
  prime := v.prime
  prime_prime := fun i _ ↦ v.prime_prime i
  prime_distinct := fun _ _ _ _ ↦ v.prime_inj.ne
  prime_lo := fun i _ ↦ v.prime_lo i
  prime_hi := fun i _ ↦ v.prime_hi i

/-- Inputs to the obstruction at these parameters. -/
def inputs [DecidableEq g.σ] : Inputs v.params where
  Axis := g.σ
  Q := g.Q
  two_le_Q := by scl only [g.R_large, g.Q_big]
  power_two := ⟨_, rfl⟩
  card_le_Q := by scl only [g.card_le, g.R_large, g.Q_big]
  n_mult := dvd_refl _
  z := v.z
  small := by
    intro t
    change |(v.z v.star t : ℝ)| ≤ exp (2 * g.height / g.K)
    rw [v.at_star]
    refine (g.small t).trans ?_
    scl only [g.K_pos, g.K_H, g.H_le]
  tiny := v.tiny
  sim := by
    intro i _ t
    change _ ∣ _ - v.z v.star t
    rw [v.at_star]
    exact v.sim i t

end

end Labels

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
end

end

/-!
# Simulating the target probes

At each helper we transform both probe matrices by the same change of columns.
Modulo the prescribed prime power, this translates and truncates the Taylor
expansions to agree with those at the target.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable {g : JetAgreement} (v : g.Labels) (T : ℕ)

private lemma prec_le : (v.params.prec T : ℝ) ≤ exp (-10 * g.size) * T :=
  Nat.floor_le (by positivity)

private lemma room : g.shallow T + v.params.prec T ≤ g.depth T := by
  have := g.rho_pos
  apply Nat.le_floor
  rw [Nat.cast_add]
  refine (add_le_add (Nat.floor_le (by positivity)) (v.prec_le T)).trans ?_
  rw [two_mul, add_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold OAI.NumberTheory.ABC.Scale.rho
  rw [g.scale_S]
  scl only [g.hC, g.CK_order.trans g.K_size]

private lemma mixed_tiny (hT : 0 < T) {i} (hi : i ≠ v.star)
    (M : Matrix (g.Deep T) (g.Col T) ℤ)
    (hM : ∀ j k, |M j k| ≤ (v.prime i : ℤ) ^ v.params.prec T)
    (a : Bool) (b : g.Row T) (c : g.Col T) :
    |((g.full T (v.z i) a * M) b c : ℝ)| ≤ exp (exp (-160 * g.size) * T * g.height) := by
  have hp : (0 : ℝ) < v.prime i := Nat.cast_pos.mpr (v.prime_prime i).pos
  have hb (j) : ‖M j c‖ ≤ exp (v.params.prec T * log (v.prime i)) := by
    rw [Int.norm_eq_abs, Real.exp_nat_mul, Real.exp_log hp]
    exact_mod_cast hM j c
  rw [← Int.norm_eq_abs, Matrix.mul_apply]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun j _ ↦
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _))).trans ?_)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (g.tiny T hT (v.tiny i hi) a b)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  scl only [hT, g.size_large, g.height_pos, v.prec_le T, v.prime_hi i]

/-- Column mixing makes both probes simulate the target probes, while remaining tiny. -/
public theorem simulate (hT : 0 < T) {i} (hi : i ≠ v.star) :
    ∃ M : Matrix (g.Deep T) (g.Col T) ℤ,
      (∀ a b c, |((g.full T (v.z i) a * M) b c : ℝ)| ≤
        exp (exp (-160 * g.size) * T * g.height)) ∧
      ∀ a b c, (g.full T (v.z i) a * M) b c ≡
        g.full T g.z₀ a b (g.inc T c) [ZMOD (v.prime i : ℤ) ^ v.params.prec T] := by
  have ha (t) : (v.prime i : ℤ) ∣ (g.z₀ - v.z i) t := by
    rw [Pi.sub_apply, dvd_sub_comm]
    exact (dvd_pow_self _ (NeZero.ne g.s)).trans (v.sim i t)
  obtain ⟨M, hM, hp⟩ := Probe.shift_matrix (v.room T)
    (Nat.cast_pos.mpr (v.prime_prime i).pos) ha
  refine ⟨M, v.mixed_tiny T hT hi M hM, fun a b c ↦ ?_⟩
  by_cases h : b.1 = a
  · simp only [Matrix.mul_apply, full, Plan.S, Matrix.of_apply, ite_eq_left h]
    refine (hp _ _).trans ?_
    rw [translate_translate, sub_add_cancel]
    rfl
  · simp only [Matrix.mul_apply, full, Plan.S, Matrix.of_apply, ite_eq_right h, zero_mul,
      Finset.sum_const_zero]
    rfl

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels
