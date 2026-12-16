module

public import OAI.Analysis.FiniteMean
public import OAI.NumberTheory.Transcendence.Schanuel.DiskExit.Lattice

/-!
# Analytic disk perturbations

A perturbation vanishes at the origin and has bounded mean square on the
circle. Centering the second summand gives an additive bound for products
of label spaces. Elliptic disk estimates also give a continuous loop whose
values lie in geodesically convex hulls of separated approximations.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open OAI.Analysis.FiniteMean

open Real Metric CAT MeasureTheory

structure DiskPerturbation (X : Type*) (B : ℝ) where
  d : ℂ → X → ℂ
  hol (i : X) : AnalyticOnNhd ℂ (fun z => d z i) (closedBall 0 1)
  zero (i : X) : d 0 i = 0
  budget : ∫ z : Circle, meanSq (d z) ∂circleMeasure ≤ B

variable {X Y : Type*} {B B' : ℝ}

namespace DiskPerturbation

variable (s : DiskPerturbation X B)

def zeroPerturbation (X : Type*) : DiskPerturbation X 0 where
  d _ _ := 0
  hol _ := analyticOnNhd_const
  zero _ := rfl
  budget := by simp [meanSq_zero]

theorem cont (i : X) : Continuous (fun z : Circle => s.d z i) :=
  (s.hol i).continuousOn.comp_continuous continuous_subtype_val
    fun z => sphere_subset_closedBall z.property

theorem continuous_boundaryMeanSq [Finite X] : Continuous (fun z : Circle => meanSq (s.d z)) :=
  continuous_meanSq s.cont

include s in
theorem nonneg : 0 ≤ B :=
  le_trans (integral_nonneg (fun _ => meanSq_nonneg _)) s.budget

def mono (h : B ≤ B') : DiskPerturbation X B' :=
  ⟨s.d, s.hol, s.zero, s.budget.trans h⟩

def equiv (e : Y ≃ X) : DiskPerturbation Y B where
  d z i := s.d z (e i)
  hol _ := s.hol _
  zero _ := s.zero _
  budget := by simp only [meanSq_equiv]; exact s.budget

def scale (a : ℂ) : DiskPerturbation X (‖a‖ ^ 2 * B) where
  d z i := a * s.d z i
  hol i := analyticOnNhd_const.mul (s.hol i)
  zero i := by rw [s.zero, mul_zero]
  budget := by
    simp only [meanSq_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left s.budget (sq_nonneg _)

variable [Finite X] [Nonempty X]

def center : DiskPerturbation X B where
  d z i := s.d z i - mean (s.d z)
  hol i := (s.hol i).sub (analytic_mean s.hol)
  zero i := by rw [show s.d 0 = _ from funext s.zero, mean_zero, sub_self]
  budget := by
    have c : Continuous (fun z : Circle => mean (s.d z)) :=
      (analytic_mean s.hol).continuousOn.comp_continuous continuous_subtype_val
        fun z => sphere_subset_closedBall z.property
    refine le_trans ?_ s.budget
    refine integral_mono ?_ (loop_integrable s.continuous_boundaryMeanSq) (fun z => meanSq_center_le _)
    exact loop_integrable (continuous_meanSq fun i => (s.cont i).sub c)

variable [Finite Y] [Nonempty Y]

def prod (t : DiskPerturbation Y B') : DiskPerturbation (X × Y) (B+B') where
  d z i := s.d z i.1 + t.center.d z i.2
  hol _ := (s.hol _).add (t.center.hol _)
  zero _ := by rw [s.zero, t.center.zero, add_zero]
  budget := by
    have mc z : mean (t.center.d z) = 0 := mean_center _
    simp_rw [meanSq_prod_add _ (mc _)]
    rw [integral_add (loop_integrable s.continuous_boundaryMeanSq) (loop_integrable t.center.continuous_boundaryMeanSq)]
    exact add_le_add s.budget t.center.budget

end DiskPerturbation

theorem integral_meanSq_le [Finite X] [Nonempty X] (p : Circle → X → ℂ)
    (cp : ∀ i, Continuous (fun z => p z i))
    (h : ∀ i, ∫ z, ‖p z i‖ ^ 2 ∂circleMeasure ≤ B) :
    ∫ z, meanSq (p z) ∂circleMeasure ≤ B := by
  let := Fintype.ofFinite X
  simp_rw [meanSq_eq, Finset.expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum, ← Finset.expect_eq_sum_div_card]
  · exact Finset.expect_le Finset.univ_nonempty fun i _ => h i
  · exact fun i _ => loop_integrable ((cp i).norm.pow _)

open EllipticTwist DiskExit
open scoped UpperHalfPlane

/-- Subtract the value at the center of an analytic disk. -/
def perturbation [Finite X] [Nonempty X] {τ : ℍ} {r ε : ℝ} {p : X → ℂ}
    (P : SimultaneousExit X τ r p B ε) : DiskPerturbation X B where
  d z i := P.d z i - p i
  hol i := (P.hol i).sub analyticOnNhd_const
  zero i := by rw [P.zero, sub_self]
  budget := integral_meanSq_le _
    (fun i => (P.continuous_d i).sub continuous_const) P.moment

/-- Diameter for very fine readings. -/
def phaseRadius (k : ℝ) : ℝ := exp (-4 * k)

theorem phaseRadius_pos (k) : 0 < phaseRadius k := exp_pos _

theorem phaseRadius_le_one {k : ℝ} (hk : 1 ≤ k) : phaseRadius k ≤ 1 :=
  exp_le_one_iff.mpr (by linarith)

/-- Continuous loop with separated approximations on a square grid.
Scaling for k and an extra factor R: spacing ≍ 1/(√k R), budget
≲ 1/R², tolerance ≤ phaseRadius/R. -/
structure LatticeLoop (k R B ε : ℝ) (p : X → ℂ) {Y : Type*} [MetricSpace Y] [Space Y]
    (hit : (X → ℂ) → Y) (miss : Y) where
  perturbation : DiskPerturbation X B
  loop : C(Circle, Y)
  q : Circle → ℝ
  nonneg (z : Circle) : 0 ≤ q z
  cont : Continuous q
  small : ∫ z, q z ∂circleMeasure ≤ ε
  mem (z : Circle) (s : Set Y) (hc : Geoconvex s)
    (hh : ∀ d : X → ℂ,
      (∀ i j, d i ≠ d j → (1/2)/(√k * R) ≤ dist (d i) (d j)) →
      (∀ i, dist (p i + perturbation.d z i) (d i) ≤ phaseRadius k / R) →
      hit d ∈ s)
    (hm : 1/4 < q z → miss ∈ s) : loop z ∈ s

universe u v

theorem exists_latticeLoop (ell : Elliptic) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {k R ε : ℝ}, 1 ≤ k → 1 ≤ R → 0 < ε →
      ∀ {X : Type u} [Finite X] [Nonempty X] (p : X → ℂ)
      {Y : Type v} [MetricSpace Y] [Space Y]
      (hit : (X → ℂ) → Y) (miss : Y),
        Nonempty (LatticeLoop k R (C / R^2) ε p hit miss) := by
  obtain ⟨C, hC, h⟩ := ell
  refine ⟨12 * C, by positivity, fun {k R ε} hk hR hε X _ _ p Y _ _ hit miss => ?_⟩
  have hρ := phaseRadius_pos k
  have hI : (1 : ℝ) / 2 ≤ UpperHalfPlane.I.im := by norm_num [UpperHalfPlane.I_im]
  set c := √k * R with c_def
  have hRc : R ≤ c := le_mul_of_one_le_left (by linarith) (one_le_sqrt.mpr hk)
  obtain ⟨P⟩ := (h _ hI _ (by positivity : 0 < phaseRadius k / 8)).cast hI (by positivity)
    (by linarith [phaseRadius_le_one hk]) (fun i => c * p i) hε
  refine ⟨⟨((perturbation P).scale (1 / c : ℝ)).mono ?_,
    P.loop (fun n => hit fun i => lat UpperHalfPlane.I (n i) / c) miss, P.q, P.nonneg,
    P.continuous_q, P.small, fun z s hc hh hm => P.loop_mem hc (fun hq => hh _ ?_ ?_) hm⟩⟩
  · rw [phaseRadius, log_div (by positivity) (by norm_num), log_exp, abs_of_nonpos
      (by nlinarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 8)]), Complex.norm_real, norm_div,
      norm_one, Real.norm_of_nonneg (by positivity), c_def, div_pow, mul_pow, sq_sqrt (by linarith),
      UpperHalfPlane.I_im]
    field_simp
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  · intro i j hne
    have := lat_sep hI (m := P.n z i) (n := P.n z j) fun h => hne (by rw [h])
    rw [Complex.dist_eq, ← sub_div, norm_div, ← Complex.dist_eq, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr
  · intro i
    have : (c : ℂ) ≠ 0 := by exact_mod_cast (by linarith : c ≠ 0)
    have e (L : ℂ) : p i + ↑(1 / c) * (P.d z i - c * p i) - L / c = (P.d z i - L) / c := by
      push_cast
      field_simp
      ring
    change dist (p i + ↑(1 / c) * (P.d z i - c * p i)) _ ≤ _
    have := P.near z hq i
    rw [Complex.dist_eq] at this ⊢
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith

/-! ## Budget arithmetic -/

structure CircleIntegralBound (f : Circle → ℝ) (B : ℝ) : Prop where
  cont : Continuous f
  le : ∫ z, f z ∂circleMeasure ≤ B

namespace CircleIntegralBound

variable {f g : Circle → ℝ}

theorem smaller (h : CircleIntegralBound f B) (cg : Continuous g) (le : ∀ z, g z ≤ f z) :
    CircleIntegralBound g B :=
  ⟨cg, (integral_mono (loop_integrable cg) (loop_integrable h.cont) le).trans h.le⟩

theorem const (a : ℝ) : CircleIntegralBound (fun _ => a) a :=
  ⟨continuous_const, by simp⟩

theorem add (h : CircleIntegralBound f B) (k : CircleIntegralBound g B') :
    CircleIntegralBound (fun z => f z + g z) (B + B') :=
  ⟨h.cont.add k.cont, by
    rw [integral_add (loop_integrable h.cont) (loop_integrable k.cont)]
    exact add_le_add h.le k.le⟩

theorem mul (h : CircleIntegralBound f B) {a : ℝ} (ha : 0 ≤ a) :
    CircleIntegralBound (fun z => a * f z) (a * B) :=
  ⟨continuous_const.mul h.cont, by
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h.le ha⟩

/-- L² contraction. -/
theorem sq (h : CircleIntegralBound f B) (cg : Continuous g) (le : ∀ z, g z ^ 2 ≤ f z)
    {a : ℝ} (ha : 0 ≤ a) (bd : a ≤ ∫ z, g z ∂circleMeasure) :
    a ^ 2 ≤ B := by
  have low : CircleIntegralBound (fun z => 2 * a * g z + -(a^2)) B := by
    refine h.smaller (by fun_prop) fun z => le_trans ?_ (le z)
    nlinarith [sq_nonneg (g z - a)]
  have := low.le
  have cp : Continuous (fun z => 2 * a * g z) := by fun_prop
  rw [integral_add (loop_integrable cp) (integrable_const _),
    integral_const_mul, integral_const] at this
  simp only [probReal_univ, one_smul] at this
  nlinarith

theorem sq_center [MetricSpace X] [WSpace X] (h : CircleIntegralBound f B)
    (l : C(Circle, X)) (x : X) (le : ∀ z, dist (l z) x ^ 2 ≤ f z) :
    dist (wCenter l) x ^ 2 ≤ B :=
  h.sq (l.continuous.dist continuous_const) le dist_nonneg (wCenter_dist_le l x)

end CircleIntegralBound

theorem DiskPerturbation.integral_bound [Finite X] (s : DiskPerturbation X B) :
    CircleIntegralBound (fun z : Circle => meanSq (s.d z)) B :=
  ⟨s.continuous_boundaryMeanSq, s.budget⟩

theorem DiskPerturbation.add_integral_bound [Finite X] (s : DiskPerturbation X B) (p : X → ℂ) :
    CircleIntegralBound (fun z : Circle => meanSq (fun i => p i + s.d z i)) (2 * (meanSq p + B)) :=
  (((CircleIntegralBound.const (meanSq p)).add s.integral_bound).mul zero_le_two).smaller
    (continuous_meanSq fun i => continuous_const.add (s.cont i))
    (fun _ => meanSq_add _ _)

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
