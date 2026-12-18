module

public import OAI.NumberTheory.Beal.Profile.Band
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Profile.LogHaar
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators
public import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
public import OAI.NumberTheory.Beal.Calibration.State
public import OAI.NumberTheory.Beal.Rate
public import OAI.NumberTheory.Beal.Spectral
public import Mathlib.Data.Multiset.Fintype
public import OAI.NumberTheory.Beal.Calibration.Calibrated
public import OAI.NumberTheory.Beal.Calibration.Primed
public import OAI.NumberTheory.Beal.NeutralSubstitution.Syntax
public import OAI.NumberTheory.Beal.Calibration.Move
public import OAI.NumberTheory.Beal.Calibration.StateBounds
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Beal.WindowPrice.TestPrice

section
-- merged from OAI.NumberTheory.Beal.SpectralBound.MarkerError

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real MeasureTheory Profile
open scoped Classical

theorem Angle.mem_leaf_of_double (a : Angle) {D : Band} {r : ℝ} (h : 2*r ∈ D) :
    r ∈ a.leaf D := by
  rw [Band.mem_iff, leaf_lo, leaf_hi]
  constructor
  · linarith [h.1, mul_pos a.pos D.pos]
  · linarith [h.2, mul_pos a.pos D.hi_pos]

namespace Echo

/-- Common marker depth required for resonance. -/
def depth (D : Band) (p : Nat.Primes) : ℝ :=
  2 / D.lo * (log p.val / p.val)

/-- Profile saved for a matched old marker on band E, from a
current marker on band κ D. -/
def profile (D : Band) (κ : ℝ) (E : Band) (p : Nat.Primes) (r : ℝ) : ℝ :=
  if 2*r ∈ E ∧ 2*r/(κ*p.val) ∈ D then κ * log p.val / r else 0

/-- Amount saved. -/
def amount (D : Band) (κ : ℝ) (E : Band) (p : Nat.Primes) : ℝ :=
  ∫ r, profile D κ E p r ∂logHaar

variable (D : Band) {κ : ℝ} (hk : 0 < κ) (E : Band) (p : Nat.Primes)

theorem depth_pos : 0 < depth D p :=
  mul_pos (div_pos zero_lt_two D.pos) (div_pos (NeutralSubstitution.prime_log_pos p) (NeutralSubstitution.prime_pos p))

theorem depth_le : depth D p ≤ 2 / D.lo :=
  mul_le_of_le_one_right (div_pos zero_lt_two D.pos).le ((div_le_one (NeutralSubstitution.prime_pos p)).mpr
    ((log_le_sub_one_of_pos (NeutralSubstitution.prime_pos p)).trans (sub_le_self _ zero_le_one)))

include hk

theorem profile_nonneg (r : ℝ) : 0 ≤ profile D κ E p r := by
  unfold profile
  split
  · rename_i h
    have : 0 < r := pos_of_mul_pos_right (E.mem_pos h.1) (by norm_num)
    exact (div_pos (mul_pos hk (NeutralSubstitution.prime_log_pos p)) this).le
  · exact le_refl 0

theorem le_depth (r : ℝ) : profile D κ E p r ≤ depth D p := by
  unfold profile
  split
  · rename_i h
    have hp := NeutralSubstitution.prime_pos p
    have hr : 0 < r := pos_of_mul_pos_right (E.mem_pos h.1) (by norm_num)
    have x := (le_div_iff₀ (mul_pos hk hp)).mp h.2.1
    rw [depth, div_mul_div_comm, div_le_div_iff₀ hr (mul_pos D.pos hp)]
    have := NeutralSubstitution.prime_log_pos p
    linear_combination log p.val * x
  · exact (depth_pos D p).le

theorem le_old (a : Angle) (r : ℝ) :
    profile D κ E p r ≤ (a.leaf E).up 0 (depth D p) r := by
  by_cases h : r ∈ a.leaf E
  · rw [Band.up_of_mem _ _ _ h]
    exact le_max_of_le_right (le_depth D hk E p r)
  · rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right (fun he => h (a.mem_leaf_of_double he.1))]

theorem le_new (a : Angle) (r : ℝ) :
    profile D κ E p (p.val * r) ≤ (a.leaf (D.scale κ hk)).up 0 (depth D p) r := by
  by_cases h : r ∈ a.leaf (D.scale κ hk)
  · rw [Band.up_of_mem _ _ _ h]
    exact le_max_of_le_right (le_depth D hk E p _)
  · rw [Band.up_of_notMem _ _ _ h, profile, ite_eq_right]
    intro he
    apply h
    apply a.mem_leaf_of_double
    have := NeutralSubstitution.prime_pos p
    rw [Band.mem_scale,
      show 2*r/κ = 2*(p.val*r)/(κ*p.val) by field_simp]
    exact he.2

theorem low {r : ℝ} (hr : 0 < r) :
    r * profile D κ E p r ≤ κ * log p.val := by
  unfold profile
  split
  · rw [mul_div_cancel₀ _ hr.ne']
  · rw [mul_zero]
    exact (mul_pos hk (NeutralSubstitution.prime_log_pos p)).le

theorem window : Window 0 (profile D κ E p) := by
  have he : IsBand {r : ℝ | 2*r ∈ E} := E.isBand.dilate zero_lt_two
  refine he.window ?_ ?_ (fun r _ => profile_nonneg D hk E p r)
    _ (fun r _ => le_depth D hk E p r)
  · have hd : MeasurableSet {r : ℝ | 2*r/(κ*p.val) ∈ D} :=
      D.measurableSet.preimage (show Measurable (fun r => 2*r/(κ*p.val)) by fun_prop)
    exact Measurable.ite (he.measurable.inter hd)
      (measurable_const.div measurable_id') measurable_const
  · exact fun _ _ h => ite_eq_right fun h' => h h'.1

private theorem rescale (u : ℝ) :
    profile D κ E p (κ*p.val/2*u) =
      if p.val*(κ*u) ∈ E ∧ u ∈ D then log p.val / p.val * (2 * u⁻¹) else 0 := by
  have := NeutralSubstitution.prime_pos p
  rw [profile, show 2*(κ*p.val/2*u)/(κ*p.val) = u by field_simp,
    show 2*(κ*p.val/2*u) = p.val*(κ*u) by ring]
  split
  · rename_i h
    have := D.mem_pos h.2
    field_simp
  · rfl

/-- Collect echoes over rational primes by testing each frequency. -/
theorem sum_amount (s : Finset Nat.Primes) (B : ℝ)
    (hs : ∀ u ∈ D, B ≤ ∑ p ∈ s.filter (fun p => p.val*(κ*u) ∈ E), log p.val / p.val) :
    B * (2 * D.width) ≤ ∑ p ∈ s, amount D κ E p := by
  let f (p : Nat.Primes) (u : ℝ) := profile D κ E p (κ*p.val/2*u)
  have hc (p : Nat.Primes) : 0 < κ*p.val/2 := div_pos (mul_pos hk (NeutralSubstitution.prime_pos p)) zero_lt_two
  have hi (p : Nat.Primes) (_ : p ∈ s) : Integrable (f p) logHaar :=
    (logHaar_integrable_mul (hc p) _).mpr
      (by simpa only [sub_zero] using (window D hk E p).logIntegrable)
  calc
    _ = ∫ u, (D : Set ℝ).indicator (fun u => B * (2*u⁻¹)) u ∂logHaar := by
      rw [integral_indicator D.measurableSet, integral_const_mul, integral_const_mul,
        D.integral_inv]
    _ ≤ ∫ u, ∑ p ∈ s, f p u ∂logHaar := by
      refine integral_mono ((integrable_indicator_iff D.measurableSet).mpr
        ((D.integrable_inv.const_mul _).const_mul _)) (integrable_finsetSum s hi) ?_
      intro u
      by_cases hu : u ∈ (D : Set ℝ)
      · rw [Set.indicator_of_mem hu]
        have := D.mem_pos hu
        refine (mul_le_mul_of_nonneg_right (hs u hu) (by positivity)).trans_eq ?_
        rw [Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [f, rescale D hk, show u ∈ D from hu, and_true]
      · rw [Set.indicator_of_notMem hu]
        exact Finset.sum_nonneg fun p _ => profile_nonneg D hk E p _
    _ = _ := by
      rw [integral_finsetSum s hi]
      exact Finset.sum_congr rfl fun p _ => logHaar_integral_mul (hc p) (profile D κ E p)

end Echo
end OAI.NumberTheory.Beal
end
end

end

section
-- merged from OAI.NumberTheory.Beal.SpectralBound.PrimeErrors

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

namespace Echo

/-- Primes in a half-open range, logarithmic units. -/
def primes (u w : ℝ) : Finset Nat.Primes :=
  (PrimeEstimate.primes w).filter (fun p => u ≤ log p.val ∧ log p.val < w)

theorem mem_primes {u w : ℝ} {p : Nat.Primes} :
    p ∈ primes u w ↔ u ≤ log p.val ∧ log p.val < w := by
  rw [primes, Finset.mem_filter, PrimeEstimate.mem_primes]
  exact ⟨And.right, fun h => ⟨h.2.le,h⟩⟩

/-- Uniform availability of a PNT estimate above u. -/
def Clear (u ε : ℝ) : Prop :=
  ∀ x y : ℝ, u ≤ x → x ≤ y →
    |(∑ p ∈ primes x y, log p.val / p.val) - (y-x)| ≤ ε

theorem eventually_clear (hp : PrimeEstimate.Result) :
    ∃ c > 0, ∀ᶠ u : ℝ in atTop, ∀ ε ≥ exp (-c * √u), Clear u ε := by
  obtain ⟨c,hc,h⟩ := hp.mertens
  refine ⟨c,hc, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr h] with u hu ε he x y hx hxy
  refine (hu x hx y hxy _
    (fun _ a b => mem_primes.mpr ⟨a.le,b⟩)
    (fun _ h => ⟨(mem_primes.mp h).1, (mem_primes.mp h).2.le⟩)).trans ?_
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sqrt_le_sqrt hx)
    (neg_nonpos.mpr hc.le))).trans he

variable {u w ε : ℝ} (D : Band)

theorem Clear.sum_depth (h : Clear u ε) (hle : u ≤ w) :
    ∑ p ∈ primes u w, depth D p ≤ (2 / D.lo) * (w-u+ε) := by
  simp only [depth, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos zero_lt_two D.pos).le
  exact sub_le_iff_le_add'.mp (le_of_abs_le (h u w le_rfl hle))

private theorem mem_log {E : Band} (p : Nat.Primes) {κ t : ℝ} (hk : 0 < κ) (ht : 0 < t) :
    p.val * (κ*t) ∈ E ↔
      log E.lo - (log κ + log t) ≤ log p.val ∧ log p.val < log E.hi - (log κ + log t) := by
  have hx := mul_pos (NeutralSubstitution.prime_pos p) (mul_pos hk ht)
  rw [Band.mem_iff, ← log_le_log_iff E.pos hx, ← log_lt_log_iff hx E.hi_pos,
    log_mul (NeutralSubstitution.prime_pos p).ne' (mul_pos hk ht).ne', log_mul hk.ne' ht.ne',
    sub_le_iff_le_add, lt_sub_iff_add_lt]

theorem Clear.sum_amount (h : Clear u ε) {κ : ℝ} (hk : 0 < κ) (E : Band)
    (hlo : u ≤ log (E.lo/κ) - log D.hi)
    (hhi : log (E.lo/κ) - log D.lo + E.len ≤ w) :
    (E.len - ε) * (2 * D.width) ≤ ∑ p ∈ primes u w, amount D κ E p := by
  apply Echo.sum_amount D hk
  intro t ht
  let x := log E.lo - (log κ + log t)
  let y := log E.hi - (log κ + log t)
  have he : y-x = E.len := by rw [E.len_eq]; dsimp [x,y]; ring
  have ht0 := D.mem_pos ht
  rw [log_div E.pos.ne' hk.ne'] at hlo hhi
  rw [E.len_eq] at hhi
  have hx : u ≤ x := by dsimp [x]; linarith [log_le_log ht0 ht.2.le]
  have hy : y ≤ w := by dsimp [y]; linarith [log_le_log D.pos ht.1]
  rw [show ((primes u w).filter (fun p => p.val * (κ*t) ∈ E)) = primes x y by
    ext p
    rw [Finset.mem_filter, mem_log p hk ht0, mem_primes, mem_primes]
    exact ⟨And.right, fun H => ⟨⟨hx.trans H.1, H.2.trans_le hy⟩,H⟩⟩, ← he]
  have hxy : x ≤ y := sub_nonneg.mp (he.ge.trans' E.len_pos.le)
  apply sub_le_comm.mp
  exact le_of_abs_le (by rw [abs_sub_comm]; exact h x y hx hxy)

end Echo

namespace Calibration.State

open Spectral
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

/-- Echo savings target at a prime, system normalization.
Each old slot saves its resonance amount on exactly one chosen packet
letter, on each of its two leaves. -/
def rebate (p : Nat.Primes) : ℝ :=
  2 * 𝔼 x : A, ∑ z : S.old x, Echo.amount s.band S.κ z.1.band p

theorem Regular.sum_rebate {S : State s q A} {g : Rate} {δ : ℝ}
    (hr : S.Regular g δ) {u w ε : ℝ} (hc : Echo.Clear u ε)
    (hlo : u ≤ g.r 49000 - log s.band.hi)
    (hhi : g.r 70000 - log s.band.lo + s.band.len ≤ w) :
    4 * s.band.width * (s.band.len - ε) * S.h ≤
      ∑ p ∈ Echo.primes u w, S.rebate p := by
  let m := (s.band.len - ε) * (2 * s.band.width)
  rw [show 4 * s.band.width * (s.band.len - ε) * S.h = 2 * (S.h * m) by dsimp [m]; ring]
  simp only [rebate, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [h, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [Finset.sum_comm, ← Multiset.card_coe, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  have hl := hr.len x z Multiset.coe_mem
  obtain ⟨ha,hb⟩ := hr.freq x z Multiset.coe_mem
  have hp := div_pos z.1.band.pos S.κ_pos
  rw [← le_log_iff_exp_le hp] at ha
  rw [← log_le_iff_le_exp hp] at hb
  dsimp only [m]
  rw [← hl]
  apply hc.sum_amount _ S.κ_pos
  · exact hlo.trans (sub_le_sub_right ha _)
  · rw [hl]
    exact (add_le_add (sub_le_sub_right hb _) le_rfl).trans hhi

end Calibration.State
end OAI.NumberTheory.Beal
end
end

end

section
-- merged from OAI.NumberTheory.Beal.SpectralBound.Test

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration.State

open WindowPrice Spectral NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
  [Fintype A] (S : State s q A)

/-- Neutral signals with common increment t. -/
def signals (t : ℝ) : NeutralSubstitution.Signals K S.P.env (A × Fin q) where
  cut := S.P.angle.cut
  y j x i := S.X j x (.inr i)
  typed _ := S.P.typed _
  t j := S.d j.1 + t

def lockTest (U : ℝ) : Test K S.P.env :=
  (∑ j : A × Fin q, ∑ i, S.ask (fun x => cipherVal s (S.X j x) i) (S.d j.1 + U)) +
  (∑ j : A × Fin q, ∑ i, S.ask (fun x => S.Z j x i) (S.d j.1))

/-- Test with markers, cipher and Z. -/
def neutralTest (U : ℝ) : Test K S.P.env :=
  S.marks + S.lockTest U

/-- With exact flag taps on X. -/
def flagTest (U t : ℝ) (v : FinPlace K) : Test K S.P.env :=
  S.neutralTest U + (S.signals t).flagTaps (s.flag v)

/-- Archive: only old markers and basal taps. -/
def archive : Test K S.P.env :=
  S.oldMarks + S.taps .idle

/-- Archive with reserve. -/
def archivePlus (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.archive + S.reserve .idle m H

theorem neutralTest_add (U t c : ℝ) :
    S.neutralTest U + (S.signals t).taps c = S.pureTest U (t-c) := by
  rw [neutralTest, pureTest, add_assoc]
  congr 1
  rw [lockTest, add_right_comm, taps_eq]
  rw [NeutralSubstitution.Signals.taps, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs =>
    rw [Fintype.sum_sum_type]
    lhs; rw [Fintype.sum_sum_type]
  simp only [resp_pure]
  simp only [Act.pure, Act.xOnly, pureH, Sum.elim_inl, Sum.elim_inr, add_zero,
    ← add_sub_assoc]
  rfl

theorem flagTaps_eq (U t : ℝ) (v : FinPlace K) :
    (S.signals t).flagTaps (s.flag v) =
      ∑ j : A × Fin q, ∑ i, S.ask (fun x => flagVal s v (S.X j x) i)
        (S.d j.1 + flagH s U t v (.inr i)) := by
  unfold NeutralSubstitution.Signals.flagTaps
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [flagVal, zsmul_eq_mul]
  refine congrArg (Test.tap _) ?_
  fin_cases i <;> simp [signals, flagH] <;> ring

theorem lockTest_taps (U : ℝ) : (S.lockTest U).Taps := by
  simp [lockTest, ask, Test.Taps]

theorem neutralTest_pure (U : ℝ) : (S.neutralTest U).Pure :=
  (Test.all_add ..).mpr ⟨S.marks_pure, (S.lockTest_taps U).pure⟩

theorem fee_neutralTest (U : ℝ) : (S.neutralTest U).fee = S.marks.fee := by
  rw [neutralTest, map_add, (S.lockTest_taps U).fee, add_zero]

theorem archive_pure : S.archive.Pure :=
  (Test.all_add ..).mpr ⟨S.oldMarks_pure, (S.taps_taps _).pure⟩

theorem archivePlus_pure (m : ℕ) (H : ℝ) : (S.archivePlus m H).Pure :=
  (Test.all_add ..).mpr ⟨S.archive_pure, (S.reserve_taps _ _ _).pure⟩

theorem fee_archivePlus (m : ℕ) (H : ℝ) : (S.archivePlus m H).fee = S.oldMarks.fee := by
  rw [archivePlus, archive, map_add, map_add, (S.taps_taps _).fee,
    (S.reserve_taps _ _ _).fee, add_zero, add_zero]

section Splice

open Cone

/-- Take X-side from the first assignment and Z-side from the second. -/
def splice (x y : S.P.Assign) : S.P.Assign
  | (a, .inl i) => x (a,.inl i)
  | (a, .inr i) => y (a,.inr i)

omit [Fintype A] in
@[simp] theorem splice_splice (x y : S.P.Assign) :
    S.splice (S.splice x y) (S.splice y x) = x := by
  funext ⟨a, i⟩
  cases i <;> rfl

/-- Swap Z-sides between paired assignments. -/
def swapZ : Equiv.Perm (S.P.Assign × S.P.Assign) where
  toFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  invFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem splice_rel {I : Sector} {x x' y y' : S.P.Assign}
    (hx : S.P.env.rel I x x') (hy : S.P.env.rel I y y') :
    S.P.env.rel I (S.splice x y) (S.splice x' y') := by
  rintro ⟨a, i|i⟩
  · exact hx (a,.inl i)
  · exact hy (a,.inr i)

theorem swapZ_isIso :
    (S.P.env.prod S.P.env).IsIso (S.P.env.prod S.P.env) S.swapZ := by
  rw [Env.isIso_iff]
  constructor <;> exact fun _ _ _ h => ⟨S.splice_rel h.1 h.2, S.splice_rel h.2 h.1⟩

end Splice

end OAI.NumberTheory.Beal.Calibration.State
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.SpectralBound

open WindowPrice Spectral Calibration NumberField Real OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

/-- Off the distinguished set there is no contribution to the spectral bound,
and no ramification. -/
structure Covers (s : Input K) (small : Finset (FinPlace K)) : Prop where
  flag (v) : v ∉ small → (s.flag v).Null
  delta (v) : v ∉ small → s.δ v = 0
  disc (v) : v ∉ small → v.abv (discr K) = 1

/-- Fixed setup for small-place estimates. -/
structure Scene (s : Input K) where
  small : Finset (FinPlace K)
  covers : Covers s small
  t : ℝ
  U : ℝ
  width_lt : s.band.width < t
  t_lt : t < U
  flag_lt (v) : (s.flag v).w / 2 < t
  flag_add_lt (v) : t + (s.flag v).w / 2 < U
  /-- Shallow marker depth -/
  low : ℝ
  low_pos : 0 < low
  /-- Local balancing correction -/
  loss : FinPlace K → ℝ
  /-- Required modulus -/
  M : ℕ
  M_pos : 0 < M

variable {s : Input K}

def Scene.gain (z : Scene s) (v : FinPlace K) : ℝ :=
  Module.finrank ℚ K *
    (2 * s.band.len * z.t + (s.flag v).psi s.band + 2 * s.band.width * s.δ v) -
    2 * s.band.width * log (v.abv (discr K)) -
    4 * z.loss v

variable {q : ℕ} {A : Type}

/-- Conditions on a snapshot to record comparisons. -/
structure Ready (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ) : Prop where
  q_pos : 0 < q
  m_pos : 0 < m
  dvd : z.M ∣ m
  basal (x : A) : 0 ≤ S.d x
  top (x : A) : 4 * (S.d x + z.U) ≤ S.top
  ceil (x : A) : S.d x + z.U ≤ H
  len (x : A) (a : Slot K) : a ∈ S.old x → a.band.len = s.band.len
  low_le : z.low ≤ S.top
  far_le : 2 / s.band.lo ≤ S.top

variable [Fintype A]

/-- Either marker budget or a slight overestimate, allowing the band enlargement. -/
def capAt (S : State s q A) (l : ℝ) : ℝ :=
  2 * (s.band.len + 3 * S.P.angle.η) * l *
    (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K)

def shallow (S : State s q A) (l : ℝ) : Test K S.P.env :=
  S.marks.scale (l / S.top)

/-- Exact comparison record on a snapshot. -/
structure Record (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ)
    (C : TestPrice K) (W : FinPlace K → TestPrice K) : Prop where
  neutral (F : Finset (FinPlace K)) : Disjoint z.small F →
    (∑ v ∈ z.small, v.place.weight * (S.cost C (S.pureTest z.U z.t) -
        S.cost (W v) (S.flagTest z.U z.t v))) +
      (∑ v ∈ F, v.place.weight * (S.cost C (S.pureTest z.U z.t) -
        S.cost (W v) (S.pureTest z.U z.t))) ≤
    S.cost C (S.pureTest z.U (z.t - s.band.width)) -
      S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom
  archive (v) :
    S.cost (W v) S.archive ≤ S.cost C S.archive
  archivePlus (v : FinPlace K) :
    v.place.weight * (S.cost C (S.archivePlus m H) -
      S.cost (W v) (S.archivePlus m H)) ≤ S.κ * S.oldMarks.fee / S.denom
  recession (v) (T : Test K S.P.env) : T.Taps → ∀ l : ℝ, 0 ≤ l → l ≤ S.top →
    S.cost (W v) (S.marks + T) ≤ S.cost (W v) (shallow S l) +
      (1 - l / S.top) * S.cost C (S.marks + T) + (l / S.top) * S.cost C T
  near (v) : v ∈ z.small →
    S.cost (W v) (shallow S z.low) ≤ capAt S z.low - 4 * z.loss v
  far (v) : v ∉ z.small →
    S.cost (W v) (shallow S (Echo.depth s.band v.resPrime)) ≤
      capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime
  exchange (v) : v ∈ z.small →
    S.cost (W v) (S.flagTest z.U z.t v) +
      S.cost (W v) (S.archivePlus m H) - S.resCost .idle m H + z.gain v ≤
    S.cost (W v) (S.mixTest z.U z.t v) + S.cost (W v) S.archive

/-- Ability to record the comparisons, for suitable setup. -/
def Source (s : Input K) (C : TestPrice K) : Prop :=
  ∃ z : Scene s,
    ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A] (S : State s q A) (m : ℕ) (H : ℝ),
      Ready z S m H → ∃ W, Record z S m H C W

end OAI.NumberTheory.Beal.SpectralBound
