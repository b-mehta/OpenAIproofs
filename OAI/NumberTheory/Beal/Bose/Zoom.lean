module

public import OAI.NumberTheory.Beal.Bose.SeedTest
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Bose.Cost
public import OAI.NumberTheory.Beal.Bose.Query
public import OAI.NumberTheory.Beal.Bose.RadialBounds
public import OAI.NumberTheory.Beal.Bose.SeedBasic
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Sector
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Bose.Regular
import Mathlib.MeasureTheory.Integral.Layercake
public import OAI.NumberTheory.Beal.Profile.LogHaar
import OAI.NumberTheory.Beal.Bose.Weak
public import OAI.NumberTheory.Beal.Cone.Geometry

section
-- merged from OAI.NumberTheory.Beal.Bose.Branch

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Seed Real Topology

variable [Costs] (L : LocalModel B p) (I : Sector) {m : ℕ} {h s : ℝ}

/-- Elementary branch fee: Vandermonde. -/
private theorem testPrice_vandermonde [NeZero m] (hh : 0 < h) (hs : 0 < s)
    {f : ∀ i, Fin m → L.R i}
    (hf : ∀ᶠ i in U B, Pairwise fun j k => L.av (L.lift i (f i j) - L.lift i (f i k)) = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s ≤ testPrice L I f h s := by
  have ht : (Read.tap (up h) (fun _ => id)).UB (request L I f h s)
      (Asymptotic.const (U B) (((Nat.card (Fin m) : ℝ) - 1) * s)) :=
    ub_tap_read_ask etype hf hs.le
  have he := ht.cost
  rwa [cost_tap _ hh.le, cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le, Nat.card_fin,
    ← sub_le_iff_le_add] at he

private theorem pot_ge_testPrice_add {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (emb : A →+* B) (n : ℕ)
    (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s +
      testPrice L I (slotLabel L emb n) h (m*s) ≤ L.pot I h s := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨x,hx,hxp,hxs⟩ := L.branches hm ha
  choose y hy using fun k : Fin (q p n) => IsAlgClosed.exists_pow_nat_eq (slot A k) hm
  have hyo (k) : IsOfFinOrder (y k) := by
    obtain ⟨d, hd, he⟩ := (slot_finOrder A k).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m*d, mul_pos hm hd, by rw [pow_mul, hy, he]⟩

  let g i (z : Fin m × Fin (q p n)) := L.red i (x z.1) * L.red i (emb (y z.2))
  have hg : ∀ᶠ i in U B, ∀ z, slotLabel L emb n i z.2 = g i z ^ m := by
    apply eventually_all.mpr
    intro z
    filter_upwards [L.eventually_mem_S (hx z.1), eventually_root L emb (hyo z.2)] with i hx' hy'
    unfold g
    rw [slotLabel, mul_pow, ← L.red_pow hx', hxp, red_one, one_mul, ← L.red_pow hy',
      ← map_pow, hy]
  refine le_trans (add_le_add
    (testPrice_vandermonde L I hh hs (f := fun i j => L.red i (x j)) (eventually_sep L hx hxs))
    le_rfl) ?_
  refine le_trans ?_ (testPrice_le L I g h hs)
  refine testPrice_joint hs (by positivity) ?_ (fun i k => L.red i (emb (y k)⁻¹)) ?_
  · rw [request_congr hg]
    exact request_pow g hs.le m
  · apply eventually_all.mpr
    intro z
    filter_upwards [eventually_root L emb (hyo z.2),
      eventually_root L emb (inv_finOrder (hyo z.2))] with i h₁ h₂
    unfold g
    rw [mul_assoc, ← L.red_mul h₁ h₂, ← map_mul, mul_inv_cancel₀ (hyo z.2).isUnit.ne_zero,
      map_one, red_one, mul_one]

theorem ratio_lower (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s ≤ L.pot I h s - L.pot I h (m*s) := by
  obtain ⟨emb⟩ := L.hasQbar
  rw [le_sub_iff_add_le]
  exact le_of_tendsto' (tendsto_const_nhds.add (tends_slot L I emb hh (by positivity)))
    (fun n => pot_ge_testPrice_add L I emb n hh hs hm ha)

theorem ratio_upper (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    L.pot I h s - L.pot I h (m*s) ≤ I.mass*h*log m + 2*((m-1 : ℝ)*s) := by
  let d J := L.pot J h s - L.pot J h (m*s)
  have hs' : 0 < (m : ℝ)*s := by positivity
  have hd : Angular d := (angular_pot L h hs).sub (angular_pot L h hs')
  have hlo (J) : J.mass*h*log m - (m-1 : ℝ)*s ≤ d J := ratio_lower L J hh hs hm ha
  let g D := d D - D.mass*h*log m
  have glim : Tendsto g atTop (𝓝 (boseCost h s - boseCost h (m*s) - 1*h*log m)) :=
    ((tends_pot L h hs).sub (tends_pot L h hs')).sub ((tends_mass.mul_const h).mul_const _)
  suffices g I - 2*((m-1 : ℝ)*s) ≤ 0 by
    dsimp only [g,d] at this
    linarith
  refine le_trans (ge_of_tendsto glim ?_) (sub_nonpos.mpr (by
    rw [one_mul]; exact boseCost_sub_nat_le hh.le hs hm))
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  dsimp only [g]
  rw [hd h₁, hd h₂, angular_mass h₁, angular_mass h₂]
  linarith [hlo J, hlo K]

omit [Costs] in
private theorem good_int (k : ℕ) : L.av ((p.val*k+1 : ℕ) : B) = 1 := by
  have hk : L.av (k : B) ≤ 1 := L.av_le_one (natCast_mem L.O _)
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, L.ultra.add_eq_right_of_lt (AbsoluteValue.map_neg _), map_one]
  rw [map_mul, map_one]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (L.av.nonneg _) hk) L.av_p_lt

private def corr (h s : ℝ) := L.pot I h s + I.mass*h*log s

private theorem corr_mul_low (hh : 0 < h) (hs : 0 < s)
    (hm : 0 < m) (ha : L.av m = 1) :
    corr L I h s - 2*(m*s) ≤ corr L I h (m*s) := by
  unfold corr
  rw [log_mul (by positivity) hs.ne']
  linarith [ratio_upper L I hh hs hm ha]

private theorem corr_mul_up (hh : 0 < h) (hs : 0 < s)
    (hm : 0 < m) (ha : L.av m = 1) :
    corr L I h (m*s) ≤ corr L I h s + m*s := by
  unfold corr
  rw [log_mul (by positivity) hs.ne']
  linarith [ratio_lower L I hh hs hm ha]

omit [Costs] in
private theorem bounds (a t : ℝ) (ha : 0 < a) (hat : a ≤ t) :
    let k := ⌊(t/a - 1) / p.val⌋₊
    let m := p.val*k + 1
    t - p.val*a ≤ m*a ∧ m*a ≤ t := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  let b := (t/a - 1) / p.val
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (a := b)
    (div_nonneg (sub_nonneg.mpr ((one_le_div ha).mpr hat)) hp.le))
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one b)
  dsimp only
  push_cast
  rw [sub_le_iff_le_add, ← add_mul, ← div_le_iff₀ ha, ← le_div_iff₀ ha]
  unfold b at *
  constructor <;> linarith

/-- A useful uniform quantitative version, comparing two positive
scores by taking prime-to-p multiples of a much smaller score. -/
theorem ratio_bound {t : ℝ} (hh : 0 < h) (hs : 0 < s) (ht : 0 < t) :
    L.pot I h t + I.mass*h*log t ≤ L.pot I h s + I.mass*h*log s + 2*s + t := by
  let n (i : ℕ) := p.val*i + 1
  let a i := s / (n i : ℝ)
  let m i := n ⌊(t/a i - 1) / p.val⌋₊
  let r i := (m i : ℝ) * a i
  have hn (i) : 0 < n i := Nat.succ_pos _
  have hn' (i) : 0 < (n i : ℝ) := by exact_mod_cast hn i
  have ha (i) : 0 < a i := div_pos hs (hn' _)
  have hr (i) : 0 < r i := mul_pos (hn' _) (ha i)
  have hnTop : Tendsto n atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => by dsimp [n]; nlinarith [p.property.pos]) tendsto_id
  have ha0 : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hnTop)
  have he : ∀ᶠ i in atTop, t-p.val*a i ≤ r i ∧ r i ≤ t :=
    (ha0.eventually (ge_mem_nhds ht)).mono fun i => bounds _ _ (ha i)
  have hlo := (tendsto_const_nhds (x := t)).sub (ha0.const_mul (p.val : ℝ))
  rw [mul_zero, sub_zero] at hlo
  have hlim : Tendsto r atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (he.mono fun _ hi => hi.1) (he.mono fun _ hi => hi.2)
  refine le_of_tendsto (tendsto_const_nhds.add ((hlim.log ht.ne').const_mul _)) ?_
  filter_upwards [he] with i hi
  have hlow := corr_mul_low L I hh (ha i) (hn i) (good_int L i)
  have eq : (n i : ℝ)*a i = s := mul_div_cancel₀ _ (hn' i).ne'
  rw [eq] at hlow
  calc
    _ ≤ corr L I h (r i) := add_le_add (pot_anti L I h (hr i) hi.2) le_rfl
    _ ≤ corr L I h (a i) + r i := corr_mul_up L I hh (ha i) (hn _) (good_int L _)
    _ ≤ _ := add_le_add (sub_le_iff_le_add.mp hlow) hi.2

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Bose.Measure

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

open BoseDist Profile MeasureTheory
open scoped ENNReal

variable {F : ℝ → ℝ} {b s : ℝ}

namespace Radial

private theorem cdf_eq (h : Radial F) (x : ℝ) : cdf F x = deriv F x := by
  rw [cdf, dite_eq_left h.mono_deriv, Monotone.stieltjesFunction_eq]
  exact h.cont_deriv.continuousAt.continuousWithinAt.rightLim_eq

private theorem Ioc_eq (h : Radial F) (x y : ℝ) :
    (cdf F).measure (Ioc x y) = ENNReal.ofReal (deriv F y - deriv F x) := by
  rw [StieltjesFunction.measure_Ioc, h.cdf_eq, h.cdf_eq]

theorem zoom_sum (h : Radial F) {ι : Type*} {G : ι → ℝ → ℝ}
    (hg : ∀ i, Radial (G i)) {s : Finset ι} (e : ∀ x, F x = ∑ i ∈ s, G i x) (b : ℝ) :
    zoom F b = ∑ i ∈ s, zoom (G i) b := by
  have ed (x) : deriv F x = ∑ i ∈ s, deriv (G i) x := by
    rw [funext e]
    exact (HasDerivAt.fun_sum fun i _ => ((hg i).diff x).hasDerivAt).deriv
  have em : (cdf F).measure = ∑ i ∈ s, (cdf (G i)).measure := by
    refine Measure.ext_of_Ioc _ _ (fun x y hxy => ?_)
    simp_rw [Measure.finsetSum_apply, h.Ioc_eq, fun i => (hg i).Ioc_eq]
    rw [ed, ed, ← Finset.sum_sub_distrib]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.mpr ((hg i).mono_deriv hxy.le)
  unfold zoom
  split
  · rw [em, Measure.map_finset_sum (by fun_prop)]
  · simp

theorem zoom_add (h : Radial F) {G H : ℝ → ℝ} (hg : Radial G) (hh : Radial H)
    (e : ∀ x, F x = G x + H x) (b : ℝ) :
    zoom F b = zoom G b + zoom H b := by
  let g (i : Bool) := if i then G else H
  have r (i) : Radial (g i) := by cases i; exact hh; exact hg
  simpa [g] using h.zoom_sum (s := Finset.univ) r (by simp [g, e]) b

theorem zoom_mul (F : ℝ → ℝ) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    zoom F (b*t) = (zoom F b).map (fun r => t*r) := by
  unfold zoom
  simp only [mul_pos_iff_of_pos_right ht]
  split
  · rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, ← mul_div_assoc, mul_comm t b]
  · simp

private theorem Iic_eq (h : Radial F) (x : ℝ) :
    (cdf F).measure (Iic x) = ENNReal.ofReal (deriv F x) := by
  rw [StieltjesFunction.measure_Iic (l := 0), sub_zero, h.cdf_eq]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  rw [h.cdf_eq, h.deriv_zero ht]

private theorem pos (h : Radial F) : ∀ᵐ x ∂(cdf F).measure, 0 < x := by
  simp only [ae_iff, not_lt]
  change (cdf F).measure (Iic 0) = 0
  rw [h.Iic_eq, h.deriv_zero le_rfl, ENNReal.ofReal_zero]

theorem zoom_tail (h : Radial F) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    zoom F b (Ici r) < ∞ := by
  unfold zoom
  split
  · rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
    refine lt_of_le_of_lt (measure_mono_ae (t := Iic (b/r)) ?_) (by rw [h.Iic_eq]; simp)
    filter_upwards [h.pos] with x hx hrx
    change x ≤ b/r
    rw [le_div_iff₀ hr, mul_comm]
    exact (le_div_iff₀ hx).mp hrx
  · simp

private theorem hinge_int (h : Radial F) (a : ℝ) :
    Integrable (fun x => max (a - x) 0) (cdf F).measure := by
  apply IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Icc 0 a)
  · exact ContinuousOn.integrableOn_Icc (by fun_prop)
  filter_upwards [h.pos] with x hx ha
  have : a < x := lt_of_not_ge fun e => ha ⟨hx.le, e⟩
  exact max_eq_right (sub_nonpos.mpr this.le)

private theorem hinge_eq (h : Radial F) (a : ℝ) :
    ∫ x, max (a - x) 0 ∂(cdf F).measure = F a := by
  rw [(h.hinge_int a).integral_eq_integral_Ioc_meas_le (M := max a 0)
    (.of_forall fun _ => le_max_right ..) (h.pos.mono fun x hx =>
      max_le_max (sub_le_self a hx.le) le_rfl)]
  have hd (t) : HasDerivAt (fun x => -F (a - x)) (deriv F (a - t)) t := by
    simpa using! ((h.diff _).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub a)).neg
  calc
    _ = ∫ t in Ioc 0 (max a 0), deriv F (a - t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have n (x) : 0 ≤ deriv F x := by
        rw [← h.deriv_zero (min_le_right x 0)]; exact h.mono_deriv (min_le_left x 0)
      rw [show {x | t ≤ max (a-x) 0} = Iic (a-t) by
        ext; simp [not_le.mpr ht.1, le_sub_comm]]
      rw [Measure.real, h.Iic_eq, ENNReal.toReal_ofReal (n _)]
    _ = F a := by
      have hc := h.cont_deriv.comp (continuous_const.sub continuous_id' : Continuous (a - ·))
      rw [← intervalIntegral.integral_of_le (le_max_right ..),
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            (hc.intervalIntegrable ..)]
      rw [h.nonpos (sub_nonpos.mpr (le_max_left ..))]
      simp

private theorem hinge_id (a x : ℝ) (ht : 0 < s / b) :
    max (a - s / (b/x)) 0 = (s/b) * max (a / (s/b) - x) 0 := by
  rw [mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub, mul_div_cancel₀ _ ht.ne',
    div_div_eq_mul_div, mul_div_right_comm]

theorem integrable_hinge (h : Radial F) (a b : ℝ) (hs : 0 < s) :
    Integrable (fun r => max (a - s / r) 0) (zoom F b) := by
  unfold zoom
  split
  next hb =>
    rw [integrable_map_measure (by fun_prop) (by fun_prop), Function.comp_def]
    simp_rw [fun x => hinge_id a x (div_pos hs hb)]
    exact (h.hinge_int _).const_mul _
  · simp

theorem integral_hinge (h : Radial F) (a : ℝ) (hb : 0 < b) (hs : 0 < s) :
    ∫ r, max (a - s / r) 0 ∂(zoom F b) = (s/b) * F (a / (s/b)) := by
  rw [zoom, ite_eq_left hb, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [fun x => hinge_id a x (div_pos hs hb)]
  rw [integral_const_mul, h.hinge_eq]

/-- Radial measure in the negative log frequency coordinate. For positive b. -/
def ν (F : ℝ → ℝ) (b : ℝ) : Measure ℝ :=
  (cdf F).measure.map (fun x => log (x / b))

theorem zoom_eq (h : Radial F) (hb : 0 < b) :
    zoom F b = (ν F b).map (fun x => exp (-x)) := by
  rw [zoom, ite_eq_left hb, ν, Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [h.pos] with x hx
  rw [Function.comp_apply, exp_neg, exp_log (div_pos hx hb), inv_div]

private theorem ν_Ioc (h : Radial F) (hb : 0 < b) (x y : ℝ) :
    ν F b (Ioc x y) = ENNReal.ofReal (deriv F (b * exp y) - deriv F (b * exp x)) := by
  rw [ν, Measure.map_apply (by fun_prop) measurableSet_Ioc, ← h.Ioc_eq]
  apply measure_congr
  filter_upwards [h.pos] with z hz
  change log (z / b) ∈ Ioc x y ↔ z ∈ Ioc (b * exp x) (b * exp y)
  rw [mem_Ioc, mem_Ioc, lt_log_iff_exp_lt (div_pos hz hb), log_le_iff_le_exp (div_pos hz hb),
    lt_div_iff₀' hb, div_le_iff₀' hb]

theorem ν_real (h : Radial F) (hb : 0 < b) {x y} (hxy : x ≤ y) :
    (ν F b).real (Ioc x y) = deriv F (b * exp y) - deriv F (b * exp x) := by
  rw [Measure.real, h.ν_Ioc hb, ENNReal.toReal_ofReal]
  apply sub_nonneg.mpr
  apply h.mono_deriv
  gcongr

theorem ν_le (h : Radial F) (hb : 0 < b) : ν F b ≤ volume := by
  let g x := x - deriv F (b * exp x)
  have gm : Monotone g := by
    intro x y hxy
    have k := h.bound (add_le_add_right hxy (log b))
    rw [exp_add, exp_add, exp_log hb] at k
    unfold g
    linarith
  have gc := continuous_id'.sub (h.cont_deriv.comp (continuous_const.mul continuous_exp :
    Continuous (fun x => b * exp x)))
  let G : StieltjesFunction ℝ :=
    ⟨g, gm, fun _ => gc.continuousAt.continuousWithinAt⟩
  have e : volume = ν F b + G.measure := by
    refine Measure.ext_of_Ioc _ _ fun x y hxy => ?_
    have k := h.mono_deriv (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hxy.le) hb.le)
    rw [volume_Ioc, Measure.add_apply, h.ν_Ioc hb, G.measure_Ioc,
      ← ENNReal.ofReal_add (sub_nonneg.mpr k) (sub_nonneg.mpr (G.mono hxy.le))]
    congr 1
    change y - x = _ + (g y - g x)
    unfold g
    ring
  rw [e]
  intro s
  rw [Measure.add_apply]
  exact le_self_add

theorem negExp_me : MeasurableEmbedding (fun x => exp (-x)) :=
  (continuous_exp.comp continuous_neg).measurableEmbedding
    (exp_injective.comp neg_injective)

theorem negExp_eq : logHaar = volume.map (fun x => exp (-x)) := by
  change volume.map exp = volume.map (exp ∘ Neg.neg)
  rw [← Measure.map_map measurable_exp measurable_neg, Measure.map_neg_eq_self]

theorem zoom_le (h : Radial F) (b : ℝ) : zoom F b ≤ logHaar := by
  by_cases hb : 0 < b
  · rw [h.zoom_eq hb, negExp_eq]
    exact Measure.map_mono (h.ν_le hb) negExp_me.measurable
  · rw [zoom, ite_eq_right hb]
    exact bot_le

end Radial
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

end

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Real MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable [Costs] (L : LocalModel B p) (I : Sector)

private def F (x : ℝ) := L.pot I x 1

private theorem convex_pot {s : ℝ} (hs : 0 < s) :
    ConvexOn ℝ Set.univ (fun x => L.pot I x s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [show a = 1-b by linarith]
  exact pot_convex L I x y hs ⟨hb, by linarith⟩

private theorem regular : Radial (F L I) := by
  unfold F
  refine radial_of_convex (fun _ hx => pot_of_nonpos L I hx one_pos)
    (convex_pot L I one_pos) ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [show a = 1-b by linarith]
  simp only [smul_eq_mul]
  linarith [pot_curvature L I x y one_pos ⟨hb, by linarith⟩]

omit [Costs] in
private theorem μ_eq : L.μ I = BoseDist.zoom (F L I) := L.μ_def I

theorem boseLaws : L.BoseLaws where
  toQueryLaws := queryLaws L
  μ_le_logHaar I b := by
    rw [μ_eq]; exact (regular L I).zoom_le b
  μ_Ici_lt_top I b _ hr := by
    rw [μ_eq]; exact (regular L I).zoom_tail b hr
  μ_mul I b _ ht := by
    rw [μ_eq]; exact Radial.zoom_mul _ b ht
  μ_split {I J K} h b := by
    simp only [μ_eq]
    exact (regular L I).zoom_add (regular L J) (regular L K)
      (fun x => angular_pot L x one_pos h) b
  μ_partition {I} _ h b := by
    simp only [μ_eq]
    exact (regular L I).zoom_sum (regular L) (fun x => partition_pot L h x one_pos) b
  integrable_hinge I b h _ hs := by
    rw [μ_eq]; exact (regular L I).integrable_hinge h b hs
  cap_ask I a h {s b} hb hs := by
    have hp := div_pos hs hb
    rw [cap_ask_eq L I a h hp, μ_eq, (regular L I).integral_hinge h hb hs,
      F, ← pot_scale L I _ one_pos hp, mul_one, mul_div_cancel₀ _ hp.ne']
  cap_ask_le I a h _ hs := by
    rw [cap_ask_eq L I a h hs]
    exact Asymptotic.const_le.mpr (pot_le L I h hs)
  ask_seed I h b _ _ _ _ _ emb hs := ask_seed L I emb h b hs

private def shape (b x : ℝ) := L.pot I x b⁻¹ - x * L.pot I 1 b⁻¹

private theorem shape_c1 {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ConvexOn ℝ Set.univ (shape L I b) ∧
    HasDerivAt (shape L I b) (deriv (F L I) (b*x) - L.pot I 1 b⁻¹) x := by
  unfold shape
  constructor
  · refine (convex_pot L I (inv_pos.mpr hb)).sub
      (g := fun y => y * L.pot I 1 b⁻¹) ⟨convex_univ, ?_⟩
    intros
    simp only [smul_eq_mul]
    apply le_of_eq; ring
  · apply HasDerivAt.fun_sub
    · have e (y) : L.pot I y b⁻¹ = (F L I) (b*y) / b := by
        have h := pot_scale L I y (inv_pos.mpr hb) hb
        rw [mul_inv_cancel₀ hb.ne'] at h
        rw [F, h, mul_div_cancel_left₀ _ hb.ne']
      simp_rw [e]
      simpa [hb.ne'] using!
        (((regular L I).diff _).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul b)).div_const b
    · simpa using! (hasDerivAt_id' x).mul_const (L.pot I 1 b⁻¹)

variable {Z : Type} {l : Filter Z} {b : Z → ℝ} (M : Z → LocalModel B p)

private theorem tends_shape (hb : Tendsto b l atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => shape (M i) I (b i) x) l (𝓝 (I.mass * (x * log x))) := by
  have hlim := (tendsto_inv_atTop_zero.comp hb).const_mul (2 * (1+x))
  rw [mul_zero] at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim)
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  have hs := inv_pos.mpr hi
  have ht := mul_pos hx hs
  have up := ratio_bound (M i) I hx ht hs
  have lo := ratio_bound (M i) I hx hs ht
  have e := pot_scale (M i) I 1 hs hx
  rw [mul_one] at e
  rw [e, log_mul hx.ne' hs.ne'] at up lo
  simp only [shape, Function.comp_apply, Real.dist_eq, Real.norm_eq_abs, abs_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem tends_d (hb : Tendsto b l atTop) (y : ℝ) :
    Tendsto (fun i => deriv (F (M i) I) (b i * exp y) - (M i).pot I 1 (b i)⁻¹) l
      (𝓝 (I.mass * (y + 1))) := by
  have hd : HasDerivAt (fun x => I.mass * (x * log x)) (I.mass * (y+1)) (exp y) := by
    simpa [(exp_pos y).ne'] using!
      ((hasDerivAt_id' _).mul (hasDerivAt_log (exp_pos y).ne')).const_mul I.mass
  refine deriv_limit (f := fun i => shape (M i) I (b i)) ?_ hd ?_ tendsto_const_nhds
    (tends_shape I M hb (exp_pos y))
  · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi using shape_c1 (M i) I hi _
  · filter_upwards [lt_mem_nhds (exp_pos y)] with x hx using tends_shape I M hb hx

open Radial

private theorem tends_log (hb : Tendsto b l atTop) {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂ν (F (M i) I) (b i)) l
      (𝓝 (I.mass * ∫ x, f x)) := by
  let c := ENNReal.ofReal I.mass
  have hc : c.toReal = I.mass := ENNReal.toReal_ofReal I.mass_pos.le
  rw [← hc, ← smul_eq_mul, ← integral_smul_measure]
  have pos := hb.eventually (eventually_gt_atTop 0)
  refine weak_of_Ioc (pos.mono fun i hi => (regular (M i) I).ν_le hi) ?_ ?_ hf
  · intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left bot_le
      (by simpa [c] using ENNReal.ofReal_le_ofReal I.mass_le_one)
  · intro x y hxy
    rw [Measure.real, Measure.smul_apply, smul_eq_mul, volume_Ioc, ENNReal.toReal_mul, hc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
    have h := (tends_d I M hb y).sub (tends_d I M hb x)
    rw [← mul_sub, add_sub_add_right_eq_sub] at h
    apply h.congr'
    filter_upwards [pos] with i hi
    rw [sub_sub_sub_cancel_right, (regular (M i) I).ν_real hi hxy.le]

theorem tends_μ (hb : Tendsto b l atTop) {f : ℝ → ℝ} (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ x, f x ∂(M i).μ I (b i)) l
      (𝓝 (I.mass * ∫ x, f x ∂logHaar)) := by
  rw [negExp_eq, negExp_me.integrable_map_iff] at hf
  rw [negExp_eq, negExp_me.integral_map]
  apply (tends_log I M hb hf).congr'
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  rw [μ_eq, (regular (M i) I).zoom_eq hi, negExp_me.integral_map]
  rfl

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
