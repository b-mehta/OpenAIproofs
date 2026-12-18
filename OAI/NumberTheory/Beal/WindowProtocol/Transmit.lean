module

public import OAI.NumberTheory.Beal.Sensor.PowerSensors
public import OAI.NumberTheory.Beal.PowerPrice.Loss
public import OAI.NumberTheory.Beal.Bose.SeedBasic
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.PowerPrice.PowerSensors
public import OAI.NumberTheory.Beal.Sensor.Multiplexing
public import OAI.NumberTheory.Beal.Sensor.Slots
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.Beal.WindowProtocol.Fee
import OAI.NumberTheory.Beal.Weighted
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Gauss.LocalModel
import OAI.NumberTheory.Beal.Gauss.Scale
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Gauss.PriceAt
public import OAI.NumberTheory.Beal.Gauss.System
public import OAI.NumberTheory.Beal.Gauss.Valid
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.Rate
import OAI.NumberTheory.Beal.Gauss.Calm
public import OAI.Combinatorics.WeakComposition
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Degree.DegreeBound
public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.PowerPrice.Cost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Mean.Basic

section
-- merged from OAI.NumberTheory.Beal.WindowProtocol.RMS

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset
open scoped Classical BigOperators

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N) [Finite X]

/-- Log radius of all noises in a slot. -/
@[expose] public def rad (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) : ℝ :=
  log (prob (P.base i) j)/2 - (P.win i).rms - log ‖σ (P.win i).d‖

@[expose] public def radius (σ : K →+* ℂ) (i : D) (t : P.Term i) : ℝ :=
  P.rad σ i t.1 + if t.2.isSome then 0 else (P.win i).tau

private def partsBound (c : Cut) : ℝ := if c.J = c.I then 1 else 3

private lemma parts_le (c : Cut) : (c.parts.card : ℝ) ≤ partsBound c := by
  unfold partsBound
  split
  · simp [c.parts_self ‹_›]
  · exact_mod_cast c.card_parts_le_three

local instance : Fintype X := Fintype.ofFinite X

private def moment (w : Win K A) (σ : K →+* ℂ) :=
  𝔼 x, ‖σ ((w.x x : K) / w.d)‖ ^ 2

private def mass (w : Win K A) (σ : K →+* ℂ) :=
  (partsBound w.cut + exp (2*w.tau) * moment w σ) / exp (2*w.rms)

private lemma mean_mass (w : Win K A) : 𝔼 σ, mass w σ = 1 := by
  unfold mass
  simp_rw [div_eq_mul_inv]
  rw [← expect_mul, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  let E := partsBound w.cut + exp (2*w.tau) * (𝔼 σ, moment w σ)
  have h : 0 < E := add_pos_of_pos_of_nonneg
    (by unfold partsBound; split <;> norm_num)
    (mul_nonneg (exp_pos _).le
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))
  change E * (exp (2 * (log E / 2)))⁻¹ = 1
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log h, mul_inv_cancel₀ h.ne']

omit [Finite X] [NumberField K] in
private lemma d_ne (σ : K →+* ℂ) (i : D) : σ (P.win i).d ≠ 0 :=
  (map_ne_zero σ).mpr (fun h => (P.win i).ne (NumberField.RingOfIntegers.ext h))

private lemma rad_norm (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :
    exp (2*P.rad σ i j) * ‖σ (P.win i).d‖^2 =
      prob (P.base i) j / exp (2*(P.win i).rms) := by
  have hd := norm_pos_iff.mpr (d_ne P σ i)
  rw [rad, mul_sub, mul_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    exp_sub, exp_sub, exp_log (prob_pos _ _), two_mul (log _), exp_add, ← sq, exp_log hd,
    div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]

variable [Nonempty X] [Fintype J] [Fintype D] {b : ℝ} [Fintype (P.Assign b)]

omit [NumberField K] in
private lemma marginal (s : J) (f : X → ℝ) : (𝔼 x : P.Assign b, f (x.1 s)) = 𝔼 x, f x := by
  let Y : Type := (({ j // j ≠ s } → X) × (P.Noise → Seed b))
  let e : P.Assign b ≃ X × Y :=
    (Equiv.prodCongr (Equiv.piSplitAt s (fun _ => X)) (Equiv.refl _)).trans
      (Equiv.prodAssoc ..)
  let : Fintype Y := Fintype.ofFinite _
  refine (Fintype.expect_equiv e _ (fun p => f p.1) (fun _ => rfl)).trans ?_
  rw [← univ_product_univ, expect_product]
  simp

omit [NumberField K] in
private lemma carrier_second (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :
    (𝔼 x : P.Assign b, ‖σ (P.carrier true i j x.1)‖^2) ≤
      ‖σ (P.win i).d‖^2 * moment (P.win i) σ := by
  cases j using Fin.lastCases with
  | last =>
    refine le_trans (b := 0) (by simp [carrier]) (mul_nonneg (sq_nonneg _) ?_)
    exact expect_nonneg fun _ _ => sq_nonneg _
  | cast k =>
    simp only [carrier, ↓reduceIte, Fin.lastCases_castSucc]
    rw [marginal P _ (fun x => ‖σ ((P.win i).x x)‖^2), moment, mul_expect]
    apply expect_le_expect
    intro x _
    rw [map_div₀, norm_div, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (d_ne P σ i)))]

variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable (e : K →+* F)

private lemma slot (σ : F →+* ℂ) (i : D) (j : Fin (N+1)) :
    ∑ o, exp (2*P.radius (σ.comp e) i (j,o)) *
      (𝔼 x, ‖σ (P.coefficient e true b i (j,o) x)‖^2) ≤
        prob (P.base i) j * mass (P.win i) (σ.comp e) := by
  let τ := σ.comp e
  let w := P.win i
  let d := ‖τ w.d‖
  let r := exp (2*P.rad τ i j)
  let s := exp (2*(P.rad τ i j + w.tau))
  rw [Fintype.sum_option]
  refine le_trans (b := s * (d^2 * moment w τ) + partsBound w.cut * (r * d^2))
    (add_le_add (mul_le_mul_of_nonneg_left (carrier_second P τ i j) (exp_pos _).le) ?_) ?_
  · refine le_trans (b := ∑ _o : P.Piece i, r * d^2) (sum_le_sum ?_) ?_
    · intro o _
      simp [coefficient, radius, r, d, w, τ]
    · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (parts_le _) (by unfold r; positivity)
  · have hs : s = r * exp (2*w.tau) := by rw [← exp_add, ← mul_add]
    have hr : r * d^2 = prob (P.base i) j / exp (2*w.rms) := rad_norm P τ i j
    change _ ≤ prob (P.base i) j * mass w τ
    apply le_of_eq
    rw [hs, mass, ← mul_div_assoc, mul_div_right_comm, ← hr]
    ring

public lemma rms_rig (h T : ℝ) :
    (P.rig e h T true b).RMS e P.radius := by
  refine ⟨fun σ i => mass (P.win i) σ, ?_, fun i => (mean_mass _).le⟩
  intro σ i
  rw [Fintype.sum_prod_type]
  exact (sum_le_sum fun j _ => slot P e σ i j).trans_eq (by rw [← sum_mul, sum_prob, one_mul])

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

end

section
-- merged from OAI.NumberTheory.Beal.WindowProtocol.Balance

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor Real Finset OAI.NumberTheory.Transcendence.Arith
open scoped BigOperators

private lemma entropy_trunc (B : Band) (N : ℕ) :
    log (1-ratio B) + ratio B * log (ratio B) / (1-ratio B) ≤
      ∑ j : Fin (N+1), prob B j * log (prob B j) := by
  let q := ratio B
  have hq : 0 < q := ratio_pos B
  have hq' : q < 1 := ratio_lt B
  have hp := sub_pos.mpr hq'
  change log (1-q) + q * log q / (1-q) ≤ _
  induction N with
  | zero =>
    simpa [prob] using add_nonpos (log_nonpos hp.le (by linarith))
      (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hq.le (log_nonpos hq.le hq'.le)) hp.le)
  | succ N ih =>
    rw [Fin.sum_univ_succ, prob_zero]
    simp_rw [prob_succ, log_mul (ratio_pos _).ne' (prob_pos _ _).ne', mul_assoc, ← mul_sum,
      mul_add, sum_add_distrib]
    rw [← sum_mul, sum_prob]
    simp only [← show q = ratio B from rfl]
    linear_combination (norm := (apply le_of_eq; field_simp; ring)) q * ih

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

section
variable [Finite X]

@[expose] public def beta (κ α : ℝ) (σ : K →+* ℂ) (i : D) (j : Fin (N+1)) :=
  κ * (α + P.rad σ i j)

public lemma shift (h T κ α : ℝ) (σ : K →+* ℂ) :
    PowerPrice.shift (P.score h T 0 0) κ α (P.radius σ) =
      P.score h T (P.discount κ) (P.beta κ α σ) := by
  funext i t
  simp only [PowerPrice.shift, score, radius, beta, discount, Pi.zero_apply]
  split <;> ring

private lemma sensor_balance (B : Band) (N : ℕ) (c d : ℝ) {κ : ℝ} (hk : 0 < κ)
    (α : ℝ) :
    κ * PowerPrice.rate α -
      (∑ j : Fin (N+1), prob B j * (κ * (α + (log (prob B j)/2 - c - d)))) ≤
        κ * (psi (ratio B) + c + d + exp (-2*α)/2) := by
  simp only [mul_left_comm _ κ, ← mul_sum]
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hk.le
  simp only [mul_add, mul_sub, ← mul_div_assoc, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← sum_div, sum_prob]
  unfold psi PowerPrice.rate
  linear_combination (entropy_trunc B N) / 2

end
variable [Fintype D]

@[expose] public def dues (κ : ℝ) (v : FinPlace K) :=
  ∑ i, P.weight i * (κ * -log (v.abv (P.win i).d))

private def duesInf (κ : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * (κ * log ‖σ (P.win i).d‖)

open Weighted in
private lemma dues_eq {V : Finset (FinPlace K)} (hc : P.Covered V) (κ : ℝ) :
    ∑ v ∈ V, v.place.weight * P.dues κ v = 𝔼 σ, P.duesInf κ σ := by
  have ht : Total (P.dues κ) (𝔼 σ, P.duesInf κ σ) := by
    simp only [duesInf, expect_sum_comm, ← mul_expect]
    refine Total.sum (fun i _ => Total.mul _ (Total.mul _ ?_))
    simpa using (total_log ((P.win i).d : K)).neg
  rw [← ht.eq, wsum, finsum_eq_sum_of_support_subset]
  intro v hv
  by_contra hn
  exact hv (by simp [dues, hc _ v hn])

variable [Finite X]

@[expose] public def offset (κ α : ℝ) (σ : K →+* ℂ) :=
  ∑ i, P.weight i * ∑ j, prob (P.base i) j * P.beta κ α σ i j

private lemma balance (σ : K →+* ℂ) {κ : ℝ} (hk : 0 < κ) (α : ℝ) :
    κ * (∑ i, P.weight i * PowerPrice.rate α) - P.offset κ α σ ≤
      κ * P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2) + P.duesInf κ σ := by
  rw [offset, fee, duesInf, mul_assoc _ _ (_ / 2), sum_mul]
  simp only [mul_sum _ _ κ, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm κ, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left
    (sensor_balance (P.base i) N (P.win i).rms (log ‖σ (P.win i).d‖) hk α)
    (P.weight_pos i).le).trans_eq ?_
  ring

open Filter Topology

public lemma payable {V : Finset (FinPlace K)} (hc : P.Covered V)
    {κ : ℝ} (hk : 0 < κ) {g : FinPlace K → ℝ} {a : ℝ}
    (h : ∀ α,
      ∑ v ∈ V, v.place.weight * (g v + P.dues κ v) ≤
        (𝔼 σ, (a - P.offset κ α σ)) + κ * ∑ i, P.weight i * PowerPrice.rate α) :
    ∑ v ∈ V, v.place.weight * g v ≤ a + κ * P.fee := by
  have ht : Tendsto
      (fun α => a + κ*P.fee + κ * (∑ i, P.weight i) * (exp (-2*α)/2))
      atTop (𝓝 (a + κ*P.fee)) := by
    have ht' : Tendsto (fun α => exp (-2*α)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    simpa using ((ht'.div_const 2).const_mul (κ * ∑ i, P.weight i)).const_add (a + κ*P.fee)
  refine ge_of_tendsto' ht fun α => ?_
  have hb := expect_le_expect (s := univ) fun σ _ => P.balance σ hk α
  rw [expect_sub_distrib, Fintype.expect_const, expect_add_distrib, Fintype.expect_const] at hb
  specialize h α
  simp_rw [mul_add, sum_add_distrib, P.dues_eq hc, expect_sub_distrib, Fintype.expect_const] at h
  linear_combination hb + h

end OAI.NumberTheory.Beal.WindowPrice.Mux
end

end

section
-- merged from OAI.NumberTheory.Beal.WindowProtocol.Near

/-!
# ε-close to a real constant
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Asymptotic
open Filter

variable {I : Type} {U : Ultrafilter I} {x y b : Asymptotic U} {r s ε : ℝ}

def Near (x : Asymptotic U) (r ε : ℝ) : Prop :=
  |x - const U r| ≤ const U ε

lemma Near.lower (h : Near x r ε) : const U (r-ε) ≤ x := by
  rw [map_sub, sub_le_comm]
  exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact h)

lemma Near.upper (h : Near x r ε) : x ≤ const U (r+ε) := by
  rw [map_add, ← sub_le_iff_le_add']
  exact (le_abs_self _).trans h

lemma Near.sub (h : Near x r (ε/2)) (h' : Near y s (ε/2)) :
    Near (x-y) (r-s) ε := by
  rw [Near, map_sub, sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add h h').trans_eq (by rw [← map_add, add_halves]))

lemma Near.diff (h : Near (x-b) r (ε/2)) (h' : Near (y-b) s (ε/2)) :
    Near (x-y) (r-s) ε := by simpa using h.sub h'

lemma Near.smul {g : ℝ} (hg : 0 < g) (h : Near x r (ε/g)) : Near (g • x) (g*r) ε := by
  rw [Near, const_mul, ← smul_sub]
  rcases abs_le.mp h with ⟨a,b⟩
  apply abs_le.mpr
  rw [show const U ε = g • const U (ε/g) by rw [← const_mul, mul_div_cancel₀ _ hg.ne'],
    ← smul_neg]
  exact ⟨smul_le_smul_of_nonneg_left a hg.le, smul_le_smul_of_nonneg_left b hg.le⟩

/-- Approaches a finite limit. -/
def Tracks (f : ℝ → Asymptotic U) (r : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ t in atTop, Near (f t) r ε

namespace Tracks
variable {f g c : ℝ → Asymptotic U}

lemma diff (h : Tracks (fun t => f t - c t) r) (h' : Tracks (fun t => g t - c t) s) :
    Tracks (fun t => f t - g t) (r-s) := by
  intro ε hε
  exact ((h _ (half_pos hε)).and (h' _ (half_pos hε))).mono fun _ p => p.1.diff p.2

lemma smul {a : ℝ} (h : Tracks f r) (ha : 0 < a) : Tracks (fun t => a • f t) (a*r) :=
  fun _ hε => (h _ (div_pos hε ha)).mono fun _ => Near.smul ha

lemma le (h : Tracks f r) (h' : Tracks g s) (hle : ∀ t, f t ≤ g t) : r ≤ s := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, ht, ht'⟩ := ((h _ (half_pos hε)).and (h' _ (half_pos hε))).exists
  rw [← add_halves ε, ← add_assoc, ← sub_le_iff_le_add]
  exact const_le.mp (ht.lower.trans ((hle t).trans ht'.upper))

lemma eq (h : Tracks f r) (h' : Tracks g s) (he : ∀ t, f t = g t) : r = s :=
  le_antisymm (h.le h' fun t => (he t).le) (h'.le h fun t => (he t).ge)

end Tracks
end OAI.NumberTheory.Beal.Asymptotic
end
end

end

section
-- merged from OAI.NumberTheory.Beal.WindowProtocol.Quote

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {v : FinPlace K} {κ : ℝ}
variable (h : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (live : Bool)

section
variable (e : K →+* F) (L : ScaledModel v κ) (a : Arena F L.B)

/-- Generic quote in a lab topped with a coefficient map and variables,
using the given seed zoom `b`. -/
def bid (b : L.I → ℝ) (T : ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun i => (P.rig e h T live (b i)).bid a (L.lab i).toPriceAt
    (PowerPrice.wt (P.score h T δ β) (L.b i))

lemma bid_scale [Costs] {g : ℝ} (hg : 0 < g) (b : L.I → ℝ) (T : ℝ) :
    P.bid h δ β live e (L.scale g hg) (a.scale g) b T =
      g⁻¹ • (P.scale g g⁻¹ (inv_pos.mpr hg)).bid (g*h) δ β live e L a b T := by
  unfold bid PowerPrice.Rig.bid
  rw [← Asymptotic.mk_const_mul]
  change Asymptotic.mk L.u _ = _
  apply congrArg
  funext i
  change Trial.price _ (a.scale g) ((L.lab i).toPriceAt.scale hg)
    (PowerPrice.extend _ (PowerPrice.wt _ (g * L.b i)) 0) = _
  rw [Trial.price_scale, PowerPrice.smul_extend, rig_scale, PowerPrice.Rig.trial_scale]
  have hwt : g • PowerPrice.wt (P.score h T δ β) (g * L.b i) =
      PowerPrice.wt ((P.scale g g⁻¹ (inv_pos.mpr hg)).score (g*h) T δ β) (L.b i) := by
    funext s t
    have he := P.score_scale g g⁻¹ (inv_pos.mpr hg) h T δ β s t
    rw [mul_inv_cancel₀ hg.ne', one_smul, one_smul, one_mul] at he
    simp only [Pi.smul_apply, PowerPrice.wt, he, smul_eq_mul]
    rw [div_mul_eq_div_div_swap, mul_div_cancel₀ _ hg.ne']
  rw [hwt]
  rfl

end

variable {e : K →+* F} {S : System e} (Z : Zoom S)

def frozen (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.frozen Z (fun n => P.rig e h T live n) (P.score h T δ β)

def warm (z : Z.Z v κ) (T : ℝ) : Asymptotic Z.U :=
  PowerPrice.warm Z (fun n => P.rig e h T live n) (P.score h T δ β) z

lemma frozen_eq (hs : S.Valid) (v : FinPlace K) :
    P.frozen h δ β live Z =
      P.bid h δ β live e (Z.coldLab v) S.arena (fun i => Z.b i) :=
  funext fun _ => PowerPrice.frozen_eq _ _ _ hs v

lemma warm_eq (hk : 0 < κ) (z : Z.Z v κ) :
    P.warm h δ β live Z z =
      P.bid h δ β live e (Z.thermalLab hk z) S.arena (fun i => Z.b i) := rfl

lemma warm_le (hs : S.Valid) (hk : 0 < κ) (z : Z.Z v κ) (T : ℝ) :
    P.warm h δ β live Z z T ≤ P.frozen h δ β live Z T :=
  PowerPrice.warm_le _ _ _ hs hk z

lemma frozen_scale (hs : S.Valid) {g : ℝ} (hg : 0 < g) (T : ℝ) :
    (P.scale g 1 one_pos).frozen (g*h) (g • δ) (g • β) live Z T =
      g • P.frozen h δ β live Z T := by
  have he : (P.scale g 1 one_pos).score (g*h) T (g • δ) (g • β) = g • P.score h T δ β := by
    funext s t
    simpa only [mul_one, Pi.smul_apply, smul_eq_mul] using P.score_scale g 1 one_pos h T δ β s t
  simp only [frozen, rig_scale, he]
  exact PowerPrice.frozen_scale _ _ _ hs hg

end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

end

set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Gauss OAI.NumberTheory.Transcendence.Arith Filter Topology Asymptotic
open scoped BigOperators

variable {K X J D : Type} [Field K] [NumberField K] [Finite X] [Nonempty X]
variable [Fintype J] [Fintype D] {A : Env X} {N : ℕ} (P : Mux K A J D N)
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
variable {e : K →+* F} {S : System e} (Z : Zoom S)
variable [Degree.PenaltyTheory]

private lemma eventually_payable (v : FinPlace K) (hs : S.Valid) :
    ∀ᶠ T in atTop, PowerPrice.Payable Z (fun n => P.rig e 1 T true n) (P.score 1 T 0 0) P.weight := by
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt one_pos 0 0] with T hT he
  refine PowerPrice.payable Z _ _ v hs P.sector (fun _ => P.rig_typed _ _ _ _ _)
    (fun _ => height_pos one_pos hT) (fun _ => rfl)
    (P.floorScore_pos one_pos hT) P.weight_pos (fun i => ?_) he
  exact mul_div_mul_left _ _ (height_pos one_pos hT).ne'

variable [Costs]

private lemma passage (v₀ : FinPlace K) (hs : S.Valid) {V : Finset (FinPlace K)}
    {κ : ℝ} (hk : 0 < κ) (α : ℝ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ z,
      Near (P.frozen 1 0 0 true Z T - P.warm 1 0 0 true Z z T) (g v z) ε)
    (a : (K →+* ℂ) → ℝ)
    (ha : ∀ σ, Tracks
      (fun T => P.frozen 1 (P.discount κ) (P.beta κ α σ) true Z T - P.frozen 1 0 0 true Z T)
      (a σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤
      (𝔼 σ, a σ) + κ * ∑ i, P.weight i * PowerPrice.rate α := by
  have hl : Continuous (fun ε : ℝ => ∑ v ∈ V, v.place.weight * (Z.mean v κ (g v) - ε)) := by
    fun_prop
  have hr : Continuous (fun ε : ℝ =>
      (𝔼 σ, a σ) + ε + κ * ∑ i, P.weight i * PowerPrice.rate α) := by fun_prop
  have hl' := (hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hr' := (hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero, add_zero] at hl' hr'
  apply le_of_tendsto_of_tendsto hl' hr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨T, hp, hv, hσ⟩ := ((P.eventually_payable Z v₀ hs).and
    ((V.eventually_all.mpr (fun v hv => hg v hv ε hε)).and
      (eventually_all.mpr (fun σ => ha σ ε hε)))).exists
  let (b : ℝ) : Fintype (P.Assign b) := Fintype.ofFinite _
  have h := PowerPrice.pf Z _ _ hs P.weight_pos hp
    (P.tends_log_card.comp tendsto_natCast_atTop_atTop)
    (fun _ => P.rms_rig e 1 T) V hk α (fun v z => g v z - ε)
    (fun v h => (hb v h).sub (.const ε))
    (fun v h z => (hv v h z).lower)
    (fun σ => a σ + ε) (fun σ => by rw [P.shift]; exact (hσ σ).upper)
  simpa only [Mean.sub, Mean.const, Finset.expect_add_distrib, Fintype.expect_const] using h

theorem transmit (v₀ : FinPlace K) (hs : S.Valid) {V : Finset (FinPlace K)} (hc : P.Covered V)
    {κ : ℝ} (hk : 0 < κ) (g : ∀ v, Z.Z v κ → ℝ)
    (hb : ∀ v ∈ V, Mean.Bdd (g v))
    (hg : ∀ v ∈ V, ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ z,
      Near (P.frozen 1 0 0 true Z T - P.warm 1 0 0 true Z z T) (g v z + P.dues κ v) ε)
    (a : ℝ)
    (ha : ∀ α σ, Tracks
      (fun T => P.frozen 1 (P.discount κ) (P.beta κ α σ) true Z T - P.frozen 1 0 0 true Z T)
      (a - P.offset κ α σ)) :
    ∑ v ∈ V, v.place.weight * Z.mean v κ (g v) ≤ a + κ * P.fee := by
  refine P.payable hc hk fun α => ?_
  simpa only [Mean.add, Mean.const] using
    P.passage Z v₀ hs hk α (fun v z => g v z + P.dues κ v)
      (fun v h => (hb v h).add (.const _)) hg _ (ha α)

end OAI.NumberTheory.Beal.WindowPrice.Mux
