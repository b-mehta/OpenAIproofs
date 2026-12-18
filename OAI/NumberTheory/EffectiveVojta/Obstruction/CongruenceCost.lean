module

public import OAI.NumberTheory.ABC.HeightPrice.Spec
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
public import OAI.NumberTheory.ABC.Cost.MarkedTensor
import OAI.NumberTheory.ABC.Cost.MarkedTools

section
-- merged from OAI.NumberTheory.EffectiveVojta.Obstruction.CostTransfer

/-!
# Transferring price bounds along congruences

Apply the height-price menu directly to the prescribed tensor. Pairwise
coprimality ensures that at each finite place, at most one modulus contributes
to the valuation of their product. The upper bound may be `⊥`, so that
vanishing of every comparison tensor implies vanishing of the given tensor.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)

variable {K I X : Type} [Field K] [NumberField K] [Finite X] [Fintype I] [Nonempty I]

/-- At most one nonunit factor per finite place. -/
private lemma abv_prod {d : I → ℤ} (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (w : FinPlace K) :
    ∃ i, w.abv (↑(∏ j, d j)) = w.abv (d i) := by
  -- Choose a nonunit if available, arbitrary index otherwise.
  let p (j : I) := (d j : 𝓞 K) ∈ w.asIdeal
  let i := Classical.epsilon p
  rw [Int.cast_prod, map_prod]
  refine ⟨i, Fintype.prod_eq_single i (fun j hj => ?_)⟩
  rw [← map_intCast (algebraMap (𝓞 K) K)]
  refine (w.abv_eq_one_iff _).mpr (fun h => ?_)
  have hi : p i := Classical.epsilon_spec (p := p) ⟨j, h⟩
  exact Ideal.IsPrime.notMem_of_isCoprime_of_mem (hd hj).intCast h hi

/-- Transfer from `V` to `U` at fixed toll, using the coprime family `d`.

Use `ζ` so the saving hypothesis asks for `ζ * h / 2`, while charging
a toll with denominator *twice* `ζ`. This uses the menu at height `h / 2`,
allowing entries up to `exp (5 * h)`. -/
public theorem transfer {H : ColdPrice K} (menu : HeightPrice.Menu H)
    {s : Finset Plane} {L : Layout Plane X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {ζ h : ℝ} (hζ : 0 < ζ) (hζ' : 2 * ζ ≤ 1)
    (hsize : 16 + 8 * log (Nat.card X) ≤ ζ * h)
    (d : I → ℤ) (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (U : X → ℤ) (V : I → X → ℤ)
    (habv : ∀ x, |(U x : ℝ)| ≤ exp (5 * h))
    (hgain : ∀ x, |(U x : ℝ)| ≤ exp (log |(↑(∏ i, d i) : ℝ)| - ζ * h / 2))
    (hcongr : ∀ i x, d i ∣ U x - V i x)
    {cost : WithBot ℝ} (hcost : ∀ i, H.val L (Int.castRingHom K ∘ V i) ≤ cost) :
    H.val L (Int.castRingHom K ∘ U) ≤ cost + ↑((Flat.width s + 1) * 300 / (2 * ζ)) := by
  let fee := (Flat.width s + 1) * 300 / (2 * ζ)
  refine WithBot.forall_le_coe_iff_le.mp fun a hstep => ?_
  rw [← sub_add_cancel a fee] at hstep ⊢
  rw [WithBot.coe_add, WithBot.add_le_add_iff_right WithBot.coe_ne_bot] at hstep

  let M := ∏ i, d i
  -- Menu allowance: log|M|_v, minus the guaranteed saving at infinity.
  refine menu (h := h / 2) hs hL (by positivity) hζ'
    (by linarith only [hsize, Real.log_natCast_nonneg (Nat.card X)]) (by linarith only [hsize])
    ((Gauge.light_log (M : K)).add (Gauge.light_arch (-(ζ * h / 2)))) ?_ ?_ ?_
  · rw [Gauge.mean_add (Gauge.light_log _) (Gauge.light_arch _),
      Gauge.product_formula, Gauge.mean_arch]
    exact le_of_eq (by ring)
  · rintro (w | w) x
    · rw [Gauge.arch_eq (by simp)]
      change w (U x) ≤ _
      rw [w.map_intCast, Int.norm_eq_abs, show 10 * (h / 2) = 5 * h by ring]
      exact habv x
    · rw [Gauge.arch_eq_zero (by simp), Real.exp_zero]
      exact (Place.isNonarchimedean _ (by simp)).apply_intCast_le_one (by simp) (by simp) (by simp)
  rintro (w | w)
  · refine ⟨0, by simp, fun x => ?_⟩
    rw [sub_zero, Gauge.arch_eq (by simp)]
    change w (U x) ≤ exp (log (w M) - ζ * h / 2)
    simpa only [w.map_intCast, Int.norm_eq_abs] using hgain x
  · obtain ⟨i, hi⟩ := abv_prod hd w
    refine ⟨_, (hcost i).trans hstep, fun x => ?_⟩
    rw [Gauge.arch_eq_zero (by simp), add_zero]
    refine le_trans (?_ : (Place.fin w).abv ((U x : K) - V i x) ≤ w.abv M) (Real.le_exp_log _)
    rw [← Int.cast_sub, (hcongr i x).choose_spec, Int.cast_mul, map_mul, hi]
    exact mul_le_of_le_one_right ((Place.fin w).abv.nonneg _)
      ((Place.isNonarchimedean _ (by simp)).apply_intCast_le_one (by simp) (by simp) (by simp))

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

end

/-!
# Local pullback and transfer for marked tensors

A marked tensor of length `m` is a stack, indexed by the marked position, of
tensor products with `m - 1` copies of `U` and one copy of `C`. Local pullback
bounds its price even when `U` vanishes. Congruence transfer lets us vary `C`,
provided the total height of the copies of `U` is small. This last requirement
is important because `m` can grow exponentially in the governing parameter.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost

open OAI.NumberTheory.ABC Cost OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor
open Real (exp log)

variable {K X : Type} [Field K] [Finite X]
variable {L : Layout Plane X} {M : Plane}

/-- If the distinguished factor can optionally be pulled from `U`,
controlled locally at `M`, pay for just `m` copies of `U`. -/
public lemma markedTensor_pull
    (H : ColdPrice K) (m : ℕ) (U C : X → K) (f : Bool × X → X)
    (hf : ((Layout.atom M Bool).prod L).Local L f)
    (hU : ∀ x, U x = U (f (false, x)))
    (hC : ∀ x, C x = U (f (true, x))) :
    H.val (wave L M m) (markedTensor m U C) ≤ m • H.val L U := by
  by_cases hu : U = 0
  · have : markedTensor m U C = 0 := by
      funext ⟨k, x⟩
      rw [markedTensor_eq_mul_prod_erase, hC, hu, Pi.zero_apply, zero_mul, Pi.zero_apply]
    rw [this, H.val_zero]
    exact bot_le
  rw [H.val_eq_real _ hu, ← WithBot.coe_nsmul, nsmul_eq_mul]
  exact markedTensor_price_le H m L M U U C f hf hU hC

variable [NumberField K]

local notation "up" => Int.castRingHom K

/-- Transfer for marked tensors, varying the distinguished factor. -/
public theorem transfer_markedTensor {H : ColdPrice K} (menu : HeightPrice.Menu H)
    {s : Finset Plane} (hL : L.supp ⊆ s) (hM : M ∈ s)
    {ζ h : ℝ} (hζ : 0 < ζ) (hζ' : 2 * ζ ≤ 1) (hh : 0 ≤ h)
    {m : ℕ} (hsize : 16 + 8 * log (Nat.card (Fin m × (Fin m → X))) ≤ ζ * h)
    (U : X → ℤ)
    {e : ℝ} (he : 0 ≤ e) (hU : ∀ x, |(U x : ℝ)| ≤ exp e) (hme : m * e ≤ ζ * h / 4)
    {I : Type} [Fintype I] [Nonempty I]
    (d : I → ℤ) (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (C : X → ℤ) (V : I → X → ℤ)
    (habv : ∀ x, |(C x : ℝ)| ≤ exp (4 * h))
    (hgain : ∀ x, |(C x : ℝ)| ≤ exp (log |(↑(∏ i, d i) : ℝ)| - 3 * ζ * h / 4))
    (hcongr : ∀ i x, d i ∣ C x - V i x)
    {cost : WithBot ℝ}
    (hcost : ∀ i, H.val (wave L M m) (markedTensor m (up ∘ U) (up ∘ V i)) ≤ cost) :
    H.val (wave L M m) (markedTensor m (up ∘ U) (up ∘ C)) ≤
      cost + ↑((Flat.width s + 1) * 300 / (2 * ζ)) := by
  have size {c : ℝ} (hC : ∀ x, |(C x : ℝ)| ≤ exp c) (z) :
      |(↑(markedTensor m U C z) : ℝ)| ≤ exp (c + m * e) := by
    change AbsoluteValue.abs ((Int.castRingHom ℝ ∘ markedTensor m U C) z) ≤ _
    rw [markedTensor_map]
    exact markedTensor_abv m he hU hC z
  rw [← markedTensor_map]
  refine transfer menu ⟨_, hM⟩ (wave_supp m hL hM) hζ hζ' hsize d hd
    (markedTensor m U C) (fun i => markedTensor m U (V i)) ?_ ?_ ?_ ?_
  · intro z
    refine (size habv z).trans (Real.exp_le_exp.mpr ?_)
    linarith only [hme, mul_le_mul_of_nonneg_right hζ' hh, hh]
  · intro z
    exact (size hgain z).trans (Real.exp_le_exp.mpr (by linarith only [hme]))
  · rintro i ⟨k, x⟩
    rw [markedTensor_eq_mul_prod_erase, markedTensor_eq_mul_prod_erase, ← sub_mul]
    exact dvd_mul_of_dvd_left (hcongr i _) _
  · intro i
    rw [markedTensor_map]
    exact hcost i

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
