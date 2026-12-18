module

public import OAI.NumberTheory.ABC.HeightPrice.Offers
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.ArchOnly
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Arithmetic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Arch
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.Transcendence.Arith.Place.Approx
public import OAI.Analysis.RealBounds

section
-- merged from OAI.NumberTheory.ABC.HeightPrice.Patched

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

variable [Finite X]

/-- T has price h, and cheaper tensors F and A save g.
At finite places subtract F, at infinity subtract A; the result
obeys the norm bounds. -/
public structure Patched (H : ColdPrice K) (L : Layout Plane X)
    (T : X → K) (h g : ℝ) (a : Place K → ℝ) (F A : X → K) : Prop where
  fee : H.val L T = ↑h
  fcheap : H.val L F ≤ ↑(h - g)
  acheap : H.val L A ≤ ↑(h - g)
  fin (v : FinPlace K) : Bound (.fin v) (T - F) (a (.fin v))
  inf (w : InfinitePlace K) : Bound (.inf w) (T - A) (a (.inf w))

variable {H : ColdPrice K} {s : Finset Plane} {L : Layout Plane X} {T F A : X → K}
  {h g θ μ : ℝ} {a b : Place K → ℝ}

private theorem Patched.amplify (p : Patched H L T h g a F A)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * g)
    (hb : ∀ v, Bound v T (b v)) (hab : ∀ v, a v ≤ b v) (n : ℕ) :
    Patched H (L.pow n) (tpow T n) (n * h) n
      (fun v => n * blend v θ (a v) (b v)) (cut T F n θ) (cut T A n θ) where
  fee := fee_pow p.fee n
  fcheap := cut_fee hs hL p.fee.le p.fcheap hθ.1 hg n
  acheap := cut_fee hs hL p.fee.le p.acheap hθ.1 hg n
  fin v := cut_bound (p.fin v) (hb _) (hab _) hθ.2.le n
  inf w := cut_bound (p.inf w) (hb _) (hab _) hθ.2.le n

private theorem Patched.endgame (p : Patched H L T h g a F A) (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * (g - 2 * toll s))
    {D : ℝ} (hD : 0 ≤ D)
    (hover : ∀ w, Bound (.inf w) (T - F) (a (.inf w) + D))
    (ha : HasMean a μ)
    (hμ : μ + (θ * D + 3) < -Price.Height.cost K) : False := by
  have ht : toll s < g := by
    have h0 := toll_nonneg H hs
    have := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hg) hθ.1.le
    linarith only [this, h0]
  have hl := fee_lower hs hL p.fee p.fcheap ht
  have hnz : T - F ≠ 0 := fun he => by simp [he] at hl
  -- Integral rescaling with slack at infinity.
  let extra := θ * D + 3
  obtain ⟨c, hc, hi, hw⟩ := rescale hnz (ha.add (hasMean_arch extra)) hμ (by
    intro v x
    rw [ga_fin, add_zero]
    exact p.fin v x)
  let U := c • (T - F)
  let Y := c • (A - F)
  have hu : U ≠ 0 := smul_ne_zero hc hnz
  have hu' : h - toll s ≤ H.real L U := by
    apply WithBot.coe_le_coe.mp
    rw [← H.val_eq_real L hu, show U = c • (T - F) from rfl, fee_smul H L hc]
    exact hl
  have hy : H.val L Y ≤ ↑(H.real L U - (g - 2 * toll s)) := by
    rw [show Y = c • (A - F) from rfl, fee_smul H L hc]
    exact (fee_sub hs hL p.acheap p.fcheap).trans (WithBot.coe_le_coe.mpr (by linarith only [hu']))
  apply ho L hu hi
  intro n
  refine ⟨tpow U n - cut U Y n θ, cut U Y n θ, (sub_add_cancel ..).symm, fun w => ?_, ?_⟩
  · have hc' : (Place.inf w).abv c ≤ exp (-(a (.inf w) + extra)) := by
      simpa only [ga_inf, Place.abv_inf, InfinitePlace.coe_apply] using hw w
    have hU : Bound (.inf w) U (D - extra) :=
      ((hover w).smul hc').mono (by linarith only)
    have hE : Bound (.inf w) (U - Y) (-extra) := by
      rw [show U - Y = c • (T - A) by
        unfold U Y
        rw [← smul_sub, sub_sub_sub_cancel_right]]
      exact ((p.inf w).smul hc').mono (by linarith only)
    exact (cut_bound hE hU (by linarith only [hD]) hθ.2.le n).mono
      (le_of_eq (by rw [blend, ga_inf]; dsimp only [extra]; ring))
  · rw [mul_sub, mul_one]
    exact cut_fee hs hL (H.val_eq_real L hu).le hy hθ.1 hg n

open Filter Topology

-- Auxiliary choices here and in Height.

/-- Impossible to have a large enough gap *and* maintain negative mean
after amplifying. No assumption on the archimedean growth of F. -/
public theorem Patched.obstruction (p : Patched H L T h g a F A) (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * g)
    (hb : ∀ v, Bound v T (b v)) (hab : ∀ v, a v ≤ b v)
    (ha : HasMean (fun v => blend v θ (a v) (b v)) μ) (hμ : μ < 0) : False := by
  obtain ⟨D, hD, hF⟩ := bound_inf (T - F) (fun w => a (.inf w))
  obtain ⟨θ', hθ', hμ'⟩ := OAI.Analysis.exists_mem_Ioo_add_mul_neg hμ D
  obtain ⟨n, hn, hg'⟩ := ((OAI.Analysis.eventually_lt_natCast_mul (neg_pos.mpr hμ') (Price.Height.cost K + 3)).and
    (OAI.Analysis.eventually_lt_natCast_mul hθ'.1 (2 * toll s + 1 + θ' * (2 * toll s)))).exists
  refine (p.amplify hs hL hθ hg hb hab n).endgame ho hs ((L.supp_pow n).trans hL)
    hθ' (by linarith only [hg']) (mul_nonneg (Nat.cast_nonneg n) hD)
    (fun w => ?_) (ha.const_mul n) (by linarith only [hn])
  -- F's size overhead D has become n*D.
  exact (cut_bound (hF w) ((hb _).mono (le_add_of_nonneg_right hD))
    (by gcongr; exact hab _) hθ.2.le n).mono (le_of_eq (by unfold blend; ring))

end OAI.NumberTheory.ABC.HeightPrice

end

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

private theorem approx_inf (z : InfinitePlace K → K) {ε : InfinitePlace K → ℝ}
    (hε : ∀ w, 0 < ε w) : ∃ c : K, ∀ w, w (c - z w) ≤ ε w := by
  have hi : Function.Injective (.inf : InfinitePlace K → Place K) := @Place.inf.inj K _
  obtain ⟨c, hc⟩ := Place.weak_approx hi Set.finite_univ (fun w => algebraMap K _ (z w))
    (fun w _ => hε w)
  refine ⟨c, fun w => ?_⟩
  have h := (hc w trivial).le
  rw [← map_sub, Place.norm_algebraMap, Place.abv_inf] at h
  exact h

variable [Finite X] {T : X → K}

private theorem glue_inf {r : InfinitePlace K → ℝ} {Y : InfinitePlace K → X → K}
    (h : ∀ w, Bound (.inf w) (T - Y w) (r w)) :
    ∃ d : InfinitePlace K → K, ∀ w, Bound (.inf w) (T - ∑ i, d i • Y i) (r w + 1) := by
  classical
  let S w := ∑ i, archEu w (Y i)
  have hS w : 0 ≤ S w := Finset.sum_nonneg (fun _ _ => archEu_nonneg ..)
  let ε w := exp (r w) / (S w + 1)
  have hε w : 0 < ε w := div_pos (exp_pos _) (by linarith only [hS w])
  let δ (i w : InfinitePlace K) : K := if w = i then 1 else 0
  choose d hd using fun i => approx_inf (δ i) hε
  refine ⟨d, fun w => ?_⟩
  have herr : Bound (.inf w) (∑ i, (d i - δ i w) • Y i) (r w) := calc
    _ ≤ _ := archEu_sum_le w ..
    _ ≤ ε w * S w := by
      simp only [S, Finset.mul_sum, archEu_smul]
      exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hd i w) (archEu_nonneg ..))
    _ ≤ ε w * (S w + 1) := by nlinarith only [hε w]
    _ = exp (r w) := div_mul_cancel₀ _ (by linarith only [hS w])
  have hh : (∑ i, δ i w • Y i) = Y w := by simp [δ, ite_smul]
  simp only [sub_smul, Finset.sum_sub_distrib, hh] at herr
  simpa [ga_inf] using (h w).add herr.neg

variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}

omit [NumberField K] in
private theorem combination (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {ι : Type} [Fintype ι] {h g c : ℝ} {Y : ι → X → K}
    (hc : Flat.width s * log (Fintype.card ι) ≤ c)
    (hy : ∀ i, H.val L (Y i) ≤ ↑(h - g)) (d : ι → K) :
    H.val L (∑ i, d i • Y i) ≤ ↑(h - (g - c)) := by
  refine (H.val_sum_le hs hL (fun i => (fee_smul_le ..).trans (hy i))).trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith only [hc]

public noncomputable def overhead (s : Finset Plane) (S : Finset (FinPlace K)) : ℝ :=
  max (Flat.width s * log (Fintype.card S))
      (Flat.width s * log (Fintype.card (InfinitePlace K)))

/-- Patch for an integral tensor, losing a price `overhead` depending only
on the sites and the sets of places, and one nat at infinity. -/
public theorem patch (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (S : Finset (FinPlace K)) (hi : ∀ x, IsIntegral ℤ (T x))
    {h g : ℝ} (hp : H.val L T = ↑h)
    {a : Place K → ℝ} (ha : ∀ v ∉ S, a (.fin v) = 0)
    (hz : ∀ v, ∃ Y, H.val L Y ≤ ↑(h - g) ∧ Bound v (T - Y) (a v)) :
    ∃ F A, Patched H L T h (g - overhead s S) (fun v => a v + Gauge.arch v 1) F A := by
  choose Y hy hy' using hz
  obtain ⟨d, hd⟩ := glue (r := fun v => a (.fin v)) ha hi
    (Z := fun i : S => Y (.fin i.val)) (fun i => hy' (.fin i.val))
  obtain ⟨e, he⟩ := glue_inf (Y := fun w => Y (.inf w)) (fun w => hy' (.inf w))
  refine ⟨_, _, ⟨hp,
    combination hs hL (le_max_left ..) (fun i : S => hy (.fin i.val)) d,
    combination hs hL (le_max_right ..) (fun w => hy (.inf w)) e,
    fun v => ?_, fun w => ?_⟩⟩
  · rw [ga_fin, add_zero]
    exact hd v
  · rw [ga_inf]
    exact he w

end OAI.NumberTheory.ABC.HeightPrice
