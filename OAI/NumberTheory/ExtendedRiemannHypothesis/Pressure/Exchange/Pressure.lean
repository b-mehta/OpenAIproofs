module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Press
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Local
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Split
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Coeff
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Phase
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Diagonal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.TapLower
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Charge

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Transpose

/-!
# Transposing blocks of degree legs

We permute freshly appended row legs with freshly appended tap legs. This
file is concerned with degree reindexing, independent of coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange

open Graded

variable {X I Y J : Type}

/-- Swap the freshly added rows and taps. -/
def swap : Deg (X ⊕ Y) (I ⊕ J) ≃+ Deg (X ⊕ J) (I ⊕ Y) :=
  split.trans ((AddEquiv.prodCongr (.refl _) (.prodComm ..)).trans split.symm)

@[simp] lemma swap_block (d : Deg X I) (r : Y →₀ ℕ) (s : J →₀ ℕ) :
    swap (split.symm (d, r, s)) = split.symm (d, s, r) := by
  simp only [swap, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

@[simp] lemma swap_x (e : Deg (X ⊕ Y) (I ⊕ J)) (x : X) :
    (swap e).1 (.inl x) = e.1 (.inl x) := rfl

@[simp] lemma swap_i (e : Deg (X ⊕ Y) (I ⊕ J)) (i : I) :
    (swap e).2 (.inl i) = e.2 (.inl i) := rfl

@[simp] lemma swap_y (e : Deg (X ⊕ Y) (I ⊕ J)) (y : Y) :
    (swap e).2 (.inr y) = e.1 (.inr y) := rfl

@[simp] lemma swap_j (e : Deg (X ⊕ Y) (I ⊕ J)) (j : J) :
    (swap e).1 (.inr j) = e.2 (.inr j) := rfl

lemma degreeView_swap [Finite X] [Finite I] [Finite Y] [Finite J] {K L : Type}
    {a : Graded K L (X ⊕ Y) (I ⊕ J)} {b : Graded K L (X ⊕ J) (I ⊕ Y)}
    (hx : ∀ x, a.row (.inl x) = b.row (.inl x))
    (hi : ∀ i, a.tap (.inl i) = b.tap (.inl i))
    (hy : ∀ y, a.row (.inr y) = b.tap (.inr y))
    (hj : ∀ j, a.tap (.inr j) = b.row (.inr j)) :
    a.degreeView = b.degreeView.comap swap := by
  ext p d e
  simp only [View.rel_comap, degreeView_rel, Sum.forall, hx, hi, hy, hj,
    swap_x, swap_i, swap_y, swap_j]
  tauto

/-- To show something for every degree on the mask side,
split off fresh degrees `j` (rows) and `k` (single tap). -/
lemma forall_maskDegree {p : Deg (X ⊕ Y) (I ⊕ Unit) → Prop}
    (h : ∀ d j k, p (split.symm (d, j, Finsupp.single () k))) : ∀ e, p e := by
  intro e
  obtain ⟨⟨d, j, k⟩, rfl⟩ := split.symm.surjective e
  obtain ⟨k, rfl⟩ := (Finsupp.uniqueAddEquiv ()).symm.surjective k
  exact h d j k

end OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange
end
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Sides

/-!
# Exchanging rows with taps

This file prepares the two sides of the exchange and demonstrates
the transposition identity: a mask with one tap and rows indexed by Y
turns into one row, taps indexed by Y and an exponential phase in the
weight. The coefficients agree up to legwise diagonal maps. No
positions, intercepts, absolute values etc. are needed for the
identity itself. We give formulas connecting the scores in terms
of the intercepts on both sides.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded Pressure.Exchange

variable {R K L X I Y : Type} [CommRing R] [Field K]

namespace Bose

/-- A simple mask, with arbitrary intercepts. -/
def maskSide [Fintype Y] (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (z : Signal R L X) : Bose R L (X ⊕ Y) :=
  (T.addRows r).addTap a (Signal.rename Sum.inl z - ∑ y, Signal.var (.inr y))

/-- Exchange the simple mask. (We must also insert the phase, below.) -/
def phaseSide [Finite Y] (T : Bose R L X) (b : Pair) (s : Y → Pair) :
    Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => b)).addTaps s (fun _ => Signal.var (.inr ()))

private lemma press_of_map_eq [Finite L] [Finite X] {P : Pricing R K} {φ : R →+* K}
    (T : Bose R L X) (h : P.map = φ) (t : ℝ) (w : BoseWeight K L X) :
    T.press P t w = ((T.map φ).graded t w).pressure P.price := by
  subst φ
  rfl

end Bose

namespace LocalData

variable {p : ℕ} (D : LocalData R K p)

/-- Phase e(s^n z U) for the new row U. -/
def phaseWeight [Finite X] [CharZero K] (n : ℕ)
    (z : Signal R L X) (w : BoseWeight K L X) : BoseWeight K L (X ⊕ Unit) :=
  BoseWeight.rename Sum.inl w *
    D.phase n (Signal.rename Sum.inl z * Signal.var (.inr ()))

/-! ## Diagonal maps -/

section

variable (n : ℕ)

/-- `(π s^n)^k/k!` -/
def markedCoeff (k : ℕ) : K :=
  D.coeff k * (D.s ^ n) ^ k

/-- `(-π s^n)^j/j!` -/
def rowFactor (j : ℕ) : K :=
  (-1) ^ j * D.markedCoeff n j

private lemma markedCoeff_eq (k : ℕ) :
    D.markedCoeff n k = (D.pi * D.s ^ n) ^ k / k.factorial := by
  rw [markedCoeff, coeff, div_mul_eq_mul_div, mul_pow]

private lemma rowFactor_eq (j : ℕ) :
    D.rowFactor n j = (-(D.pi * D.s ^ n)) ^ j / j.factorial := by
  rw [rowFactor, markedCoeff_eq, ← mul_div_assoc, ← neg_pow]

variable [Fintype Y]

/-- Exchange factor on the phase side; multiply by this factor to
return to mask coefficients. -/
def multiplier (d : Deg (X ⊕ Unit) (I ⊕ Y)) : K :=
  (∏ y, D.rowFactor n (d.2 (.inr y))) * (D.markedCoeff n (d.1 (.inr ())))⁻¹

lemma multiplier_block (d : Deg X I) (k : ℕ) (j : Y →₀ ℕ) :
    D.multiplier n (split.symm (d, Finsupp.single () k, j)) =
      (∏ y, D.rowFactor n (j y)) * (D.markedCoeff n k)⁻¹ := by
  change _ * (D.markedCoeff n (Finsupp.single () k ()))⁻¹ = _
  rw [Finsupp.single_eq_same]
  rfl

lemma pure_multiplier [Finite X] [Finite I] (a : Graded K L (X ⊕ Unit) (I ⊕ Y)) :
    a.degreeView.Pure (D.multiplier n) := by
  unfold multiplier
  refine View.Pure.mul (View.pure_prod fun y _ => ?_) ?_
  · exact View.Has.pure (s := a.tap (.inr y)) fun d e h =>
      congrArg _ (h.2 (.inr y) rfl)
  · exact View.Has.pure (s := a.row (.inr ())) fun d e h =>
      congrArg (fun k => (D.markedCoeff n k)⁻¹) (h.1 (.inr ()) rfl)

variable [Fact p.Prime] [CharZero K]

lemma markedCoeff_ne_zero (k : ℕ) : D.markedCoeff n k ≠ 0 :=
  mul_ne_zero (D.coeff_ne_zero _) (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))

lemma rowFactor_ne_zero (j : ℕ) : D.rowFactor n j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (D.markedCoeff_ne_zero n _)

lemma multiplier_ne_zero (d : Deg (X ⊕ Unit) (I ⊕ Y)) :
    D.multiplier n d ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => D.rowFactor_ne_zero n _)
    (inv_ne_zero (D.markedCoeff_ne_zero n _))

end

/-! ## Comparing arrays -/

private lemma graded_coeff_map (T : Bose R L X) (t : ℝ) (w : BoseWeight K L X)
    (l : L) (d : Deg X T.I) :
    ((T.map D.φ).graded t w).coeff l d =
      MvPowerSeries.coeff d.1 (w l * D.image l (T.powers d.2)) := by
  erw [Bose.graded_coeff, Bose.powers_map, image_apply]

variable [Finite X] [Fintype Y] (T : Bose R L X) (t : ℝ) (n : ℕ)
    (a : Pair) (r : Y → Pair) (b : Pair) (s : Y → Pair)
    (z : Signal R L X) (w : BoseWeight K L X)

/-- The mask-side array, at scale t. -/
def maskArray : Graded K L (X ⊕ Y) (T.I ⊕ Unit) :=
  ((T.maskSide a r z).map D.φ).graded t (BoseWeight.rename Sum.inl w)

/-- The phase-side array. -/
def phaseArray [CharZero K] : Graded K L (X ⊕ Unit) (T.I ⊕ Y) :=
  ((T.phaseSide b s).map D.φ).graded t (D.phaseWeight n z w)

lemma press_maskSide [Finite L] {P : Pricing R K} (h : P.map = D.φ) :
    (T.maskSide a r z).press P t (BoseWeight.rename Sum.inl w) =
      (D.maskArray T t a r z w).pressure P.price :=
  Bose.press_of_map_eq (T.maskSide a r z) h t _

lemma press_phaseSide [CharZero K] [Finite L] {P : Pricing R K} (h : P.map = D.φ) :
    (T.phaseSide b s).press P t (D.phaseWeight n z w) =
      (D.phaseArray T t n b s z w).pressure P.price :=
  Bose.press_of_map_eq (T.phaseSide b s) h t _

open Bose MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

-- Common factor in both arrays
private def common (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * D.image l (T.powers d.2)

attribute [local implicit_reducible] addTap addTaps addRows maskSide phaseSide Bose.map

private lemma maskArray_coeff (l : L) (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).coeff l (split.symm (d, j, Finsupp.single () k)) =
      MvPowerSeries.coeff (sumIndex (d.1, j))
        (rename Sum.inl (common D T w l d) *
          (rename Sum.inl (D.image l z) - ∑ y, MvPowerSeries.X (.inr y)) ^ k) := by
  rw [maskArray, graded_coeff_map]
  change MvPowerSeries.coeff (sumIndex (d.1, j)) (_ * D.image l
    ((T.maskSide a r z).powers (d.2.sumElim (Finsupp.single () k)))) = _
  unfold maskSide
  rw [powers_addTap, powers_addRows]
  simp only [map_mul, map_pow, map_sub, map_sum, image_rename, image_var,
    BoseWeight.rename_apply, mul_assoc, common]

private lemma maskArray_score (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).score (split.symm (d, j, Finsupp.single () k)) =
      T.score t d - (∑ y, j y * (r y).b) / t + k * a.b / t := by
  change (T.maskSide a r z).score t (splitTap.symm (splitRows.symm (d, j), k)) = _
  unfold maskSide
  rw [score_addTap, score_addRows, Finsupp.sum_fintype _ _ (by simp)]

variable [CharZero K]

private lemma phaseArray_coeff (l : L) (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.phaseArray T t n b s z w).coeff l (split.symm (d, Finsupp.single () k, j)) =
      MvPowerSeries.coeff (sumIndex (d.1, Finsupp.single () k))
        (rename Sum.inl (common D T w l d) *
          (PowerSeries.subst
            (rename Sum.inl (D.image l z) * MvPowerSeries.X (.inr ())) (D.exp n) *
            ∏ y, MvPowerSeries.X (.inr ()) ^ j y)) := by
  rw [phaseArray, graded_coeff_map, phaseWeight, Pi.mul_apply, BoseWeight.rename_apply]
  rw [phase_apply]
  change MvPowerSeries.coeff (sumIndex (d.1, Finsupp.single () k))
    (_ * D.image l ((T.phaseSide b s).powers (d.2.sumElim j))) = _
  unfold phaseSide
  rw [powers_addTaps, powers_addRows, Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_mul, map_prod, map_pow, image_rename, image_var, common]
  rw [mul_mul_mul_comm]

private lemma phaseArray_score (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.phaseArray T t n b s z w).score (split.symm (d, Finsupp.single () k, j)) =
      T.score t d - k * b.b / t + (∑ y, j y * (s y).b) / t := by
  change (T.phaseSide b s).score t
    (splitTaps.symm (splitRows.symm (d, Finsupp.single () k), j)) = _
  unfold phaseSide
  rw [score_addTaps, score_addRows, Finsupp.sum_single_index (by simp),
    Finsupp.sum_fintype _ _ (by simp)]

lemma array_score_diff (d : Deg X T.I) (j : Y →₀ ℕ) (k : ℕ) :
    (D.maskArray T t a r z w).score (split.symm (d, j, Finsupp.single () k)) -
      (D.phaseArray T t n b s z w).score (split.symm (d, Finsupp.single () k, j)) =
    k * (a.b + b.b) / t - ∑ y, j y * ((r y).b + (s y).b) / t := by
  rw [maskArray_score, phaseArray_score, ← Finset.sum_div]
  simp only [mul_add, Finset.sum_add_distrib, add_div]
  abel

/-- Single-copy diagonal identity, with no condition on leg positions. -/
lemma array_exchange [Fact p.Prime] (l : L) :
    ∀ e, (D.maskArray T t a r z w).coeff l e =
      (D.phaseArray T t n b s z w).coeff l (swap e) * D.multiplier n (swap e) := by
  refine forall_maskDegree fun d j k => ?_
  rw [swap_block, multiplier_block, maskArray_coeff, phaseArray_coeff, ← mul_assoc,
    ← div_eq_mul_inv, eq_div_iff (D.markedCoeff_ne_zero n k), mul_comm _ (D.markedCoeff n k),
    mul_comm _ (∏ y, D.rowFactor n (j y)), markedCoeff_eq]
  simp only [rowFactor_eq]
  exact exchange_coeff ..

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

end

/-!
# The pressure cost of an exchange

* **Cold exchange**: Pressure stays the same (scores also stay
  the same).
* **Thermal exchange**: We may lower all intercepts of the simple
  mask by the charge nβ **and** perform the exchange. Any drop in
  pressure is o(1).

Here β is the rescaled charge per unit. The powers of the marker
in the diagonal maps are crucial: their thermal score pays exactly
for the lowering. Cost also arises from the single-leg exponential
coefficients. To bound this, we use the sublinear growth of their
valuation. As we only need o(1), we can proceed a little differently
from the proof in ERH: perturb one intercept down slightly, using a
continuity bound for changing just one tap, and then bound the total
cost via diagonal maps directly. We thus don't need to reason about
degrees of near-optimal sectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded Pressure.Exchange

namespace Pair

/-- When turning a row into a tap or vice versa, negate intercept. -/
def dual (a : Pair) : Pair := ⟨a.site, -a.b⟩

variable (a : Pair)

@[simp] lemma dual_site : a.dual.site = a.site := rfl
@[simp] lemma dual_b : a.dual.b = -a.b := rfl

@[simp] lemma dual_dual : a.dual.dual = a := Pair.ext rfl (neg_neg _)

lemma dual_neg (x) : a.dual (-x) = -a x := by
  simp [apply_def, add_comm]

end Pair

namespace LocalData

variable {R K L X I Y : Type} [CommRing R] [Field K] {p : ℕ}

/-- Dual of lowered pair, for use with thermal prices. -/
def loweredDual (D : LocalData R K p) (n : ℕ) (a : Pair) : Pair :=
  (a + Pair.mk 0 (-(n * D.beta))).dual

lemma loweredDual_site (D : LocalData R K p) (n : ℕ) (a : Pair) :
    (D.loweredDual n a).site = a.site := by simp [loweredDual]

@[simp] lemma loweredDual_zero (D : LocalData R K p) (a : Pair) :
    D.loweredDual 0 a = a.dual := by
  simp [loweredDual, show Pair.mk 0 0 = 0 from rfl]

lemma loweredDual_neg (D : LocalData R K p) (n : ℕ) (a : Pair) (x) :
    D.loweredDual n a (-x) = n * D.beta - a x := by
  simp [loweredDual, Pair.dual_neg, sub_eq_add_neg]

private lemma share_read {T : Bose R L X} {z : Signal R L X} {g : PL}
    {r : Y → Pair} {c : ℝ} (hz : T.Read z g) (hg : c < g 0)
    (hr : ∀ y, c < (r y).b) (s : Finset Y) :
    ∃ f, c < f 0 ∧
      (T.addRows r).Read (Signal.rename Sum.inl z - ∑ y ∈ s, Signal.var (.inr y)) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨g, hg, by simpa using (T.embeds_addRows r).read hz⟩
  | @insert y s hy ih =>
    obtain ⟨f, hf, hz'⟩ := ih
    refine ⟨f ⊓ (r y).pl, by simpa using And.intro hf (hr y), ?_⟩
    rw [Finset.sum_insert hy, add_comm, ← sub_sub]
    exact hz'.sub (.tap (.row _))

variable [CharZero K] [Fact p.Prime]
    {D : LocalData R K p} {P H : Pricing R K} {t : ℝ}

/-- Lossless cold exchange. -/
lemma exchange_cold [Graded.Law] [Finite X] [Fintype Y] [Finite L]
    (ha : D.Admissible t P H)
    (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (n : ℕ) (z : Signal R L X) (w : BoseWeight K L X) :
    (T.maskSide a r z).press H t (BoseWeight.rename Sum.inl w) =
      (T.phaseSide a.dual (fun y => (r y).dual)).press H t (D.phaseWeight n z w) := by
  rw [press_maskSide _ _ _ _ _ _ _ ha.cold_map, press_phaseSide _ _ _ _ _ _ _ _ ha.cold_map]
  refine (Law.press H.price).diagonal_eq _ _ swap (D.multiplier n) (D.multiplier_ne_zero n)
    (D.pure_multiplier n _) ?_ rfl (D.array_exchange _ _ _ _ _ _ _ _ _) ?_
  · exact degreeView_swap (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · refine forall_maskDegree fun d j k => ?_
    rw [ha.cold, add_zero, swap_block, ← sub_eq_zero, array_score_diff]
    simp

variable [Fintype Y]

/-- Log of the exchange factor for a valuation v. -/
private lemma log_multiplier (v : AbsoluteValue K ℝ) (n : ℕ) (d : Deg X I)
    (k : ℕ) (j : Y →₀ ℕ) :
    Real.log (v (D.multiplier n (split.symm (d, Finsupp.single () k, j)))) =
      (∑ y, (Real.log (v (D.coeff (j y))) + j y * (n * Real.log (v D.s)))) -
      (Real.log (v (D.coeff k)) + k * (n * Real.log (v D.s))) := by
  have hm (i : ℕ) : Real.log (v (D.markedCoeff n i)) =
      Real.log (v (D.coeff i)) + i * (n * Real.log (v D.s)) := by
    rw [markedCoeff, map_mul, Real.log_mul (v.ne_zero (D.coeff_ne_zero i))
      (v.ne_zero (pow_ne_zero _ (pow_ne_zero _ D.s_ne_zero))),
      map_pow, map_pow, Real.log_pow, Real.log_pow]
  have hr (i : ℕ) : v (D.rowFactor n i) = v (D.markedCoeff n i) := by
    rw [rowFactor, map_mul, map_pow, v.map_neg, map_one, one_pow, one_mul]
  rw [multiplier_block, map_mul, map_prod, map_inv₀]
  simp_rw [hr]
  have hz (i) := v.ne_zero (D.markedCoeff_ne_zero n i)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun _ _ => hz _) (inv_ne_zero (hz k)),
    Real.log_inv, Real.log_prod (fun _ _ => hz _)]
  simp only [hm, sub_eq_add_neg]

variable [Finite X] [Finite L]

private lemma exchange_perturbed [Graded.Law] (ha : D.Admissible t P H)
    {h C : ℝ} (hc : ∀ k, -Real.log (P.v (D.coeff k)) ≤ (h * k + C) / t)
    (T : Bose R L X) (a : Pair) (r : Y → Pair)
    (n : ℕ) (z : Signal R L X) (w : BoseWeight K L X) :
    (T.maskSide ⟨a.site, a.b - h⟩ r z).press P t (BoseWeight.rename Sum.inl w) ≤
      (T.phaseSide (D.loweredDual n a) (fun y => D.loweredDual n (r y))).press P t
        (D.phaseWeight n z w) + (↑(C / t) : EReal) := by
  rw [press_maskSide _ _ _ _ _ _ _ ha.hot_map, press_phaseSide _ _ _ _ _ _ _ _ ha.hot_map]
  refine (Law.press P.price).diagonal _ _ swap (D.multiplier n) (D.pure_multiplier n _)
    ?_ ?_ (D.array_exchange _ _ _ _ _ _ _ _ _) ?_
  · exact degreeView_swap (fun _ => rfl) (fun _ => rfl)
      (fun y => (D.loweredDual_site n (r y)).symm) (fun _ => (D.loweredDual_site n a).symm)
  · exact le_refl _
  refine forall_maskDegree fun d j k _ => ?_
  rw [swap_block, log_multiplier, ha.hot_s, ← sub_le_iff_le_add', add_sub_right_comm,
    array_score_diff]
  have hr : (∑ y, (Real.log (P.v (D.coeff (j y))) + j y * (n * (D.beta / t)))) ≤
      ∑ y, j y * ((r y).b + (D.loweredDual n (r y)).b) / t := by
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [loweredDual, Pair.dual_b, Pair.add_b]
    linear_combination Real.log_nonpos (P.v.nonneg _) (ha.coeff_le_one (j y))
  simp only [loweredDual, Pair.dual_b, Pair.add_b] at hr ⊢
  linear_combination hr + hc k

open Filter

omit [CharZero K] [Fact p.Prime] in
lemma Rel.trans_left {f g f' : Pricing R K → ℝ → EReal} (h : D.Rel f g)
    (h' : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ P H,
      D.Admissible t P H → f' P t ≤ f P t + ε) :
    D.Rel f' g := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with t hm hn P H ha
  refine (hn P H ha).trans ((add_le_add_left (hm P H ha) _).trans ?_)
  rw [add_assoc, ← EReal.coe_add, add_halves]

/-- Thermal exchange. We may replace a simple mask by its dual
after lowering, adding the corresponding phase to the weight. -/
lemma exchange_hot [Mask.Law] (D : LocalData R K p)
    {T : Bose R L X} {z : Signal R L X} {g : PL}
    (a : Pair) (r : Y → Pair) (n : ℕ)
    (hz : T.Read z g) (hg : a.b < g 0) (hr : ∀ y, a.b < (r y).b)
    (w : BoseWeight K L X) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ P H, D.Admissible t P H →
      (T.maskSide a r z).press P t (BoseWeight.rename Sum.inl w) ≤
        (T.phaseSide (D.loweredDual n a) (fun y => D.loweredDual n (r y))).press P t
          (D.phaseWeight n z w) + ε := by
  intro ε hε
  obtain ⟨f, hf, hz'⟩ := share_read hz hg hr Finset.univ
  obtain ⟨h, hh, hlo⟩ :=
    Bose.press_addTap_lower (K := K) (a := a) hz' hf (half_pos hε)
  obtain ⟨C, _, hc⟩ := D.log_coeff_bound hh
  have he : ∀ᶠ t in atTop, C / t ≤ ε / 2 :=
    tendsto_const_nhds.div_atTop tendsto_id |>.eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [he] with t ht P H ha
  refine (hlo P t ha.pos _).trans ?_
  apply le_trans (add_le_add_left (exchange_perturbed ha (hc ha) T a r n z w) _)
  rw [add_assoc, ← EReal.coe_add]
  exact add_le_add_right (EReal.coe_le_coe_iff.mpr (by linarith only [ht])) _

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
