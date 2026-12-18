module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Bridge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Diagonal
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.ShiftBasic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Phase
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Charge
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Exp
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Basic

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Rescale

/-!
# Rescaling rows

Suppose we multiply each row variable by a nonzero scalar, and every
tap polynomial scales by some nonzero scalar too. The pressure is
unchanged if we

* act on the **weight** (not taps) by this row substitution,
* increase each pair intercept (rows and taps alike) by scale times
  the log absolute value of its scalar.

This follows from diagonal sector laws. We'll use it to implement the
marker charge calculation on paired rows.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K]

namespace BoseWeight

/-- Action of rescaling row variables. -/
@[expose]
public def rescale (c : X → R) : BoseWeight R L X →+* BoseWeight R L X :=
  RingHom.pi fun l => (MvPowerSeries.rescale c).comp (Pi.evalRingHom _ l)

public lemma rescale_apply (c : X → R) (w : BoseWeight R L X) (l : L) :
    rescale c w l = MvPowerSeries.rescale c (w l) := rfl

end BoseWeight

/-- Increase the intercept by the cost of a scalar. -/
@[expose]
public def Pricing.adjust (P : Pricing R K) (t : ℝ) (a : K) (J : Pair) : Pair :=
  ⟨J.site, J.b + Real.log (P.v a) * t⟩

@[simp]
public lemma Pricing.adjust_one (P : Pricing R K) (t : ℝ) (J : Pair) :
    P.adjust t 1 J = J := by simp [adjust]

namespace Bose

open Graded

private def factor (c : X → K) (r : X →₀ ℕ) : K :=
  r.prod fun i n => c i ^ n

private lemma factor_ne_zero {c : X → K} (h : ∀ i, c i ≠ 0) (r) : factor c r ≠ 0 :=
  Finsupp.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h i)

variable (P : Pricing R K)

private lemma sum_adjust (t : ℝ) {c : X → K} (h : ∀ i, c i ≠ 0) (J : X → Pair)
    (r : X →₀ ℕ) :
    r.sum (fun i n => n * (P.adjust t (c i) (J i)).b) =
      r.sum (fun i n => n * (J i).b) + Real.log (P.v (factor c r)) * t := by
  rw [factor, map_finsuppProd, Finsupp.log_prod]
  · simp only [Pricing.adjust, mul_add, ← mul_assoc, map_pow, Real.log_pow, Finsupp.sum,
      Finset.sum_add_distrib, Finset.sum_mul]
  · simp [h]

variable (T : Bose R L X) (w : BoseWeight K L X) {c : X → K} {u : T.I → K}

private lemma entry_rescale (hu : ∀ i, u i ≠ 0)
    (h : ∀ l i, MvPowerSeries.rescale c (series P l (T.tap i)) =
      u i • series P l (T.tap i)) (l : L) (d : Deg X T.I) :
    T.entry P (BoseWeight.rescale c w) l d =
      T.entry P w l d * (factor c d.1 * (factor u d.2)⁻¹) := by
  have he : MvPowerSeries.rescale c (series P l (T.powers d.2)) =
      factor u d.2 • series P l (T.powers d.2) := by
    simp only [powers, factor, map_prod, map_pow, h, smul_pow, Finsupp.prod,
      Finset.prod_smul]
  rw [← mul_assoc, mul_comm (T.entry ..) (factor ..), ← div_eq_mul_inv,
    eq_div_iff (factor_ne_zero hu _), entry, entry, factor.eq_def c,
    ← MvPowerSeries.coeff_rescale, map_mul (MvPowerSeries.rescale _), he, mul_smul_comm,
    map_smul, smul_eq_mul, BoseWeight.rescale_apply, mul_comm]

attribute [local implicit_reducible] place

/-- Invariance under simultaneous row rescaling and intercept adjustment. -/
public theorem press_rescale [Graded.Law] [Finite L] [Finite X] {t : ℝ} (ht : t ≠ 0)
    (hc : ∀ i, c i ≠ 0) (hu : ∀ i, u i ≠ 0)
    (h : ∀ l i, MvPowerSeries.rescale c (series P l (T.tap i)) =
      u i • series P l (T.tap i)) :
    (T.place (fun i => P.adjust t (c i) (T.row i)) (fun i => P.adjust t (u i) (T.loc i))).press
        P t (BoseWeight.rescale c w) =
      T.press P t w := by
  rw [← table_pressure, ← table_pressure]
  refine (Graded.Law.press P.price).diagonal_eq _ _ (.refl _)
    (fun d => factor c d.1 * (factor u d.2)⁻¹)
    (fun d => mul_ne_zero (factor_ne_zero hc _) (inv_ne_zero (factor_ne_zero hu _)))
    ?_ (View.ext fun _ _ _ => Iff.rfl) rfl (entry_rescale P T w hu h) ?_
  · let := Fintype.ofFinite X
    let := Fintype.ofFinite T.I
    simp only [factor, Finsupp.prod_pow]
    refine View.Pure.mul ?_ (View.Pure.hom ?_ invMonoidHom)
    · refine View.pure_prod fun i _ => View.Has.pure (s := (T.row i).site) fun _ _ e => ?_
      exact congrArg _ (e.1 i rfl)
    · refine View.pure_prod fun i _ => View.Has.pure (s := (T.loc i).site) fun _ _ e => ?_
      exact congrArg _ (e.2 i rfl)
  · intro d
    simp only [table, place, score, AddEquiv.refl_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [sum_adjust P t hc, sum_adjust P t hu, ← div_eq_mul_inv, map_div₀,
      Real.log_div ((map_ne_zero _).mpr (factor_ne_zero hc _))
        ((map_ne_zero _).mpr (factor_ne_zero hu _))]
    field_simp
    ring

end Bose
end OAI.NumberTheory.ExtendedRiemannHypothesis
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Paired

/-!
# Pressure invariances on paired rows

On the paired system (`u,v` at `A,B`, tap of `u` at `J`), pressure
is invariant under:

* translating `u,v` in the weight by signals tapped at the requisite
  pairs;
* scaling `u,v` in the weight accompanied by the corresponding
  intercept adjustments.

Together these will allow translating by **scaled** signals,
accounting for the scales by taps at improved intercepts.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation

variable {R K L X : Type} [CommRing R] [Field K]
  {T : Bose R L X} {A J B : Pair}
  (P : Pricing R K) {t : ℝ} {w : BoseWeight K L (X ⊕ Bool)}

section Translate

variable {z : Bool → Signal R L X}

private lemma embeds_shifted :
    T.Embeds ((T.paired A J B).shift z) Sum.inl where
  inj := Sum.inl_injective
  label := le_rfl
  row _ := rfl
  tap i := by
    rw [← Signal.shift_rename z]
    exact Bose.Taps.tap (T := (T.paired A J B).shift z) (Sum.inl i)

public lemma embeds (T : Bose R L X) (A J B : Pair) :
    T.Embeds (T.paired A J B) Sum.inl :=
  (T.embeds_addRows _).trans (Bose.embeds_addTaps ..)

/-- The shifted system can restore the tap of u at J. -/
private lemma restore (hJ : T.Taps (z false) J) :
    (T.paired A J B).Embeds ((T.paired A J B).shift z) id := by
  refine Bose.embeds_id le_rfl rfl ?_
  rintro (i | _)
  · exact (embeds_shifted (T := T)).tap i
  · let V := (T.paired A J B).shift z
    have shifted : V.Taps (Signal.shift z (Signal.var (.inr false))) J :=
      Bose.Taps.tap (T := V) (Sum.inr ())
    change V.Taps (Signal.var (.inr false)) J
    simpa [Signal.shift_var, Signal.shiftVar] using shifted.sub (embeds_shifted.taps hJ)

variable [Bose.Law] [Finite X] [Finite L]

private lemma shift_le (ht : 0 < t)
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).press P t (BoseWeight.shift (fun i => Signal.map P.map (z i)) w) ≤
      (T.paired A J B).press P t w := by
  have law := Bose.Law.at_scale P ht
  refine (law.press_mono_id (restore hJ) _).trans (law.shift_le _ z ?_ h0 w)
  intro i
  apply (embeds ..).taps
  cases i
  · exact hA
  · exact hB

/-- Pressures equal after translating the paired rows in the weight. -/
public lemma press_shift (ht : 0 < t)
    (hA : T.Taps (z false) A) (hJ : T.Taps (z false) J) (hB : T.Taps (z true) B)
    (h0 : ∀ i l, MvPolynomial.constantCoeff (z i l) = 0) :
    (T.paired A J B).press P t (BoseWeight.shift (fun i => Signal.map P.map (z i)) w) =
      (T.paired A J B).press P t w := by
  refine le_antisymm (shift_le P ht hA hJ hB h0)
    (le_trans ?_ (shift_le P (z := -z) ht hA.neg hJ.neg hB.neg (by simp [h0])))
  have e : (fun i => Signal.map P.map ((-z) i)) = -(fun i => Signal.map P.map (z i)) :=
    funext fun _ => map_neg ..
  rw [e, BoseWeight.shift_neg_shift]
  simp [Signal.map_apply, h0]

end Translate

section Scale

/-- Scaling factors for the paired rows. -/
@[expose]
public def factors (a b : K) : X ⊕ Bool → K :=
  Sum.elim (fun _ => 1) (fun i => cond i b a)

public lemma rescale_X (c : X → K) (i : X) :
    MvPowerSeries.rescale c (MvPowerSeries.X i) = c i • MvPowerSeries.X i := by
  rw [MvPowerSeries.rescale_eq_subst, MvPowerSeries.subst_X (.smul_X _)]
  rfl

variable [Finite X]

public lemma rescale_factors_rename (a b : K) (f : MvPowerSeries X K) :
    MvPowerSeries.rescale (factors a b) (MvPowerSeries.rename Sum.inl f) =
      MvPowerSeries.rename Sum.inl f := by
  rw [MvPowerSeries.rescale_eq_subst, SeriesBlocks.subst_rename_of_eq _ (.smul_X _)]
  exact fun _ => one_smul K _

public lemma rescale_rename (a b : K) (w : BoseWeight K L X) :
    BoseWeight.rescale (factors a b) (BoseWeight.rename Sum.inl w) = BoseWeight.rename Sum.inl w :=
  funext fun _ => rescale_factors_rename ..

/-- Scaling the paired rows in the weight preserves pressure
if we adjust their intercepts. -/
public lemma press_rescale [Graded.Law] [Finite L] (ht : t ≠ 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (T.paired (P.adjust t a A) (P.adjust t a J) (P.adjust t b B)).press P t
        (BoseWeight.rescale (factors a b) w) =
      (T.paired A J B).press P t w := by
  let u : (T.paired A J B).I → K := Sum.elim (fun _ => 1) (fun _ => a)
  refine Eq.trans ?_ ((T.paired A J B).press_rescale P w ht (c := factors a b) (u := u) ?_ ?_ ?_)
  · refine congrArg (fun V => Bose.press V P t (BoseWeight.rescale (factors a b) w))
      (Bose.ext rfl (funext ?_) rfl (heq_of_eq (funext ?_)) HEq.rfl)
    · rintro (i | i)
      · exact (P.adjust_one _ _).symm
      · cases i <;> rfl
    · rintro (i | _)
      · exact (P.adjust_one _ _).symm
      · rfl
  · simp [factors, ha, hb]
  · rintro (i | _)
    · exact one_ne_zero
    · exact ha
  · rintro l (i | _)
    · change MvPowerSeries.rescale _ (Bose.series P l (Signal.rename Sum.inl (T.tap i))) =
        (1 : K) • Bose.series P l (Signal.rename Sum.inl (T.tap i))
      rw [Bose.series_rename, rescale_factors_rename, one_smul]
    · change MvPowerSeries.rescale (factors a b) (Bose.series P l (Signal.var (.inr false))) =
        a • Bose.series P l (Signal.var (.inr false))
      rw [Bose.series_var, rescale_X]
      rfl

end Scale

end OAI.NumberTheory.ExtendedRiemannHypothesis.PairedTranslation
end

end

/-!
# Separating phases

In the paired system we can replace

    e(S^(a+b) x y) e(-uv)

with

    e(-uv) e(S^a x v) e(S^b y u)

without changing pressure, if the row translations are available:
taps of `x` at u's pairs and `y` at v's pair, with intercepts
improved by `a β` and `b β`, respectively.

First scale u by `S^a` and v by `S^b` (in the weights) and do
the corresponding intercept adjustments, increasing intercepts by
`a β` and `b β` for thermal, zero for cold.

Now translate the scaled u by `-x` and v by `-y` in the first
scaled expression to obtain the second. This translation is with
integral signals, and preserves pressure thanks to the taps.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R K L X : Type} [CommRing R] [Field K] [CharZero K]
  {p : ℕ} (D : LocalData R K p)

omit [CharZero K] in
private lemma Signal.Vanishes.map {x : Signal R L X} (h : x.Vanishes) (φ : R →+* K) :
    (Signal.map φ x).Vanishes :=
  fun _ => by simp [Signal.map_apply, h _]

namespace LocalData

private lemma rescale_phase (c : X → K) (n m : ℕ) {x : Signal R L X} (hx : x.Vanishes)
    (h : ∀ l, MvPowerSeries.rescale c (D.image l x) = D.s ^ m • D.image l x) :
    BoseWeight.rescale c (D.phase n x) = D.phase (n + m) x := by
  funext l
  rw [BoseWeight.rescale_apply, MvPowerSeries.rescale_eq_subst,
    D.subst_phase n hx _ (.smul_X _), ← MvPowerSeries.rescale_eq_subst, h l, exp,
    subst_rescale _ ((D.hasSubst_image hx l).smul' _), smul_smul, mul_assoc,
    D.phase_eq_exp _ hx, pow_add]

private lemma shift_phase {Y : Type} [Finite X] [Finite Y] {z : Y → Signal R L X}
    (hz : ∀ i, (z i).Vanishes) (n : ℕ) {x : Signal R L (X ⊕ Y)} (hx : x.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (z i)) (D.phase n x) =
      D.phase n (Signal.shift z x) := by
  funext l
  rw [BoseWeight.shift_apply,
    D.subst_phase n hx _ (Signal.hasSubst_shiftVar (fun i => (hz i).map _) _),
    image_apply, Signal.subst_shiftVar, ← Signal.map_shift, phase_apply, image_apply]

open PairedTranslation

variable [Finite X] (w : BoseWeight K L X) (a b : ℕ)

local notation "U" => Signal.var (Sum.inr false)
local notation "V" => Signal.var (Sum.inr true)
local notation "ι" => Signal.rename Sum.inl

/-- Weight with two separated phases. -/
@[expose]
public def separated (x y : Signal R L X) : BoseWeight K L (X ⊕ Bool) :=
  D.pairedWeight w * D.phase a (ι x * V) * D.phase b (ι y * U)

variable {x y : Signal R L X}

private def offset (x y : Signal R L X) (i : Bool) : Signal R L X :=
  cond i (-y) (-x)

omit [Finite X] in
private lemma offset_vanishes (hx : x.Vanishes) (hy : y.Vanishes) (i) :
    (offset x y i).Vanishes := by
  cases i
  · exact hx.neg
  · exact hy.neg

/-- The translation identity in scaled coordinates. -/
private lemma conjugate (hx : x.Vanishes) (hy : y.Vanishes) :
    BoseWeight.shift (fun i => Signal.map D.φ (offset x y i))
        (BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b))
          (D.pairedWeight (w * D.phase (a + b) (x * y)))) =
      BoseWeight.rescale (factors (D.s ^ a) (D.s ^ b)) (D.separated w a b x y) := by
  have hu : (U : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have hv : (V : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have huv := hv.mul_left (-U)
  have hxv := hv.mul_left (ι x)
  have hyu := hu.mul_left (ι y)
  -- Rescale to the common tag a+b using the three eigenrelations.
  unfold separated pairedWeight
  simp only [map_mul (BoseWeight.rescale _), rescale_rename]
  rw [D.rescale_phase _ 0 (a + b) huv, zero_add, D.rescale_phase _ a b hxv,
    D.rescale_phase _ b a hyu, add_comm b a]
  · -- Shifting only affects the -uv phase; conclude by a polynomial identity.
    have hz := offset_vanishes hx hy
    have hz' := fun i => (hz i).map D.φ
    rw [BoseWeight.shift_mul hz', BoseWeight.shift_rename hz', map_mul,
      D.rename_phase _ (hx.mul_right y), map_mul, D.shift_phase hz _ huv]
    simp only [map_mul, map_neg, Signal.shift_var, Signal.shiftVar, Sum.elim_inr, offset,
      Bool.cond_false, Bool.cond_true, mul_assoc]
    rw [← D.phase_add _ hxv hyu, ← D.phase_add _ huv (hxv.add hyu),
      ← D.phase_add _ ((hx.rename _).mul_right _) ((hv.add (hy.rename _).neg).mul_left _)]
    congr 2
    ring
  rotate_right
  · intro l
    rw [map_mul, map_neg, image_var, image_var, map_mul, map_neg, rescale_X, rescale_X,
      ← smul_neg, smul_mul_smul_comm, pow_add]
    rfl
  all_goals
    intro l
    rw [map_mul, image_rename, image_var, map_mul, rescale_factors_rename, rescale_X,
      mul_smul_comm]
    rfl

section

variable [Fact p.Prime] [Finite L] [Bose.Law] {D w a b} {T : Bose R L X} {A J B : Pair}
  (hx : x.Vanishes) (hy : y.Vanishes)
  (hA : T.Taps x ⟨A.site, A.b + a * D.beta⟩)
  (hJ : T.Taps x ⟨J.site, J.b + a * D.beta⟩)
  (hB : T.Taps y ⟨B.site, B.b + b * D.beta⟩)

include hx hy hA hJ hB

private lemma press_separated {P : Pricing R K} {t : ℝ} (ht : 0 < t) (hm : P.map = D.φ)
    (hs : Real.log (P.v D.s) * t ≤ D.beta) :
    (T.paired A J B).press P t (D.pairedWeight (w * D.phase (a + b) (x * y))) =
      (T.paired A J B).press P t (D.separated w a b x y) := by
  have ha := pow_ne_zero a D.s_ne_zero
  have hb := pow_ne_zero b D.s_ne_zero
  have h {z : Signal R L X} {n : ℕ} {C : Pair} (hz : T.Taps z ⟨C.site, C.b + n * D.beta⟩) :
      T.Taps (-z) (P.adjust t (D.s ^ n) C) := by
    unfold Pricing.adjust
    rw [map_pow, Real.log_pow, mul_assoc]
    exact hz.neg.lower (add_le_add_right (mul_le_mul_of_nonneg_left hs n.cast_nonneg) _)
  conv_lhs =>
    rw [← press_rescale P ht.ne' ha hb,
      ← press_shift P (z := offset x y) ht (h hA) (h hJ) (h hB) (offset_vanishes hx hy)]
  rw [hm, D.conjugate w a b hx hy, press_rescale P ht.ne' ha hb]

/-- Can prove a comparison by separating the product phase. -/
public lemma balanced_of_separated (h : D.Balanced (T.paired A J B) (D.separated w a b x y)) :
    D.Balanced (T.paired A J B) (D.pairedWeight (w * D.phase (a + b) (x * y))) := by
  refine Rel.mono h (fun _ _ _ ha => ?_) (fun _ _ _ ha => ?_)
  · refine (press_separated hx hy hA hJ hB ha.pos ha.hot_map ?_).le
    rw [ha.hot_s, div_mul_cancel₀ _ ha.pos.ne']
  · refine (press_separated hx hy hA hJ hB ha.pos ha.cold_map ?_).ge
    rw [ha.cold, zero_mul]
    exact D.beta_pos.le

end

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
