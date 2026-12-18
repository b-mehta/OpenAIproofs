module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.API
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Yoneda
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Universal
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hinge

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofModel

/-!
# Model cost: setup

We work at a fixed pricing and scale throughout the proof of the
mask theorem. The main object studied is the pressure of a linear
model - rows tapped along linear forms. We start with elementary
comparison lemmas.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

/-- Common parameters in the proof of the mask theorem. -/
structure Setup (R K : Type) [CommRing R] [Field K] where
  P : Pricing R K
  t : ℝ
  ht : 0 < t
  law : LawAt P t

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-- Coordinate linear form. -/
def coord (y : Y) : Y → R := by
  classical
  exact Pi.single y 1

lemma coord_ne {x y : Y} (h : x ≠ y) : coord (R := R) y x = 0 := by
  classical
  exact Pi.single_eq_of_ne h _

lemma coord_unit : coord (R := R) () = fun _ => 1 := by
  funext ⟨⟩
  simp [coord]

variable [Fintype Y] [Finite I] [Finite J]

@[simp]
lemma lin_coord (y : Y) (z : Y → Signal R L X) :
    Signal.lin (coord y) z = z y := by
  classical
  simp [Signal.lin, coord, Pi.single_apply, ite_smul]

@[simp]
lemma lin_unit (z : Unit → Signal R L X) :
    Signal.lin (fun _ => 1) z = z () := by
  simp [Signal.lin]

variable (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

lemma model_taps (i : I) : (model r a A).Taps (Signal.lin (A i) Signal.var) (a i) :=
  Taps.tap (T := model r a A) i

section
variable {r a A}

lemma model_taps_of_mem {b : Pair} {B : Y → R} (h : ∃ i, a i = b ∧ A i = B) :
    (model r a A).Taps (Signal.lin B Signal.var) b := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact model_taps r a A i

end

lemma model_row (y : Y) : (model r a A).Taps (Signal.var y) (r y) :=
  Taps.row (T := model r a A) y

lemma model_embeds_iff {V : Bose R Unit X} {f : Y → X} (hf : Function.Injective f) :
    (model r a A).Embeds V f ↔
      (∀ y, V.row (f y) = r y) ∧
      ∀ i, V.Taps (Signal.lin (A i) (fun y => Signal.var (f y))) (a i) := by
  constructor
  · intro h
    refine ⟨h.row, fun i => ?_⟩
    simpa using h.taps (model_taps r a A i)
  · rintro ⟨hr, ht⟩
    refine ⟨hf, sup_le_sup bot_le le_rfl, hr, fun i => ?_⟩
    change V.Taps (Signal.rename f (Signal.lin (A i) Signal.var)) (a i)
    simpa using ht i

namespace Setup

-- Deliberately explicit in r, a and A lest the many models be confused.
def cost (S : Setup R K) (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : EReal :=
  (model r a A).press S.P S.t

section
variable {r a A}

lemma cost_mono {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, (model r b B).Taps (Signal.lin (A i) Signal.var) (a i)) :
    S.cost r a A ≤ S.cost r b B :=
  S.law.press_mono_one (embeds_id le_rfl rfl h)

lemma cost_mono_reindex {b : J → Pair} {B : J → Y → R}
    (h : ∀ i, ∃ j, b j = a i ∧ B j = A i) :
    S.cost r a A ≤ S.cost r b B :=
  S.cost_mono fun i => model_taps_of_mem (h i)

end

lemma cost_eq_zero
    (h : ∀ (X : Type) (z : Y → Signal R Unit X) (T : Bose R Unit X),
      (∀ y, T.Taps (z y) (r y)) → ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    S.cost r a A = 0 := by
  let T := Bose.empty R (⊥ : View _ Unit)
  have e := S.law.press_addModel T r a A 1
  rw [S.law.press_addTaps (h _ _ (T.addRows r) (fun y =>
      Taps.row (T := T.addRows r) (.inr y))), S.law.press_addRows, S.law.press_empty] at e
  have ee := congrArg (· - (↑(S.P.price.center (⊥ : View _ Unit)) : EReal)) e.symm
  rw [EReal.add_sub_cancel_left, ← EReal.coe_sub, sub_self, EReal.coe_zero] at ee
  exact ee

lemma cost_empty [IsEmpty I] : S.cost r a A = 0 :=
  S.cost_eq_zero r a A fun _ _ _ _ => isEmptyElim

lemma cost_nonneg : 0 ≤ S.cost r a A := by
  rw [← S.cost_empty r Empty.elim Empty.elim]
  exact S.cost_mono isEmptyElim

/-- Model increment principle, written with an amalgamated tap family. -/
lemma increment [Finite L] [Finite X] (b : J → Pair) (B : J → Y → R)
    (T : Bose R L X) (z : Y → Signal R L X) (w : BoseWeight K L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    (T.addTaps b (fun j => Signal.lin (B j) z)).press S.P S.t w + S.cost r a A ≤
      T.press S.P S.t w + S.cost r (Sum.elim a b) (Sum.elim A B) := by
  unfold cost
  rw [← model_addTaps]
  exact S.law.increment T r a b A B z hr ha w

/-- The model cost for a single row with all tapped forms equal
to that row coordinate. -/
def scalar (c : Pair) (a : I → Pair) : EReal :=
  S.cost (fun _ : Unit => c) a (fun _ _ => 1)

lemma scalar_base (c : Pair) (a : I → Pair) (h : ∀ i, a i = c) : S.scalar c a = 0 := by
  refine S.cost_eq_zero _ _ _ fun _ _ _ hr i => ?_
  rw [lin_unit, h i]
  exact hr ()

lemma scalar_increment [Finite L] [Finite X] (c : Pair) (a : I → Pair) (b : J → Pair)
    (T : Bose R L X) (z : Signal R L X) (w : BoseWeight K L X)
    (hc : T.Taps z c) (ha : ∀ i, T.Taps z (a i)) :
    (T.addTaps b (fun _ => z)).press S.P S.t w + S.scalar c a ≤
      T.press S.P S.t w + S.scalar c (Sum.elim a b) := by
  have h := S.increment (fun _ : Unit => c) a (fun _ _ => 1) b (fun _ _ => 1) T
    (fun _ => z) w (fun _ => hc) (by simpa using ha)
  have he : (Sum.elim (fun _ _ => 1) (fun _ _ => 1) : I ⊕ J → Unit → R) =
      (fun _ _ => 1) := by funext i; cases i <;> rfl
  simpa only [scalar, he, lin_unit] using h

/-- Diagonal models factor into one-row models. -/
lemma diagonal {ι : Y → Type} [∀ y, Finite (ι y)] (d : ∀ y, ι y → Pair) :
    S.cost r (fun p : Σ y, ι y => d p.1 p.2) (fun p => coord p.1) =
      ∑ y, S.scalar (r y) (d y) := by
  classical
  induction h : Nat.card Y using Nat.strong_induction_on generalizing Y with
  | ind n ih =>
  rcases isEmpty_or_nonempty Y with _ | ⟨⟨y⟩⟩
  · rw [S.cost_empty, Fintype.sum_empty]
  have hlt : Nat.card {z // z ≠ y} < n := h ▸ Finite.card_subtype_lt fun hy => hy rfl
  rw [Fintype.sum_eq_add_sum_subtype_ne _ y,
    ← ih _ hlt (fun z : {z // z ≠ y} => r z) (fun z => d z) rfl, add_comm, eq_comm, scalar,
    cost, cost, ← S.law.press_addModel, map_one]
  let e := (Equiv.optionEquivSumPUnit {z // z ≠ y}).symm.trans (Equiv.optionSubtypeNe y)
  refine S.law.press_yoneda e (map_one _) fun V f hf => ?_
  rw [addTaps_embeds_iff, addRows_embeds_iff (hf.comp e.injective),
    model_embeds_iff _ _ _ ((hf.comp e.injective).comp Sum.inl_injective),
    model_embeds_iff _ _ _ hf]
  simp only [lin_coord, lin_unit, Signal.rename_var, Sigma.forall,
    e.surjective.forall, Sum.forall, Unique.forall_iff (α := Unit)]
  exact and_assoc.trans and_and_and_comm

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

end

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofRegular

/-!
# Regular models and finiteness

A regular model has strictly lower intercept on a tapped form
than on each row it uses, with the exception that we allow equal
pairs (both site and intercept must agree). To bound pressure from
above we can tap the constituent coordinates instead, reducing to
independent scalar models. Those are finite by the increment principle
and finiteness of a single wire.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-- Comparison of pairs for regularity. -/
def Below (a b : Pair) : Prop := a = b ∨ a.b < b.b

lemma Below.le {a b : Pair} (h : Below a b) : a.b ≤ b.b := by
  rcases h with rfl | h
  · exact le_rfl
  · exact h.le

lemma Below.refl (a : Pair) : Below a a := .inl rfl

/-- Regular placements respect the dependency of each form
on the row coordinates. -/
def Regular (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ i y, A i y ≠ 0 → Below (a i) (r y)

lemma Regular.join {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    {b : J → Pair} {B : J → Y → R} (ha : Regular r a A) (hb : Regular r b B) :
    Regular r (Sum.elim a b) (Sum.elim A B) :=
  fun
  | .inl i => ha i
  | .inr j => hb j

namespace Setup

variable [Fintype Y] [Finite I] [Finite J] (S : Setup R K)

lemma wire (c d : Pair) (hd : d.b < 0) :
    S.scalar c (fun _ : Unit => c + d) = (↑(∫ p, (d p)⁺ ∂bose S.t) : EReal) := by
  rw [integral_pair_bose S.ht hd]
  simpa only [scalar, cost, Pair.add_b, Pair.add_site, add_sub_cancel_left] using
    S.law.wire c (c + d) (by simpa using hd)

/-- A joint list of linear taps costs no more than the separate lists. -/
lemma cost_join (r : Y → Pair) (a : I → Pair) (A : I → Y → R)
    (b : J → Pair) (B : J → Y → R) :
    S.cost r (Sum.elim a b) (Sum.elim A B) ≤ S.cost r a A + S.cost r b B := by
  have h := S.increment r Empty.elim Empty.elim b B (model r a A) Signal.var 1
    (model_row r a A) isEmptyElim
  rw [S.cost_empty, add_zero, model_addTaps] at h
  refine h.trans (add_le_add_right (S.cost_mono_reindex ?_) _)
  rintro (e|j)
  · exact e.elim
  · exact ⟨j, rfl, rfl⟩

lemma scalar_finite (c : Pair) (a : I → Pair) (ha : ∀ i, Below (a i) c) :
    S.scalar c a < ⊤ := by
  induction h : Nat.card I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    cases isEmpty_or_nonempty I with
    | inl _ =>
      rw [S.scalar_base _ _ isEmptyElim]
      exact EReal.zero_lt_top
    | inr hI =>
      obtain ⟨i⟩ := hI
      have hi : S.scalar c (fun _ : Unit => a i) < ⊤ := by
        rcases ha i with he | hlt
        · rw [S.scalar_base _ _ (fun _ => he)]
          exact EReal.zero_lt_top
        · unfold scalar cost
          rw [S.law.wire c (a i) hlt]
          exact EReal.coe_lt_top _
      have hlt : Nat.card {j // j ≠ i} < n := by
        rw [← h]
        exact Finite.card_subtype_lt fun h => h rfl
      have hrest := ih _ hlt (fun j : {j // j ≠ i} => a j) (fun j => ha j) rfl
      unfold scalar at hi hrest ⊢
      apply lt_of_le_of_lt _ (EReal.add_lt_top hi.ne hrest.ne)
      refine le_trans (S.cost_mono_reindex ?_) (S.cost_join _ _ _ _ _)
      intro j
      by_cases he : j = i
      · subst j
        exact ⟨.inl (), rfl, rfl⟩
      · exact ⟨.inr ⟨j, he⟩, rfl, rfl⟩

lemma cost_finite {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : S.cost r a A < ⊤ := by
  let d (y) (i : {i // A i y ≠ 0}) := a i
  have hsum : ∑ y, S.scalar (r y) (d y) < ⊤ :=
    Finset.sum_induction _ (· < ⊤) (fun _ _ hx hy => EReal.add_lt_top hx.ne hy.ne)
      EReal.zero_lt_top (fun y _ => S.scalar_finite _ _ (fun i => ha _ _ i.prop))
  rw [← S.diagonal] at hsum
  apply lt_of_le_of_lt _ hsum
  refine S.cost_mono fun i => Taps.sum fun y _ => ?_
  by_cases h : A i y = 0
  · rw [h, zero_smul]
    exact Taps.zero _
  · apply Taps.smul
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨⟨y, i, h⟩, rfl, rfl⟩

lemma exists_cost {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (ha : Regular r a A) : ∃ c : ℝ, S.cost r a A = c :=
  ⟨_, (EReal.coe_toReal (S.cost_finite ha).ne
    (lt_of_lt_of_le EReal.bot_lt_zero (S.cost_nonneg r a A)).ne').symm⟩

end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

end

/-!
# Extrusion

We prove an extrusion formula for regular linear models, directly
for the given price (also in thermal applications). This is
`r:extrusion`, replacing the use of homogeneity with a midpoint
argument. Duplicating a complete family of taps with placements
shifted by a pair with negative intercept, the increase in pressure
is the number of rows times the Bose integral of the associated
hinge.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K Y I : Type} [CommRing R] [Field K]

@[expose] public noncomputable section

/-- A complete tap family includes the coordinate forms at
their row pairs. -/
def Full (r : Y → Pair) (a : I → Pair) (A : I → Y → R) : Prop :=
  ∀ y, ∃ i, a i = r y ∧ A i = coord y

/-- Duplicate placements with the second copy translated by `d`. -/
def extrude (a : I → Pair) (d : Pair) : I ⊕ I → Pair :=
  Sum.elim a (fun i => a i + d)

lemma Regular.extrude {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
    (h : Regular r a A) {d : Pair} (hd : d.b < 0) :
    Regular r (extrude a d) (Sum.elim A A) :=
  h.join fun i y hy => .inr (by
    rw [Pair.add_b]
    exact (add_lt_of_neg_right _ hd).trans_le (h i y hy).le)

end

namespace Setup

variable [Fintype Y] [Finite I] (S : Setup R K)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

noncomputable section

private def E (d : Pair) : EReal :=
  S.cost r (extrude a d) (Sum.elim A A)

private def H (S : Setup R K) (Y : Type) [Fintype Y] (d : Pair) : ℝ :=
  Fintype.card Y * ∫ p, (d p)⁺ ∂bose S.t

private lemma H_wires {d : Pair} (hd : d.b < 0) :
    (↑(S.H Y d) : EReal) =
      S.cost r (fun p : Σ _ : Y, Unit => r p.1 + d) (fun p => coord p.1) := by
  rw [S.diagonal r (fun y (_ : Unit) => r y + d)]
  simp_rw [S.wire _ _ hd]
  simp [H, EReal.nsmul_eq_mul]

private lemma H_double {d : Pair} (hd : d.b < 0) :
    S.H Y (d + d) = S.H Y d + S.H Y d := by
  have e (x : ℝ) : (x + x)⁺ = x⁺ + x⁺ := by
    rw [← two_mul, ← two_mul]
    change max _ 0 = _ * max _ 0
    simpa only [mul_zero] using (mul_max_of_nonneg x 0 (by norm_num : (0 : ℝ) ≤ 2)).symm
  simp only [H, Pair.add_apply, e]
  have hi := integrable_pair_bose S.t hd
  rw [integral_add hi hi, mul_add]

private lemma E_zero : S.E r a A 0 = S.cost r a A := by
  apply le_antisymm
  · apply S.cost_mono_reindex
    rintro (i | i)
    · exact ⟨i, rfl, rfl⟩
    · exact ⟨i, (add_zero _).symm, rfl⟩
  · exact S.cost_mono_reindex fun i => ⟨.inl i, rfl, rfl⟩

-- Lower bound by keeping the shifted coordinate taps.
private lemma H_le (h : Full r a A) {d : Pair} (hd : d.b < 0) :
    (↑(S.H Y d) : EReal) ≤ S.E r a A d := by
  rw [S.H_wires r hd]
  refine S.cost_mono_reindex fun p => ?_
  obtain ⟨i, hi, hi'⟩ := h p.1
  exact ⟨.inr i, congrArg (· + d) hi, hi'⟩

-- At zero base placements, this is also an upper bound:
-- all other taps are redundant.
private lemma E_collapsed {d : Pair} (hd : d.b < 0) :
    S.E 0 0 A d ≤ (↑(S.H Y d) : EReal) := by
  rw [S.H_wires 0 hd]
  apply S.cost_mono
  rintro (i | i)
  · exact Taps.lin _ (fun y => model_row _ _ _ y)
  · refine Taps.lin _ fun y => ?_
    rw [← lin_coord y Signal.var]
    exact model_taps_of_mem ⟨⟨y, ()⟩, rfl, rfl⟩

private lemma halved {V : Type} [AddCommGroup V] [Module ℝ V] {x y z : V}
    (h : y + z = x + x) :
    (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
  rw [← smul_add, h, smul_add, ← add_smul]
  norm_num

private lemma half_cost (r₁ r₂ : Y → Pair) (a₁ a₂ : I → Pair) :
    S.cost ((1 / 2 : ℝ) • r₁ + (1 / 2 : ℝ) • r₂) ((1 / 2 : ℝ) • a₁ + (1 / 2 : ℝ) • a₂) A ≤
      (↑(1 / 2 : ℝ) : EReal) * S.cost r₁ a₁ A + (↑(1 / 2 : ℝ) : EReal) * S.cost r₂ a₂ A :=
  S.law.press_convex (model r₁ a₁ A) r₁ r₂ a₁ a₂
    (by norm_num) (by norm_num) (by norm_num) 1

private lemma E_midpoint (d : Pair)
    (r₁ r₂ : Y → Pair) (a₁ a₂ : I → Pair) (d₁ d₂ : Pair)
    (hr : r₁ + r₂ = r + r) (ha : a₁ + a₂ = a + a) (hd : d₁ + d₂ = d + d) :
    S.E r a A d + S.E r a A d ≤ S.E r₁ a₁ A d₁ + S.E r₂ a₂ A d₂ := by
  have he : extrude a₁ d₁ + extrude a₂ d₂ = extrude a d + extrude a d := by
    funext i
    cases i with
    | inl i => exact congrFun ha i
    | inr i =>
      have h : a₁ i + a₂ i = a i + a i := congrFun ha i
      simp only [extrude, Pi.add_apply, Sum.elim_inr]
      rw [add_add_add_comm, h, hd, add_add_add_comm]
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := S.half_cost (Sum.elim A A) r₁ r₂ (extrude a₁ d₁) (extrude a₂ d₂)
  rw [halved hr, halved he] at h
  have eq (p : EReal) : (↑(1 / 2 : ℝ) : EReal) * p + (↑(1 / 2 : ℝ) : EReal) * p = p := by
    rw [← EReal.right_distrib_of_nonneg (EReal.coe_nonneg.mpr hh) (EReal.coe_nonneg.mpr hh),
      ← EReal.coe_add]
    norm_num
  have h' := add_le_add h h
  rw [add_add_add_comm, eq, eq] at h'
  exact h'

-- At the placements midway between doubled base (with shift zero)
-- and zero base with doubled shift, we get an upper bound
-- of H plus a constant.
private lemma E_bound {d : Pair} (hd : d.b < 0) :
    S.E r a A d + S.E r a A d ≤
      S.cost (r + r) (a + a) A + (↑(S.H Y d + S.H Y d) : EReal) := by
  rw [← S.H_double hd]
  apply (S.E_midpoint r a A d (r + r) 0 (a + a) 0 0 (d + d)
    (add_zero _) (add_zero _) (zero_add _)).trans
  rw [S.E_zero]
  exact add_le_add_right (S.E_collapsed A (add_neg hd hd)) _

private lemma cost_translate (d : Pair) :
    S.cost (fun y => r y + d) (fun i => a i + d) A = S.cost r a A :=
  S.law.model_translate ..

private lemma E_double (h : Full r a A) (d : Pair) :
    S.E r a A (d + d) + S.cost r a A = S.E r a A d + S.E r a A d := by
  apply le_antisymm
  · -- Add the second layer. Since the first layer is a translated
    -- copy of the complete initial list, the increment is bounded
    -- by the cost of adding the first layer.
    have inc := S.increment (fun y => r y + d) (fun i => a i + d) A
      (fun i => a i + d + d) A (model r (extrude a d) (Sum.elim A A)) Signal.var 1
      (fun y => by
        obtain ⟨i, hi, hi'⟩ := h y
        rw [← lin_coord y Signal.var]
        exact model_taps_of_mem ⟨.inr i, congrArg (· + d) hi, hi'⟩)
      (fun i => model_taps_of_mem ⟨.inr i, rfl, rfl⟩)
    have e : Sum.elim (fun i => a i + d) (fun i => a i + d + d) =
        fun k => extrude a d k + d := by funext k; cases k <;> rfl
    rw [model_addTaps, e, S.cost_translate, S.cost_translate] at inc
    refine le_trans (add_le_add_left (S.cost_mono_reindex ?_) _) inc
    rintro (i | i)
    · exact ⟨.inl (.inl i), rfl, rfl⟩
    · exact ⟨.inr i, add_assoc _ _ _, rfl⟩
  · rw [← S.E_zero r a A]
    exact S.E_midpoint r a A d r r a a (d + d) 0 rfl rfl (add_zero _)

private lemma bounded_doubles {α : Type} (f : α → ℝ) (b c : ℝ)
    (h : ∀ x, b ≤ f x ∧ f x ≤ c ∧ ∃ y, f y = f x + f x)
    (x : α) : f x = 0 := by
  have hu : BddAbove (Set.range f) := ⟨c, by rintro _ ⟨i, rfl⟩; exact (h i).2.1⟩
  have hl : BddBelow (Set.range f) := ⟨b, by rintro _ ⟨i, rfl⟩; exact (h i).1⟩
  have : Nonempty α := ⟨x⟩
  have hu' : ⨆ i, f i ≤ (⨆ i, f i) / 2 := by
    apply ciSup_le
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    linarith [le_ciSup hu j]
  have hl' : (⨅ i, f i) / 2 ≤ ⨅ i, f i := by
    apply le_ciInf
    intro i
    obtain ⟨j, hj⟩ := (h i).2.2
    linarith [ciInf_le hl j]
  linarith [le_ciSup hu x, ciInf_le hl x]

/-- Extrusion: a shift with negative intercept increases the
cost by the hinge integral times the number of rows. -/
public lemma cost_extrude (hreg : Regular r a A) (h : Full r a A)
    {d : Pair} (hd : d.b < 0) :
    S.cost r (extrude a d) (Sum.elim A A) =
      S.cost r a A +
        (↑(Fintype.card Y * ∫ p, (d p)⁺ ∂bose S.t) : EReal) := by
  obtain ⟨b, hb⟩ := S.exists_cost hreg
  have hreg' : Regular (r + r) (a + a) A := by
    intro i y hy
    rcases hreg i y hy with he | hlt
    · left
      simp [he]
    · exact .inr (add_lt_add hlt hlt)
  obtain ⟨c, hc⟩ := S.exists_cost hreg'
  choose f hf using fun x : {x : Pair // x.b < 0} =>
    show ∃ v : ℝ, S.E r a A x = v from S.exists_cost (hreg.extrude x.prop)
  change S.E r a A d = _ + (↑(S.H Y d) : EReal)
  rw [hb, ← EReal.coe_add, hf ⟨d, hd⟩, EReal.coe_eq_coe_iff, ← sub_eq_zero]
  refine bounded_doubles (fun x => f x - (b + S.H Y x)) (-b) (c / 2 - b) ?_ ⟨d, hd⟩
  intro x
  refine ⟨?_, ?_, ?_⟩
  · have lo := S.H_le r a A h x.prop
    rw [hf x, EReal.coe_le_coe_iff] at lo
    linarith
  · have hi := S.E_bound r a A x.prop
    rw [hf x, hc, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
    linarith
  · let y : {y : Pair // y.b < 0} := ⟨x.val + x.val, add_neg x.prop x.prop⟩
    refine ⟨y, ?_⟩
    have he := S.E_double r a A h x
    change S.E r a A y + _ = _ at he
    rw [hf y, hb, hf x, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff] at he
    have he' : S.H Y y = S.H Y x + S.H Y x := S.H_double x.prop
    linarith

end
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
