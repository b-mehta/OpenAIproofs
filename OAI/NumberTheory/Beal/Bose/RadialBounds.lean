module

public import OAI.NumberTheory.Beal.Cone.Geometry
public import OAI.NumberTheory.Beal.ProbeCalculus.Sector
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Bose.Shears
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Bose.Query
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Leg
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.Identities
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Bose
import OAI.NumberTheory.Beal.Bose.Newton
public import OAI.NumberTheory.Beal.Degree.PowerBody
public import OAI.NumberTheory.Beal.Bose.Cost

section
-- merged from OAI.NumberTheory.Beal.Bose.Angular

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone Filter MeasureTheory Topology

/-- Sector additivity. -/
@[expose] def Angular (f : Sector → ℝ) : Prop :=
  ∀ ⦃I J K : Sector⦄, I.Split J K → f I = f J + f K

theorem Angular.sub {f g : Sector → ℝ} (hf : Angular f) (hg : Angular g) :
    Angular (fun I => f I - g I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, hg h]; abel

theorem Angular.add {f g : Sector → ℝ} (hf : Angular f) (hg : Angular g) :
    Angular (fun I => f I + g I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, hg h]; abel

theorem Angular.mul {f : Sector → ℝ} (hf : Angular f) (c : ℝ) :
    Angular (fun I => c * f I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, mul_add]

theorem angular_mass : Angular Sector.mass := by
  intro I J K h
  have e : J ⊔ K = I :=
    le_antisymm (sup_le h.left_le h.right_le)
      (Sector.le_iff.mpr (by simp; exact ⟨.inl h.1.ge, .inr h.2.2.ge⟩))
  rw [← e]
  exact Sector.mass_add h.2.1

/-- Every sufficiently large sector can be split around `I`. -/
theorem eventually_split (I : Sector) :
    ∀ᶠ D in (atTop : Filter Sector),
      ∃ J K E, D.Split J E ∧ E.Split I K := by
  let D₀ : Sector := ⟨I.lo - 1, I.hi + 1, by linarith [I.lt]⟩
  filter_upwards [eventually_ge_atTop D₀] with D h
  have h₁ : D.lo < I.lo := lt_of_le_of_lt (Sector.le_iff.mp h).1 (sub_lt_self _ one_pos)
  have h₂ : I.hi < D.hi := lt_of_lt_of_le (lt_add_of_pos_right _ one_pos) (Sector.le_iff.mp h).2
  exact ⟨⟨_,_,h₁⟩, ⟨_,_,h₂⟩, ⟨_,_,I.lt.trans h₂⟩, ⟨rfl,rfl,rfl⟩, rfl,rfl,rfl⟩

theorem Angular.le_of_tendsto {f g : Sector → ℝ} (hf : Angular f)
    (hf0 : ∀ I, 0 ≤ f I) (hg : ∀ I, f I ≤ g I) {b : ℝ}
    (h : Tendsto g atTop (𝓝 b)) (I : Sector) : f I ≤ b := by
  apply ge_of_tendsto h
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  calc
    f I ≤ f J + (f I + f K) := by linarith [hf0 J, hf0 K]
    _ = f D := by rw [hf h₁, hf h₂]
    _ ≤ g D := hg D

theorem tends_mass : Tendsto Sector.mass atTop (𝓝 1) := by
  let J (n : ℕ) : Sector := ⟨-(n+1), n+1, by linarith⟩
  have hm : Monotone (fun n => (J n : Set ℝ)) := by
    intro n m h
    change J n ≤ J m
    rw [Sector.le_iff]
    dsimp only [J]
    constructor <;> gcongr
  have hu : ⋃ n, (J n : Set ℝ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨n, Sector.mem_iff.mpr ?_⟩
    simp only [J]
    constructor <;> linarith [(abs_lt.mp hn).1, (abs_lt.mp hn).2]
  have h := tendsto_measure_iUnion_atTop (μ := slopeVol) hm
  rw [hu, measure_univ] at h
  have h' : Tendsto (fun n => (J n).mass) atTop (𝓝 1) := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.tendsto_toReal (by simp)).comp h
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := (h'.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (J n)] with I hI using
      lt_of_lt_of_le hn (Sector.mass_mono hI)
  · intro a ha
    exact .of_forall fun I => lt_of_le_of_lt I.mass_le_one ha

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Bose.Floor

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

/-! ## Testing at a fresh letter -/

section

variable {ι : Type} {U : Ultrafilter ι} {L : Series U} {I : Sector}
variable {X Y : ι → Type}

abbrev Test (L : Series U) (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :=
  Read L (fun i => Env.atom I (X i))

theorem etype {f : ∀ i, X i → Y i} :
    ∀ᶠ i in U, (Env.atom I (X i)).Typed I (f i) :=
  .of_forall fun _ => Env.typed_atom

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable {P Q : Probe L I X}

/-- Read probe on fresh letter. -/
abbrev test (P : Probe L I X) : Test L I X := P.read (fun _ => id)

theorem cost_test (hp : Probe.tap 0 ≤ P) : (test P).cost = P.len := by
  rw [test, Probe.cost_read_id, Probe.defect_tap_right hp, Probe.cap_zero]

theorem le_of_test (hq : Probe.tap 0 ≤ Q) (h : test P ≤ test Q) : P ≤ Q := by
  refine Probe.le_iff.mpr fun W x hx => ?_
  have ha := World.assigns_atom.mpr (World.has_tap.mp (hx.mono hq))
  have hs : W.Sees (test Q) x := (World.sees_read etype).mpr ⟨ha, hx⟩
  exact ((World.sees_read etype).mp (hs.mono h)).2

theorem eq_of_test (hp : Probe.tap 0 ≤ P) (hq : Probe.tap 0 ≤ Q)
    (h : test P = test Q) : P = Q :=
  le_antisymm (le_of_test hq h.le) (le_of_test hp h.ge)

theorem test_sup (P Q : Probe L I X) : test (P ⊔ Q) = test P ⊔ test Q :=
  Probe.read_sup etype P Q

theorem test_tap (a : Plane) :
    test (Probe.tap a : Probe L I X) = Read.tap a (fun _ => id) :=
  Probe.read_tap etype a

theorem eq_of_shift {a : Plane} (h : P.shift a = Q.shift a) : P = Q :=
  le_antisymm (Probe.shift_le_shift_iff.mp h.le) (Probe.shift_le_shift_iff.mp h.ge)

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] {A : ∀ i, Env (Z i)}

theorem read_pull (P : Probe L I X) (f : ∀ i, Y i →+ X i)
    {g : ∀ i, Z i → Y i} (hg : ∀ᶠ i in U, (A i).Typed I (g i)) :
    ((P.pull 0 f).read g : Read L A) = P.read (fun i z => f i (g i z)) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_read hg, World.has_pull, World.has_tap,
    World.sees_read (f := fun i z => f i (g i z)) (hg.mono fun i hi => hi.post (f i))]
  have ht := hx.typed hg
  have ha := hx.zero.map g
  exact and_congr_right' (and_iff_right ⟨ht, ha⟩)

theorem test_pull (P : Probe L I X) (f : ∀ i, Y i →+ X i) :
    test (P.pull 0 f) = P.read (fun i => f i) :=
  read_pull _ _ etype

theorem eq_of_realizes {R S : Read L A} {b c : ∀ i, Body (L.lab i) (Z i)}
    (hr : R.Realizes b) (hs : S.Realizes c) (h : ∀ᶠ i in U, b i = c i) : R = S :=
  le_antisymm (hr.le hs (h.mono fun _ hi => hi.le)) (hs.le hr (h.mono fun _ hi => hi.ge))

end

/-! ## Query and tap -/

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} [Costs]
variable {L : LocalModel B p} {s : ℝ} {I : Sector} {S : Shape} {a b c d : Plane}

theorem realizes_test (hs : 0 ≤ s) :
    (test (L.query I S a c s)).Realizes (L.queryBody S a c s) :=
  (realizes_query_body hs etype).congr (.of_forall fun _ => Body.comap_id _)

theorem realizes_test_leg (hs : 0 ≤ s) :
    (test (L.query I S 0 c s)).Realizes (fun i => (L.queryLeg S s i).atSite c) :=
  (Read.realizes_add_tap_zero_iff (fun _ => id)).mp (realizes_test hs)

private theorem tap_zero_le (hs : 0 ≤ s) : Probe.tap 0 ≤ L.query I S 0 c s := by
  -- Length is unchanged on adding the tap: the raw leg realizes.
  have h : (L.query I S 0 c s).len = (test (L.query I S 0 c s)).cost := by
    rw [(realizes_test_leg hs).cost, query_def, Probe.len_ofBody _ (valid_query hs)]
    rfl
  rw [test, Probe.cost_read_id, Probe.defect, Probe.len_tap_zero, sub_zero] at h
  exact sup_eq_left.mp (Probe.eq_of_len le_sup_left h).symm

theorem tap_le_query (hs : 0 ≤ s) :
    Probe.tap a ≤ L.query I S a c s := by
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_tap, shift_query hs, add_neg_cancel]
  exact tap_zero_le hs

theorem query_le_taps (hs : 0 ≤ s) :
    L.query I S a c s ≤ Probe.tap a ⊔ Probe.tap c := by
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query hs, Probe.shift_sup, Probe.shift_tap,
    Probe.shift_tap, add_neg_cancel]
  apply le_of_test le_sup_left
  rw [test_sup, test_tap, test_tap]
  exact (realizes_test hs).le ((Read.realizes_tap ..).sup (Read.realizes_tap ..))
    (.of_forall fun _ => queryBody_le_taps)

theorem query_floor (hs : 0 ≤ s) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    L.query I S a c s ⊔ Probe.tap b = L.query I S b c s := by
  apply eq_of_shift (a := -a)
  rw [Probe.shift_sup, shift_query hs, Probe.shift_tap, shift_query hs, add_neg_cancel]
  have hb (r) (hr : r ∈ I) : temp r 0 ≤ temp r (b + -a) := by
    simpa [← sub_eq_add_neg] using h r hr
  refine eq_of_test ((tap_zero_le hs).trans le_sup_left)
    ((Probe.tap_mono hb).trans (tap_le_query hs)) ?_
  rw [sup_comm, test_sup, test_tap]
  exact eq_of_realizes ((Read.realizes_tap ..).sup (realizes_test_leg hs))
    (realizes_test hs) (.of_forall fun _ => rfl)

private theorem query_score {s' : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s) :
    L.query I S a c s ≤ L.query I S a c s' := by
  have ht := hs'.trans hs
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query ht, shift_query hs', add_neg_cancel]
  refine le_of_test (tap_le_query hs') ((realizes_test_leg ht).le (realizes_test_leg hs') ?_)
  refine .of_forall fun _ => Leg.atSite_mono ?_ _
  rw [queryLeg_eq, queryLeg_eq]
  exact weighted_mono _ (int_scl L hs') (by simpa [av_scl]) _

theorem query_mono {s' : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s)
    (h : ∀ r ∈ I, temp r c ≤ temp r d) :
    L.query I S a c s ≤ L.query I S a d s' := by
  have ht (r) (hr : r ∈ I) : temp r (c-d) ≤ temp r 0 := by
    simpa using h r hr
  have ha (r) (hr : r ∈ I) : temp r (a + (c-d)) ≤ temp r a := by
    simpa using h r hr
  have hh := (L.query I S a d s').shift_mono ht
  rw [Probe.shift_zero, shift_query hs', add_sub_cancel] at hh
  refine (query_score hs' hs).trans ?_
  rw [← query_floor hs' ha]
  exact sup_le hh (tap_le_query hs')

theorem cap_shift_query (hs : 0 ≤ s) (d : Plane) :
    (L.query I S (a+d) (c+d) s).cap (a+d) = (L.query I S a c s).cap a := by
  rw [Probe.cap, Probe.cap, ← shift_query hs, ← Probe.shift_tap, Probe.len_shift, Probe.len_shift,
    add_sub_add_right_eq_sub]

theorem has_shift_query {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔ (W.shift (-a)).Has (L.query I S 0 (c + -a) s) x := by
  rw [← World.has_shift (a := -a), shift_query hs, add_neg_cancel]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Bose.Coordinate

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {I : Sector} {S : Shape} {s t : ℝ} {a c : Plane}

open Real

theorem score_mul {u v : B} (hu : L.av u = exp (-s)) (hv : L.av v = exp (-t)) :
    L.av (u * v) = exp (-(s+t)) := by
  rw [map_mul, hu, hv, ← exp_add]
  congr 1
  ring

theorem score_pow {u : B} (hu : L.av u = exp (-s)) (m : ℕ) :
    L.av (u ^ m) = exp (-(m*s)) := by
  rw [map_pow, hu, ← mul_neg, exp_nat_mul]

variable [Costs]

section
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)}

theorem realizes_scalar (hs : 0 ≤ s) {u : B} (hu : L.av u = exp (-s))
    {f : ∀ i, X i → L.R i} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    {x : ∀ i, X i → L.S i} (hx : ∀ᶠ i in U B, ∀ z, L.π i (x i z) = f i z) :
    ((L.ask I 0 c s).read f : Read L.series A).Realizes (fun i =>
      (Leg.power L.lab (fun z => u * (x i z).val)).atSite c) :=
  (realizes_weighted hs hu hf hx).congr (.of_forall fun _ => by rw [weighted_id])

theorem realizes_select (hs : 0 ≤ s) {u : B} (hu : L.av u = exp (-s))
    {f : ∀ i, X i → S.X (L.R i)} (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      (fun i => (weighted S u (fun z => select S (f i z))).atSite c) :=
  realizes_weighted hs hu hf (.of_forall fun _ _ => π_select ..)

theorem read_coord [Fintype S.D] (hs : 0 ≤ s)
    {f : ∀ i, X i → S.X (L.R i)} (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S 0 c s).read f : Read L.series A) =
      Finset.univ.sup (fun d =>
        (L.ask I 0 c (S.w d * s)).read (fun i z => S.coord (f i z) d)) := by
  refine eq_of_realizes (realizes_select hs (av_scl L s) hf)
    (Read.realizes_finset_sup (fun d _ => realizes_scalar (by positivity)
      (score_pow (av_scl L s) _) ?_
      (x := fun i z => S.coord (select S (f i z)) d) ?_)) ?_
  · exact hf.mono fun _ hi => hi.post (fun x => S.coord x d)
  · exact .of_forall fun _ _ => by rw [← S.coord_map, π_select]
  · exact .of_forall fun _ => by rw [weighted_eq, atSite_sum]; rfl

end

theorem tap_le_ask (hs : 0 ≤ s) : Probe.tap a ≤ L.ask I a c s :=
  tap_le_query (S := Shape.id) hs

private theorem has_coord_zero {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S 0 c s) x ↔
      ∀ d, W.Has (L.ask I 0 c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
  let := Fintype.ofFinite S.D
  let A (i) := Env.atom I (S.X (L.R i))
  have h (hx : W.Assigns A x) :
      W.Has (L.query I S 0 c s) x ↔
        ∀ d, W.Has (L.ask I 0 c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
    have e : W.Has (L.query I S 0 c s) x ↔ W.Sees (test (L.query I S 0 c s)) x := by
      rw [test, World.sees_read etype, and_iff_right hx]
      rfl
    rw [e, test, read_coord hs etype, World.sees_finset_sup, and_iff_right hx]
    refine forall_congr' fun d => ?_
    rw [imp_iff_right (Finset.mem_univ _), World.sees_read etype, and_iff_right hx]
    rfl
  constructor
  · intro hx
    have ha := World.has_tap.mp (hx.mono (tap_le_query hs))
    exact (h (World.assigns_atom.mpr ha)).mp hx
  · intro hx
    have ha (d) := World.has_tap.mp ((hx d).mono (tap_le_ask (by positivity)))
    refine (h (World.assigns_atom.mpr ?_)).mpr hx
    have ht : W.Typed I (fun i z => S.coord (x i z)) :=
      World.typed_pi.mpr fun d => (ha d).1
    have hu : W.At 0 (fun i z => S.coord (x i z)) :=
      World.at_pi.mpr fun d => (ha d).2
    constructor
    · simpa using ht.map (fun _ => S.coord.symm)
    · simpa using hu.map (fun _ => S.coord.symm)

theorem has_query_coord {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔
      ∀ d, W.Has (L.ask I a c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
  rw [has_shift_query hs, has_coord_zero hs]
  exact forall_congr' fun d =>
    (has_shift_query (S := Shape.id) (show 0 ≤ (S.w d : ℝ) * s by positivity)).symm

section

omit [Costs]
variable {ι : Type} {u : Ultrafilter ι} {K : Series u}
variable {X Y : ι → Type}

theorem iso_atom (I : Sector) (e : ∀ i, X i ≃ Y i) :
    ∀ᶠ i in u, (Env.atom I (X i)).IsIso (Env.atom I (Y i)) (e i) :=
  .of_forall fun i J x y => by simp

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem len_eq_of_equiv {P : Probe K I X} {Q : Probe K I Y}
    (hp : Probe.tap 0 ≤ P) (hq : Probe.tap 0 ≤ Q)
    (e : ∀ i, X i ≃ Y i)
    (h : ∀ (W : World K) (x : W.Val X), W.Has P x ↔ W.Has Q (fun i z => e i (x i z))) :
    P.len = Q.len := by
  rw [← cost_test hp, ← cost_test hq, ← Read.cost_comap (iso_atom I e)]
  congr 1
  rw [test, test, Read.comap_read ((iso_atom I e).mono fun _ hi => hi.local) etype]
  refine Read.ext fun W x _ => ?_
  rw [World.sees_read etype, World.sees_read etype]
  exact and_congr_right' (h W x)

end

private theorem len_coord (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S 0 c s).len = ∑ d, (L.ask I 0 c (S.w d * s)).len := by
  rw [← Probe.len_pi]
  refine len_eq_of_equiv (tap_le_query hs) ?_ (fun _ => S.coord) ?_
  · refine Probe.le_iff.mpr fun W y hy => World.has_tap.mpr ⟨hy.typed, World.at_pi.mpr ?_⟩
    intro d
    exact (World.has_tap.mp ((World.has_pi.mp hy d).mono (tap_le_ask (by positivity)))).2
  · intro W x
    rw [has_coord_zero hs, World.has_pi]

theorem cap_eq_len_query (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = (L.query I S 0 (c-a) s).len := by
  rw [← cap_shift_query hs (-a), add_neg_cancel, Probe.cap_zero, sub_eq_add_neg]

theorem cap_eq_len_ask (hs : 0 ≤ s) :
    (L.ask I a c s).cap a = (L.ask I 0 (c-a) s).len :=
  cap_eq_len_query (S := Shape.id) hs

theorem cap_query (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = ∑ d, (L.ask I a c (S.w d * s)).cap a := by
  rw [cap_eq_len_query hs, len_coord S hs]
  exact Finset.sum_congr rfl fun _ _ => (cap_eq_len_ask (by positivity)).symm

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Bose.Laws

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable [Costs] {L : LocalModel B p} {I : Sector} {S T V : Shape} {a c d : Plane}
variable {s s' t : ℝ}

section Pull

theorem pull_query_scale {k : ℝ} {u : B} (hs : 0 ≤ s)
    (hu : u ∈ L.O) (hk : L.av u = Real.exp (-k)) :
    (L.query I S a c s).pull a (fun i => S.scale (L.red i u)) = L.query I S a c (s+k) := by
  have hk0 : 0 ≤ k := by simpa [hk] using L.av_le_one hu
  have ht := add_nonneg hs hk0
  apply eq_of_shift (a := -a)
  rw [Probe.shift_pull, shift_query hs, shift_query ht, add_neg_cancel]
  refine eq_of_test (Probe.tap_le_pull ..) (tap_le_query ht) ?_
  rw [test_pull]
  refine eq_of_realizes
    (realizes_weighted hs (av_scl L s) etype
      (x := fun i x => S.scale (approxStage L i u) (select S x)) ?_)
    (realizes_select ht (score_mul (av_scl L s) hk) etype) ?_
  · filter_upwards [L.eventually_mem_S hu] with i hi x
    rw [S.map_scale, π_select, π_approxStage hi]
  · filter_upwards [L.eventually_mem_S hu] with i hi
    rw [weighted_scale, approxStage_val hi]
    rfl

variable {m n : ℕ}

private theorem realizes_unary (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (test ((L.query I T 0 c (n*s)).pull 0 (fun _ => g.f))).Realizes
      (fun _ => (weighted T (L.lab.scl s ^ n) (fun x => g.f (select S x))).atSite c) := by
  rw [test_pull]
  refine realizes_weighted (by positivity) (score_pow (av_scl L s) n) etype ?_
  exact .of_forall fun i x => by rw [g.map_f, π_select]

theorem pull_query_unary_le (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) ≤ L.query I S a c (m*s) := by
  have hm : 0 ≤ (m : ℝ)*s := by positivity
  have hn : 0 ≤ (n : ℝ)*s := by positivity
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_pull, shift_query hn,
    shift_query hm, add_neg_cancel]
  refine le_of_test (tap_le_query hm) ((realizes_unary g hs).le
    (realizes_select hm (score_pow (av_scl L s) m) etype) ?_)
  exact .of_forall fun _ => Leg.atSite_mono (weighted_unary_le g (int_scl L hs) _) _

theorem pull_query_unary {g : Shape.Unary m n S T} (hg : g.Reflects) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) = L.query I S a c (m*s) := by
  refine le_antisymm (pull_query_unary_le g hs) ?_
  have hm : 0 ≤ (m : ℝ)*s := by positivity
  have hn : 0 ≤ (n : ℝ)*s := by positivity
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_pull, shift_query hn,
    shift_query hm, add_neg_cancel]
  refine le_of_test (Probe.tap_le_pull ..) ((realizes_select hm
    (score_pow (av_scl L s) m) etype).le (realizes_unary g hs) ?_)
  exact .of_forall fun _ => Leg.atSite_mono (le_weighted_unary hg _ _) _

end Pull

private theorem read_bilin (g : Shape.Bilin S T V) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((L.query I V 0 c (s+t)).read (fun _ z => g.f z.1 z.2) :
      Test L.series I (fun i => S.X (L.R i) × T.X (L.R i))) ≤
        (L.query I S 0 c s).read (fun _ => Prod.fst) ⊔
        (L.query I T 0 c t).read (fun _ => Prod.snd) := by
  refine (realizes_weighted (add_nonneg hs ht) (score_mul (av_scl L s) (av_scl L t)) etype
    (x := fun _ z => g.f (select S z.1) (select T z.2)) ?_).le
      ((realizes_select hs (av_scl L s) etype).sup (realizes_select ht (av_scl L t) etype)) ?_
  · exact .of_forall fun i z => by rw [g.map_f, π_select, π_select]
  · refine .of_forall fun i => ?_
    rw [← Leg.atSite_add]
    exact Leg.atSite_mono (weighted_bilin_le g (int_scl L hs) (int_scl L ht) _ _) _

theorem has_query_bilin {W : World L.series} {x y}
    (g : Shape.Bilin S T V) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : W.Has (L.query I S a c s) x)
    (hy : W.Has (L.query I T a c t) y) :
    W.Has (L.query I V a c (s+t)) (fun i z => g.f (x i z) (y i z)) := by
  rw [has_shift_query hs] at hx
  rw [has_shift_query ht] at hy
  rw [has_shift_query (add_nonneg hs ht)]
  have ha := World.assigns_atom.mpr ⟨hx.typed.pair hy.typed,
    (World.has_tap.mp (hx.mono (tap_le_query hs))).2.pair
    (World.has_tap.mp (hy.mono (tap_le_query ht))).2⟩
  have h := Read.le_iff.mp (read_bilin (I := I) (c := c + -a) g hs ht)
    (W.shift (-a)) (fun i z => (x i z, y i z))
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype] at h
  exact (h ⟨⟨ha, hx⟩, ha, hy⟩).2

variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → L.R i}

omit [Costs] in
theorem select_id {i : ι B} (x : L.R i) :
    (select Shape.id x).val = L.lift i x := coord_select Shape.id x ()

theorem realizes_ask_lift (hs : 0 ≤ s) (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.ask I 0 c s).read f : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => L.lab.scl s * L.lift i (f i z))).atSite c) :=
  (realizes_select (S := Shape.id) hs (av_scl L s) hf).congr
    (.of_forall fun _ => by rw [weighted_id]; simp_rw [select_id])

omit [Costs] in
theorem mix_nonneg (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1-t)*s + t*s' :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs) (mul_nonneg ht.1 hs')

theorem interp_ask (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    Read.Interp t ((L.ask I 0 c s).read f : Read L.series A) ((L.ask I 0 d s').read f)
      ((L.ask I 0 ((1-t) • c + t • d) ((1-t)*s + t*s')).read f) := by
  have hm := mix_nonneg hs hs' ht
  refine Read.interp_of_slide (realizes_ask_lift hs hf) (realizes_ask_lift hs' hf)
    (realizes_ask_lift hm hf) (.of_forall fun i => ?_)
  have hb {r} (hr : 0 ≤ r) (z) : L.lab.av (L.lift i (f i z)) ≤ Real.exp r :=
    (L.lift_av _).trans (Real.one_le_exp_iff.mpr hr)
  exact Body.slide_power_scl (L := L.lab) (f := fun z => L.lift i (f i z))
    rfl rfl (hb hs) (hb hs') (hb hm)

private theorem interp_test (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Read.Interp t (test (L.query I S 0 c s)) (test (L.query I S 0 d s'))
      (test (L.query I S 0 ((1-t) • c + t • d) ((1-t)*s + t*s'))) := by
  let := Fintype.ofFinite S.D
  unfold test
  rw [read_coord hs etype, read_coord hs' etype, read_coord (mix_nonneg hs hs' ht) etype]
  refine Read.interp_finset_sup (fun j _ => ?_)
  have eq (w : ℝ) : w*((1-t)*s + t*s') = (1-t)*(w*s) + t*(w*s') := by ring
  rw [eq]
  exact interp_ask (by positivity) (by positivity) ht etype

theorem query_interp (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.query I S a ((1-t) • c + t • d) ((1-t)*s + t*s') ≤
      L.query I S a c s ⊔ L.query I S a d s' := by
  have eq : (1-t) • c + t • d + -a = (1-t) • (c + -a) + t • (d + -a) := by
    rw [smul_add, smul_add t d, add_add_add_comm _ ((1-t) • -a), ← add_smul,
      sub_add_cancel, one_smul]
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query (mix_nonneg hs hs' ht),
    Probe.shift_sup, shift_query hs, shift_query hs', add_neg_cancel, eq]
  refine le_of_test ((tap_le_query hs).trans le_sup_left) ?_
  rw [test_sup]
  exact (interp_test hs hs' ht).le_sup ht

theorem ub_tap_read_ask {Y : Type} [Finite Y]
    {f : ∀ i, X i → Y} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    {x : ∀ i, Y → L.R i}
    (hx : ∀ᶠ i in U B, Pairwise (fun y z => L.av (L.lift i (x i y) - L.lift i (x i z)) = 1))
    (hs : 0 ≤ s) :
    (Read.tap c f : Read L.series A).UB
      ((L.ask I a c s).read (fun i z => x i (f i z)))
      (Asymptotic.const (U B) (((Nat.card Y : ℝ) - 1) * s)) := by
  rw [← Asymptotic.mk_const]
  refine (Read.realizes_tap ..).ub (realizes_query_body (S := Shape.id) hs
    (hf.mono fun i hi => hi.post (x i))) (d := fun _ => ((Nat.card Y : ℝ) - 1) * s) ?_
  filter_upwards [hx] with i hi
  rw [comap_queryBody hs, weighted_id]
  simp_rw [Function.comp_apply, select_id]
  exact (BoseSlice.rescue_label (L := L.lab) c (f i) hs (L.lab.av_scl s)
    (x := fun y => L.lift i (x i y)) (fun _ => L.lift_av _) hi).sandwich le_rfl
      (le_add_of_nonneg_left (Body.nonneg _))

theorem queryLaws (L : LocalModel B p) : L.QueryLaws where
  shift_query := shift_query
  res_query := res_query
  tap_le_query := tap_le_query
  query_le_taps := query_le_taps
  query_floor := query_floor
  query_mono := query_mono
  query_interp := query_interp
  pull_query_scale := pull_query_scale
  pull_query_unary_le := pull_query_unary_le
  pull_query_unary := pull_query_unary
  has_query_coord := has_query_coord
  has_query_bilin := has_query_bilin
  cap_query := cap_query
  realizes_read_ask := realizes_read_ask
  realizes_tap_sup_read_ask := realizes_tap_sup_read_ask
  ub_tap_read_ask := ub_tap_read_ask

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

end

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable (L : LocalModel B p)
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]

abbrev radial (I : Sector) (h s : ℝ) := L.ask I 0 (up h) s

abbrev request (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ) : Test L.series I X :=
  (radial L I h s).read f

/-- Cost of querying on a particular fresh letter. -/
@[expose] def testPrice (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ) : ℝ :=
  Asymptotic.st (request L I f h s).cost

variable [Costs] {h s : ℝ}

section

variable (I : Sector)

theorem radial_of_nonpos (hh : h ≤ 0) (hs : 0 ≤ s) :
    radial L I h s = Probe.tap 0 := by
  refine le_antisymm ?_ (tap_le_ask hs)
  have hle := query_le_taps (L := L) (I := I) (S := Shape.id) (a := 0) (c := up h) hs
  exact hle.trans (sup_le le_rfl (Probe.tap_mono (by simp [hh])))

theorem request_of_nonpos (f : ∀ i, X i → L.R i) (hh : h ≤ 0) (hs : 0 ≤ s) :
    request L I f h s = ⊥ := by
  rw [request, radial_of_nonpos _ _ hh hs, Probe.read_tap etype, Read.tap_zero]

theorem len_le (h : ℝ) (hs : 0 < s) :
    (radial L I h s).len ≤ Asymptotic.const (U B) (boseCost h s) := by
  rcases le_total h 0 with hh|hh
  · rw [radial_of_nonpos _ _ hh hs.le, Probe.len_tap_zero, boseCost_of_nonpos hh, map_zero]
  rw [← cost_test (tap_le_ask hs.le)]
  have hub : (test (radial L I h s)).UB (Read.tap 0 (fun _ => id))
      (Asymptotic.const (U B) (boseCost h s)) := by
    rw [← Asymptotic.mk_const]
    refine ((realizes_ask_lift hs.le etype).add_tap_zero (fun _ => id)).ub
      (Read.realizes_tap ..) (.of_forall fun i => ?_)
    have hd : dist (0 : Plane) (up h) = h := by simp [up, abs_of_nonneg hh]
    rw [← congrArg (fun d => boseCost d s) hd]
    refine Body.wire_power (L := L.lab) (by simp) hs (fun z => ?_) 0 (up h)
    rw [map_mul, PriceModel.av_scl]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (L.lift_av z)
  simpa using hub.cost

theorem len_radial (h : ℝ) (hs : 0 < s) :
    (radial L I h s).len = Asymptotic.const (U B) (L.pot I h s) := by
  rw [pot, Probe.cap_zero]
  refine (Asymptotic.const_st_of_nonneg ?_ (len_le L I h hs)).symm
  rw [← Probe.cap_zero]
  exact Probe.cap_nonneg (tap_le_ask hs.le)

theorem pot_le (h : ℝ) (hs : 0 < s) : L.pot I h s ≤ boseCost h s := by
  have ht := len_le L I h hs
  rwa [len_radial _ _ h hs, Asymptotic.const_le] at ht

theorem cap_ask_eq (a : Plane) (h : ℝ) (hs : 0 < s) :
    (L.ask I a (a + up h) s).cap a = Asymptotic.const (U B) (L.pot I h s) := by
  rw [cap_eq_len_ask hs.le, add_sub_cancel_left]
  exact len_radial _ _ _ hs

variable (f : ∀ i, X i → L.R i)

theorem request_ub (h : ℝ) (hs : 0 < s) :
    (request L I f h s).UB ⊥ (Asymptotic.const (U B) (L.pot I h s)) := by
  rw [← len_radial _ _ _ hs, ← Probe.cap_zero,
    ← Probe.defect_tap_right (tap_le_ask hs.le)]
  exact Probe.read_ub_bot etype _

theorem cost_request_le (h : ℝ) (hs : 0 < s) :
    (request L I f h s).cost ≤ Asymptotic.const (U B) (L.pot I h s) := by
  simpa using (request_ub L I f h hs).cost

theorem cost_request (h : ℝ) (hs : 0 < s) :
    (request L I f h s).cost = Asymptotic.const (U B) (testPrice L I f h s) :=
  (Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) (cost_request_le L I f h hs)).symm

theorem testPrice_le (h : ℝ) (hs : 0 < s) : testPrice L I f h s ≤ L.pot I h s := by
  have ht := cost_request_le L I f h hs
  rwa [cost_request _ _ _ h hs, Asymptotic.const_le] at ht

theorem testPrice_nonneg (h : ℝ) (hs : 0 < s) : 0 ≤ testPrice L I f h s := by
  rw [← Asymptotic.const_nonneg (u := U B), ← cost_request _ _ _ _ hs]
  exact Read.cost_nonneg _

theorem testPrice_id (h : ℝ) (hs : 0 ≤ s) :
    testPrice L I (fun _ => id) h s = L.pot I h s :=
  congrArg Asymptotic.st ((cost_test (tap_le_ask hs)).trans (Probe.cap_zero _).symm)

theorem pot_nonneg (h : ℝ) (hs : 0 < s) : 0 ≤ L.pot I h s := by
  rw [← testPrice_id _ _ _ hs.le]
  exact testPrice_nonneg _ _ _ _ hs

theorem pot_of_nonpos (hh : h ≤ 0) (hs : 0 < s) : L.pot I h s = 0 :=
  le_antisymm ((pot_le _ _ _ hs).trans_eq (boseCost_of_nonpos hh _))
    (pot_nonneg _ _ _ hs)

theorem pot_anti (h : ℝ) {t} (hs : 0 < s) (ht : s ≤ t) :
    L.pot I h t ≤ L.pot I h s := by
  rw [← Asymptotic.const_le (u := U B), ← len_radial _ _ _ hs, ← len_radial _ _ _ (hs.trans_le ht)]
  exact Probe.len_mono (query_mono (S := Shape.id) hs.le ht (fun _ _ => le_rfl))

variable {t : ℝ}

/-- Movement along a ray (using score zero at the origin). -/
theorem testPrice_scale_le (h : ℝ) (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1) :
    testPrice L I f (t*h) (t*s) ≤ t * testPrice L I f h s := by
  have hb : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.le, ht1⟩
  have hh : Read.Interp t (request L I f 0 0) (request L I f h s)
      (request L I f (t*h) (t*s)) := by
    simpa [request, radial, up_mul] using interp_ask (L := L) (I := I)
      (c := up 0) (d := up h) (f := f) (le_refl 0) hs.le hb etype
  have ha := hh.cost hb
  rwa [request_of_nonpos _ _ _ le_rfl le_rfl, Read.cost_bot, smul_zero, zero_add,
    cost_request _ _ _ _ (mul_pos ht hs), cost_request _ _ _ _ hs,
    ← Asymptotic.const_mul, Asymptotic.const_le] at ha

theorem pot_scale_le (h : ℝ) (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1) :
    L.pot I (t*h) (t*s) ≤ t * L.pot I h s := by
  rw [← testPrice_id _ _ _ hs.le, ← testPrice_id _ _ _ (mul_pos ht hs).le]
  exact testPrice_scale_le _ _ _ _ hs ht ht1

/-- Convexity in height. -/
theorem pot_convex (h k : ℝ) (hs : 0 < s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.pot I ((1-t)*h+t*k) s ≤ (1-t)*L.pot I h s + t*L.pot I k s := by
  have hh := (interp_ask (L := L) (I := I) (c := up h) (d := up k)
    (f := fun _ => id) hs.le hs.le ht etype).cost ht
  rw [← up_mul, ← up_mul, ← up_add, show (1-t)*s+t*s=s by ring] at hh
  have eq (x : ℝ) : ((L.ask I 0 (up x) s).read (fun _ => id) : Test _ I L.R).cost =
      Asymptotic.const (U B) (L.pot I x s) :=
    (cost_test (tap_le_ask hs.le)).trans (len_radial _ _ _ hs)
  rwa [eq, eq, eq, ← Asymptotic.const_mul, ← Asymptotic.const_mul, ← map_add, Asymptotic.const_le] at hh

end

variable {I J : Sector}

theorem res_radial (h : ℝ) (hs : 0 ≤ s) (hj : J ≤ I) :
    (radial L I h s).res J = radial L J h s :=
  res_query hs hj

theorem angular_pot (h : ℝ) (hs : 0 < s) :
    Angular (fun I => L.pot I h s) := by
  intro I J K hI
  have he := (radial L I h s).len_split hI
  rw [res_radial _ _ hs.le hI.left_le, res_radial _ _ hs.le hI.right_le] at he
  simp_rw [len_radial _ _ _ hs, ← map_add] at he
  exact Asymptotic.const_inj.mp he

theorem partition_pot {a} (hp : I.Partition a) (h : ℝ) (hs : 0 < s) :
    L.pot I h s = ∑ J ∈ a, L.pot J h s := by
  rw [← Asymptotic.const_inj (u := U B), ← len_radial _ _ _ hs, Probe.len_partition _ hp, map_sum]
  exact Finset.sum_congr rfl fun _ hj => by
    rw [res_radial _ _ hs.le (hp.le hj), len_radial _ _ _ hs]

variable {G : ι B → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable (f : ∀ i, G i →+ L.R i)

/-- If the letter labels are additive, the bill itself computes a
capacity (restricted by pullback). -/
theorem len_pull (I : Sector) (h : ℝ) (hs : 0 < s) :
    ((radial L I h s).pull 0 f).len = Asymptotic.const (U B) (testPrice L I (fun i => f i) h s) := by
  rw [← cost_test (Probe.tap_le_pull ..), test_pull]
  exact cost_request _ _ _ _ hs

theorem angular_testPrice (h : ℝ) (hs : 0 < s) :
    Angular (fun I => testPrice L I (fun i => f i) h s) := by
  intro I J K hI
  have he := ((radial L I h s).pull 0 f).len_split hI
  rw [Probe.res_pull _ _ _ hI.left_le, Probe.res_pull _ _ _ hI.right_le,
    res_radial _ _ hs.le hI.left_le, res_radial _ _ hs.le hI.right_le] at he
  simp_rw [len_pull _ _ _ _ hs, ← map_add] at he
  exact Asymptotic.const_inj.mp he

/-- Thus costs on any alphabet contained in the range are bounded. -/
theorem request_ub_of_range {g : ∀ i, X i → L.R i}
    (hg : ∀ᶠ i in U B, ∀ z, g i z ∈ Set.range (f i)) (h : ℝ) (hs : 0 < s) :
    (request L I g h s).UB ⊥ (Asymptotic.const (U B) (testPrice L I (fun i => f i) h s)) := by
  let x (i z) := Classical.epsilon (fun w => f i w = g i z)
  have hx : ∀ᶠ i in U B, g i = (fun z => f i (x i z)) :=
    hg.mono fun i hi => funext fun z => (Classical.epsilon_spec (hi z)).symm
  rw [request, Probe.read_congr etype hx, ← read_pull _ _ etype,
    ← len_pull _ _ _ _ hs, ← Probe.cap_zero, ← Probe.defect_tap_right (Probe.tap_le_pull ..)]
  exact Probe.read_ub_bot etype _

omit [Costs] in
theorem cost_tap {Y : Type} [Finite Y] [Nonempty Y] (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => id) : Test L.series I (fun _ => Y)).cost =
      Asymptotic.const (U B) (I.mass*h*Real.log (Nat.card Y)) := by
  rw [Read.cost_tap_atom]
  simp [hh, Asymptotic.mk_const]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
