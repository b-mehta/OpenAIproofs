module

public import OAI.NumberTheory.Beal.Sensor.Phase
public import OAI.NumberTheory.Beal.Bose.SeedBasic
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.PowerPrice.PowerSensors
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.Raise
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction
public import OAI.NumberTheory.Beal.ProbeCalculus.Tuples
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Beal.Sensor.Bracket
public import OAI.NumberTheory.Beal.Sensor.Multiplexing
public import OAI.NumberTheory.Beal.Sensor.PowerSensors
public import OAI.NumberTheory.Beal.WindowPrice.Test
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.PowerPrice.Cost
public import OAI.NumberTheory.Beal.Sensor.Listening
import OAI.NumberTheory.Beal.Profile.Hinge
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Asymptotic.Iteration
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Leg
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.ProbeCalculus.Sector
public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Beal.Sensor.Formula

section
-- merged from OAI.NumberTheory.Beal.Sensor.BaseReading

/-! Realizing the base reading by the taps in the rig. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.TapList

open Cone ProbeCalculus

variable {X : Type} [Finite X] (M : PriceModel)

def body : TapList X →+ Body M X where
  toFun b := Body.view M b.view
  map_zero' := by simp
  map_add' _ _ := by rw [view_add, Body.view_sup]

theorem body_ask {Y : Type} (f : X → Y) (h : ℝ) :
    body M (ask f h) = Body.tap M (up h) f := by
  rw [body, AddMonoidHom.coe_mk, ZeroHom.coe_mk, view_ask]
  rfl

theorem body_pull {Y : Type} [Finite Y] (b : TapList X) (f : Y → X) :
    body M (b.pull f) = (body M b).comap f := by
  induction b using induct <;> simp_all [body_ask]

variable [Nonempty X] {ι : Type} {u : Ultrafilter ι} (L : Series u) (A : Env X)

theorem realizes (b : TapList X) :
    (b.read L A).Realizes (fun k => body (L.lab k) b) := by
  induction b using induct with
  | zero => simpa only [read_zero, map_zero] using Read.realizes_bot (L := L) (A := fun _ => A)
  | ask => simp only [read_ask, body_ask]; exact Read.realizes_tap ..
  | add _ _ ih kh => simp only [read_add, map_add]; exact ih.sup kh

theorem read_raise (b : TapList X) {t : ℝ} (ht : 0 ≤ t) :
    (b.raise t).read L A = (b.read L A).raise t := by
  rw [raise, read_add, read_ask, ← Read.raise_bot ht]
  induction b using induct with
  | zero => simp
  | ask => rw [shift_ask, read_ask, read_ask, Read.raise_tap _ _ ht, up_add]
  | add _ _ ih kh =>
    rw [map_add, read_add, read_add, Read.raise_sup _ _ ht, ← ih, ← kh, sup_sup_sup_comm,
      sup_idem]

end OAI.NumberTheory.Beal.WindowPrice.TapList

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

section Realize

variable {ι : Type} {u : Ultrafilter ι} {C : Series u}

private theorem realize_pi {α : Type} [Fintype α] {X : α → ι → Type}
    [∀ j k, Finite (X j k)] [∀ j k, Nonempty (X j k)]
    {A : ∀ j k, Env (X j k)}
    {p : ∀ j, Read C (A j)}
    {b : ∀ j k, Body (C.lab k) (X j k)}
    (h : ∀ j, (p j).Realizes (b j)) :
    (Read.pi p).Realizes (fun k => ∑ j, (b j k).comap (fun x => x j)) := by
  exact Read.realizes_finset_sup (A := fun k => Env.pi (fun j => A j k))
    (R := fun j => (p j).comap (fun _ x => x j))
    (b := fun j k => (b j k).comap (fun x => x j))
    (fun j _ => (h j).comap (.of_forall fun _ _ _ _ hr => hr j))

private theorem realize_prod {X Y : ι → Type}
    [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (Y k)] [∀ k, Nonempty (Y k)]
    {A : ∀ k, Env (X k)} {B : ∀ k, Env (Y k)}
    {p : Read C A} {q : Read C B}
    {b : ∀ k, Body (C.lab k) (X k)}
    {d : ∀ k, Body (C.lab k) (Y k)}
    (hp : p.Realizes b) (hq : q.Realizes d) :
    (p.prod q).Realizes (fun k => (b k).comap Prod.fst + (d k).comap Prod.snd) :=
  (hp.comap (.of_forall fun _ => Env.local_fst)).sup
    (hq.comap (.of_forall fun _ => Env.local_snd))

end Realize

variable [Fintype J] [Fintype D]

abbrev hardware (k : L.I) := P.rig R.e S.h T R.live (R.b k)

variable [Finite X] [Nonempty X]

theorem realizes_base :
    R.base.Realizes (fun k => Body.view (L.series.lab k) (R.hardware k.1).tap) := by
  have hp s :
      ((R.bare s).raise (S.raiseBy T s)).Realizes
        (fun k => TapList.body (L.series.lab k)
          ((if R.live then P.tap s else 0).raise (S.raiseBy T s))) := by
    rw [bare, ← TapList.read_raise _ _ _ (R.raise_nonneg s)]
    exact TapList.realizes ..
  have hn u :
      (Read.raise ⊥ (P.level S.h T u) : Read L.series (R.atom u)).Realizes
        (fun k => Body.tap (L.series.lab k) (up (P.level S.h T u)) id) := by
    rw [Read.raise_bot (R.level_nonneg u)]
    exact Read.realizes_tap ..
  refine ((realize_prod (realize_pi hp) (realize_pi hn)).add_tap_zero (fun _ => id)).congr ?_
  apply Eventually.of_forall
  intro k
  change _ = TapList.body _ (P.rigTap S.h T R.live (R.b k.1))
  simp only [rigTap, map_add, map_sum, TapList.body_pull, TapList.body_ask, up_zero,
    Body.comap_sum, Body.comap_comap, Body.comap_tap]
  rfl

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Sensor.Lift

/-! Lifting the sensor mix. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

open NumberField

/-! ## Reductions at one stage -/

private def Codes (L : ScaledModel v κ) (k : L.ι) (x : L.B) (y : L.R k) : Prop :=
  x ∈ (L.lab k.1).S k.2 ∧ L.red k x = y

private theorem Codes.add {k : L.ι} {x x' : L.B} {y y' : L.R k}
    (h : Codes L k x y) (h' : Codes L k x' y') : Codes L k (x + x') (y + y') :=
  ⟨add_mem h.1 h'.1, ((L.lab k.1).red_add h.1 h'.1).trans (congrArg₂ _ h.2 h'.2)⟩

private theorem Codes.mul {k : L.ι} {x x' : L.B} {y y' : L.R k}
    (h : Codes L k x y) (h' : Codes L k x' y') : Codes L k (x * x') (y * y') :=
  ⟨mul_mem h.1 h'.1, ((L.lab k.1).red_mul h.1 h'.1).trans (congrArg₂ _ h.2 h'.2)⟩

private theorem codes_zero {k : L.ι} : Codes L k 0 0 :=
  ⟨zero_mem _, (L.lab k.1).red_zero _⟩

private theorem codes_sum {k : L.ι} {ι : Type} {x : ι → L.B} {y : ι → L.R k}
    {s : Finset ι} (h : ∀ j, Codes L k (x j) (y j)) :
    Codes L k (∑ j ∈ s, x j) (∑ j ∈ s, y j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (codes_zero (k := k))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h j).add ih

private theorem codes_glob (k : L.ι) (x : 𝓞 K) :
    Codes L k (R.σ (R.e x)) (L.glob k x) := by
  rw [← RingHom.comp_apply, R.emb]
  exact ⟨L.emb_mem x _ _, L.red_emb ..⟩

private theorem eventually_seed :
    ∀ᶠ k in L.U, ∀ x : Seed (R.b k.1),
      Codes L k (R.σ (Seed.value R.F x)) (R.noise k x) := by
  rw [L.eventually_iff]
  apply Eventually.of_forall
  intro m
  dsimp only
  refine eventually_all.mpr fun x => ?_
  have h := (L.lab m).mem_O_of_isIntegral ((Seed.value_integral R.F x).map R.σ.toIntAlgHom)
  exact ((L.lab m).eventually_mem_S h).mono fun _ hk => ⟨hk, rfl⟩

private theorem eventually_phase (i : D) :
    ∀ᶠ k in L.U, ∀ t, Codes L k (R.phase i t k.1) (L.red k (R.phase i t k.1)) := by
  rw [L.eventually_iff]
  exact .of_forall fun m => eventually_all.mpr fun t =>
    ((L.lab m).eventually_mem_S (R.phase_O i t m)).mono fun _ hk => ⟨hk, rfl⟩

/-! ## Sensor polynomials -/

variable [Fintype J] [Fintype D]

def sensed (i : D) (m : L.I) : P.Assign (R.b m) → L.B :=
  (R.hardware m).signal R.σ (R.z m) i

def lifted (i : D) (k : L.ι) : R.Data k → L.B :=
  (R.hardware k.1).signal R.σ (fun j t => R.phase j t k.1) i

theorem sensed_integral (i : D) (m : L.I) (x : P.Assign (R.b m)) :
    (L.lab m).av (R.sensed i m x) ≤ 1 := by
  refine ((R.hardware m).av_signal_lt (L.lab m).toPriceAt R.σ (R.z m) i zero_lt_one
    (fun t => ?_) x).le
  rw [R.av, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact div_pos ((P.floorScore_pos S.pos R.ok.t_pos i).trans (R.ok.score_gt i t)) (L.b_pos m)

theorem scaled (i : D) (k : L.ι) (x : R.Data k) :
    R.gauge i k.1 * R.lifted i k x = R.sensed i k.1 x := by
  rw [lifted, PowerPrice.Rig.signal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← mul_assoc, phase, mul_div_cancel₀ _ (R.gauge_ne i k.1)]

theorem typed_lifted (i : D) (k : L.ι) :
    (R.env k).Typed (P.win i).cut.I (R.lifted i k) :=
  (R.hardware k.1).signal_typed (P.rig_typed _ _ _ _ _) _ _ _

theorem lift (i : D) :
    ∀ᶠ k in L.U, ∀ x,
      R.lifted i k x ∈ (L.lab k.1).S k.2 ∧ L.red k (R.lifted i k x) = R.mix i k x := by
  filter_upwards [R.eventually_seed, R.eventually_phase i] with k hs hp x
  change Codes L k _ _
  rw [lifted, PowerPrice.Rig.signal]
  unfold Term
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option]
  rw [Finset.sum_add_distrib, mix]
  refine Codes.add ?_ ?_
  · rw [Fin.sum_univ_castSucc]
    have hz : (R.hardware k.1).coeff i (Fin.last _, none) x = 0 := by
      simp [hardware, rig, coefficient, carrier]
    rw [hz, map_zero, mul_zero, add_zero]
    refine codes_sum fun j => Codes.mul (hp _) ?_
    change Codes L k (R.σ (R.e (P.carrier _ _ _ _))) _
    rw [carrier, sig]
    split
    · rw [Fin.lastCases_castSucc]
      exact R.codes_glob ..
    · change Codes L k (R.σ (R.e 0)) _
      rw [map_zero, map_zero]
      exact codes_zero
  · rw [Finset.sum_comm]
    refine codes_sum fun a => codes_sum fun j => ?_
    change Codes L k (_ * R.σ (R.e (P.win i).d * _)) _
    rw [map_mul, ← mul_assoc]
    exact ((hp _).mul (R.codes_glob ..)).mul (hs _)

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end

end

/-! Identification of the full transcript with the sensor rig. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]
variable [Profiles]

theorem send_full (i : D) :
    R.send i (R.full i) =
      (L.win (P.win i).cut.I .id 0 (R.full i (P.core i))).read (R.mix i) := by
  refine Read.ext fun W x hx => ?_
  simp only [send, World.sees_finset_sup, World.sees_read (R.mix_typed i), hx,
    Finset.mem_univ, true_and, forall_true_left]
  exact (has_full_iff (P.win i).cut.partition_parts ⟨P.core i⟩ (R.radial_full i (P.core i))).symm

def signalBody (i : D) (k : L.ι) : Body (L.series.lab k) (R.Data k) :=
  (Leg.power (L.series.lab k) (R.sensed i k.1)).atSite (up (height S.h T))

variable [Bose]

theorem realizes_send (i : D) :
    (R.send i (R.full i)).Realizes (R.signalBody i) := by
  have hl : ∀ᶠ k in L.U, R.mix i k = fun x => L.red k (R.lifted i k x) :=
    (R.lift i).mono fun _ hk => funext fun x => (hk x).2.symm
  rw [send_full, Probe.read_congr (R.mix_typed i) hl]
  have hu := Eventually.of_forall (f := L.u.toFilter) (R.av_gauge i)
  have hx := (R.lift i).mono fun k hk => And.intro (R.typed_lifted i k) (fun x => (hk x).1)
  refine (L.realizes_hinge (t := height S.h T)
    (P.floorScore_pos S.pos R.ok.t_pos i) hu hx).congr ?_
  exact .of_forall fun k => by simp only [R.scaled i k, signalBody]

theorem cost_full :
    (R.transcript R.full).cost = outer L.u (LocalModel.U L.B) R.raw := by
  have h := R.realizes_base.sup (Read.realizes_finset_sup
    (d := Finset.univ) (fun i _ => R.realizes_send i))
  rw [transcript, h.cost, raw, Mux.raw, outer_mk]
  congr 1
  funext k
  rw [← add_assoc, add_comm (Body.tap ..), PowerPrice.Rig.absorb_tap]
  exact ((R.hardware k.1).cost_eq_power _ _ _ (fun i => R.sensed_integral i k.1)).symm

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
