module

public import OAI.NumberTheory.Beal.Cone.Costs
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Degree.DegreeBound
import OAI.NumberTheory.Beal.Bose.Shears
import OAI.NumberTheory.Beal.Segre.Roof
import OAI.NumberTheory.Beal.Asymptotic.Iteration
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Bose.Query
public import OAI.NumberTheory.Beal.Cone.AtSite
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cone.Leg
public import OAI.NumberTheory.Beal.Cone.Price
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.Degree.Power
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.ProbeCalculus.TensorAction
public import OAI.NumberTheory.Beal.Profile.LogHaar
import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Transcendence.Tensor.Price
import OAI.NumberTheory.Beal.Degree.Transfer
import OAI.NumberTheory.Beal.Degree.ExposedDeterminant
public import OAI.Combinatorics.WeakComposition
public import OAI.NumberTheory.Beal.Bose.Cost
import OAI.NumberTheory.Beal.Degree.Gain

section
-- merged from OAI.NumberTheory.Beal.Degree.Exposed

public section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Filter Topology Profile MeasureTheory Cone Segre ProbeCalculus

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
    {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (S : Sector) (d h : ℝ) [Costs]

omit [Costs] in
private theorem query_leg (L : LocalModel B p) (s : ℝ) (i : LocalModel.ι B) :
    L.queryLeg .id s i =
      Leg.power L.lab ((L.lab.scl s) • L.lift i) := by
  unfold LocalModel.queryLeg LocalModel.powerLeg
  simp
  rfl

private theorem single_len (hb : Tendsto b u atTop) (s : Unit → ℝ) (hs : 0 < s ()) :
    oneCost u L b S (up d) (fun _ => up h) s =
      Asymptotic.pack u _ (fun ω => ((L ω).ask S (up d) (up h) (s () / b ω)).len) := by
  let f ω i := ((L ω).queryBody .id (up d) (up h) (s () / b ω) i).cost (Env.atom S _)
  refine Eq.trans (Eq.trans ?_ (Asymptotic.pack_mk u (LocalModel.U B) f).symm) ?_
  · simp [oneCost, f, LocalModel.queryBody, query_leg]
    rfl
  · apply Asymptotic.pack_congr
    filter_upwards [hb.eventually (eventually_ge_atTop 0)] with ω hω
    rw [LocalModel.ask, LocalModel.query_def, Probe.len_ofBody _ (LocalModel.BoseImpl.valid_query (div_nonneg hs.le hω))]

omit [Costs] in
private theorem roof_eq (s : Unit → ℝ) (r : ℝ) :
    roof (fun _ => h) s r = max (h - s () / r) 0 := by
  simp [roof, max_comm]

omit [Costs] in
private theorem load_eq (s : Unit → ℝ) (hh : 0 < h) (hs : 0 < s ()) :
    ∫ r, Segre.load (fun _ => h) s () r ∂logHaar = h / s () := by
  rw [show h / s () = (s () / h)⁻¹ from (inv_div ..).symm,
    ← logHaar_integral_Ioi_inv (div_pos hs hh), ← Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [logHaar_ae_pos] with r hr
  simp only [Segre.load, roof_eq, max_eq_left_iff, sub_nonneg, div_le_iff₀ hr,
    ← div_le_iff₀' hh, Set.indicator, Set.mem_Ici]

/-- Single positive score on a vertical line. -/
theorem exposed [Bose] (hb : Tendsto b u atTop) (s : Unit → ℝ)
    (hd : d < h) (hs : 0 < s ()) :
    Exposed u L b S (up d) (fun _ => up h) s (fun _ => (h-d)*S.mass/s ()) := by
  rintro ⟨⟩
  have hh := sub_pos.mpr hd
  let H : Unit → ℝ := fun _ => h-d
  have der := (Segre.exposure H s (fun _ _ _ => rfl) () hh hs).2.const_mul S.mass
  rw [load_eq (h-d) s hh hs, mul_neg, ← mul_div_assoc, mul_comm S.mass] at der
  refine ⟨_, der, ?_⟩
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hs)] with t ht
  let t' : Unit → ℝ := s + Pi.single () t
  have hp : 0 < t' () := by simpa [t'] using neg_lt_iff_pos_add'.mp ht
  have hi := (radial_roof H t' (fun | () => hp)).logIntegrable_sub
    (radial_roof H s (fun | () => hs)) |t| fun _ hr => by
      simpa [t'] using roof_lip H s () t 0 hr
  refine (congrArg₂ (· - ·) (single_len _ _ _ _ _ _ hb t' hp) (single_len _ _ _ _ _ _ hb s hs)).trans ?_
  refine (map_sub ..).symm.trans ?_
  have he := Asymptotic.mk_eq_const.mpr (Bose.tends_μ L S hb hi)
  apply Eq.trans _ (Asymptotic.outer_const _ (LocalModel.U B) _)
  rw [← he, ← Asymptotic.pack_const]
  apply Asymptotic.pack_congr
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with ω hω
  have cap := (L ω).bose
  simp only [H, roof_eq, Pi.sub_apply]
  rw [integral_sub (cap.integrable_hinge _ _ _ hp) (cap.integrable_hinge _ _ _ hs),
    map_sub, ← cap.cap_ask _ (up d) _ hω hp, ← cap.cap_ask _ (up d) _ hω hs,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, up_sub, add_sub_cancel]

end OAI.NumberTheory.Beal.Degree
end
end

end

noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics

open Filter Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable (L : LocalModel B p)

private abbrev model (s : ℝ) (i : LocalModel.ι B) (v : Unit → L.R i) : B :=
  L.lab.scl s * L.lift i (v ())

private theorem model_av {s : ℝ} (hs : 0 ≤ s) (i) (v) :
    L.lab.av (model L s i v) ≤ 1 :=
  L.lab.int.mul_mem (L.lab.scl_mem_int.mpr hs) (L.lift_av _)

/-- Approximate translation action in the fresh model. -/
private theorem perm {s : ℝ} (hs : 0 ≤ s) (b : ℝ)
    {X : Type} [Finite X] (z : X → B) (hz : ∀ x, L.av (z x) < exp (-s)) :
    ∀ᶠ i in LocalModel.U B, ∃ σ : B → Equiv.Perm (Unit → L.R i),
      ∀ x v, L.av (model L s i v - z x - model L s i (σ (z x) v)) ≤ exp (-b) := by
  let u : B := L.lab.scl s
  have hu : L.av u = exp (-s) := L.lab.av_scl _
  have hzO x : z x / u ∈ L.O := L.mem_O_of_lt (by
    rw [map_div₀, hu, div_lt_one (exp_pos _)]
    exact hz x)
  filter_upwards [eventually_all.mpr (fun x => L.eventually_mem_S (hzO x)),
    L.tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-b)))] with i hi hb
  refine ⟨fun t => Equiv.subRight (fun _ => L.red i (t/u)), fun x v => ?_⟩
  let a := L.lift i (v ())
  let a' := L.lift i (v () - L.red i (z x / u))
  change L.av (u*a - z x - u*a') ≤ _
  rw [show u*a - z x = u * (a - z x/u) by rw [mul_sub, mul_div_cancel₀ _ (L.lab.scl_ne_zero s)],
    ← mul_sub, map_mul]
  refine (mul_le_of_le_one_left (L.av.nonneg _) (L.lab.scl_mem_int.mpr hs)).trans (le_trans ?_ hb)
  rw [← L.red_eq_iff ((L.S i).sub_mem (L.lift_mem _) (hi x)) (L.lift_mem _),
    L.red_sub (L.lift_mem _) (hi x), L.red_lift, L.red_lift]

variable {Ω : Type} {u : Ultrafilter Ω}

omit [Field B] [CharZero B] in
private theorem conclude {c d : Ω → ℝ} {a b : Ω × LocalModel.ι B → ℝ} {t : ℝ}
    (model : Asymptotic.const (flat B u) (-t) ≤ Asymptotic.mk _ a - Asymptotic.mk _ b)
    {err : Ω → ℝ} (he : Tendsto err u (nhds 0))
    (actual : ∀ᶠ ω in u, ∀ᶠ i in LocalModel.U B, c ω + a (ω,i) ≤ d ω + b (ω,i) + err ω) :
    Asymptotic.mk u c ≤ Asymptotic.mk u d + Asymptotic.const u t := by
  rw [show flat B u = tensor u (LocalModel.U B) from rfl] at model
  rw [map_neg, neg_le, neg_sub] at model
  rw [← Asymptotic.outer_le (v := LocalModel.U B), map_add, Asymptotic.outer_const]
  refine le_trans ?_ (add_le_add le_rfl model)
  rw [← add_sub_assoc, le_sub_iff_add_le, ← add_zero (Asymptotic.outer _ _ (Asymptotic.mk u d) + _),
    ← map_zero (Asymptotic.outer u (LocalModel.U B)), ← Asymptotic.mk_eq_zero.mpr he]
  simp only [Asymptotic.outer_mk, ← Asymptotic.mk_add]
  exact Asymptotic.mk_mono ((eventually_tensor ..).mpr actual)

private theorem env (S : Sector) (Y : Type) :
    Env.pi (fun _ : Unit => Env.atom S Y) = Env.atom S (Unit → Y) :=
  Env.ext fun _ _ _ => ⟨fun h e => funext (fun i => h i e), fun h i e => congrFun (h e) i⟩

public theorem penaltyTheory [Costs] [Bose] : PenaltyTheory where
  bound {B} _ _ {p} {Ω} u L b rate {X} _ _ A c S Z d h s hd hs pen G ct ok := by
    let t := (h-d)*S.mass/s
    let T : Trial B p Ω Unit Unit := {
      u, L, b, rate
      S _ := S
      d := up d
      h _ := up h
      s _ _ := s
      hs _ _ := hs
      a _ _ := t
      ex _ := exposed u L b S d h rate.1 _ hd hs
    }
    have large := rate.1.eventually (eventually_gt_atTop 0)
    let y (ω : Ω) := model (L ω) (s / b ω)
    let M : Legs Unit Unit L :=
      fun q _ => Leg.series _ (y q.1 q.2) (pen q.1)
    let g (ω : Ω) (_ : Unit) (k : Unit → ℕ) := -pen ω (k ())
    let gmin (q : ℝ × (Unit → ℝ)) := -G (q.1, q.2 ())
    have gain : Asymptotic.const _ (-G (0,t)) ≤ T.cost M - T.cost T.raw := by
      refine le_trans ?_ (T.gain M g (fun _ => gmin) ?_ ?_ ?_)
      · rw [Fintype.sum_unique]
      · intro _
        have f : ContinuousAt (fun q : ℝ × (Unit → ℝ) => (q.1, q.2 ())) (0, fun _ => t) := by fun_prop
        exact (ct.tendsto.comp f).neg
      · apply (eventually_tensor ..).mpr
        filter_upwards [ok,large] with ω hw hb
        obtain ⟨_,_,_,h0,hm,_⟩ := hw
        refine .of_forall fun i _ k => ?_
        simp only [g, neg_neg, Fintype.prod_unique]
        exact (Leg.gen_series (model_av _ (div_nonneg hs.le hb.le) i) h0 hm).mem (k ())
      · filter_upwards [ok,large] with ω hw hb
        obtain ⟨_,_,_,_,hm,hw⟩ := hw
        intro j
        constructor
        · intro k k' h
          simp only [net, Trial.scores, T, Fintype.sum_unique, g]
          exact sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h _))
            (div_nonneg hs.le hb.le)) (neg_le_neg (hm (h _)))
        · intro d n _
          apply le_trans (neg_le_neg (hw n (d ())))
          rw [← Finset.expect_neg_distrib]
          rw [mean]
          exact (Fintype.expect_equiv (Equiv.piUnique (fun i => WeakComposition n (d i)))
            (fun m : Keys n d => g ω j (parts m 0)) (fun w => -pen ω (w.val 0)) (fun _ => rfl)).ge
    refine conclude gain ((boseCost_tendsto_atTop (dist (up d) (up h))).comp rate.1) ?_
    filter_upwards [ok,large] with ω hw hb
    obtain ⟨hc,ht,hz,h0,hm,_⟩ := hw
    have hs := div_nonneg hs.le hb.le
    filter_upwards [perm (L ω) hs (b ω) (Z ω) hz] with i hi
    obtain ⟨σ,hσ⟩ := hi
    simp only [Trial.raw, plain, Fintype.sum_unique, T, env]
    exact Penalty.transfer _ S hc (fun x => (hz x).le.trans (by simpa using hs)) ht
      (model_av _ hs i) h0 hm hb σ hσ (up d) h

end OAI.NumberTheory.Beal.Degree
