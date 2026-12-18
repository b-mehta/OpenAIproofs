module

public import OAI.NumberTheory.Beal.Profile.ProductTransfer
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Bose.Query
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Profile.Raster
public import OAI.NumberTheory.Beal.Profile.RasterExpression
public import OAI.NumberTheory.Beal.Profile.RasterLaws
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.ABC.Witt.Shape
public import OAI.NumberTheory.Beal.ProbeCalculus.Push
public import OAI.NumberTheory.ABC.Witt.Vec
public import OAI.NumberTheory.Beal.Profile.Definitions
public import OAI.NumberTheory.Beal.Asymptotic.Iteration
public import OAI.NumberTheory.Beal.Cut
public import OAI.NumberTheory.Beal.ProbeCalculus.Pack
public import OAI.NumberTheory.Beal.ProbeCalculus.SeriesProducts
public import OAI.NumberTheory.Beal.Profile.LogHaar
public import OAI.NumberTheory.Beal.ScaledModel
public import OAI.NumberTheory.Beal.ScaledModel.Series
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Beal.ScaledModel.Val
import OAI.NumberTheory.Beal.Profile.RasterInterpolation
import OAI.NumberTheory.Beal.Profile.ProductBinary
import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Profile.Energy

section
-- merged from OAI.NumberTheory.Beal.Profile.ProductUnary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {T : Shape} {a d : ℝ} {f : ℝ → ℝ}

def re (d : ℝ) (f : ℝ → ℝ) (r : ℝ) := f (d * r)

lemma re_line (a b s d : ℝ) :
    re d (line a b s) = line a b (s / d) := by
  funext r
  unfold re line bend
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

variable (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i))
local notation "P" => L.raster I S
local notation "Q" => L.raster I T

/-- Rescale degree `d`. -/
structure Law (I : Sector) (d : ℝ) (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i)) : Prop where
  pos : 0 < d
  pull {a b s : ℝ} (hs : 0 < s) :
    (q L I T a b s).pull (up a) φ ≤ q L I S a b (s / d)
  homogeneous {k : ℝ} (hk : 0 < k) :
    ∃ c c', Score L c k ∧ Score L c' (k / d) ∧
      ∀ᶠ i in U B, ∀ x, φ i (sc L S c' i x) = sc L T c i (φ i x)

variable {φ}
variable [Bose]

namespace Law
variable (law : Law I d φ)
include law

lemma has_line {s b : ℝ} (hs : 0 < s) {W : World L.series} {x}
    (hx : W.Has (P a (line a b (s / d))) x) :
    W.Has (Q a (line a b s)) (fun i w => φ i (x i w)) := by
  rw [raster_line hs]
  rw [raster_line (div_pos hs law.pos)] at hx
  exact (World.has_pull.mp (hx.mono (law.pull hs))).2

lemma tent_le {s b h : ℝ} (hs : 0 < s) :
    (Q a (line a b s ⊓ line a h (-s))).pull (up a) φ ≤
      P a (re d (line a b s ⊓ line a h (-s))) := by
  change _ ≤ P a (re d (line a b s) ⊓ re d (line a h (-s)))
  rw [re_line, re_line]
  obtain ⟨k, hk⟩ := exists_gt s
  obtain ⟨c, c', hc, hc', scale⟩ := law.homogeneous (hs.trans hk)
  have hk : 0 < -s + k := by linarith
  obtain ⟨e, h₁, h₂⟩ :=
    ((eventual_transfer_lines (I := I) (S := T) (a := a) (h := b) (j := h) hc hs hk).and
     (eventual_transfer_lines (I := I) (S := S) (a := a) (h := b) (j := h) (t := -s / d)
       hc' (div_pos hs law.pos) (by rw [← add_div]; exact div_pos hk law.pos))).exists
  rw [← h₁, ← h₂, ← add_div, Probe.le_iff]
  intro W x
  rw [World.has_pull, World.has_sup, World.has_sup,
    World.has_transfer, World.has_transfer, World.has_tap, World.has_tap]
  rintro ⟨⟨y, hy, hx⟩, ht⟩
  refine ⟨ht, ⟨_, law.has_line hk hy, (law.has_line hs hx).congr ?_⟩,
    ht.1.map _, ht.2.map _⟩
  filter_upwards [scale] with i hi
  funext w
  rw [map_sub, hi]

lemma lsc_le (hf : Radial a f) (hf' : LowerSemicontinuous f) :
    (Q a f).pull (up a) φ ≤ P a (re d f) := by
  rw [Probe.le_iff]
  intro W x hx
  have hf₂ : Radial a (re d f) := hf.dilate law.pos
  have ht := hx.mono (tap_le_raster hf₂)
  rw [World.has_pull]
  refine ⟨ht, World.has_of_approx (hx.typed.map _) fun ε hε => ?_⟩
  let μ := L.μShape I T 1
  let p j := W.Has (Q a j) (fun i w => φ i (x i w))
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    refine ⟨_, hj', ?_⟩
    rw [raster_defect hf hj, Asymptotic.const_le]
    exact hc
  refine approx_of_local μ hf p ?_ ?_ ?_ hε
  · unfold p; rw [raster_const, World.has_tap]
    exact ⟨hx.typed.map _, (World.has_tap.mp ht).2.map _⟩
  · intro _ _ hg hj pg pj
    unfold p; rw [← raster_sup hg hj, World.has_sup]
    exact ⟨pg, pj⟩
  · intro r hr t ha ht
    obtain ⟨_, ⟨_, _, _, hs, rfl⟩, hle, k⟩ := local_tent hf hf' hr ha ht
    exact ⟨_, radial_tent hs, (World.has_pull.mp (hx.mono
      ((law.tent_le hs).trans (raster_mono ((radial_tent hs).dilate law.pos) hf₂
         fun _ hr => hle _ (mul_pos law.pos hr))))).2, k⟩

lemma le (hf : Radial a f) :
    (Q a f).pull (up a) φ ≤ P a (re d f) := by
  rw [← Probe.defect_eq_zero]
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Probe.defect_nonneg ..)
  have hf' : Radial a (re d f) := hf.dilate law.pos
  obtain ⟨g, hg, hg', hle, hc⟩ := exists_lsc (L.μShape I S 1) hf' hε
  apply le_trans (Probe.defect_mono (P' := P a g) ?_ le_rfl)
  · rw [raster_defect hg hf', zero_add, Asymptotic.const_le]
    exact hc
  have hd := inv_pos.mpr law.pos
  have he : re d (re d⁻¹ g) = g := funext fun _ => by unfold re; rw [inv_mul_cancel_left₀ law.pos.ne']
  rw [← he]
  have hg₂ : Radial a (re d⁻¹ g) := hg.dilate hd
  refine (Probe.pull_mono φ (raster_mono hf hg₂ ?_)).trans
    (law.lsc_le hg₂ (hg'.comp (continuous_const.mul continuous_id')))
  intro r hr
  simpa only [re, mul_inv_cancel_left₀ law.pos.ne'] using hle _ (mul_pos hd hr)

lemma piece {g h : ℝ → ℝ} (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (ns : ∀ r, 0 < r → max (g r) (h r) = f r)
    (ni : ∀ r, 0 < r → min (g r) (h r) = a)
    (exact : P a (re d f) ≤ (Q a f).pull (up a) φ) :
    P a (re d g) ≤ (Q a g).pull (up a) φ := by
  have e : Q a f = Q a g ⊔ Q a h := by
    rw [raster_sup hg hh]
    exact (raster_congr (hg.sup hh) hf ns).symm
  rw [e, Probe.pull_sup] at exact
  have hg' : Radial a (re d g) := hg.dilate law.pos
  have hh' : Radial a (re d h) := hh.dilate law.pos
  have hl : P a (re d g) ≤ P a (re d f) :=
    raster_mono hg' (hf.dilate law.pos) (fun _ hr =>
      (le_max_left ..).trans_eq (ns _ (mul_pos law.pos hr)))
  have hu := (hl.trans exact).trans (sup_le_sup le_rfl (law.le hh))
  have hd : P a (re d g) ⊓ P a (re d h) = Probe.tap (up a) := by
    rw [raster_inf hg' hh', ← raster_const]
    exact raster_congr (hg'.inf hh') (.const _) (fun _ hr => ni _ (mul_pos law.pos hr))
  have he := Probe.modular (P a (re d h)) (law.le hg)
  rw [inf_comm, hd, sup_eq_left.mpr (Probe.tap_le_pull ..), inf_of_le_right hu] at he
  exact he.ge

omit law [Bose] in
lemma radial_piecewise {g : ℝ → ℝ} (hf : Radial a f) (hg : Radial a g)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    Radial a (s.piecewise f g) := by
  apply (hf.sup hg).of_le (hf.measurable.piecewise hs hg.measurable)
  · intro r hr
    exact iteInduction (fun _ => hf.le hr) (fun _ => hg.le hr)
  · intro r hr
    simp only [Set.piecewise]
    split <;> simp

lemma eq (hf : Radial a f)
    (ex : ∀ b, (q L I T a b 1).pull (up a) φ = q L I S a b (1 / d)) :
    (Q a f).pull (up a) φ = P a (re d f) := by
  classical
  let line' (b : ℚ) := line a b 1
  let s b := {r | line' b r ≤ f r}
  let g b := (s b).piecewise (line' b) (fun _ => a)
  apply le_antisymm (law.le hf)
  rw [← Probe.defect_le_zero]
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let p j := P a j ≤ (Q a f).pull (up a) φ
  have hf' : Radial a (re d f) := hf.dilate law.pos
  suffices ∃ j, Radial a j ∧ p j ∧ cost (L.μShape I S 1) (re d f) j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    apply le_trans (Probe.defect_mono le_rfl hj')
    rwa [raster_defect hf' hj, zero_add, Asymptotic.const_le]
  refine approx_of_countable _ hf' p ?_ (fun b => re d (g b)) ?_ ?_ hε
  · intro _ _ hi hj pi pj
    unfold p; rw [← raster_sup hi hj]
    exact sup_le pi pj
  · intro b
    have hl : Radial a (line' b) := radial_line one_pos
    have hs : MeasurableSet (s b) := measurableSet_le hl.measurable hf.measurable
    have hg : Radial a (g b) := radial_piecewise hl (.const _) hs
    have le : Q a (g b) ≤ Q a f := by
      refine raster_mono hg hf fun r hr => ?_
      simp only [g, Set.piecewise]
      split
      · exact ‹r ∈ s b›
      · exact hf.le hr
    have he : P a (re d (line' b)) ≤ (Q a (line' b)).pull (up a) φ := by
      unfold line'
      rw [re_line, raster_line one_pos, raster_line (one_div_pos.mpr law.pos), ex]
    refine ⟨hg.dilate law.pos, (law.piece hl hg
      (radial_piecewise (.const _) hl hs) ?_ ?_ he).trans (Probe.pull_mono _ le)⟩
    all_goals
      intro r hr
      simp only [g, Set.piecewise]
      split <;> simp [hl.le hr]
  · intro r hr t _ ht
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (add_lt_add_left ht (1 / (d * r)))
    have hx : d * r ∈ s b :=
      max_le (hf.le (mul_pos law.pos hr)) (sub_le_iff_le_add.mpr hb'.le)
    refine ⟨b, ?_⟩
    unfold re g
    rw [piecewise_eq_of_mem _ _ _ hx]
    exact (le_sub_iff_add_le.mpr hb.le).trans (le_max_right ..)

end Law

variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)

omit [Bose] in
lemma score_pow {c : B} {k : ℝ} (hc : Score L c k) (n : ℕ) :
    Score L (c ^ n) (n * k) :=
  ⟨L.O.pow_mem hc.mem _, by rw [map_pow, hc.av, ← Real.exp_nat_mul, mul_neg]⟩

omit [Bose] in
private lemma rescale (m n s : ℝ) : s / (n / m) = m * (s / n) := by
  rw [div_div_eq_mul_div, mul_comm s, mul_div_assoc]

include hm hn in
lemma unary_law (g : Shape.Unary m n S T) :
    Law (L := L) I ((n : ℝ) / m) (fun _ => g.f) where
  pos := by positivity
  pull {a b s} hs := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
      L.bose.pull_query_unary_le (I := I) (a := up a) (c := up b) g (div_pos hs hn).le
  homogeneous {k} hk := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨c, hc⟩ := exists_score L (div_pos hk hn)
    rw [rescale]
    refine ⟨c ^ n, _, ?_, score_pow hc m, ?_⟩
    · simpa only [mul_div_cancel₀ _ hn.ne'] using score_pow hc n
    · filter_upwards [L.eventually_mem_S hc.mem] with i hi x
      rw [sc, sc, L.red_pow hi, L.red_pow hi, g.f_scale]

include hm hn in
lemma raster_pull_unary_le (hf : Radial a f) (g : Shape.Unary m n S T) :
    (Q a f).pull (up a) (fun _ => g.f) ≤ P a (fun r => f ((n : ℝ) / m * r)) :=
  (unary_law hm hn g).le hf

include hm hn in
lemma raster_pull_unary (hf : Radial a f) (g : Shape.Unary m n S T) (hg : g.Reflects) :
    (Q a f).pull (up a) (fun _ => g.f) = P a (fun r => f ((n : ℝ) / m * r)) := by
  refine (unary_law hm hn g).eq hf fun b => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
    L.bose.pull_query_unary (I := I) (a := up a) (c := up b) hg (one_div_pos.mpr hn).le

lemma raster_pull_bilin_le {V : Shape} (hf : Radial a f) (g : Shape.Bilin V S T)
    (c : ∀ i, V.X (L.R i)) :
    (Q a f).pull (up a) (fun i => g.f (c i)) ≤ P a f := by
  suffices Law I 1 (fun i => g.f (c i)) by
    simpa only [show re 1 f = f by funext r; simp [re]] using this.le hf
  refine ⟨one_pos, ?_, ?_⟩
  · intro a b s hs
    rw [div_one, Probe.le_iff]
    intro W x hx
    refine World.has_pull.mpr ⟨hx.mono (tap_le_q hs.le), ?_⟩
    simpa only [zero_add] using L.bose.has_query_bilin g le_rfl hs.le (W.has_const _ c) hx
  · intro k hk
    obtain ⟨_, h⟩ := exists_score L hk
    rw [div_one]
    exact ⟨_, _, h, h, Eventually.of_forall fun _ _ => g.scale_r ..⟩

end OAI.NumberTheory.Beal.LocalModel.H
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Profile.ProductFrobenius

public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H

open Cone Profile ProbeCalculus G Filter MeasureTheory OAI.NumberTheory.ABC.Witt

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I : Sector} {a d : ℝ} {f : ℝ → ℝ} [Bose]
variable {Ω : World L.series}

omit [Bose] in
@[expose] def Low (a d : ℝ) (f : ℝ → ℝ) : Prop := ∀ r, 0 < r → r * (f r - a) ≤ d

local notation "T" => (Probe.tap (up a) : L.Screen I Shape.id)
local notation "P" => L.raster I Shape.id a f

lemma has_low (hf : Radial a f) {c} (hc : Score L c d) (he : Low a d f)
    {x} (hx : Ω.Has T x) (hd : ∀ᶠ i in U B, ∀ w, L.red i c ∣ x i w) :
    Ω.Has P x := by
  have hl : (P).pull (up a) (sc L .id c) ≤ T := by
    rw [raster_pull hf le_rfl hc]
    exact raster_le_tap (radial_bend hf le_rfl hc.nonneg)
      (fun _ hr => max_le le_rfl (sub_le_comm.mpr ((le_div_iff₀' hr).mpr (he _ hr))))
  refine (World.has_pull.mp ((hx.post_tap (fun i => Function.invFun (sc L .id c i))).mono hl)).2.congr ?_
  exact hd.mono fun _ hi => funext fun w => Function.invFun_eq ((hi w).imp fun _ h => h.symm)

lemma has_low_congr (hf : Radial a f) {c} (hc : Score L c d) (he : Low a d f)
    {x y} (hx : Ω.Has P x) (hy : Ω.Has T y)
    (hd : ∀ᶠ i in U B, ∀ w, L.red i c ∣ y i w - x i w) :
    Ω.Has P y := by
  rw [← sub_add_cancel y x]
  exact (has_low hf hc he (hy.sub (hx.mono (tap_le_raster hf))) hd).add hx

/-! ### Truncation lifts -/

variable {m n : ℕ}

local instance : Fact (Nat.Prime p) := ⟨p.prop⟩

omit [Bose] in
lemma μ_witt_succ :
    L.μShape I (W.shape p (n + 1)) 1 =
      L.μShape I (W.shape p n) 1 + L.μShape I .id (1 / ((p ^ n : ℕ) : ℝ)) := by
  rw [μShape_id]
  change Measure.sum (fun j : Fin (n + 1) => L.μ I (1 / ((p ^ j.val : ℕ) : ℝ))) =
    Measure.sum (fun j : Fin n => L.μ I (1 / ((p ^ j.val : ℕ) : ℝ))) + _
  rw [Measure.sum_fintype, Measure.sum_fintype, Fin.sum_univ_castSucc]
  rfl

lemma integral_scale (hf : Radial a f) {b : ℝ} (hb : 0 < b) :
    ∫ r, f r - a ∂L.μShape I .id b =
      ∫ r, f (b * r) - a ∂L.μShape I .id 1 := by
  rw [μShape_id, μShape_id]
  have e := L.bose.μ_mul I 1 hb
  rw [one_mul] at e
  rw [e, integral_map (by fun_prop)]
  exact (hf.measurable.sub measurable_const).aestronglyMeasurable

lemma raster_pull_final (hf : Radial a f) :
    (L.raster I (W.shape p (n + 1)) a f).pull (up a) (fun _ => W.final) =
      L.raster I .id a (fun r => f (((p : ℝ) ^ n)⁻¹ * r)) := by
  have hp : 0 < p.val := p.prop.pos
  simpa only [Nat.cast_one, Nat.cast_pow, one_div] using
    (raster_pull_unary (L := L) (I := I) (by positivity) one_pos hf (W.final_op p n)
      (W.reflects_final p n))

lemma raster_pull_trunc_le (hf : Radial a f) (h : m ≤ n) :
    (L.raster I (W.shape p m) a f).pull (up a) (fun _ => (W.trunc h).toAddMonoidHom) ≤
      L.raster I (W.shape p n) a f := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    (raster_pull_unary_le (L := L) (I := I) one_pos one_pos hf (W.trunc_op p h))

lemma raster_push_trunc_succ (hf : Radial a f) :
    (L.raster I (W.shape p (n + 1)) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      L.raster I (W.shape p n) a f := by
  apply Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final)
    (tap_le_raster hf) (raster_pull_trunc_le hf _)
  have hp : 0 < p.val := p.prop.pos
  have ht : 0 < ((p : ℝ) ^ n)⁻¹ := by positivity
  rw [raster_pull_final hf, raster_cap hf, raster_cap hf, raster_cap (hf.dilate ht), μ_witt_succ,
    integral_add_measure (integrable_base _ hf) (integrable_base _ hf),
    Nat.cast_pow, one_div, integral_scale hf ht, map_add]

lemma has_trunc_lift (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I (W.shape p m) a f) x) (h : m ≤ n) :
    ∃ y, Ω.Has (L.raster I (W.shape p n) a f) y ∧ (fun j ω => W.trunc h (y j ω)) = x := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨x, hx, rfl⟩
  | succ n h ih =>
    obtain ⟨z, hz, rfl⟩ := ih
    rw [← raster_push_trunc_succ hf,
      World.has_push (fun _ => W.trunc_surjective _)] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, hy, rfl⟩

lemma has_base_lift (n : ℕ)
    (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I .id a f) x) :
    ∃ y, Ω.Has (L.raster I (W.shape p (n + 1)) a f) y ∧ (fun j ω => W.base (y j ω)) = x := by
  have hh : Ω.Has ((L.raster I (W.shape p 1) a f).pull (up a) (fun _ => W.final)) x := by
    rw [raster_pull_final hf]
    simpa only [pow_zero, inv_one, one_mul] using hx
  obtain ⟨y, hy, e⟩ := has_trunc_lift hf (World.has_pull.mp hh).2 (Nat.succ_pos n)
  refine ⟨y, hy, ?_⟩
  funext j ω
  exact congrArg W.base (congrFun (congrFun e j) ω)

lemma has_raster_ghost (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I (W.shape p (n + 1)) a (fun r => f (((p ^ n : ℕ) : ℝ) * r))) x) :
    Ω.Has (L.raster I .id a f) (fun j ω => W.ghost (x j ω)) := by
  have hp : 0 < p.val := p.prop.pos
  have h := raster_pull_unary_le (L := L) (I := I) one_pos (by positivity) hf (W.ghost_op p n)
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp (hx.mono h)).2

omit [Bose] in
lemma score_p : Score L p.val (-Real.log (L.av p.val)) :=
  ⟨natCast_mem _ _, by rw [neg_neg, Real.exp_log L.av_p_pos]⟩

theorem has_raster_frob (hf : Radial a f) (he : Low a (-Real.log (L.av p.val)) f)
    (q : ℕ) (hq : ∃ n : ℕ, q = p.val ^ n)
    {x} (hx : Ω.Has (L.raster I .id a (fun r => f (q * r))) x) :
    Ω.Has P (fun i w => x i w ^ q) := by
  obtain ⟨n, rfl⟩ := hq
  have ht : 0 < ((p ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos p.prop.pos n
  obtain ⟨y, hy, rfl⟩ := has_base_lift n (hf.dilate ht) hx
  refine has_low_congr hf score_p he (has_raster_ghost hf hy)
    ((hx.mono (tap_le_raster (hf.dilate ht))).post_tap (fun _ x => x ^ (p ^ n : ℕ))) ?_
  simp only [red_natCast]
  exact Eventually.of_forall fun _ _ => W.ghost_dvd _

end OAI.NumberTheory.Beal.LocalModel.H
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Profile.ZoomBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

/-- Profile in physical frequencies. -/
abbrev phys (i : Z.I) (f : ℝ → ℝ) (r : ℝ) : ℝ := f (Z.b i * r)

lemma radial (hf : Radial a f) (i : Z.I) : Radial a (phys Z i f) :=
  hf.dilate (Z.b_pos i)

/-- The inner stage. -/
abbrev frame (i : Z.I) (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    (Z.lab i).Screen I S :=
  (Z.lab i).raster I S a (phys Z i f)

lemma win :
    Z.win I S a f = Probe.pack Z.u (fun i => frame Z i I S a f) :=
  Z.win_def ..

lemma view {D : Cut} :
    Z.view D S a f =
      Probe.pack Z.u (fun i => (Z.lab i).layer D S a (phys Z i f)) := by
  rw [ScaledModel.view, win, ← Probe.pack_focus _ _ _ D.le]

abbrev ν (i : Z.I) (I : Sector) (S : Shape) : Measure ℝ :=
  (Z.lab i).μShape I S (Z.b i)

variable [Bose]

lemma ae_ν (i : Z.I) {p : ℝ → Prop} (h : ∀ᵐ r ∂logHaar, p r) :
    ∀ᵐ r ∂ν Z i I S, p r :=
  Measure.ae_sum_iff.mpr fun _ => ae_mono ((Z.lab i).bose.μ_le_logHaar _ _) h

lemma map (i : Z.I) :
    Measure.map (fun r => Z.b i * r) ((Z.lab i).μShape I S 1) = ν Z i I S := by
  unfold ν μShape
  rw [Measure.map_sum (by fun_prop)]
  congr 1; ext1
  rw [←(Z.lab i).bose.μ_mul _ _ (Z.b_pos i), div_mul_eq_mul_div, one_mul]

lemma integral_phys (i : Z.I) (f : ℝ → ℝ) :
    (∫ r, phys Z i f r ∂(Z.lab i).μShape I S 1) = ∫ r, f r ∂ν Z i I S := by
  rw [← map, (mul_me (Z.b_pos i)).integral_map]

lemma defect (i : Z.I) (hf : Radial a f) (hg : Radial a g) :
    (frame Z i I S a f).defect (frame Z i I S a g) =
      Asymptotic.const _ (cost (ν Z i I S) f g) := by
  unfold frame
  rw [raster_defect (radial Z hf i) (radial Z hg i)]
  exact congrArg _ (integral_phys Z i (fun r => max (f r - g r) 0))

lemma integrable_ν (hf : Integrable f logHaar) (i : Z.I) :
    Integrable f (ν Z i I S) := by
  unfold ν μShape
  let := Fintype.ofFinite S.D
  rw [Measure.sum_fintype]
  exact integrable_finsetSum_measure.mpr fun _ _ =>
    hf.mono_measure ((Z.lab i).bose.μ_le_logHaar _ _)

lemma tendsto_ν (I : Sector) (S : Shape) (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ r, f r ∂ν Z i I S) Z.u
      (𝓝 (Nat.card S.D * I.mass * ∫ r, f r ∂logHaar)) := by
  unfold ν μShape
  let := Fintype.ofFinite S.D
  simp_rw [Measure.sum_fintype, integral_finsetSum_measure
    (fun _ _ => hf.mono_measure ((Z.lab _).bose.μ_le_logHaar _ _))]
  rw [mul_assoc, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine tendsto_finsetSum _ fun d _ => ?_
  exact Bose.tends_μ _ _ (Z.tendsto_b.atTop_div_const (by exact_mod_cast S.pos d)) hf

lemma win_const : Z.win I S a (fun _ => a) = Probe.tap (up a) := by
  rw [win]
  simp only [frame, raster_const, Probe.pack_tap]

lemma win_mono_ae (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S b g := by
  rw [win, win]
  refine Probe.pack_mono (.of_forall fun i => raster_mono_ae (radial Z hf i) (radial Z hg i) hab ?_)
  have hi := ae_ν (I := I) (S := S) Z i h
  rw [← map] at hi
  exact ae_of_ae_map (by fun_prop) hi

lemma win_sup (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊔ Z.win I S a g = Z.win I S a (fun r => max (f r) (g r)) := by
  rw [win, win, win, ← Probe.pack_sup]
  exact Probe.pack_congr (.of_forall fun i => raster_sup (radial Z hf i) (radial Z hg i))

lemma win_inf (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊓ Z.win I S a g = Z.win I S a (fun r => min (f r) (g r)) := by
  rw [win, win, win, ← Probe.pack_inf]
  exact Probe.pack_congr (.of_forall fun i => raster_inf (radial Z hf i) (radial Z hg i))

lemma win_raise (hf : Radial a f) (hab : a ≤ b) :
    Z.win I S a f ⊔ Probe.tap (up b) = Z.win I S b (fun r => max b (f r)) := by
  rw [← win_const Z, win, win, win, ← Probe.pack_sup]
  refine Probe.pack_congr (.of_forall fun i => ?_)
  unfold frame
  rw [raster_const, raster_raise (radial Z hf i) hab]

lemma win_res (hf : Radial a f) (h : J ≤ I) :
    (Z.win I S a f).res J = Z.win J S a f := by
  rw [win, win, ← Probe.pack_res _ _ h]
  exact Probe.pack_congr (.of_forall fun i => (Z.lab i).raster_laws.res (radial Z hf i) h)

lemma win_shift (hf : Radial a f) (t : ℝ) :
    (Z.win I S a f).shift (up t) = Z.win I S (a + t) (fun r => f r + t) := by
  rw [win, win, ← Probe.pack_shift]
  exact Probe.pack_congr (.of_forall fun i => (Z.lab i).raster_laws.shift (radial Z hf i) _)

lemma tap_le_win (hf : Radial a f) : Probe.tap (up a) ≤ Z.win I S a f := by
  rw [← win_const Z]
  exact win_mono_ae Z (.const _) hf le_rfl (logHaar_ae_pos.mono fun _ hr => hf.le hr)

lemma view_shift {D : Cut} (hf : Radial a f) (t : ℝ) :
    (Z.view D S a f).shift (up t) = Z.view D S (a + t) (fun r => f r + t) := by
  rw [view, view, ← Probe.pack_shift]
  exact Probe.pack_congr (.of_forall fun i => layer_shift (radial Z hf i) _)

lemma win_cap_μ (hf : Radial a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.mk Z.U (fun j => ∫ r, f r - a ∂ν Z j.1 I S) := by
  rw [← Probe.defect_tap_right (tap_le_win Z hf), ← win_const Z, win, win, Probe.defect_pack]
  simp_rw [defect Z _ hf (Radial.const _), cost_base _ hf, ← Asymptotic.mk_const]
  rw [Asymptotic.pack_mk]

lemma win_len_sub (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
    (Z.win I S a f).len - (Z.win I S a g).len =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - g r ∂logHaar) := by
  have eq : (Z.win I S a f).cap (up a) - (Z.win I S a g).cap (up a) =
      (Z.win I S a f).len - (Z.win I S a g).len := sub_sub_sub_cancel_right ..
  rw [← eq, win_cap_μ Z hf, win_cap_μ Z hg, ← Asymptotic.mk_sub, Asymptotic.mk_eq_const]
  apply ((tendsto_ν Z I S hi).comp Z.tendsto_fst).congr
  intro j
  rw [Function.comp_apply, ← integral_sub (integrable_base _ hf) (integrable_base _ hg)]
  simp

lemma win_hinge {s : ℝ} (hs : 0 < s) :
    Z.win I S a (fun r => max a (b - s / r)) =
      Probe.pack Z.u (fun i => (Z.lab i).query I S (up a) (up b) (s / Z.b i)) := by
  simp_rw [Z.win_def, ← div_div]
  exact Probe.pack_congr (.of_forall fun i => raster_line (div_pos hs (Z.b_pos i)))

end OAI.NumberTheory.Beal.ScaledModel.Zooming
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Profile.ZoomScale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

lemma phys_dilate (i : Z.I) (d : ℝ) :
    phys Z i (fun r => f (d * r)) = fun r => phys Z i f (d * r) := by
  funext
  unfold phys
  rw [mul_left_comm]

lemma pull (T : Shape) (g : ∀ j, T.X (Z.R j) →+ S.X (Z.R j)) :
    (Z.win I S a f).pull (up a) g =
      Probe.pack Z.u (fun i => (frame Z i I S a f).pull (up a) (fun j => g (i, j))) := by
  rw [win, Probe.pack_pull]

variable [Bose] {T V : Shape} {m n : ℕ}

lemma win_pull_unary_le (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) :
    (Z.win I T a f).pull (up a) (fun _ => g.f) ≤
      Z.win I S a (fun r => f ((n : ℝ) / m * r)) := by
  rw [pull, win]
  refine Probe.pack_mono (.of_forall fun i => ?_)
  unfold frame
  rw [phys_dilate]
  exact H.raster_pull_unary_le hm hn (radial Z hf i) g

lemma win_pull_unary (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) (hg : g.Reflects) :
    (Z.win I T a f).pull (up a) (fun _ => g.f) =
      Z.win I S a (fun r => f ((n : ℝ) / m * r)) := by
  rw [pull, win]
  refine Probe.pack_congr (.of_forall fun i => ?_)
  unfold frame
  rw [phys_dilate]
  exact H.raster_pull_unary hm hn (radial Z hf i) g hg

lemma win_pull_bilin_le (hf : Radial a f) (g : Shape.Bilin S T V)
    (c : ∀ j, S.X (Z.R j)) :
    (Z.win I V a f).pull (up a) (fun j => g.f (c j)) ≤ Z.win I T a f := by
  rw [pull, win]
  exact Probe.pack_mono (.of_forall fun i => H.raster_pull_bilin_le (radial Z hf i) g _)

/-- Continuity of tilt: the test function `1/r`, restricted away from zero,
is log-integrable, so we can directly use convergence of measures to
bound the defect. -/
lemma pack_bend_le (hf : Radial a f) {k l : Z.I → ℝ}
    (hk : ∀ᶠ i in Z.u, 0 ≤ k i) (hl : ∀ᶠ i in Z.u, 0 ≤ l i)
    {d : ℝ} (ht : Tendsto k Z.u (𝓝 d)) (ht' : Tendsto l Z.u (𝓝 d)) :
    Probe.pack Z.u (fun i => frame Z i I S a (bend a (k i) f)) ≤
      Probe.pack Z.u (fun i => frame Z i I S a (bend a (l i) f)) := by
  obtain ⟨m, hm, hfm⟩ := hf.lower
  let g := (Ici m).indicator (fun r => r⁻¹)
  have hg : Integrable g logHaar :=
    (integrable_indicator_iff measurableSet_Ici).mpr (logHaar_integrableOn_Ici_inv hm)
  let e := fun i => |l i - k i| * ∫ r, g r ∂ν Z i I S
  have he : Tendsto e Z.u (𝓝 0) := by
    simpa using (ht'.sub ht).abs.mul (tendsto_ν Z I S hg)
  rw [← Probe.defect_le_zero, Probe.defect_pack]
  have eq : Asymptotic.pack Z.u (LocalModel.U Z.B) (fun i => Asymptotic.const _ (e i)) = 0 := by
    rw [Asymptotic.pack_const, Asymptotic.mk_eq_const.mpr he, map_zero, map_zero]
  rw [← eq]
  apply Asymptotic.pack_mono
  filter_upwards [hk, hl] with i hk hl
  have h₁ := radial_bend hf le_rfl hk
  have h₂ := radial_bend hf le_rfl hl
  unfold e
  rw [defect Z i h₁ h₂, Asymptotic.const_le, ← integral_const_mul]
  apply integral_le _ (cost_int _ h₁ h₂) ((integrable_ν Z hg i).const_mul _)
  intro r hr
  unfold g bend
  by_cases h : r ∈ Ici m
  · rw [indicator_of_mem h, ←div_eq_mul_inv]
    have nn : 0 ≤ |l i - k i| / r := by positivity
    apply max_le ((max_sub_max_le_max ..).trans _) nn
    rw [sub_self, sub_sub_sub_cancel_left, ← sub_div]
    exact max_le nn (div_le_div_of_nonneg_right (le_abs_self _) hr.le)
  · rw [indicator_of_notMem h, mul_zero, hfm r hr (not_le.mp h),
      max_eq_left (sub_le_self _ (div_nonneg hk hr.le))]
    exact max_le (sub_nonpos.mpr (le_max_left ..)) le_rfl

lemma frame_pull (hf : Radial a f) {i : Z.I} {c : Z.B} {k : ℝ}
    (hc : Score (Z.lab i) c k)
    {x : ∀ j, Z.R (i, j)} (hx : ∀ᶠ j in LocalModel.U Z.B, (Z.lab i).red j c = x j) :
    (frame Z i I S a f).pull (up a) (fun j => S.scale (x j)) =
      frame Z i I S a (bend a (Z.b i * k) f) := by
  have he : phys Z i (bend a (Z.b i * k) f) = bend a k (phys Z i f) := by
    funext r
    unfold phys bend
    rw [mul_div_mul_left _ _ (Z.b_pos i).ne']
  unfold frame
  rw [he, ← raster_pull (radial Z hf i) le_rfl hc]
  apply probe_ext
  intro W y
  rw [World.has_pull, World.has_pull, and_congr_right_iff]
  intro _
  exact ⟨fun h => h.congr (hx.mono fun j hj => by rw [sc, hj]),
    fun h => h.congr (hx.mono fun j hj => by rw [sc, hj])⟩

lemma win_pull_scale (hf : Radial a f) {c d} (hc : Z.Val c d) :
    (Z.win I S a f).pull (up a) (fun j => S.scale (c j)) =
      Z.win I S a (fun r => max a (f r - d / r)) := by
  have hd : ∀ᶠ _ in Z.u.toFilter, 0 ≤ d := Eventually.of_forall fun _ => hc.nonneg
  obtain ⟨x, hx, hc, ht⟩ := hc
  let k := fun i => -Real.log ((Z.lab i).av (x i))
  have hk : ∀ᶠ i in Z.u, Score (Z.lab i) (x i) (k i) := by
    filter_upwards [hx] with i hi
    exact ⟨hi.1, by rw [show -k i = _ from neg_neg _, Real.exp_log ((Z.lab i).av.pos hi.2)]⟩
  have hl : ∀ᶠ i in Z.u, 0 ≤ Z.b i * k i :=
    hk.mono fun i hi => mul_nonneg (Z.b_pos i).le hi.nonneg
  rw [pull, win]
  refine Eq.trans ?_ (le_antisymm
    (pack_bend_le Z hf hl hd ht tendsto_const_nhds)
    (pack_bend_le Z hf hd hl tendsto_const_nhds ht))
  apply Probe.pack_congr
  filter_upwards [hk, Z.eventually_iff.mp hc] with i hk hi using frame_pull Z hf hk hi

end OAI.NumberTheory.Beal.ScaledModel.Zooming
end
end

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

variable {D : Cut} {h : ℝ → ℝ} {T V : Shape}
variable {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {x : ∀ j, X j → S.X (Z.R j)}

lemma read_win (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j)) :
    ((Z.win I S a f).read x : Read Z.series A) =
      Read.pack Z.u (fun i => ((frame Z i I S a f).read (fun j => x (i, j)) :
        Read _ (fun j => A (i, j)))) := by
  rw [win, Read.pack_read _ (Z.eventually_iff.mp hx)]

lemma read_view (hx : ∀ᶠ j in Z.U, (A j).Typed D.I (x j)) :
    ((Z.view D S a f).read x : Read Z.series A) =
      Read.pack Z.u (fun i => (((Z.lab i).layer D S a (phys Z i f)).read (fun j => x (i, j)) :
        Read _ (fun j => A (i, j)))) := by
  rw [view, Read.pack_read _ (Z.eventually_iff.mp hx)]

variable [Bose]

lemma interp_view {m t : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    (hx : ∀ᶠ j in Z.U, (A j).Typed D.I (x j)) :
    Read.Interp t ((Z.view D S a f).read x : Read Z.series A)
      ((Z.view D S b g).read x) ((Z.view D S m h).read x) := by
  rw [read_view Z hx, read_view Z hx, read_view Z hx]
  exact Read.interp_pack ((Z.eventually_iff.mp hx).mono fun i hi =>
    interp_layer (radial Z hf i) (radial Z hg i) (radial Z hh i)
      (fun _ hr => hle _ (mul_pos (Z.b_pos i) hr)) hi)

/-!
To transport a rule `Has input → Has output` (or binary variant),
pack a Reading inequality, then infer the rule in the zoomed world
by assigning letters with the input sector types. To assign these
letters, first translate to make freely available floor taps on the
inputs be at nonnegative temperature.
-/

variable {W : World Z.series}

lemma assign (hf : Radial a f) (ha : 0 ≤ a) {x : W.Val (fun j => S.X (Z.R j))}
    (hx : W.Has (Z.win I S a f) x) :
    W.Assigns (fun _ => Env.atom I _) x := by
  rw [World.assigns_atom, ← World.has_tap, ← up_zero]
  exact hx.mono ((Probe.tap_mono (up_le ha)).trans (tap_le_win Z hf))

section
variable {u v' : ℝ} (hf : Radial u f) (hg : Radial v' g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v') (hI : I ≤ D.I) (hJ : J ≤ D.I) (he : EnergyLe I J D.J f g h)
    (β : Shape.Bilin S T V)
include hf hg hh hu hv hI hJ he

lemma read_bilin {y : ∀ j, X j → T.X (Z.R j)}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j))
    (hy : ∀ᶠ j in Z.U, (A j).Typed J (y j))
    (hz : ∀ᶠ j in Z.U, (A j).Typed D.I (fun w => β.f (x j w) (y j w))) :
    ((Z.view D V a h).read (fun j w => β.f (x j w) (y j w)) : Read Z.series A) ≤
      (Z.win I S u f).read x ⊔ (Z.win J T v' g).read y := by
  rw [read_view Z hz, read_win Z hx, read_win Z hy, ← Read.pack_sup]
  apply Read.pack_mono
  rw [Z.eventually_iff] at hx hy hz
  filter_upwards [hx, hy, hz] with i hx hy hz
  exact H.read_product_le β (radial Z hf i) (radial Z hg i) (radial Z hh i) hu hv hI hJ
    (he.dilate (Z.b_pos i)) hx hy hz

lemma has_bilin (ha : 0 ≤ a)
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
    W.Has (Z.view D V a h) (fun j ω => β.f (x j ω) (y j ω)) := by
  let A j := (Env.atom I (S.X (Z.R j))).prod (Env.atom J (T.X (Z.R j)))
  have h₁ : ∀ᶠ j in Z.U, (A j).Typed I Prod.fst :=
    Eventually.of_forall fun _ _ _ h => h.1 le_rfl
  have h₂ : ∀ᶠ j in Z.U, (A j).Typed J Prod.snd :=
    Eventually.of_forall fun _ _ _ h => h.2 le_rfl
  have h₃ : ∀ᶠ j in Z.U, (A j).Typed D.I (fun w => β.f w.1 w.2) :=
    Eventually.of_forall fun _ _ _ h => by dsimp only; rw [h.1 hI, h.2 hJ]
  have ht : W.Assigns A (fun j ω => (x j ω, y j ω)) :=
    World.assigns_prod.mpr ⟨assign Z hf (ha.trans hu) hx, assign Z hg (ha.trans hv) hy⟩
  have hr := Read.le_iff.mp (read_bilin Z hf hg hh hu hv hI hJ he β h₁ h₂ h₃)
    W (fun j ω => (x j ω, y j ω))
  rw [World.sees_sup, World.sees_read h₁, World.sees_read h₂, World.sees_read h₃] at hr
  exact (hr ⟨⟨ht, hx⟩, ht, hy⟩).2

lemma has_view_bilin_mixed
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
    W.Has (Z.view D V a h) (fun j ω => β.f (x j ω) (y j ω)) := by
  rw [← World.has_shift (a := up (-a))] at hx hy ⊢
  rw [win_shift Z hf] at hx
  rw [win_shift Z hg] at hy
  rw [view_shift Z hh]
  exact has_bilin Z (hf.shift _) (hg.shift _) (hh.shift _)
    (by gcongr) (by gcongr) hI hJ (he.add (.const _)) β (by simp) hx hy
end

omit [Bose] in
lemma low_phys (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * Real.log v.resPrime.val) (i : Z.I) :
    ∀ r, 0 < r → r * (phys Z i f r - a) ≤ -Real.log ((Z.lab i).av v.resPrime.val) := by
  intro r hr
  apply le_of_mul_le_mul_left _ (Z.b_pos i)
  unfold phys
  rw [← mul_assoc]
  refine (he _ (mul_pos (Z.b_pos i) hr)).trans ?_
  rw [← map_natCast Z.emb, Z.av_emb, Real.log_rpow, v.abv_resPrime]
  · rw [Real.log_inv, mul_neg (Z.t i), neg_neg, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le))
    rcases lt_or_ge 0 κ with h|h
    · exact (Z.bt_eq h i).ge
    · exact h.trans (mul_pos (Z.b_pos i) (Z.t_pos i)).le
  · exact v.abv.pos (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero)

section
variable (hf : Radial a f) (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * Real.log v.resPrime.val)
    (q : ℕ) (hq : ∃ n : ℕ, q = v.resPrime.val ^ n)
include hf he hq

lemma read_frob
    {x : ∀ j, X j → Z.R j}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j)) :
    ((Z.win I .id a f).read (fun j w => x j w ^ q) : Read Z.series A) ≤
      (Z.win I .id a (fun r => f (q * r))).read x := by
  have hy : ∀ᶠ j in Z.U, (A j).Typed I (fun w => x j w ^ q) :=
    hx.mono fun _ hi => hi.post _
  rw [read_win (S := Shape.id) Z hx, read_win (S := Shape.id) Z hy]
  apply Read.pack_mono
  rw [Z.eventually_iff] at hx hy
  filter_upwards [hx, hy] with i hx hy
  unfold frame
  rw [phys_dilate, Read.le_iff]
  intro W x
  rw [World.sees_read hx, World.sees_read hy]
  rintro ⟨ha, hx⟩
  exact ⟨ha, H.has_raster_frob (radial Z hf i) (low_phys Z he i) q hq hx⟩

omit hf he [Bose] in
lemma pow_pos_real : (0 : ℝ) < q := by
  obtain ⟨n, rfl⟩ := hq
  exact_mod_cast pow_pos v.resPrime.prop.pos n

lemma has_frob (ha : 0 ≤ a)
    {x : W.Val Z.R} (hx : W.Has (Z.win I .id a (fun r => f (q * r))) x) :
    W.Has (Z.win I .id a f) (fun j ω => x j ω ^ q) := by
  have h₁ : ∀ᶠ j in Z.U, (Env.atom I (Z.R j)).Typed I id :=
    Eventually.of_forall fun _ => Env.typed_atom
  have h₂ : ∀ᶠ j in Z.U, (Env.atom I (Z.R j)).Typed I (fun w => id w ^ q) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hr := Read.le_iff.mp (read_frob Z hf he q hq h₁) W x
  rw [World.sees_read h₁, World.sees_read h₂] at hr
  exact (hr ⟨assign Z (hf.dilate (pow_pos_real q hq)) ha hx, hx⟩).2

lemma has_win_frob
    {x : W.Val Z.R} (hx : W.Has (Z.win I .id a (fun r => f (q * r))) x) :
    W.Has (Z.win I .id a f) (fun j ω => x j ω ^ q) := by
  rw [← World.has_shift (a := up (-a))] at hx ⊢
  rw [win_shift Z (hf.dilate (pow_pos_real q hq))] at hx
  rw [win_shift Z hf]
  exact has_frob Z (hf.shift _) (by simpa [sub_eq_add_neg] using he) q hq (by simp) hx

end

end OAI.NumberTheory.Beal.ScaledModel.Zooming
