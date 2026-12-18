module

public import OAI.NumberTheory.Beal.Profile.Raster
public import OAI.NumberTheory.Beal.ProbeCalculus.Partition
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Bose.Query
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.ProbeCalculus.Sector
public import OAI.NumberTheory.Beal.ProbeCalculus.Series
public import OAI.NumberTheory.Beal.Profile.LogHaar
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Transcendence.Tensor.Price

section
-- merged from OAI.NumberTheory.Beal.Profile.RasterBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h s t k : ℝ} {f g j : ℝ → ℝ}

def bend (h k : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun r => max h (f r - k / r)

def line (a b s : ℝ) : ℝ → ℝ :=
  bend a s (fun _ => b)

lemma radial_line (hs : 0 < s) : Radial a (line a b s) :=
  .hinge _ _ hs

lemma radial_bend_pos (hf : Radial a f) (hk : 0 < k) :
    Radial h (bend h k f) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine (Radial.hinge h M hk).of_le ?_ (fun _ _ => le_max_left ..)
    (fun r hr => max_le_max_left _ (sub_le_sub_right (hM r hr) _))
  unfold bend
  exact measurable_const.max (hf.measurable.sub (measurable_const.div measurable_id'))

lemma radial_bend (hf : Radial a f) (hh : a ≤ h) (hk : 0 ≤ k) :
    Radial h (bend h k f) := by
  obtain hk | rfl := hk.lt_or_eq
  · exact radial_bend_pos hf hk
  · unfold bend
    simpa only [zero_div, sub_zero] using hf.raise hh

/-- Two successive bends. -/
lemma bend_bend (hh : a ≤ h) (hk : 0 ≤ k) {r : ℝ} (hr : 0 < r) :
    bend h k (bend a s f) r = bend h (s + k) f r := by
  unfold bend
  rw [← max_sub_sub_right, ← max_assoc, max_eq_left ((sub_le_self a (div_nonneg hk hr.le)).trans hh),
    sub_sub, add_div]

lemma bend_sup (h k : ℝ) (f g : ℝ → ℝ) :
    bend h k (f ⊔ g) = bend h k f ⊔ bend h k g := by
  funext r
  simp only [bend, Pi.sup_apply, ← max_sub_sub_right]
  ac_rfl

lemma bend_shift (h k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    bend (h + t) k (fun r => f r + t) = fun r => bend h k f r + t := by
  funext r; unfold bend
  rw [add_sub_right_comm, max_add_add_right]

/-! ### Bose costs -/

class Spectrum (μ : Measure ℝ) : Prop where
  positive : ∀ᵐ r ∂μ, 0 < r
  tail (l : ℝ) : 0 < l → μ (Ici l) < ∞

variable (μ : Measure ℝ)

/-- Directed profile defect. -/
def cost (f g : ℝ → ℝ) : ℝ :=
  ∫ r, max (f r - g r) 0 ∂μ

lemma cost_nonneg : 0 ≤ cost μ f g := integral_nonneg fun _ => le_max_right ..

@[simp] lemma cost_self (f : ℝ → ℝ) : cost μ f f = 0 := by simp [cost]

lemma cost_shift (f g : ℝ → ℝ) (t : ℝ) :
    cost μ (fun r => f r + t) (fun r => g r + t) = cost μ f g := by simp [cost]

section
variable [Spectrum μ]

lemma integral_congr (h : ∀ r, 0 < r → f r = g r) : ∫ r, f r ∂μ = ∫ r, g r ∂μ :=
  integral_congr_ae (Spectrum.positive.mono h)

lemma cost_congr {F G : ℝ → ℝ}
    (h : ∀ r, 0 < r → max (f r - g r) 0 = max (F r - G r) 0) :
    cost μ f g = cost μ F G :=
  integral_congr μ h

lemma cost_of_le (h : ∀ r, 0 < r → f r ≤ g r) : cost μ f g = 0 := by
  rw [← cost_self μ g]
  exact cost_congr μ fun r hr => by rw [max_eq_right (sub_nonpos.mpr (h r hr)), sub_self, max_self]

lemma integral_le (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ r, 0 < r → f r ≤ g r) : ∫ r, f r ∂μ ≤ ∫ r, g r ∂μ :=
  integral_mono_ae hf hg (Spectrum.positive.mono h)

lemma cost_of_ge (h : ∀ r, 0 < r → g r ≤ f r) :
    cost μ f g = ∫ r, f r - g r ∂μ :=
  integral_congr μ fun r hr => max_eq_left (sub_nonneg.mpr (h r hr))

lemma cost_base (hf : Radial a f) :
    cost μ f (fun _ => a) = ∫ r, f r - a ∂μ :=
  cost_of_ge μ fun _ hr => hf.le hr

lemma integrable_base (hf : Radial a f) :
    Integrable (fun r => f r - a) μ :=
  hf.integrable Spectrum.positive Spectrum.tail

lemma cost_int_of_le (hf : Radial a f) (hg : Radial b g) (hab : a ≤ b) :
    Integrable (fun r => max (f r - g r) 0) μ := by
  apply (integrable_base μ hf).mono'
    ((hf.measurable.sub hg.measurable).max measurable_const).aestronglyMeasurable
  filter_upwards [Spectrum.positive (μ := μ)] with r hr
  change ‖max (f r - g r) 0‖ ≤ f r - a
  rw [Real.norm_of_nonneg (le_max_right ..)]
  exact max_le (sub_le_sub_left (hab.trans (hg.le hr)) _) (sub_nonneg.mpr (hf.le hr))

lemma cost_int (hf : Radial a f) (hg : Radial a g) :
    Integrable (fun r => max (f r - g r) 0) μ :=
  cost_int_of_le μ hf hg le_rfl

lemma cost_triangle (hf : Radial a f) (hg : Radial a g) (hj : Radial a j) :
    cost μ f j ≤ cost μ f g + cost μ g j := by
  rw [cost, cost, cost, ← integral_add (cost_int μ hf hg) (cost_int μ hg hj)]
  apply integral_le μ (cost_int μ hf hj) ((cost_int μ hf hg).add (cost_int μ hg hj))
  exact fun _ _ => max_le
    (le_trans (sub_add_sub_cancel _ _ _).symm.le (add_le_add (le_max_left ..) (le_max_left ..)))
    (add_nonneg (le_max_right ..) (le_max_right ..))

lemma cost_bend_le (hf : Radial a f) (hg : Radial a g) (hh : a ≤ h) (hk : 0 ≤ k) :
    cost μ (bend h k f) (bend h k g) ≤ cost μ f g := by
  apply integral_le μ (cost_int μ (radial_bend hf hh hk) (radial_bend hg hh hk)) (cost_int μ hf hg)
  intro r _
  apply max_le _ (le_max_right ..)
  unfold bend
  rw [← max_sub_sub_right]
  exact max_le
    ((sub_nonpos.mpr (le_max_left ..)).trans (le_max_right ..))
    ((sub_le_sub_left (le_max_right ..) _).trans (by rw [sub_sub_sub_cancel_right]; exact le_max_left ..))

lemma cost_mono_measure (hf : Radial a f) (hg : Radial a g) {ν : Measure ℝ} (h : ν ≤ μ) :
    cost ν f g ≤ cost μ f g :=
  integral_mono_measure h (Eventually.of_forall fun _ => le_max_right ..) (cost_int μ hf hg)

lemma cost_sup_add_inf (hf : Radial a f) (hg : Radial a g) :
    cost μ (f ⊔ g) (fun _ => a) + cost μ (f ⊓ g) (fun _ => a) =
      cost μ f (fun _ => a) + cost μ g (fun _ => a) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  have hi : Radial a (f ⊓ g) := hf.inf hg
  rw [cost_base μ hs, cost_base μ hi, cost_base μ hf, cost_base μ hg,
    ← integral_add (integrable_base μ hs) (integrable_base μ hi),
    ← integral_add (integrable_base μ hf) (integrable_base μ hg)]
  apply integral_congr
  intro r _
  rw [Pi.sup_apply, Pi.inf_apply, sub_add_sub_comm, max_add_min, ← sub_add_sub_comm]

lemma cost_eq_sub (hf : Radial a f) (hg : Radial a g) :
    cost μ f g = cost μ (f ⊔ g) (fun _ => a) - cost μ g (fun _ => a) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  rw [cost_base μ hs, cost_base μ hg,
    ← integral_sub (integrable_base μ hs) (integrable_base μ hg)]
  apply integral_congr
  intro r _
  rw [Pi.sup_apply, sub_sub_sub_cancel_right, ← max_sub_sub_right, sub_self]

end

/-! ### Shape measure -/

section
variable [Bose]

instance : Spectrum (L.μShape I S b) where
  positive := Measure.ae_sum_iff.mpr fun _ =>
    ae_mono (L.bose.μ_le_logHaar _ _) logHaar_ae_pos
  tail l hl := by
    let := Fintype.ofFinite S.D
    rw [μShape, Measure.sum_apply _ measurableSet_Ici, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => L.bose.μ_Ici_lt_top _ _ hl

lemma μ_mono (h : J ≤ I) : L.μ J b ≤ L.μ I b := by
  induction h using Sector.subsector_induction with
  | self => exact le_rfl
  | split v _ _ ih =>
    apply ih.trans
    rcases v with v | v <;> rw [L.bose.μ_split v]
    · intro s; rw [Measure.add_apply]; exact le_self_add
    · intro s; rw [Measure.add_apply]; exact le_add_self

lemma μShape_mono (h : J ≤ I) : L.μShape J S b ≤ L.μShape I S b := by
  let := Fintype.ofFinite S.D
  rw [μShape, μShape, Measure.sum_fintype, Measure.sum_fintype]
  exact Finset.sum_le_sum fun _ _ => μ_mono h

end

/-- Short for a vertical query. -/
abbrev q (L : LocalModel B p) (I : Sector) (S : Shape) (a b s : ℝ) : L.Screen I S :=
  L.query I S (up a) (up b) s

lemma up_le (hh : a ≤ h) : ∀ r ∈ I, temp r (up a) ≤ temp r (up h) := by
  intros; simpa using hh

local notation "Q" => q L I S

section
variable [Bose]

lemma tap_le_q (hs : 0 ≤ s) : Probe.tap (up a) ≤ Q a b s :=
  L.bose.tap_le_query hs

lemma q_floor (hs : 0 ≤ s) (hh : a ≤ h) :
    Q a b s ⊔ Probe.tap (up h) = Q h b s :=
  L.bose.query_floor hs (up_le hh)

lemma q_le_tap (hs : 0 ≤ s) (ha : a ≤ h) (hb : b ≤ h) :
    Q a b s ≤ Probe.tap (up h) :=
  (L.bose.query_le_taps hs).trans
    (sup_le (Probe.tap_mono (up_le ha)) (Probe.tap_mono (up_le hb)))

lemma q_eq_tap (hs : 0 ≤ s) (h : b ≤ a) :
    Q a b s = Probe.tap (up a) :=
  le_antisymm (q_le_tap hs le_rfl h) (tap_le_q hs)

lemma q_mono (hb : b ≤ h) (ht : 0 ≤ t) (hs : t ≤ s) :
    Q a b s ≤ Q a h t :=
  L.bose.query_mono ht hs (up_le hb)

lemma shift_q (hs : 0 ≤ s) (t : ℝ) :
    (Q a b s).shift (up t) = Q (a + t) (b + t) s := by
  unfold q
  rw [L.bose.shift_query hs, up_add, up_add]

lemma res_q (hs : 0 ≤ s) (h : J ≤ I) : (Q a b s).res J = q L J S a b s :=
  L.bose.res_query hs h

lemma cap_q (hs : 0 < s) :
    (Q a b s).cap (up a) =
      Asymptotic.const (U B) (cost (L.μShape I S 1) (line a b s) (fun _ => a)) := by
  let := Fintype.ofFinite S.D
  have he : cost (L.μShape I S 1) (line a b s) (fun _ => a) =
      ∫ r, max (b - a - s / r) 0 ∂L.μShape I S 1 := by
    rw [cost_base _ (radial_line hs)]
    refine integral_congr _ fun r _ => ?_
    unfold line bend
    rw [← max_sub_sub_right, sub_self, sub_right_comm, max_comm]
  unfold q
  rw [he, μShape, Measure.sum_fintype,
    integral_finsetSum_measure (fun _ _ => L.bose.integrable_hinge _ _ _ hs),
    map_sum, L.bose.cap_query S hs.le]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hw : (0 : ℝ) < S.w d := by exact_mod_cast S.pos d
  simpa only [up_sub, add_sub_cancel, div_one, div_div_eq_mul_div, mul_comm s]
    using L.bose.cap_ask I (up a) (b - a) (one_div_pos.mpr hw) hs

lemma defect_q_tap (hs : 0 < s) (hh : a ≤ h) :
    (Q a b s).defect (Probe.tap (up h)) =
      Asymptotic.const (U B) (cost (L.μShape I S 1) (line a b s) (fun _ => h)) := by
  rw [Probe.defect, q_floor hs.le hh, ← Probe.cap, cap_q hs]
  refine congrArg _ (cost_congr _ fun r _ => ?_)
  unfold line bend
  rw [← max_sub_sub_right, ← max_sub_sub_right]
  grind

end

/-! ### Pulls and scalars -/

section
variable {α : Type} {u : Ultrafilter α} {s : Series u}
  {X Y Z : α → Type}
  [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
  [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
  [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]

lemma probe_ext {P R : Probe s I X}
    (h : ∀ (W : World s) x, W.Has P x ↔ W.Has R x) : P = R :=
  le_antisymm (Probe.le_iff.mpr fun W x => (h W x).mpr) (Probe.le_iff.mpr fun W x => (h W x).mp)

lemma pull_id (P : Probe s I X) (a : Plane) :
    P.pull a (fun i => AddMonoidHom.id (X i)) = P ⊔ Probe.tap a := by
  apply probe_ext
  intro W x
  rw [World.has_pull, World.has_sup]
  exact and_comm

lemma pull_comp (P : Probe s I Z) (a : Plane) (g : ∀ i, Y i →+ Z i)
    (f : ∀ i, X i →+ Y i) (j : ∀ i, X i →+ Z i)
    (h : ∀ᶠ i in u, ∀ x, g i (f i x) = j i x) :
    (P.pull a g).pull a f = P.pull a j := by
  apply probe_ext
  intro W x
  rw [World.has_pull, World.has_pull, World.has_pull, and_congr_right_iff]
  intro hx
  rw [and_iff_right]
  · have he : ∀ᶠ i in u, (fun w => g i (f i (x i w))) = (fun w => j i (x i w)) :=
      h.mono fun _ hi => funext fun _ => hi _
    exact ⟨fun hx => hx.congr he, fun hx => hx.congr (he.mono fun _ => Eq.symm)⟩
  · rw [World.has_tap] at hx ⊢
    exact ⟨hx.1.map _, hx.2.map _⟩

end

structure Score (L : LocalModel B p) (c : B) (k : ℝ) : Prop where
  mem : c ∈ L.O
  av : L.av c = Real.exp (-k)

variable {c d : B}

lemma Score.nonneg (hc : Score L c k) : 0 ≤ k := by
  simpa [hc.av] using L.av_le_one hc.mem

lemma Score.mul (hc : Score L c k) (hd : Score L d t) : Score L (c * d) (k + t) := by
  refine ⟨L.O.mul_mem hc.mem hd.mem, ?_⟩
  rw [map_mul, hc.av, hd.av, neg_add, Real.exp_add]

lemma score_one : Score L 1 0 :=
  ⟨L.O.one_mem, by simp⟩

lemma exists_score (L : LocalModel B p) (hk : 0 < k) : ∃ c, Score L c k := by
  obtain ⟨c, hc⟩ := L.onto _ (Real.exp_pos (-k))
  exact ⟨c, L.mem_O_of_lt (by simpa [hc] using hk), hc⟩

abbrev sc (L : LocalModel B p) (S : Shape) (c : B) (i : ι B) :
    S.X (L.R i) →+ S.X (L.R i) :=
  S.scale (L.red i c)

lemma pull_one (P : L.Screen I S) (a : ℝ) :
    P.pull (up a) (sc L S 1) = P ⊔ Probe.tap (up a) := by
  rw [← pull_id]
  congr 1
  funext i
  ext x
  simp [sc]

lemma pull_sc_mul (hc : Score L c k) (hd : Score L d t) (P : L.Screen I S) (a : ℝ) :
    (P.pull (up a) (sc L S c)).pull (up a) (sc L S d) =
      P.pull (up a) (sc L S (c * d)) := by
  apply pull_comp
  filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd x
  rw [sc, sc, sc, L.red_mul hc hd, S.scale_mul_apply]

lemma pull_sc_raise (hh : a ≤ h) (P : L.Screen I S) (c : B) :
    P.pull (up h) (sc L S c) = P.pull (up a) (sc L S c) ⊔ Probe.tap (up h) :=
  Probe.pull_raise _ _ (up_le hh)

lemma pull_sc_sup_tap (hh : a ≤ h) (P : L.Screen I S) (c : B) :
    (P ⊔ Probe.tap (up a)).pull (up h) (sc L S c) = P.pull (up h) (sc L S c) := by
  rw [Probe.pull_sup, sup_eq_left]
  exact (Probe.pull_mono _ (Probe.tap_mono (up_le hh))).trans
    ((Probe.pull_tap _ _).le.trans (Probe.tap_le_pull ..))

lemma pull_q [Bose] (hc : Score L c k) (hs : 0 ≤ s) :
    (Q a b s).pull (up a) (sc L S c) = Q a b (s + k) :=
  L.bose.pull_query_scale hs hc.mem hc.av

end OAI.NumberTheory.Beal.LocalModel.G
end
end

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "Q" => q L I S
local notation "C" => Asymptotic.const (U B)
local notation "ν" => L.μShape I S 1

lemma le_const_of_tendsto {α β : Type*} {u : Ultrafilter α} {x : Asymptotic u}
    {l : Filter β} [l.NeBot] {y : β → ℝ} (hy : Tendsto y l (𝓝 a))
    (h : ∀ᶠ i in l, x ≤ Asymptotic.const u (y i)) :
    x ≤ Asymptotic.const u a := by
  apply Asymptotic.le_of_forall_le_add_const
  intro ε hε
  obtain ⟨i, hi, hy⟩ := (h.and (hy.eventually (ge_mem_nhds (lt_add_of_pos_right a hε)))).exists
  rw [← map_add]
  exact hi.trans (Asymptotic.const_le.mpr hy)

lemma tendsto_cost (μ : Measure ℝ) [Spectrum μ]
    {α : Type*} {l : Filter α} [l.IsCountablyGenerated] {j : α → ℝ → ℝ}
    (hf : Radial a f) (hj : ∀ᶠ i in l, Measurable (j i) ∧ ∀ r, 0 < r → a ≤ j i r)
    (h : ∀ r, 0 < r → Tendsto (fun i => max (f r - j i r) 0) l (𝓝 (max (f r - g r) 0))) :
    Tendsto (fun i => cost μ f (j i)) l (𝓝 (cost μ f g)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (integrable_base μ hf)
    (Spectrum.positive.mono h)
  · exact hj.mono fun i hi =>
      ((hf.measurable.sub hi.1).max measurable_const).aestronglyMeasurable
  · refine hj.mono fun i hi => Spectrum.positive.mono fun r hr => ?_
    rw [Real.norm_of_nonneg (le_max_right ..)]
    exact max_le (sub_le_sub_left (hi.2 r hr) _) (sub_nonneg.mpr (hf.le hr))

/-- Expressions built by joining or meeting vertical queries. The first
index (raw temperature) is given on the whole line in inverse-frequency
coordinates; we can use negative arguments when finding an intersection. -/
inductive Span (a : ℝ) : (ℝ → ℝ) → L.Screen I S → Prop
  | atom {b s : ℝ} (hs : 0 < s) : Span a (fun u => b - s * u) (Q a b s)
  | hi {f g : _} {P R : _} : Span a f P → Span a g R → Span a (f ⊔ g) (P ⊔ R)
  | lo {f g : _} {P R : _} : Span a f P → Span a g R → Span a (f ⊓ g) (P ⊓ R)

def clip (a : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun r => max a (f r⁻¹)

lemma clip_hi : clip a (f ⊔ g) = clip a f ⊔ clip a g := by
  funext r; simp only [Pi.sup_apply, clip]; ac_rfl

lemma clip_lo : clip a (f ⊓ g) = clip a f ⊓ clip a g :=
  funext fun _ => sup_inf_left ..

lemma clip_atom : clip a (fun u => b - s * u) = line a b s :=
  funext fun r => by rw [clip, line, bend, div_eq_mul_inv]

namespace Span

lemma radial (hf : Span a f P) : Radial h (clip h f) := by
  induction hf with
  | atom hs => rw [clip_atom]; exact radial_line hs
  | hi _ _ x y => rw [clip_hi]; exact x.sup y
  | lo _ _ x y => rw [clip_lo]; exact x.inf y

lemma anti (hf : Span a f P) : Antitone f := by
  induction hf with
  | atom hs => exact fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left h hs.le) _
  | hi _ _ x y => exact x.max y
  | lo _ _ x y => exact x.min y

lemma cross (hf : Span a f P) (h : ℝ) : ∃ u, f u = h := by
  induction hf with
  | @atom b s hs =>
    exact ⟨(b - h) / s, by dsimp only;  rw [mul_div_cancel₀ (b - h) hs.ne', sub_sub_cancel]⟩
  | hi hf hg x y =>
    obtain ⟨x, rfl⟩ := x
    obtain ⟨y, hy⟩ := y
    rcases le_total y x with h | h
    · exact ⟨x, max_eq_left ((hg.anti h).trans_eq hy)⟩
    · exact ⟨y, (max_eq_right ((hf.anti h).trans_eq hy.symm)).trans hy⟩
  | lo hf hg x y =>
    obtain ⟨x, rfl⟩ := x
    obtain ⟨y, hy⟩ := y
    rcases le_total x y with h | h
    · exact ⟨x, min_eq_left (hy.ge.trans (hg.anti h))⟩
    · exact ⟨y, (min_eq_right (hy.le.trans (hf.anti h))).trans hy⟩

lemma lipschitz (hf : Span a f P) : ∀ᶠ s in atTop, Monotone (fun u => f u + s * u) := by
  induction hf with
  | @atom b t _ =>
    filter_upwards [eventually_ge_atTop t] with s hs x y h
    dsimp only
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
  | hi _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa only [Pi.sup_apply, ← max_add_add_right] using x.max y
  | lo _ _ x y =>
    filter_upwards [x, y] with s x y
    simpa only [Pi.inf_apply, ← min_add_add_right] using x.min y

variable [Bose]

lemma tap_le (hf : Span a f P) : Probe.tap (up a) ≤ P := by
  induction hf with
  | atom hs => exact tap_le_q hs.le
  | hi _ _ x _ => exact x.trans le_sup_left
  | lo _ _ x y => exact le_inf x y

lemma res (hf : Span a f P) (h : J ≤ I) : Span a f (P.res J) := by
  induction hf with
  | atom hs => rw [res_q hs.le h]; exact atom hs
  | hi _ _ x y => rw [Probe.res_sup _ _ h]; exact hi x y
  | lo _ _ x y => rw [Probe.res_inf _ _ h]; exact lo x y

omit [Bose] in
lemma adjust (hf : Span a f P) (h : ∀ r, f r = g r) : Span a g P :=
  funext h ▸ hf

lemma shift (hf : Span a f P) (t : ℝ) :
    Span (a + t) (fun u => f u + t) (P.shift (up t)) := by
  induction hf with
  | atom hs =>
    rw [shift_q hs.le]
    exact (atom hs).adjust fun u => add_sub_right_comm ..
  | hi _ _ x y =>
    rw [Probe.shift_sup]
    exact (hi x y).adjust fun _ => max_add_add_right ..
  | lo _ _ x y =>
    rw [Probe.shift_inf]
    exact (lo x y).adjust fun _ => min_add_add_right ..

lemma majorant (hf : Span a f P) (hh : a ≤ h) {u : ℝ} (hu : f u ≤ h) :
    ∀ᶠ s in atTop, P ≤ Q h (h + s * u) s := by
  induction hf with
  | hi _ _ x y =>
    obtain ⟨x', y'⟩ := max_le_iff.mp hu
    filter_upwards [x x', y y'] with s x y using sup_le x y
  | lo _ _ x y =>
    rcases min_le_iff.mp hu with h | h
    · exact (x h).mono fun _ x => inf_le_left.trans x
    · exact (y h).mono fun _ y => inf_le_right.trans y
  | @atom b t ht =>
    filter_upwards [eventually_ge_atTop t] with s hts
    have hs := ht.trans_le hts
    have hfrac : t / s ∈ Icc (0 : ℝ) 1 := ⟨(div_pos ht hs).le, (div_le_one hs).mpr hts⟩
    calc
      _ ≤ Q h b t := le_sup_left.trans_eq (q_floor ht.le hh)
      _ ≤ Q h (h + t * u) t := q_mono (sub_le_iff_le_add.mp hu) ht.le le_rfl
      _ ≤ Q h h 0 ⊔ Q h (h + s * u) s := by
        have he : (1 - t / s) * h + t / s * (h + s * u) = h + t * u := by
          rw [mul_add, ← mul_assoc _ s u, div_mul_cancel₀ _ hs.ne']
          ring
        have H := L.bose.query_interp (I := I) (S := S) (a := up h)
          (c := up h) (d := up (h + s * u)) le_rfl hs.le hfrac
        rw [← up_mul, ← up_mul, ← up_add, he, mul_zero, zero_add, div_mul_cancel₀ _ hs.ne'] at H
        exact H
      _ ≤ _ := by rw [q_eq_tap le_rfl le_rfl]; exact sup_le (tap_le_q hs.le) le_rfl

lemma le_tap (hf : Span a f P) (hh : a ≤ h) (hu : f 0 ≤ h) :
    P ≤ Probe.tap (up h) := by
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop 0).and (hf.majorant hh hu)).exists
  rwa [mul_zero, add_zero, q_eq_tap hs le_rfl] at hs'

omit [Bose] in
lemma layer_mono {X Y : L.Screen I S} (h : P ≤ R) (hxy : X ≤ Y) :
    P.defect X - P.defect Y ≤ R.defect X - R.defect Y := by
  have e : ∀ Z, R.defect (P ⊔ Z) = R.defect Z - P.defect Z := by
    intro Z; unfold Probe.defect
    rw [← sup_assoc, sup_eq_left.mpr h, sub_sub_sub_cancel_right]
  have he : R.defect (P ⊔ Y) ≤ R.defect (P ⊔ X) :=
    Probe.defect_mono le_rfl (sup_le_sup_left hxy _)
  rw [e, e] at he
  linear_combination (norm := abel_nf) he
  exact le_rfl

omit [Bose] in
lemma layer_pt {u r δ : ℝ} (hf : Antitone f) (hu : f u = h) (hs : 0 ≤ s) (hd : 0 ≤ δ) :
    max (line h (h + s * u) s r - h) 0 - max (line h (h + s * u) s r - (h + δ)) 0 ≤
      max (clip b f r - (h - δ)) 0 - max (clip b f r - h) 0 := by
  rcases le_total r⁻¹ u with hl | hr
  · have : h ≤ clip b f r := (hu.ge.trans (hf hl)).trans (le_max_right ..)
    grind
  · have : line h (h + s * u) s r = h :=
      max_eq_left (by rw [div_eq_mul_inv, sub_le_iff_le_add]
                      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hs))
    grind

/-- The upper estimate on capacity. At mesh `δ`, we lag the floor in
the comparison integral by `δ`; then the bound follows layer by layer
without Riemann sums. -/
lemma lag (hf : Span a f P) {δ : ℝ} (hd : 0 < δ) (hb : b ≤ a - δ) (hh : a ≤ h) :
    P.defect (Probe.tap (up h)) ≤ C (cost ν (clip b f) (fun _ => h - δ)) := by
  obtain ⟨n, hn⟩ := Archimedean.arch (f 0 - h) hd
  induction n generalizing h with
  | zero =>
    rw [zero_smul, sub_nonpos] at hn
    rw [Probe.defect_eq_zero.mpr (hf.le_tap hh hn)]
    exact Asymptotic.const_nonneg.mpr (cost_nonneg ν)
  | succ n ih =>
    have hh' : h ≤ h + δ := le_add_of_nonneg_right hd.le
    specialize ih (hh.trans hh') (by rw [← sub_sub, sub_le_iff_le_add, ← succ_nsmul]; exact hn)
    rw [add_sub_cancel_right] at ih
    apply sub_le_sub_iff_right _ |>.mp
    apply le_trans _ (sub_le_sub_left ih _)
    obtain ⟨u, hu⟩ := hf.cross h
    obtain ⟨s, hs, hq⟩ := ((eventually_gt_atTop 0).and (hf.majorant hh hu.le)).exists
    apply (layer_mono hq (Probe.tap_mono (up_le hh'))).trans
    rw [defect_q_tap hs le_rfl, defect_q_tap hs hh', ← map_sub, ← map_sub, Asymptotic.const_le]
    have hb' : b ≤ h - δ := hb.trans (sub_le_sub_right hh _)
    have hr : Radial h (line h (h + s * u) s) := radial_line hs
    have h₁ := cost_int ν hr (.const _)
    have h₂ := cost_int_of_le ν hr (.const _) hh'
    have h₃ := cost_int_of_le ν hf.radial (.const _) hb'
    have h₄ := cost_int_of_le ν hf.radial (.const _) (hb'.trans (sub_le_self _ hd.le))
    unfold cost
    rw [← integral_sub h₁ h₂, ← integral_sub h₃ h₄]
    exact integral_le ν (h₁.sub h₂) (h₃.sub h₄) fun _ _ => layer_pt hf.anti hu hs.le hd.le

lemma cap_le (hf : Span a f P) :
    P.cap (up a) ≤ C (cost ν (clip a f) (fun _ => a)) := by
  obtain ⟨b, hb⟩ := exists_lt a
  have he : cost ν (clip a f) (fun _ => a) = cost ν (clip b f) (fun _ => a) := by
    refine cost_congr _ fun _ _ => ?_
    unfold clip
    grind
  rw [he, ← Probe.defect_tap_right hf.tap_le]
  have hl : Tendsto (fun δ => a - δ) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (@tendsto_id ℝ (𝓝 0)).const_sub a
  have hb' := hl.eventually (le_mem_nhds hb)
  refine le_const_of_tendsto (tendsto_cost _ hf.radial
    (hb'.mono fun δ hd => ⟨measurable_const, fun _ _ => hd⟩)
    (fun _ _ => (hl.const_sub _).max tendsto_const_nhds)) ?_
    (y := fun δ => cost ν (clip b f) (fun _ => a - δ))
  exact (hb'.and self_mem_nhdsWithin).mono fun _ hd => hf.lag hd.2 hd.1 le_rfl

private lemma cap_step (hf : Span a f P) (hg : Span a g R)
    (hp : P.cap (up a) = C (cost ν (clip a f) (fun _ => a)))
    (hr : R.cap (up a) = C (cost ν (clip a g) (fun _ => a))) :
    (P ⊔ R).cap (up a) = C (cost ν (clip a (f ⊔ g)) (fun _ => a)) ∧
    (P ⊓ R).cap (up a) = C (cost ν (clip a (f ⊓ g)) (fun _ => a)) := by
  apply (add_eq_add_iff_eq_and_eq (hi hf hg).cap_le (lo hf hg).cap_le).mp
  rw [← map_add, clip_hi, clip_lo, cost_sup_add_inf _ hf.radial hg.radial, map_add, ← hp, ← hr]
  unfold Probe.cap
  rw [sub_add_sub_comm, Probe.len_sup_add_len_inf, ← sub_add_sub_comm]

lemma cap (hf : Span a f P) :
    P.cap (up a) = C (cost ν (clip a f) (fun _ => a)) := by
  induction hf with
  | atom hs => rw [clip_atom]; exact cap_q hs
  | hi hf hg x y => exact (cap_step hf hg x y).1
  | lo hf hg x y => exact (cap_step hf hg x y).2

lemma defect (hf : Span a f P) (hg : Span a g R) :
    P.defect R = C (cost ν (clip a f) (clip a g)) := by
  rw [cost_eq_sub ν hf.radial hg.radial, map_sub, ← clip_hi, ← (hi hf hg).cap, ← hg.cap]
  unfold Probe.defect Probe.cap
  rw [sub_sub_sub_cancel_right]

lemma pull_le (hf : Span a f P) (hh : a ≤ h) (hc : Score L c k) :
    ∃ R, Span h (fun u => f u - k * u) R ∧ P.pull (up h) (sc L S c) ≤ R := by
  induction hf with
  | atom hs =>
    rw [pull_sc_raise hh, pull_q hc hs.le, q_floor (add_nonneg hs.le hc.nonneg) hh]
    exact ⟨_, (atom (add_pos_of_pos_of_nonneg hs hc.nonneg)).adjust
      (fun u => by dsimp only; rw [add_mul, sub_sub]), le_rfl⟩
  | hi _ _ x y =>
    obtain ⟨_, hx, hx'⟩ := x
    obtain ⟨_, hy, hy'⟩ := y
    rw [Probe.pull_sup]
    exact ⟨_, (hi hx hy).adjust (fun _ => max_sub_sub_right ..), sup_le_sup hx' hy'⟩
  | lo _ _ x y =>
    obtain ⟨_, hx, hx'⟩ := x
    obtain ⟨_, hy, hy'⟩ := y
    exact ⟨_, (lo hx hy).adjust (fun _ => min_sub_sub_right ..), le_inf
      ((Probe.pull_mono _ inf_le_left).trans hx') ((Probe.pull_mono _ inf_le_right).trans hy')⟩

omit [Bose] in
/-- Comparing with a steep line through a crossing point.
At frequencies at or to the left of the crossing (in
inverse-frequency coordinates), both curves lie above the floor
after the bend, and the line dominates; to the right both lie below,
with ordering reversed. -/
lemma through {x r : ℝ}
    (hh : a ≤ h) (hk : 0 ≤ k) (ha : Antitone (fun u => f u - k * u))
    (hx : f x - k * x = h) (hs : Monotone (fun u => f u + s * u))
    (hb : b = f x + s * x) (hr : 0 < r) :
    max (clip a (fun u => b - s * u) r - clip a f r) 0 =
      (clip h (fun u => b - (s + k) * u) r - h) - (clip h (fun u => f u - k * u) r - h) := by
  simp only [clip]
  rw [add_mul, ← sub_sub, sub_sub_sub_cancel_right]
  rcases le_total r⁻¹ x with hl | hl
  · have h₁ : h ≤ f r⁻¹ - k * r⁻¹ := hx.ge.trans (ha hl)
    have h₂ : f r⁻¹ ≤ b - s * r⁻¹ := le_sub_iff_add_le.mpr ((hs hl).trans_eq hb.symm)
    have h₃ : a ≤ f r⁻¹ :=
      hh.trans (h₁.trans (sub_le_self _ (mul_nonneg hk (inv_nonneg.mpr hr.le))))
    rw [max_eq_right h₃, max_eq_right (h₃.trans h₂), max_eq_right h₁,
      max_eq_right (h₁.trans (sub_le_sub_right h₂ _)),
      sub_sub_sub_cancel_right, max_eq_left (sub_nonneg.mpr h₂)]
  · have h₁ : f r⁻¹ - k * r⁻¹ ≤ h := (ha hl).trans_eq hx
    have h₂ : b - s * r⁻¹ ≤ f r⁻¹ := sub_le_iff_le_add.mpr (hb.le.trans (hs hl))
    rw [max_eq_left h₁, max_eq_left ((sub_le_sub_right h₂ _).trans h₁), sub_self,
      max_eq_right (sub_nonpos.mpr (max_le_max_left _ h₂))]

lemma pull (hf : Span a f P) (hh : a ≤ h) (hc : Score L c k) :
    Span h (fun u => f u - k * u) (P.pull (up h) (sc L S c)) := by
  obtain ⟨R, hg, hl⟩ := hf.pull_le hh hc
  suffices R.len ≤ (P.pull (up h) (sc L S c)).len by
    rwa [Probe.eq_of_len_le hl this]
  obtain ⟨x, hx⟩ := hg.cross h
  obtain ⟨s, hpos, hs⟩ := ((eventually_gt_atTop 0).and hf.lipschitz).exists
  let b := f x + s * x
  have hk := add_pos_of_pos_of_nonneg hpos hc.nonneg
  have hq : Span a (fun u => b - s * u) (Q a b s) := atom hpos
  have hq' : Span h (fun u => b - (s + k) * u) (Q h b (s + k)) := atom hk
  apply (sub_le_sub_iff_left (Q h b (s + k)).len).mp
  apply (Probe.len_sub_le_defect ..).trans
  have he : (Q a b s).pull (up h) (sc L S c) = Q h b (s + k) := by
    rw [pull_sc_raise hh, pull_q hc hpos.le, q_floor hk.le hh]
  rw [← he]
  apply (Probe.defect_pull_le ..).trans_eq
  rw [he, hq.defect hf,
    show (Q h b (s + k)).len - R.len = (Q h b (s + k)).cap (up h) - R.cap (up h) from
      (sub_sub_sub_cancel_right ..).symm,
    hq'.cap, hg.cap, ← map_sub,
    cost_base _ (hq'.radial (h := h)), cost_base _ (hg.radial (h := h)),
    ← integral_sub (integrable_base ν (hq'.radial (h := h))) (integrable_base ν (hg.radial (h := h)))]
  exact congrArg _ <| integral_congr _ fun _ => through hh hc.nonneg hg.anti hx hs rfl

end Span

/-- Clipped representation by a lattice expression. -/
def Rep (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop :=
  ∃ e, Span a e P ∧ ∀ r, 0 < r → clip a e r = f r

namespace Rep

lemma congr (hf : Rep a f P) (h : ∀ r, 0 < r → f r = g r) : Rep a g P := by
  obtain ⟨e, he, he'⟩ := hf
  exact ⟨e, he, fun r hr => (he' r hr).trans (h r hr)⟩

lemma atom (hs : 0 < s) : Rep a (line a b s) (Q a b s) :=
  ⟨_, .atom hs, fun _ _ => congrFun clip_atom _⟩

lemma sup (hf : Rep a f P) (hg : Rep a g R) :
    Rep a (f ⊔ g) (P ⊔ R) := by
  obtain ⟨_, he, he'⟩ := hf
  obtain ⟨_, hj, hj'⟩ := hg
  exact ⟨_, .hi he hj, fun r hr => by rw [clip_hi, Pi.sup_apply, Pi.sup_apply, he' r hr, hj' r hr]⟩

lemma inf (hf : Rep a f P) (hg : Rep a g R) :
    Rep a (f ⊓ g) (P ⊓ R) := by
  obtain ⟨_, he, he'⟩ := hf
  obtain ⟨_, hj, hj'⟩ := hg
  exact ⟨_, .lo he hj, fun r hr => by rw [clip_lo, Pi.inf_apply, Pi.inf_apply, he' r hr, hj' r hr]⟩

variable [Bose]

lemma defect (hf : Rep a f P) (hg : Rep a g R) :
    P.defect R = C (cost ν f g) := by
  obtain ⟨_, he, he'⟩ := hf
  obtain ⟨_, hj, hj'⟩ := hg
  rw [he.defect hj]
  exact congrArg _ <| cost_congr _ fun r hr => by rw [he' r hr, hj' r hr]

lemma le (hf : Rep a f P) (hg : Rep a g R) (h : ∀ r, 0 < r → f r ≤ g r) :
    P ≤ R := by
  rw [← Probe.defect_eq_zero, hf.defect hg, cost_of_le _ h, map_zero]

lemma res (hf : Rep a f P) (h : J ≤ I) : Rep a f (P.res J) := by
  obtain ⟨_, he, he'⟩ := hf
  exact ⟨_, he.res h, he'⟩

lemma shift (hf : Rep a f P) (t : ℝ) :
    Rep (a + t) (fun r => f r + t) (P.shift (up t)) := by
  obtain ⟨_, he, he'⟩ := hf
  exact ⟨_, he.shift t, fun r hr => by dsimp only; rw [← he' r hr]; exact max_add_add_right ..⟩

lemma pull (hf : Rep a f P) (hh : a ≤ h) (hc : Score L c k) :
    Rep h (bend h k f) (P.pull (up h) (sc L S c)) := by
  obtain ⟨_, he, he'⟩ := hf
  refine ⟨_, he.pull hh hc, fun r hr => ?_⟩
  rw [bend, ← he' r hr, clip, clip, ← max_sub_sub_right, ← max_assoc,
    max_eq_left ((sub_le_self _ (div_nonneg hc.nonneg hr.le)).trans hh), div_eq_mul_inv]

lemma raise (hf : Rep a f P) (hh : a ≤ h) :
    Rep h (fun r => max h (f r)) (P ⊔ Probe.tap (up h)) := by
  rw [← pull_one]
  exact (hf.pull hh score_one).congr (by intros; simp [bend])

end Rep
end OAI.NumberTheory.Beal.LocalModel.G
