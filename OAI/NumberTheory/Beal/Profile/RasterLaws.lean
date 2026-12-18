module

public import OAI.NumberTheory.Beal.Profile.RasterExpression
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Bose.Query
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Profile.Raster
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Cone.PriceModel
public import OAI.NumberTheory.Beal.Cut

section
-- merged from OAI.NumberTheory.Beal.Profile.RasterInverse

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

lemma bend_line :
    bend b k (line a h s) = line b a k ⊔ line b h (s + k) := by
  funext r
  rw [Pi.sup_apply]
  dsimp only [line, bend]
  rw [← max_sub_sub_right, sub_sub, add_div]
  ac_rfl

lemma eventual_cost_bend (μ : Measure ℝ) [Spectrum μ]
    (hf : Radial a f) (hg : Radial a g) (hk : 0 ≤ k) :
    ∀ᶠ b in atBot, cost μ (bend b k f) (bend b k g) = cost μ f g := by
  obtain ⟨l, hl, he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  filter_upwards [eventually_le_atBot (a - k / l)] with b hb
  refine cost_congr _ fun r hr => ?_
  dsimp only [bend]
  rcases lt_or_ge r l with h | h
  · obtain ⟨hf', hg'⟩ := he ⟨hr, h⟩
    rw [hf', hg', sub_self, sub_self]
  · have hd : k / r ≤ k / l := div_le_div_of_nonneg_left hk hl h
    rw [max_eq_right (hb.trans (sub_le_sub (hf.le hr) hd)),
      max_eq_right (hb.trans (sub_le_sub (hg.le hr) hd)), sub_sub_sub_cancel_right]

/-- Any radial profile fits under a line of any given slope. -/
lemma exists_majorant (hf : Radial a f) (hs : 0 ≤ s) :
    ∃ h, ∀ r, 0 < r → f r ≤ line a h s r := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨l, hl, he⟩ := hf.lower
  refine ⟨M + s / l, fun r hr => ?_⟩
  rcases lt_or_ge r l with h | h
  · rw [he r hr h]
    exact le_max_left ..
  · exact le_max_of_le_right <| le_sub_iff_add_le.mpr
      (add_le_add (hM r hr) (div_le_div_of_nonneg_left hs hl h))

/-- Test representing profile `f` by probe `P`. The parameters are the
bounding line, the scalar and its score, and the auxiliary floor. -/
def Test (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S)
    (h s : ℝ) (c : B) (k b : ℝ) : Prop :=
  ∃ X,
    Q b a 0 ≤ X ∧
    X ≤ Q b a 0 ⊔ Q b h s ∧
    X ⊔ Probe.tap (up a) = P ∧
    Rep b (bend b k f) (X.pull (up b) (sc L S c))

/-- The inverse certificate says that for some parameters the test
passes at all sufficiently low auxiliary floors. -/
structure Cert (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop where
  radial : Radial a f
  test : ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧
    ∀ᶠ b in atBot, Test a f P h s c k b

variable [Bose]

/-- At the low floor, the zero-score query has the same effect
on the interval length as the tap at `a`. Approximate the former
from below by small positive scores. -/
lemma gap (hb : b ≤ a) (hs : 0 < s) :
    (Q b a 0 ⊔ Q b h s).len - (Q b a 0).len = (Q a h s).cap (up a) := by
  rw [sup_comm, ← Probe.defect, ← q_floor hs.le hb, Probe.cap, ← Probe.defect]
  apply le_antisymm _ (Probe.defect_mono le_rfl (q_le_tap le_rfl hb le_rfl))
  rw [defect_q_tap hs hb]
  have ht : Tendsto (fun t => cost ν (line b h s) (line b a t)) (𝓝[>] (0 : ℝ))
      (𝓝 (cost ν (line b h s) (fun _ => a))) := by
    apply tendsto_cost _ (radial_line hs)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ⟨(radial_line ht).measurable, fun _ _ => le_max_left ..⟩
    · intro r _
      apply Tendsto.max _ tendsto_const_nhds
      apply Tendsto.const_sub
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa [line, bend, hb] using
        tendsto_const_nhds (x := b) |>.max (((@tendsto_id ℝ (𝓝 0)).div_const r).const_sub a)
  apply le_const_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  exact le_trans (Probe.defect_mono le_rfl (q_mono le_rfl le_rfl ht.le))
    ((Rep.atom hs).defect (Rep.atom ht)).le

/-! ### The two intervals -/

lemma gap_raise (hb : b ≤ a) (hs : 0 < s) :
    ((Q b a 0 ⊔ Q b h s).pull (up a) (sc L S 1)).len -
      ((Q b a 0).pull (up a) (sc L S 1)).len =
    (Q b a 0 ⊔ Q b h s).len - (Q b a 0).len := by
  rw [gap hb hs, Probe.pull_sup, pull_one, pull_one, q_floor le_rfl hb, q_floor hs.le hb,
    q_eq_tap le_rfl le_rfl, sup_eq_right.mpr (tap_le_q hs.le), Probe.cap]

lemma lower_pull (hc : Score L c k) (hk : 0 < k) :
    Rep b (bend b k (fun _ => a)) ((Q b a 0).pull (up b) (sc L S c)) := by
  rw [pull_q hc le_rfl, zero_add]
  exact .atom hk

lemma upper_pull (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    Rep b (bend b k (line a h s)) ((Q b a 0 ⊔ Q b h s).pull (up b) (sc L S c)) := by
  rw [Probe.pull_sup, pull_q hc hs.le, bend_line]
  exact (lower_pull hc hk).sup (.atom (add_pos hs hk))

lemma eventual_gap_pull (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    ∀ᶠ b in atBot,
    ((Q b a 0 ⊔ Q b h s).pull (up b) (sc L S c)).len -
      ((Q b a 0).pull (up b) (sc L S c)).len =
    (Q b a 0 ⊔ Q b h s).len - (Q b a 0).len := by
  filter_upwards [eventually_le_atBot a,
    eventual_cost_bend ν (radial_line (a := a) (b := h) hs) (.const _) hk.le] with b hb he
  rw [← Probe.defect_of_ge (Probe.pull_mono _ le_sup_left),
    (upper_pull hs hc hk).defect (lower_pull hc hk), he, gap hb hs, cap_q hs]

/-- Compare tests with the same parameters by exactness on both intervals. -/
lemma eventual_test_defect (hf : Radial a f) (hg : Radial a g)
    (hs : 0 < s) (hc : Score L c k) (hk : 0 < k) :
    ∀ᶠ b in atBot, ∀ {P R : L.Screen I S},
      Test a f P h s c k b → Test a g R h s c k b → P.defect R = C (cost ν f g) := by
  filter_upwards [eventually_le_atBot a,
    eventual_gap_pull (I := I) (S := S) (a := a) (h := h) hs hc hk,
    eventual_cost_bend ν hf hg hk.le] with b hb he he'
  rintro P R ⟨X, xl, xu, rfl, xp⟩ ⟨Y, yl, yu, rfl, yp⟩
  rw [← pull_one, ← pull_one, Probe.defect_pull_interval _ _ _ (gap_raise hb hs) xl xu yl yu,
    ← Probe.defect_pull_interval _ _ _ he xl xu yl yu, xp.defect yp, he']

lemma Test.expand (hf : Test a f P h s c k b) (hc : Score L c k)
    {d : B} {j t h' : ℝ} (hd : Score L d j) (hh : h ≤ h') (ht : 0 < t) (hs : t ≤ s) :
    Test a f P h' t (c * d) (k + j) b := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X, xl, xu.trans (sup_le_sup le_rfl (q_mono hh ht.le hs)), xa, ?_⟩
  rw [← pull_sc_mul hc hd]
  exact (xp.pull le_rfl hd).congr fun _ => bend_bend le_rfl hd.nonneg

lemma Cert.common (hf : Cert a f P) (hg : Cert a g R) :
    ∃ h s c k, 0 < s ∧ Score L c k ∧ 0 < k ∧
      ∀ᶠ b in atBot, Test a f P h s c k b ∧ Test a g R h s c k b := by
  obtain ⟨h, s, c, k, hs, hc, hk, hf⟩ := hf.test
  obtain ⟨h', t, d, j, ht, hd, hj, hg⟩ := hg.test
  refine ⟨max h h', _, _, _, lt_min hs ht, hc.mul hd, add_pos hk hj, ?_⟩
  filter_upwards [hf, hg] with b hf hg
  refine ⟨hf.expand hc hd (le_max_left ..) (lt_min hs ht) (min_le_left ..), ?_⟩
  rw [mul_comm, add_comm]
  exact hg.expand hd hc (le_max_right ..) (lt_min hs ht) (min_le_right ..)

lemma Cert.defect (hf : Cert a f P) (hg : Cert a g R) :
    P.defect R = C (cost ν f g) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.common hg
  obtain ⟨b, ⟨hx, hy⟩, hd⟩ := (he.and
    (eventual_test_defect (h := h) (I := I) (S := S) hf.radial hg.radial hs hc hk)).exists
  exact hd hx hy

lemma Cert.sup (hf : Cert a f P) (hg : Cert a g R) : Cert a (f ⊔ g) (P ⊔ R) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.common hg
  refine ⟨hf.radial.sup hg.radial, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he]
  rintro b ⟨⟨X, xl, xu, xa, xp⟩, ⟨Y, _, yu, ya, yp⟩⟩
  refine ⟨X ⊔ Y, xl.trans le_sup_left, sup_le xu yu, ?_, ?_⟩
  · rw [← xa, ← ya]
    ac_rfl
  · rw [Probe.pull_sup, bend_sup]
    exact xp.sup yp

/-! ### Producing certificates by inverting pull -/

lemma exists_test (hf : Radial a f) (hh : ∀ r, 0 < r → f r ≤ line a h s r)
    (hs : 0 < s) (hc : Score L c k) (hk : 0 < k)
    (hrep : ∃ Y : L.Screen I S, Rep b (bend b k f) Y) :
    ∃ P : L.Screen I S, Test a f P h s c k b := by
  obtain ⟨Y, hy⟩ := hrep
  obtain ⟨X, xl, xu, xp⟩ := Probe.exists_pull_interval (sc L S c)
    (Q b a 0) (Q b a 0 ⊔ Q b h s) le_sup_left
    ((lower_pull hc hk).le hy (fun _ hr =>
      max_le_max_left _ (sub_le_sub_right (hf.le hr) _)))
    (hy.le (upper_pull hs hc hk) (fun r hr =>
      max_le_max_left _ (sub_le_sub_right (hh r hr) _)))
  exact ⟨_, X, xl, xu, rfl, xp.symm ▸ hy⟩

lemma Test.raise (hf : Test a f P h s c k b) (hs : 0 < s)
    {b' : ℝ} (hb : b ≤ b') (ha : b' ≤ a) :
    Test a f P h s c k b' := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X ⊔ Probe.tap (up b'), ?_, ?_, ?_, ?_⟩
  · rw [← q_floor le_rfl hb]
    exact sup_le_sup xl le_rfl
  · rw [← q_floor le_rfl hb, ← q_floor hs.le hb]
    exact sup_le
      (xu.trans (sup_le_sup le_sup_left le_sup_left))
      (le_sup_right.trans le_sup_right)
  · rw [sup_assoc, sup_eq_right.mpr (Probe.tap_mono (up_le ha)), xa]
  · rw [pull_sc_sup_tap le_rfl, pull_sc_raise hb]
    refine (xp.raise hb).congr fun r _ => ?_
    simp only [bend]
    rw [← max_assoc, max_eq_left hb]

/-- To represent a (possibly nonmonotone) profile, it's enough that
it is representable by expressions after bending. -/
lemma exists_cert (hf : Radial a f) (hk : 0 < k)
    (hrep : ∀ b, ∃ Y : L.Screen I S, Rep b (bend b k f) Y) :
    ∃ P : L.Screen I S, Cert a f P := by
  obtain ⟨c, hc⟩ := exists_score L hk
  obtain ⟨h, hh⟩ := exists_majorant hf zero_le_one
  -- A successful test at one sufficiently low floor ...
  obtain ⟨b, hb, huniq⟩ := ((eventually_le_atBot a).and
    (eventual_test_defect (h := h) (I := I) (S := S) hf hf one_pos hc hk)).exists
  obtain ⟨P, hp⟩ := exists_test hf hh one_pos hc hk (hrep b)
  refine ⟨P, hf, h, 1, c, k, one_pos, hc, hk, ?_⟩
  -- ... gives success at all lower floors by uniqueness.
  filter_upwards [eventually_le_atBot b] with b' hb'
  obtain ⟨R, hr⟩ := exists_test hf hh one_pos hc hk (hrep b')
  have hr' := hr.raise one_pos hb' hb
  have : P = R := le_antisymm (by simpa using huniq hp hr') (by simpa using huniq hr' hp)
  rwa [this]

lemma Cert.line (hs : 0 < s) : Cert a (G.line a h s) (Q a h s) := by
  obtain ⟨c, hc⟩ := exists_score L one_pos
  refine ⟨radial_line hs, h, s, c, 1, hs, hc, one_pos, ?_⟩
  filter_upwards [eventually_le_atBot a] with b hb
  refine ⟨_, le_sup_left, le_rfl, ?_, upper_pull hs hc one_pos⟩
  rw [sup_comm (Q b a 0), sup_assoc,
    sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl), q_floor hs.le hb]

lemma Cert.const : Cert a (fun _ => a) (Probe.tap (up a) : L.Screen I S) := by
  obtain ⟨c, hc⟩ := exists_score L one_pos
  refine ⟨.const _, a, 1, c, 1, one_pos, hc, one_pos, ?_⟩
  filter_upwards [eventually_le_atBot a] with b hb
  exact ⟨_, le_rfl, le_sup_left, sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl),
    lower_pull hc one_pos⟩

/-! ### Stability -/

lemma Cert.res (hf : Cert a f P) (hj : J ≤ I) : Cert a f (P.res J) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨hf.radial, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he]
  rintro b ⟨X, xl, xu, xa, xp⟩
  refine ⟨X.res J, ?_, ?_, ?_, ?_⟩
  · rw [← res_q le_rfl hj]
    exact Probe.res_mono hj xl
  · rw [← res_q le_rfl hj, ← res_q hs.le hj, ← Probe.res_sup _ _ hj]
    exact Probe.res_mono hj xu
  · rw [← xa, Probe.res_sup _ _ hj, Probe.res_tap _ hj]
  · rw [← Probe.res_pull _ _ _ hj]
    exact xp.res hj

lemma Test.shift (hf : Test a f P h s c k b) (hs : 0 < s) (t : ℝ) :
    Test (a + t) (fun r => f r + t) (P.shift (up t)) (h + t) s c k (b + t) := by
  obtain ⟨X, xl, xu, xa, xp⟩ := hf
  refine ⟨X.shift (up t), ?_, ?_, ?_, ?_⟩
  · rwa [← shift_q le_rfl, Probe.shift_le_shift_iff]
  · rwa [← shift_q le_rfl, ← shift_q hs.le, ← Probe.shift_sup, Probe.shift_le_shift_iff]
  · rw [← xa, up_add, Probe.shift_sup, Probe.shift_tap]
  · rw [up_add, ← Probe.shift_pull, bend_shift]
    exact xp.shift t

lemma Cert.shift (hf : Cert a f P) (t : ℝ) :
    Cert (a + t) (fun r => f r + t) (P.shift (up t)) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨hf.radial.shift t, h + t, s, c, k, hs, hc, hk, ?_⟩
  have ht : Tendsto (fun b => b - t) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually he] with b hb
  simpa only [sub_add_cancel] using hb.shift hs t

lemma Cert.pull (hf : Cert a f P)
    {a' : ℝ} (ha : a ≤ a') {d : B} (hd : Score L d t) :
    Cert a' (bend a' t f) (P.pull (up a') (sc L S d)) := by
  obtain ⟨h, s, c, k, hs, hc, hk, he⟩ := hf.test
  refine ⟨radial_bend hf.radial ha hd.nonneg, h, s, c, k, hs, hc, hk, ?_⟩
  filter_upwards [he, eventually_le_atBot a']
  rintro b ⟨X, _, xu, xa, xp⟩ hb
  refine ⟨Q b a' 0 ⊔ X.pull (up b) (sc L S d), le_sup_left, ?_, ?_, ?_⟩
  · apply sup_le le_sup_left
    apply (Probe.pull_mono _ xu).trans
    rw [Probe.pull_sup, pull_q hd le_rfl, pull_q hd hs.le]
    exact sup_le_sup
      (q_mono ha le_rfl (le_add_of_nonneg_right hd.nonneg))
      (q_mono le_rfl hs.le (le_add_of_nonneg_right hd.nonneg))
  · rw [sup_comm (Q b a' 0), sup_assoc,
      sup_eq_right.mpr (q_le_tap le_rfl hb le_rfl),
      ← xa, pull_sc_sup_tap ha, ← pull_sc_raise hb]
  · rw [Probe.pull_sup, pull_sc_mul hd hc, mul_comm d c, ← pull_sc_mul hc hd]
    refine ((lower_pull hc hk).sup (xp.pull le_rfl hd)).congr fun r hr => ?_
    rw [Pi.sup_apply, bend_bend le_rfl hd.nonneg hr, add_comm k t]
    simp only [bend, add_div]
    rw [← max_sub_sub_right, sub_sub]
    ac_rfl

end OAI.NumberTheory.Beal.LocalModel.G
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Profile.RasterDensity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "ν" => L.μShape I S 1

section
variable (μ : Measure ℝ) [Spectrum μ] {ε : ℝ}

/-- If countably many witnesses cover a target profile from below in
the pointwise-sup sense (overshooting is allowed), some finite supremum
approximates it from below in defect. -/
lemma approx_of_countable (hf : Radial a f) (p : (ℝ → ℝ) → Prop)
    (hsup : ∀ {g h}, Radial a g → Radial a h → p g → p h → p (g ⊔ h))
    {α : Type*} [Countable α] [Nonempty α] (g : α → ℝ → ℝ)
    (hg : ∀ i, Radial a (g i) ∧ p (g i))
    (h : ∀ r, 0 < r → ∀ t, a < t → t < f r → ∃ i, t ≤ g i r)
    (hε : 0 < ε) :
    ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε := by
  obtain ⟨e, he⟩ := exists_surjective_nat α
  let j := Nat.rec (motive := fun _ => ℝ → ℝ) (g (e 0)) (fun n j => j ⊔ g (e (n + 1)))
  have hj (n : ℕ) : Radial a (j n) ∧ p (j n) := by
    induction n with
    | zero => exact hg _
    | succ n ih =>
      obtain ⟨g₁, g₂⟩ := hg (e (n + 1))
      exact ⟨ih.1.sup g₁, hsup ih.1 g₁ ih.2 g₂⟩
  have hm : Monotone j := monotone_nat_of_le_succ fun _ => le_sup_left
  have he' (n) : g (e n) ≤ j n := by cases n; exact le_rfl; exact le_sup_right
  have ht : Tendsto (fun n => cost μ f (j n)) atTop (𝓝 0) := by
    rw [← cost_self μ f]
    refine tendsto_cost μ hf
      (Eventually.of_forall fun n => ⟨(hj n).1.measurable, fun _ hr => (hj n).1.le hr⟩)
      (fun r hr => ?_)
    rw [sub_self, max_self, tendsto_order]
    refine ⟨fun _ ht => Eventually.of_forall fun _ => ht.trans_le (le_max_right ..),
      fun δ hδ => ?_⟩
    obtain ⟨t, ht, ht'⟩ := exists_between (sub_lt_self (f r) hδ)
    have hx : ∀ᶠ n in atTop, t ≤ j n r := by
      rcases le_or_gt t a with h | ha
      · exact Eventually.of_forall fun n => h.trans ((hj n).1.le hr)
      · obtain ⟨i, hi⟩ := h r hr t ha ht'
        obtain ⟨m, rfl⟩ := he i
        exact (eventually_ge_atTop m).mono fun n hn => hi.trans (((he' m).trans (hm hn)) r)
    exact hx.mono fun _ hn => max_lt (sub_lt_comm.mpr (ht.trans_le hn)) hδ
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  exact ⟨_, (hj n).1, (hj n).2, hn⟩

/-- If one can cover a target from below locally by profiles satisfying
some property closed under sup, a single such profile approximates
from below in defect. -/
lemma approx_of_local (hf : Radial a f) (p : (ℝ → ℝ) → Prop)
    (hc : p (fun _ => a))
    (hsup : ∀ {g h}, Radial a g → Radial a h → p g → p h → p (g ⊔ h))
    (h : ∀ r, 0 < r → ∀ t, a < t → t < f r →
      ∃ g, Radial a g ∧ p g ∧ ∀ᶠ x in 𝓝 r, t ≤ g x)
    (hε : 0 < ε) :
    ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε := by
  let s := {x : ℝ × ℝ | 0 < x.1 ∧ a < x.2 ∧ x.2 < f x.1}
  let V (g : {g // Radial a g ∧ p g}) :=
    interior {x : ℝ × ℝ | x.2 ≤ g.val x.1}
  have : Nonempty {g // Radial a g ∧ p g} := ⟨_, .const _, hc⟩
  have hcov : s ⊆ ⋃ g, V g := by
    rintro x ⟨hr, ha, hf⟩
    obtain ⟨t, ht, ht'⟩ := exists_between hf
    obtain ⟨g, hg, hp, ht'⟩ := h _ hr t (ha.trans ht) ht'
    refine mem_iUnion.mpr ⟨⟨g, hg, hp⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [continuousAt_fst.tendsto.eventually ht',
      continuousAt_snd.tendsto.eventually (ge_mem_nhds ht)] with y h k
    exact k.trans h
  obtain ⟨g, hg⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    V (fun _ => isOpen_interior) hcov
  refine approx_of_countable μ hf p hsup (fun n => (g n).val) (fun n => (g n).property) ?_ hε
  intro r hr t ha ht
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hg (show (r, t) ∈ s from ⟨hr, ha, ht⟩))
  have hx := interior_subset hn
  exact ⟨n, hx⟩

/-- A lower semicontinuous majorant arbitrarily close in defect. -/
lemma exists_lsc (hf : Radial a f) (hε : 0 < ε) :
    ∃ g, Radial a g ∧ LowerSemicontinuous g ∧
      (∀ r, 0 < r → f r ≤ g r) ∧ cost μ g f ≤ ε := by
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨d, hd, he⟩ := hf.lower
  obtain ⟨l, hl, hl'⟩ := exists_between hd
  let ρ := μ.restrict (Ioi l)
  have : IsFiniteMeasure ρ :=
    isFiniteMeasure_restrict.mpr
      ((measure_mono Ioi_subset_Ici_self).trans_lt (Spectrum.tail _ hl)).ne
  have int (j) (hj : Radial a j) : Integrable j ρ := by
    simpa only [Pi.add_def, sub_add_cancel] using
      ((integrable_base μ hj).mono_measure (show ρ ≤ μ from Measure.restrict_le_self)).add
        (integrable_const a)
  obtain ⟨F, hF, hFl, hFi, hFt, hFε⟩ :=
    exists_lt_lowerSemicontinuous_integral_lt f (int _ hf) hε
  let g (r : ℝ) := if l < r then (min (F r) (M : EReal)).toReal else a
  have hbot (r) : ⊥ < F r := (EReal.bot_lt_coe _).trans (hF r)
  have ge {r} (hr : l < r) : (g r : EReal) = min (F r) M := by
    rw [show g r = _ from ite_eq_left hr]
    exact EReal.coe_toReal
      ((min_le_right ..).trans_lt (EReal.coe_lt_top _)).ne
      (lt_min (hbot _) (EReal.bot_lt_coe _)).ne'
  have hgf (r : ℝ) (hr : 0 < r) : f r ≤ g r := by
    by_cases h : l < r
    · rw [← EReal.coe_le_coe_iff, ge h]
      exact le_min (hF r).le (EReal.coe_le_coe_iff.mpr (hM r hr))
    · exact le_of_eq ((he r hr ((not_lt.mp h).trans_lt hl')).trans (ite_eq_right h).symm)
  have ga (r) : a ≤ g r := by
    by_cases h : l < r
    · exact (hf.le (hl.trans h)).trans (hgf _ (hl.trans h))
    · exact (show g r = a from ite_eq_right h).ge
  have hgl : LowerSemicontinuous g := by
    intro r t ht
    change t < g r at ht
    by_cases h : l < r
    · rw [← EReal.coe_lt_coe_iff, ge h, lt_min_iff] at ht
      filter_upwards [hFl r _ ht.1, lt_mem_nhds h] with x hx kx
      change t < g x
      rw [← EReal.coe_lt_coe_iff, ge kx]
      exact lt_min hx ht.2
    · rw [show g r = a from ite_eq_right h] at ht
      exact Eventually.of_forall fun x => ht.trans_le (ga x)
  have hg : Radial a g := by
    refine ⟨hgl.measurable, fun r _ => ga r, ⟨M, ?_⟩, ?_⟩
    · intro r hr
      by_cases h : l < r
      · rw [← EReal.coe_le_coe_iff, ge h]
        exact min_le_right ..
      · rw [show g r = a from ite_eq_right h]
        exact (hf.le hr).trans (hM _ hr)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hl)]
      exact fun r hr => ite_eq_right (not_lt.mpr hr)
  refine ⟨g, hg, hgl, hgf, ?_⟩
  rw [cost_of_ge μ hgf, ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ioi l)]
  · rw [integral_sub (int _ hg) (int _ hf), sub_le_iff_le_add']
    apply le_trans _ hFε.le
    apply integral_mono_ae (int _ hg) hFi
    filter_upwards [hFt, ae_restrict_mem measurableSet_Ioi] with r hr h
    change g r ≤ (F r).toReal
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hr.ne (hbot r).ne', ge h]
    exact min_le_left ..
  · refine Spectrum.positive.mono fun r hr hlo => ?_
    rw [show g r = a from ite_eq_right hlo, he r hr ((not_lt.mp hlo).trans_lt hl'), sub_self]

end

lemma radial_tent (hs : 0 < s) : Radial a (line a b s ⊓ line a h (-s)) := by
  apply (radial_line hs).of_le
  · simp only [Pi.inf_def, line, bend]
    fun_prop
  · exact fun _ _ => le_min (le_max_left ..) (le_max_left ..)
  · exact fun _ _ => min_le_left ..

variable [Bose]

/-- Tent functions in inverse-frequency coordinates. -/
lemma cert_tent (hs : 0 < s) :
    ∃ P : L.Screen I S, Cert a (line a b s ⊓ line a h (-s)) P := by
  obtain ⟨k, hk⟩ := exists_gt s
  have hk' := hs.trans hk
  refine exists_cert ?_ hk' ?_
  · exact radial_tent hs
  · intro d
    have be : ∀ f g, bend d k (f ⊓ g) = bend d k f ⊓ bend d k g := by
      intro f g; funext r
      simp only [bend, Pi.inf_apply]
      rw [← min_sub_sub_right, sup_inf_left]
    rw [be, bend_line, bend_line]
    exact ⟨_, ((Rep.atom hk').sup (.atom (add_pos hs hk'))).inf
      ((Rep.atom hk').sup (.atom (show 0 < -s + k by linarith)))⟩

omit [Bose] in
lemma local_tent (hf : Radial a f) (hf' : LowerSemicontinuous f)
    {r : ℝ} (hr : 0 < r) (ha : a < t) (ht : t < f r) :
    ∃ j, (∃ b h s, 0 < s ∧ j = line a b s ⊓ line a h (-s)) ∧
      (∀ x, 0 < x → j x ≤ f x) ∧
      ∀ᶠ x in 𝓝 r, t ≤ j x := by
  obtain ⟨h, hh, hh'⟩ := exists_between ht
  have hi := tendsto_inv₀ (inv_ne_zero hr.ne')
  rw [inv_inv] at hi
  obtain ⟨δ, hd, hf'⟩ := Metric.eventually_nhds_iff.mp (hi.eventually (hf' r _ hh'))
  let s := (h - a) / δ
  have hs : 0 < s := div_pos (sub_pos.mpr (ha.trans hh)) hd
  let j (x : ℝ) := max a (h - s * |x⁻¹ - r⁻¹|)
  refine ⟨j, ?_, ?_, ?_⟩
  · have he : j = line a (h + s * r⁻¹) s ⊓ line a (h - s * r⁻¹) (-s) := by
      funext x
      simp only [j, line, bend, Pi.inf_apply]
      rw [← sup_inf_left, abs_eq_max_neg, mul_max_of_nonneg _ _ hs.le,
        ← min_sub_sub_left, div_eq_mul_inv, div_eq_mul_inv]
      ring_nf
    exact ⟨_, _, _, hs, he⟩
  · intro x hx
    refine max_le (hf.le hx) ?_
    rcases lt_or_ge |x⁻¹ - r⁻¹| δ with hd' | hd'
    · have hhx : h < f x := by
        simpa using hf' (y := x⁻¹) (by rwa [Real.dist_eq])
      exact (sub_le_self _ (mul_nonneg hs.le (abs_nonneg _))).trans hhx.le
    · have he : s * δ = h - a := div_mul_cancel₀ _ hd.ne'
      exact (sub_le_comm.mpr (he.ge.trans (mul_le_mul_of_nonneg_left hd' hs.le))).trans (hf.le hx)
  · have hj : ContinuousAt j r := by unfold j; fun_prop (disch := exact hr.ne')
    have ht : t < j r := by simp [j, hh]
    exact hj.tendsto.eventually (le_mem_nhds ht)

lemma cert_dense (hf : Radial a f) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, (∃ P : L.Screen I S, Cert a j P) ∧
      cost ν f j ≤ ε ∧ cost ν j f ≤ ε := by
  obtain ⟨g, hg, hg', hgf, hgε⟩ := exists_lsc ν hf hε
  let p j := (∃ P : L.Screen I S, Cert a j P) ∧ ∀ r, 0 < r → j r ≤ g r
  have hp : ∃ j, Radial a j ∧ p j ∧ cost ν f j ≤ ε := by
    refine approx_of_local _ hf p ⟨⟨_, .const⟩, fun _ hr => hg.le hr⟩ ?_ ?_ hε
    · rintro _ _ _ _ ⟨⟨_, c⟩, h⟩ ⟨⟨_, d⟩, k⟩
      exact ⟨⟨_, c.sup d⟩, fun _ hr => max_le (h _ hr) (k _ hr)⟩
    · intro r hr t ha ht
      obtain ⟨_, ⟨_, _, _, hs, rfl⟩, h, k⟩ :=
        local_tent hg hg' hr ha (ht.trans_le (hgf _ hr))
      exact ⟨_, radial_tent hs, ⟨cert_tent hs, h⟩, k⟩
  obtain ⟨j, hj, ⟨c, h⟩, k⟩ := hp
  refine ⟨_, c, k, (cost_triangle ν hj hg hf).trans ?_⟩
  rwa [cost_of_le _ h, zero_add]

end OAI.NumberTheory.Beal.LocalModel.G
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Profile.RasterComplete

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {f g : ℝ → ℝ} {c : B}
variable {P R : L.Screen I S}
local notation "C" => Asymptotic.const (U B)
local notation "ν" => L.μShape I S 1

/-- Completion of the correspondence. -/
structure Completion (a : ℝ) (f : ℝ → ℝ) (P : L.Screen I S) : Prop where
  radial : Radial a f
  step (ε : ℝ) (hε : 0 < ε) :
    ∃ g R, Cert a g R ∧ cost ν f g ≤ ε ∧ cost ν g f ≤ ε ∧ R.Close P (C ε)

variable [Bose]

namespace Completion

omit [Bose] in
lemma of_cert (hf : Cert a f P) : Completion a f P := by
  refine ⟨hf.radial, fun ε hε => ⟨_, _, hf, ?_⟩⟩
  simp [Probe.Close, hε.le]

lemma ex (hf : Radial a f) : ∃ P : L.Screen I S, Completion a f P := by
  obtain ⟨δ, hδ, hδt⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hex (n : ℕ) : ∃ g, ∃ R : L.Screen I S,
      Cert a g R ∧ cost ν f g ≤ δ n ∧ cost ν g f ≤ δ n := by
    obtain ⟨g, ⟨R, c⟩, h⟩ := cert_dense (L := L) (I := I) (S := S) hf (hδt.1 n)
    exact ⟨_, _, c, h⟩
  choose g R hc hfε hgε using hex

  have hcauchy (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N, (R m).defect (R n) ≤ C ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hδt.2.eventually (ge_mem_nhds (half_pos hε)))
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [(hc m).defect (hc n), Asymptotic.const_le]
    exact (cost_triangle ν (hc m).radial hf (hc n).radial).trans
      (add_halves ε ▸ add_le_add ((hgε m).trans (hN m hm)) ((hfε n).trans (hN n hn)))
  obtain ⟨P, hp⟩ := Probe.exists_limit ⟨_, tendsto_prec⟩ R hcauchy
  refine ⟨P, hf, fun ε hε => ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((hδt.2.eventually (ge_mem_nhds hε)).and (hp ε hε)).exists
  exact ⟨_, _, hc n, (hfε n).trans hn, (hgε n).trans hn, hn'⟩

lemma defect (hf : Completion a f P) (hg : Completion a g R) :
    P.defect R = C (cost ν f g) := by
  apply Asymptotic.eq_of_forall_abs_sub_le_const
  intro ε hε
  let d := ε / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have he : d + d + d + d = ε := by dsimp [d]; ring
  obtain ⟨f', P', cf, ff, ff', pf, pf'⟩ := hf.step d hd
  obtain ⟨g', R', cg, gg, gg', pg, pg'⟩ := hg.step d hd
  have pc {p r p' r' : L.Screen I S} (h₁ : p.defect p' ≤ C d) (h₂ : r'.defect r ≤ C d) :
      p.defect r ≤ C d + (p'.defect r' + C d) :=
    (Probe.defect_triangle _ _ _).trans (add_le_add h₁
      ((Probe.defect_triangle _ _ _).trans (add_le_add le_rfl h₂)))
  have cc {x y x' y' : ℝ → ℝ} (hx : Radial a x) (hy : Radial a y)
      (hx' : Radial a x') (hy' : Radial a y')
      (h₁ : cost ν x x' ≤ d) (h₂ : cost ν y' y ≤ d) :
      C (cost ν x y) ≤ C d + (C (cost ν x' y') + C d) := by
    rw [← map_add, ← map_add, Asymptotic.const_le]
    exact (cost_triangle ν hx hx' hy).trans (add_le_add h₁
      ((cost_triangle ν hx' hy' hy).trans (add_le_add le_rfl h₂)))
  rw [← he, map_add, map_add, map_add, abs_le]
  have hm := cf.defect cg
  constructor
  · rw [neg_le, neg_sub, sub_le_iff_le_add]
    apply (cc hf.radial hg.radial cf.radial cg.radial ff gg').trans
    rw [← hm]
    exact (add_le_add le_rfl (add_le_add (pc pf pg') le_rfl)).trans_eq (by abel)
  · rw [sub_le_iff_le_add]
    apply (pc pf' pg).trans
    rw [hm]
    exact (add_le_add le_rfl (add_le_add
      (cc cf.radial cg.radial hf.radial hg.radial ff' gg) le_rfl)).trans_eq (by abel)

lemma uniq (hf : Completion a f P) (hg : Completion a f R) : P = R :=
  le_antisymm (by simpa using hf.defect hg) (by simpa using hg.defect hf)

lemma res (hf : Completion a f P) (h : J ≤ I) : Completion a f (P.res J) := by
  refine ⟨hf.radial, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.res h,
    (cost_mono_measure _ hf.radial cg.radial (μShape_mono h)).trans h₁,
    (cost_mono_measure _ cg.radial hf.radial (μShape_mono h)).trans h₂,
    (Probe.defect_res_le _ _ h).trans h₃,
    (Probe.defect_res_le _ _ h).trans h₄⟩

lemma pull (hf : Completion a f P) (hh : a ≤ h) (hc : Score L c k) :
    Completion h (bend h k f) (P.pull (up h) (sc L S c)) := by
  refine ⟨radial_bend hf.radial hh hc.nonneg, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃, h₄⟩ := hf.step ε hε
  exact ⟨_, _, cg.pull hh hc,
    (cost_bend_le _ hf.radial cg.radial hh hc.nonneg).trans h₁,
    (cost_bend_le _ cg.radial hf.radial hh hc.nonneg).trans h₂,
    (Probe.defect_pull_le ..).trans h₃,
    (Probe.defect_pull_le ..).trans h₄⟩

lemma shift (hf : Completion a f P) (t : ℝ) :
    Completion (a + t) (fun r => f r + t) (P.shift (up t)) := by
  refine ⟨hf.radial.shift _, fun ε hε => ?_⟩
  obtain ⟨g, R, cg, h₁, h₂, h₃⟩ := hf.step ε hε
  refine ⟨_, _, cg.shift t, ?_, ?_, ?_⟩
  · rwa [cost_shift]
  · rwa [cost_shift]
  · simpa only [Probe.Close, Probe.defect_shift]

end Completion

lemma _root_.OAI.NumberTheory.Beal.LocalModel.raster_laws (L : LocalModel B p) : L.RasterLaws L.raster := by
  have key (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
      ∃ P : L.Screen I S, Radial a f → Completion a f P := by
    by_cases hf : Radial a f
    · obtain ⟨P, hp⟩ := Completion.ex (L := L) (I := I) (S := S) hf
      exact ⟨P, fun _ => hp⟩
    · exact ⟨Probe.tap (up a), fun h => (hf h).elim⟩
  choose W hW using key
  have un {I : Sector} {S : Shape} {a f} {P : L.Screen I S} (c : Completion a f P) :
      W I S a f = P :=
    (hW _ _ _ _ c.radial).uniq c
  exact L.raster_choice ⟨W, {
    const := un (.of_cert .const)
    hinge hs := un (.of_cert (.line hs))
    defect hf hg := (hW _ _ _ _ hf).defect (hW _ _ _ _ hg)
    tilt hf hh _ _ hc hk := (un ((hW _ _ _ _ hf).pull hh ⟨hc, hk⟩)).symm
    res hf h := (un ((hW _ _ _ _ hf).res h)).symm
    shift hf t := (un ((hW _ _ _ _ hf).shift t)).symm
  }⟩

end OAI.NumberTheory.Beal.LocalModel.G
end
end

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
open G

abbrev layer (L : LocalModel B p) (D : Cut) (S : Shape) (a : ℝ) (f : ℝ → ℝ) : L.Screen D.I S :=
  (L.raster D.J S a f).focus D.I (up a)

variable {a b k s t : ℝ} {f g : ℝ → ℝ} {c : B} {D : Cut}
variable [Bose]

local notation "P" => L.raster I S
local notation "ν" => L.μShape I S 1
local notation "V" => L.layer D S

lemma raster_const : P a (fun _ => a) = Probe.tap (up a) :=
  L.raster_laws.const

lemma raster_line (hs : 0 < s) : P a (line a b s) = q L I S a b s :=
  L.raster_laws.hinge hs

lemma raster_defect (hf : Radial a f) (hg : Radial a g) :
    (P a f).defect (P a g) = Asymptotic.const (U B) (cost ν f g) :=
  L.raster_laws.defect hf hg

lemma raster_pull (hf : Radial a f) (hab : a ≤ b) (hc : Score L c k) :
    (P a f).pull (up b) (sc L S c) = P b (bend b k f) :=
  L.raster_laws.tilt hf hab hc.mem hc.av

lemma raster_raise (hf : Radial a f) (hab : a ≤ b) :
    P a f ⊔ Probe.tap (up b) = P b (fun r => max b (f r)) := by
  rw [← pull_one, raster_pull hf hab score_one]
  unfold bend
  simp

lemma raster_mono_ae (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂ν, f r ≤ g r) :
    P a f ≤ P b g := by
  apply (le_sup_left (b := Probe.tap (up b))).trans
  rw [raster_raise hf hab, ← Probe.defect_eq_zero, raster_defect (hf.raise hab) hg,
    Asymptotic.const_eq_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [h, Spectrum.positive] with r h hr
  exact max_eq_right (sub_nonpos.mpr (max_le (hg.le hr) h))

omit [Bose] in
lemma floor_le (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    a ≤ b := by
  obtain ⟨r, e, hr⟩ := (hg.near.and self_mem_nhdsWithin).exists
  exact (hf.le hr).trans ((h r hr).trans_eq e)

lemma raster_mono (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    P a f ≤ P b g :=
  raster_mono_ae hf hg (floor_le hf hg h) (Spectrum.positive.mono h)

lemma raster_congr (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r = g r) :
    P a f = P b g :=
  le_antisymm (raster_mono hf hg fun _ hr => (h _ hr).le)
    (raster_mono hg hf fun _ hr => (h _ hr).ge)

lemma tap_le_raster (hf : Radial a f) : Probe.tap (up a) ≤ P a f := by
  rw [← raster_const]
  exact raster_mono (.const _) hf (fun _ hr => hf.le hr)

lemma raster_le_tap (hf : Radial a f) (h : ∀ r, 0 < r → f r ≤ b) :
    P a f ≤ Probe.tap (up b) := by
  rw [← raster_const]
  exact raster_mono hf (.const _) h

lemma raster_cap' (hf : Radial a f) :
    (P a f).cap (up a) = Asymptotic.const (U B) (cost ν f (fun _ => a)) := by
  rw [← Probe.defect_tap_right (tap_le_raster hf), ← raster_const, raster_defect hf (.const _)]

lemma raster_cap (hf : Radial a f) :
    (P a f).cap (up a) = Asymptotic.const (U B) (∫ r, f r - a ∂ν) := by
  rw [raster_cap' hf, cost_base ν hf]

lemma raster_sup (hf : Radial a f) (hg : Radial a g) :
    P a f ⊔ P a g = P a (f ⊔ g) := by
  have hs : Radial a (f ⊔ g) := hf.sup hg
  apply Probe.eq_of_len (sup_le
    (raster_mono hf hs fun _ _ => le_max_left ..)
    (raster_mono hg hs fun _ _ => le_max_right ..))
  apply sub_left_inj (a := (P a g).len) |>.mp
  rw [← Probe.defect, raster_defect hf hg, cost_eq_sub ν hf hg,
    map_sub, ← raster_cap' hs, ← raster_cap' hg, Probe.cap, Probe.cap, sub_sub_sub_cancel_right]

lemma raster_inf (hf : Radial a f) (hg : Radial a g) :
    P a f ⊓ P a g = P a (f ⊓ g) := by
  have hs : Radial a (f ⊓ g) := hf.inf hg
  have hl : P a (f ⊓ g) ≤ P a f := raster_mono hs hf fun _ _ => min_le_left ..
  symm
  apply Probe.eq_of_len (le_inf hl (raster_mono hs hg fun _ _ => min_le_right ..))
  apply (sub_right_inj (a := (P a f).len)).mp
  rw [← Probe.defect_of_ge hl, ← Probe.defect_eq_sub_inf, raster_defect hf hs, raster_defect hf hg]
  exact congrArg _ <| cost_congr _ fun _ _ => by
    rw [Pi.inf_apply, ← max_sub_sub_left, sub_self]
    rw [max_comm 0 _, max_assoc, max_self]

lemma layer_const : V a (fun _ => a) = Probe.tap (up a) := by
  rw [layer, raster_const, Probe.focus_tap _ D.le]

lemma layer_shift (hf : Radial a f) (t : ℝ) :
    (V a f).shift (up t) = V (a + t) (fun r => f r + t) := by
  rw [layer, Probe.shift_focus _ _ _ D.le, L.raster_laws.shift hf, ← up_add]

lemma layer_raise (hf : Radial a f) (hab : a ≤ b) :
    V a f ⊔ Probe.tap (up b) = V b (fun r => max b (f r)) := by
  rw [layer, Probe.focus_raise _ D.le (up_le hab), raster_raise hf hab]

lemma layer_mono (hf : Radial a f) (hg : Radial b g) (h : ∀ r, 0 < r → f r ≤ g r) :
    V a f ≤ V b g := by
  have hab := floor_le hf hg h
  apply (le_sup_left (b := Probe.tap (up b))).trans
  rw [layer_raise hf hab]
  exact Probe.focus_mono D.le (raster_mono (hf.raise hab) hg fun r hr => max_le (hg.le hr) (h r hr))

lemma layer_sup (hf : Radial a f) (hg : Radial a g) :
    V a f ⊔ V a g = V a (f ⊔ g) := by
  unfold layer
  rw [← Probe.focus_sup _ _ _ D.le, raster_sup hf hg]

lemma layer_defect (hf : Radial a f) (hg : Radial a g) :
    (V a f).defect (V a g) = Asymptotic.const (U B) (cost (L.μShape D.J S 1) f g) := by
  unfold layer
  rw [Probe.defect_focus _ _ _ D.le, raster_defect hf hg]

lemma layer_pull (hf : Radial a f) (hab : a ≤ b) (hc : Score L c k) :
    (V a f).pull (up b) (sc L S c) = V b (bend b k f) := by
  unfold layer
  rw [pull_sc_raise hab, Probe.pull_focus _ _ _ D.le, Probe.focus_raise _ D.le (up_le hab),
    ← pull_sc_raise hab, raster_pull hf hab hc]

end OAI.NumberTheory.Beal.LocalModel
