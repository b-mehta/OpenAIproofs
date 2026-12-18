module

public import OAI.NumberTheory.Beal.Profile.ProductTransfer
public import OAI.NumberTheory.Beal.Bose
public import OAI.NumberTheory.Beal.Bose.Query
public import OAI.NumberTheory.Beal.Cone.Sector
public import OAI.NumberTheory.Beal.LocalModel
public import OAI.NumberTheory.Beal.ProbeCalculus.Definitions
public import OAI.NumberTheory.Beal.ProbeCalculus.ReadingLaws
public import OAI.NumberTheory.Beal.Profile.Radial
public import OAI.NumberTheory.Beal.Profile.Raster
public import OAI.NumberTheory.Beal.Profile.RasterExpression
public import OAI.NumberTheory.Beal.Profile.RasterLaws
public import OAI.NumberTheory.Beal.Profile.Shape
public import OAI.NumberTheory.Beal.Profile.Energy
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Beal.Asymptotic
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Cut

section
-- merged from OAI.NumberTheory.Beal.Profile.ProductLocalize

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a : ℝ} {f : ℝ → ℝ}
variable {D : Type} [Finite D]

private lemma common {α : Type*} (R : α → α → Prop) [IsTrans α R]
    (p : α → Prop) (hp : ∃ x, p x)
    (hdir : ∀ x y, p x → p y → ∃ z, p z ∧ R x z ∧ R y z)
    (x : D → α) (hx : ∀ i, p (x i)) :
    ∃ z, p z ∧ ∀ i, R (x i) z := by
  have : Nonempty {x // p x} := ⟨hp.choose, hp.choose_spec⟩
  have hd : Directed R (fun x : {x // p x} => x.val) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨z, hz, h⟩ := hdir x y hx hy
    exact ⟨⟨z, hz⟩, h⟩
  obtain ⟨z, hz⟩ := hd.finite_le (fun i => ⟨x i, hx i⟩)
  exact ⟨_, z.property, hz⟩

/-- A finite menu lattice rule. If at each radius satisfying
all demands under the target at that radius forces `good`,
the target itself is good.

Indeed join those demands for each realized signature, then meet
the resulting joins. -/
lemma lattice_rule (hf : Radial a f) (good : (ℝ → ℝ) → Prop)
    (mono : ∀ g, Radial a g → good g → (∀ r, 0 < r → g r ≤ f r) → good f)
    (inf : ∀ u v, Radial a u → Radial a v → good u → good v → good (u ⊓ v))
    (g : D → ℝ → ℝ) (hg : ∀ i, Radial a (g i))
    (h : ∀ r, 0 < r → ∀ j, Radial a j → (∀ i, g i r ≤ f r → g i ≤ j) → good j) :
    good f := by
  let sig (r : ℝ) := {i | g i r ≤ f r}
  have cover (d : Set D) (hd : d ∈ sig '' Ioi 0) :
      ∃ j, Radial a j ∧ good j ∧ ∀ r, 0 < r → sig r = d → j r ≤ f r := by
    let p j := Radial a j ∧ ∀ r, 0 < r → sig r = d → j r ≤ f r
    have hp : ∃ x, p x := ⟨_, .const _, fun _ hr _ => hf.le hr⟩
    have hdir : ∀ x y, p x → p y → ∃ z, p z ∧ x ≤ z ∧ y ≤ z := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨x ⊔ y, ⟨hx.sup hy, fun r hr e => max_le (hx' r hr e) (hy' r hr e)⟩, le_sup_left, le_sup_right⟩
    obtain ⟨j, ⟨hj, hj'⟩, hij⟩ := common (· ≤ ·) p hp hdir (fun i : d => g i)
      (fun i => ⟨hg _, fun r _ e => show i.val ∈ sig r from e.symm ▸ i.property⟩)
    obtain ⟨r, hr, rfl⟩ := hd
    exact ⟨j, hj, h r hr j hj (fun i hi => hij ⟨i, hi⟩), hj'⟩
  choose j hj hc hle using fun d : sig '' Ioi 0 => cover d d.property
  let p v := Radial a v ∧ good v
  have hp : ∃ x, p x :=
    ⟨_, hj ⟨_, 1, mem_Ioi.mpr one_pos, rfl⟩, hc _⟩
  have hdir : ∀ x y, p x → p y → ∃ z, p z ∧ x ≥ z ∧ y ≥ z := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨x ⊓ y, ⟨hx.inf hy, inf x y hx hy hx' hy'⟩, inf_le_left, inf_le_right⟩
  obtain ⟨z, ⟨hz, hz'⟩, hzj⟩ := common (· ≥ ·) p hp hdir j (fun d => ⟨hj d, hc d⟩)
  exact mono z hz hz' fun r hr => (hzj ⟨_, r, hr, rfl⟩ r).trans (hle _ r hr rfl)

/-- Additive localization for binary products. -/
structure Demand where
  height : ℝ
  score : ℝ

/-- A demand is eligible at a radius if the target energy strictly
exceeds the affine energy. This includes the test at zero. -/
def Demand.eligible (d : Demand) (f : ℝ → ℝ) (r : ℝ) : Prop :=
  r * (d.height - f r) < d.score

abbrev Val (W : World L.series) (S : Shape) :=
  W.Val (fun i => S.X (L.R i))

/-- `x` is ready at radius `r` if it has all eligible queries,
with scores shifted by `k` to account for a scalar. -/
def Ready (W : World L.series) (I : Sector) (S : Shape) (f : ℝ → ℝ)
    (d : D → Demand) (b r k : ℝ) (x : Val W S) : Prop :=
  ∀ j, (d j).eligible f r →
    0 < (d j).score + k ∧ W.Has (q L I S b (d j).height ((d j).score + k)) x

variable [Bose]

/-- To prove an additive property of a value satisfying profile `f`,
it suffices to check on scaled values that are ready (before scaling)
at a single radius. -/
theorem localize (hf : Radial a f) (d : D → Demand)
    (W : World L.series) (I : Sector) (S : Shape) :
    ∀ᶠ b in atBot,
      ∀ (p : Val W S → Prop),
      (∀ x y, p x → p y → p (x + y)) →
      (∀ r, 0 ≤ r → ∀ c k, Score L c k → ∀ x, Ready W I S f d b r k x →
        p (fun i w => sc L S c i (x i w))) →
      ∀ x, W.Has (L.raster I S a f) x → p x := by
  -- Choose a score shift making every score positive.
  have : ∀ᶠ k in (atTop : Filter ℝ), ∀ j, 0 < (d j).score + k := by
    rw [eventually_all]
    exact fun j => (eventually_gt_atTop (-(d j).score)).mono fun _ h => by linarith
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and this).exists
  obtain ⟨c, hc⟩ := exists_score L hk
  -- Choose a single query dominating all positive-score demands.
  obtain ⟨h, hh⟩ := Finite.exists_le (fun j => (d j).height)
  have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, 0 < (d j).score → s ≤ (d j).score := by
    rw [eventually_all]
    exact fun j => eventually_imp_distrib_left.mpr fun h => ge_mem_nhds h
  obtain ⟨s, hs, hs'⟩ :=
    ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (this.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [eventual_transfer_le (I := I) (S := S) (h := h) hf hc hk hs]
    with b hb p add test x hx
  obtain ⟨y, hy, hy'⟩ := World.has_transfer.mp (hx.mono hb)
  -- The residual satisfies every demand eligible at zero.
  let scale (z : Val W S) : Val W S := fun i w => sc L S c i (z i w)
  have hr : p (x - scale y) := by
    rw [raster_line hs] at hy'
    have rd : Ready W I S f d b 0 0 (x - scale y) := by
      intro j e
      have hj : 0 < (d j).score := by simpa [Demand.eligible] using e
      rw [add_zero]
      exact ⟨hj, hy'.mono (q_mono (hh _) hs.le (hs' _ hj))⟩
    simpa [sc] using! test 0 le_rfl 1 0 score_one _ rd
  -- For y itself, use the lattice rule and the tests at all positive radii.
  let good g := ∀ z, W.Has (L.raster I S b g) z → p (scale z)
  suffices good (bend b k f) by
    simpa using add _ _ hr (this y hy)
  have hf' : Radial b (bend b k f) := radial_bend_pos hf hk
  refine lattice_rule hf' good ?_ ?_
    (fun j => line b (d j).height ((d j).score + k)) (fun j => radial_line (hk' j)) ?_
  · exact fun _ hg h hle z hz => h z (hz.mono (raster_mono hg hf' hle))
  · intro u v hu hv u' v' z hz
    rw [← raster_inf hu hv, World.has_inf] at hz
    obtain ⟨w, uw, vw⟩ := hz
    have he : scale (z - w) + scale w = scale z := by
      funext i x
      simp [scale]
    exact he ▸ add _ _ (v' _ vw) (u' _ uw)
  · intro r hr g hg h z hz
    apply test r hr.le c k hc z
    intro j hj
    refine ⟨hk' j, ?_⟩
    rw [← raster_line (hk' j)]
    apply hz.mono
    apply raster_mono (radial_line (hk' j)) hg
    intro x _
    apply h j _ x
    unfold line bend
    apply max_le_max_left
    unfold Demand.eligible at hj
    rw [add_div, ← sub_sub]
    exact sub_le_sub_right (sub_le_comm.mpr ((le_div_iff₀' hr).mpr hj.le)) _

end OAI.NumberTheory.Beal.LocalModel.H
end
end

end

section
-- merged from OAI.NumberTheory.Beal.Profile.ProductSeparation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

open scoped Pointwise
variable {I J K : Sector} {f g h : ℝ → ℝ} {r t u v : ℝ}

/-- A simultaneous pair of demands, and separating site. -/
structure Pair (I J K : Sector) where
  site : Plane
  left : Demand
  right : Demand
  height : ℝ
  temp_left : ∀ x ∈ I, temp x site ≤ left.height
  temp_right : ∀ x ∈ J, temp x site ≤ right.height
  temp_lower : ∀ x ∈ K, height ≤ temp x site

def Pair.reaches (p : Pair I J K) (r t : ℝ) : Prop :=
  p.left.score + p.right.score < r * (p.height - t)

private lemma intersection
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hi : r * K.lo ≤ u * I.hi + v * J.hi)
    (lo : u * I.lo + v * J.lo ≤ r * K.hi) :
    ∃ x ∈ I, ∃ y ∈ J, ∃ z ∈ K, u * x + v * y = r * z := by
  have hes : (((fun x => u * x) '' Icc I.lo I.hi + (fun x => v * x) '' Icc J.lo J.hi) ∩
      ((fun x => r * x) '' Icc K.lo K.hi)).Nonempty := by
    have hI := mul_le_mul_of_nonneg_left I.lt.le hu
    have hJ := mul_le_mul_of_nonneg_left J.lt.le hv
    have hK := mul_le_mul_of_nonneg_left K.lt.le hr
    rw [image_mul_left_Icc hu I.lt.le, image_mul_left_Icc hv J.lt.le, image_mul_left_Icc hr K.lt.le,
      Icc_add_Icc hI hJ, Icc_inter_Icc, nonempty_Icc]
    exact max_le (le_min (add_le_add hI hJ) lo) (le_min hi hK)
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, z, hz, e⟩ := hes
  exact ⟨_, hx, _, hy, _, hz, e.symm⟩

/-- Separation for a single pair of radii. -/
lemma separate (he : EnergyLe I J K f g h)
    (hr : 0 < r) (ht : t < h r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ p : Pair I J K, p.reaches r t ∧ p.left.eligible f u ∧ p.right.eligible g v := by
  by_contra hn
  let ok (S : Plane) (c a b : ℝ) :=
    (∀ x ∈ I, temp x S ≤ a) ∧ (∀ x ∈ J, temp x S ≤ b) ∧ (∀ x ∈ K, c ≤ temp x S)
  have hfail (S c a b) (h : ok S c a b) :
      r * (c - t) ≤ u * (a - f u) + v * (b - g v) := by
    by_contra! hx
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_sub_iff_add_lt.mpr hx)
    obtain ⟨e, he, he'⟩ := exists_between (lt_sub_comm.mp hd')
    exact hn ⟨⟨S, ⟨a, d⟩, ⟨b, e⟩, c, h.1, h.2.1, h.2.2⟩, lt_sub_iff_add_lt'.mp he', hd, he⟩
  have test (S c a b) (h : ok S c a b) :
      r * c ≤ u * a + v * b := by
    by_contra! hx
    obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) (r * t - u * f u - v * g v)

    rw [nsmul_eq_mul] at hn
    have hm {x y : ℝ} (le : x ≤ y) := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)
    have hscale : ok ((n : ℝ) • S) (n * c) (n * a) (n * b) := by
      simp only [ok, temp_smul]
      exact ⟨fun x hx => hm (h.1 x hx), fun x hx => hm (h.2.1 x hx), fun x hx => hm (h.2.2 x hx)⟩
    linarith only [hn, hfail _ _ _ _ hscale]
  have hup (c) : ok (up c) c c c := by simp [ok]
  have hadd : u + v = r := by
    linarith only [test _ _ _ _ (hup 1), test _ _ _ _ (hup (-1))]
  let S : Plane := PiLp.single 2 0 1
  have hS (x) : temp x S = x := by simp [S, temp]
  have hpos : ok S K.lo I.hi J.hi := by
    simp only [ok, hS]
    exact ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.1⟩
  have hneg : ok (-S) (-K.hi) (-I.lo) (-J.lo) := by
    simp only [ok, temp_neg, hS, neg_le_neg_iff]
    exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.2⟩
  obtain ⟨x, hx, y, hy, z, hz, e⟩ := intersection hu hv hr.le (test _ _ _ _ hpos)
    (by linarith only [test _ _ _ _ hneg])
  linarith only [mul_lt_mul_of_pos_left ht hr, he x hx y hy z hz _ _ _ hu hv hr hadd e,
    hfail _ _ _ _ (hup 0)]

lemma Demand.eventual (d : Demand) (hf : LowerSemicontinuous f)
    (h : d.eligible f u) :
    ∀ᶠ x in 𝓝 u, 0 ≤ x → d.eligible f x := by
  have ht : Continuous (fun y : ℝ => u * (d.height - y)) := by fun_prop
  obtain ⟨y, hy, hy'⟩ := ((show ∀ᶠ y in 𝓝[<] (f u), y < f u from self_mem_nhdsWithin).and
    (((ht.tendsto _).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists
  have ht : Continuous (fun x : ℝ => x * (d.height - y)) := by fun_prop
  filter_upwards [hf u y hy, (ht.tendsto _).eventually (gt_mem_nhds hy')] with x hx hx' h0
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.le _) h0) hx'

/-- Low vertical site for tails. -/
def Pair.vertical (I J K : Sector) (a b c : ℝ) : Pair I J K :=
  ⟨up a, ⟨a, b⟩, ⟨a, c⟩, a, by simp, by simp, by simp⟩

lemma low_eligible {a b w : ℝ} (hf : Radial w f) (ha : a ≤ w)
    (hu : 0 ≤ u) (hb : -u < b) :
    Demand.eligible ⟨a - 1, b⟩ f u := by
  change u * _ < b
  refine lt_of_le_of_lt ?_ hb
  rcases hu.eq_or_lt with rfl | hu
  · simp
  rw [← mul_neg_one]
  exact mul_le_mul_of_nonneg_left (by dsimp; linarith [hf.le hu]) hu.le

lemma finite_menu (he : EnergyLe I J K f g h)
    (hf : Radial u f) (hg : Radial v g)
    (hf' : LowerSemicontinuous f) (hg' : LowerSemicontinuous g)
    (hr : 0 < r) (ht : t < h r) :
    ∃ (s : Set ℝ) (D : Set (Pair I J K)), IsBand s ∧ s ∈ 𝓝 r ∧ D.Finite ∧
      (∀ p ∈ D, ∀ x ∈ s, p.reaches x t) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → ∃ p ∈ D, p.left.eligible f x ∧ p.right.eligible g y) := by
  let V (p : Pair I J K) := interior
      {x : ℝ × ℝ | 0 ≤ x.1 → 0 ≤ x.2 → p.left.eligible f x.1 ∧ p.right.eligible g x.2}
  let B := {p : Pair I J K | p.reaches r t}

  let a := min u v
  obtain ⟨M, hM⟩ := exists_gt (1 - r * (a - 1 - t))
  have hcov : Icc 0 M ×ˢ Icc 0 M ⊆ ⋃ p ∈ B, V p := by
    intro x hx
    obtain ⟨p, hp, h₁, h₂⟩ := separate he hr ht hx.1.1 hx.2.1
    refine mem_iUnion₂.mpr ⟨p, hp, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(continuous_fst.tendsto x).eventually (Demand.eventual _ hf' h₁),
      (continuous_snd.tendsto x).eventually (Demand.eventual _ hg' h₂)]
    exact fun _ h k hx hy => ⟨h hx, k hy⟩
  obtain ⟨D, hDB, hD, hcov⟩ := (isCompact_Icc.prod isCompact_Icc).elim_finite_subcover_image
    (fun _ _ => isOpen_interior) hcov
  let p := Pair.vertical I J K (a - 1) (-M) 1
  let q := Pair.vertical I J K (a - 1) 1 (-M)
  let E := insert p (insert q D)
  have hE : E.Finite := (hD.insert _).insert _
  have hEB : E ⊆ B :=
    insert_subset (show -M + 1 < r * (a - 1 - t) by linarith only [hM])
      (insert_subset (show 1 + -M < r * (a - 1 - t) by linarith only [hM]) hDB)
  have hreach : ∀ᶠ x in 𝓝 r, ∀ p ∈ E, p.reaches x t := by
    rw [hE.eventually_all]
    exact fun p hp => (tendsto_id.mul_const (p.height - t)).eventually (lt_mem_nhds (hEB hp))
  obtain ⟨l, d, hld, hs, hreach⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem (Ioi_mem_nhds hr) hreach)
  have hl : 0 < l := (hreach (left_mem_Icc.mpr (hld.1.trans hld.2))).1
  refine ⟨_, _, isBand_Icc hl d, hs, hE, fun _ hp _ hx => (hreach hx).2 _ hp, ?_⟩
  intro x y hx hy
  rcases lt_or_ge M x with h | hx'
  · exact ⟨p, Or.inl rfl,
      low_eligible hf (min_le_left ..) hx (neg_lt_neg h),
      low_eligible hg (min_le_right ..) hy (neg_nonpos.mpr hy |>.trans_lt one_pos)⟩
  rcases lt_or_ge M y with h | hy'
  · exact ⟨q, Or.inr (Or.inl rfl),
      low_eligible hf (min_le_left ..) hx (neg_nonpos.mpr hx |>.trans_lt one_pos),
      low_eligible hg (min_le_right ..) hy (neg_lt_neg h)⟩
  obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (hcov (a := (x, y)) ⟨⟨hx, hx'⟩, hy, hy'⟩)
  exact ⟨z, Or.inr (Or.inr hz), interior_subset h hx hy⟩

end OAI.NumberTheory.Beal.LocalModel.H
end
end

end

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable [Bose] {T V : Shape} {D : Cut} {W : World L.series}
variable {a b u v t : ℝ} {f g h : ℝ → ℝ} {s : Set ℝ}

abbrev scale (c : B) (x : Val W S) : Val W S := fun i w => sc L S c i (x i w)
abbrev product (β : Shape.Bilin S T V) (x : Val W S) (y : Val W T) : Val W V :=
  fun i w => β.f (x i w) (y i w)

variable (β : Shape.Bilin S T V)
variable {x : Val W S} {y : Val W T}

lemma input (hI : I ≤ J) {j : Plane} (ht : 0 ≤ t)
    (hu : ∀ r ∈ I, temp r j ≤ u)
    (hx : W.Has (q L I S b u t) x) :
    W.Has (L.query J S (up b) j t) x := by
  refine ((World.has_res hI).mp (hx.mono ?_)).2
  rw [L.bose.res_query ht hI]
  exact L.bose.query_mono ht le_rfl (by simpa)

lemma output (hs : IsBand s)
    {j : Plane} (hu : ∀ r ∈ D.J, u ≤ temp r j)
    (ht : 0 < t) {c : B} {k : ℝ} (hc : Score L c k)
    (he : ∀ r ∈ s, t - k ≤ r * (u - v))
    (hx : W.Has (L.query D.I S (up b) j t) x) :
    W.Has (L.layer D S b (rise b v s)) (scale c x) := by
  refine (World.has_pull (f := sc L S c) (a := up b) |>.mp (hx.mono ?_)).2
  have h := (hs.window_rise b v).toRadial
  rw [layer_pull h le_rfl hc, layer, Probe.focus_le_iff D.le (L.bose.tap_le_query ht.le),
    L.bose.res_query ht.le D.le]
  apply le_trans (b := q L D.J S b u t) _ (L.bose.query_mono ht.le le_rfl (by simpa))
  rw [← raster_line ht]
  apply raster_mono (radial_bend h le_rfl hc.nonneg) (radial_line ht)
  intro r hr
  have hlo := sub_le_self b (div_nonneg hc.nonneg hr.le)
  unfold bend line
  by_cases hrs : r ∈ s
  · rw [rise_of_mem _ _ hrs, ← max_sub_sub_right, ← max_assoc, max_eq_left hlo]
    apply max_le_max_left
    have := (div_le_iff₀' hr).mpr (he r hrs)
    rw [sub_div] at this
    linarith only [this]
  rw [rise_of_notMem _ _ hrs, max_eq_left hlo]
  exact le_max_left ..

/-- One term of the localized product. -/
lemma term (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (hs : IsBand s) (z : Pair I J D.J) (hz : ∀ r ∈ s, z.reaches r t)
    {c d : B} (hc : Score L c u) (hd : Score L d v)
    (hx : 0 < z.left.score + u ∧
      W.Has (q L I S b z.left.height (z.left.score + u)) x)
    (hy : 0 < z.right.score + v ∧
      W.Has (q L J T b z.right.height (z.right.score + v)) y) :
    W.Has (L.layer D V b (rise b t s)) (product β (scale c x) (scale d y)) := by
  have h := L.bose.has_query_bilin β hx.1.le hy.1.le
    (input hI hx.1.le z.temp_left hx.2)
    (input hJ hy.1.le z.temp_right hy.2)
  refine (output hs z.temp_lower (add_pos hx.1 hy.1) (hc.mul hd) ?_ h).congr ?_
  · intro r hr
    rw [add_add_add_comm, add_sub_cancel_right]
    exact (hz r hr).le
  · filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd
    funext w
    dsimp only [scale, sc, product]
    rw [β.scale_l, β.scale_r, L.red_mul hc hd, V.scale_mul_apply]

lemma local_term (hI : I ≤ D.I) (hJ : J ≤ D.I) (hf : Radial u f) (hg : Radial v g)
    (hx : W.Has (L.raster I S u f) x) (hy : W.Has (L.raster J T v g) y)
    (hs : IsBand s) {M : Set (Pair I J D.J)} (hM : M.Finite)
    (h : ∀ z ∈ M, ∀ r ∈ s, z.reaches r t)
    (hcov : ∀ x y, 0 ≤ x → 0 ≤ y → ∃ z ∈ M, z.left.eligible f x ∧ z.right.eligible g y) :
    ∀ᶠ b in atBot, W.Has (L.layer D V b (rise b t s)) (product β x y) := by
  have : Finite M := hM
  filter_upwards [localize hf (fun z : M => z.val.left) W I S,
    localize hg (fun z : M => z.val.right) W J T] with b h₁ h₂
  let P := L.layer D V b (rise b t s)
  refine h₁ (fun x => W.Has P (product β x y)) ?_ ?_ x hx
  · intro x z hx hz
    exact (hx.add hz).congr (Eventually.of_forall fun i => funext fun w => by simp [product])
  intro r hr c k hc x hx
  refine h₂ (fun y => W.Has P (product β (scale c x) y)) ?_ ?_ y hy
  · intro y z hy hz
    exact (hy.add hz).congr (Eventually.of_forall fun i => funext fun w => by simp [product])
  intro s hs' d l hd y hy
  obtain ⟨z, hz, h₁, h₂⟩ := hcov r s hr hs'
  exact term β hI hJ hs z (h z hz) hc hd (hx ⟨z, hz⟩ h₁) (hy ⟨z, hz⟩ h₂)

lemma tap_le (hf : Radial u f) (hu : a ≤ u) :
    Probe.tap (up a) ≤ L.raster I S u f :=
  (Probe.tap_mono (up_le hu)).trans (tap_le_raster hf)

lemma product_lsc (hf : Radial u f) (hg : Radial v g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v) (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (he : EnergyLe I J D.J f g h)
    (hf' : LowerSemicontinuous f) (hg' : LowerSemicontinuous g)
    (hx : W.Has (L.raster I S u f) x) (hy : W.Has (L.raster J T v g) y) :
    W.Has (L.layer D V a h) (product β x y) := by
  have ht : W.Has (Probe.tap (up a) : L.Screen D.I V) (product β x y) := by
    obtain ⟨h₁, h₂⟩ := World.has_tap.mp (hx.mono (tap_le hf hu))
    obtain ⟨k₁, k₂⟩ := World.has_tap.mp (hy.mono (tap_le hg hv))
    exact World.has_tap.mpr ⟨(h₁.mono hI).map₂ (k₁.mono hJ) (fun _ x y => β.f x y),
      h₂.map₂ k₂ (fun _ x y => β.f x y)⟩
  refine World.has_of_approx ht.typed ?_
  intro ε hε
  let μ := L.μShape D.J V 1
  let p j := W.Has (L.layer D V a j) (product β x y)
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ h j ≤ ε by
    obtain ⟨j, hj, hj', hne⟩ := this
    refine ⟨_, hj', ?_⟩
    rw [layer_defect hh hj, Asymptotic.const_le]
    exact hne
  refine approx_of_local μ hh p ?_ ?_ ?_ hε
  · unfold p; rw [layer_const]; exact ht
  · intro _ _ hi hj pi pj
    unfold p; rw [← layer_sup hi hj, World.has_sup]
    exact ⟨pi, pj⟩
  · intro r hr t _ ht'
    obtain ⟨s, M, hs, hs', hM, hz, hcov⟩ := finite_menu he hf hg hf' hg' hr ht'
    obtain ⟨b, hb, hb'⟩ := ((eventually_le_atBot a).and
      (local_term β hI hJ hf hg hx hy hs hM hz hcov)).exists
    have h := (hs.window_rise b t).toRadial
    refine ⟨_, h.raise hb, ?_, ?_⟩
    · unfold p; rw [← layer_raise h hb, World.has_sup]
      exact ⟨hb', ht⟩
    · filter_upwards [hs'] with x hx
      rw [rise_of_mem _ _ hx]
      exact (le_max_right ..).trans (le_max_right ..)

/-- Bilinear profile rule for measurable inputs. -/
theorem read_product_le (hf : Radial u f) (hg : Radial v g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v) (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (he : EnergyLe I J D.J f g h)
    {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {x : ∀ i, X i → S.X (L.R i)} {y : ∀ i, X i → T.X (L.R i)}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i))
    (hy : ∀ᶠ i in U B, (A i).Typed J (y i))
    (hz : ∀ᶠ i in U B, (A i).Typed D.I (fun w => β.f (x i w) (y i w))) :
    ((L.layer D V a h).read (fun i w => β.f (x i w) (y i w)) : Read L.series A) ≤
      (L.raster I S u f).read x ⊔ (L.raster J T v g).read y := by
  rw [Read.le_iff_ub_zero]
  refine Read.ub_of_approx fun ε hε => ?_
  obtain ⟨f', h₁, k₁, l₁, n₁⟩ := exists_lsc (L.μShape I S 1) hf (half_pos hε)
  obtain ⟨g', h₂, k₂, l₂, n₂⟩ := exists_lsc (L.μShape J T 1) hg (half_pos hε)
  have ub := (Probe.read_ub hx (L.raster I S u f') (L.raster I S u f)).sup
    (Probe.read_ub hy (L.raster J T v g') (L.raster J T v g))
  refine (ub.mono ?_ le_rfl).weaken ?_
  · rw [Read.le_iff]
    intro W x
    rw [World.sees_sup, World.sees_read hx, World.sees_read hy, World.sees_read hz]
    rintro ⟨⟨a, hx⟩, _, hy⟩
    exact ⟨a, product_lsc β h₁ h₂ hh hu hv hI hJ (he.mono l₁ l₂ (fun _ _ => le_rfl)) k₁ k₂ hx hy⟩
  · rw [raster_defect h₁ hf, raster_defect h₂ hg, zero_add, ← map_add, Asymptotic.const_le]
    exact (add_le_add n₁ n₂).trans_eq (add_halves _)

end OAI.NumberTheory.Beal.LocalModel.H
