module

public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.ValuationSubrings
public import OAI.NumberTheory.Vojta.Comparison.LineBundle
public import OAI.NumberTheory.Vojta.FixedRank.Statements
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import Mathlib.Algebra.Algebra.Hom.Rat
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
public import OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobian
import OAI.NumberTheory.EffectiveVojta.Geometry.GenericPoint
import OAI.NumberTheory.Vojta.FixedRank.Comparison

section
-- merged from OAI.NumberTheory.EffectiveVojta.Geometry.GenericPointInequality

/-!
# Height inequality at a generic point

Each local cost records one logarithmic term per place of the internal
number field. At a place above a fixed rational place, `trim` discards
bounded errors. At a moving place it leaves each term unchanged.

`FrameCost` compares local heights with a frame of the line bundle.
`ContactCost` bounds the contribution of places centered in the divisor.
The height and contact tests produce costs satisfying these conditions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Geometry

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
  {X : Scheme.{0}}

/-- Nonnegative local cost covering each moving place centered in the boundary. -/
structure ContactCost (x : X.pt (M.ty F)) (D : Set X) (c : M.Cost F) : Prop where
  nonneg : 0 ≤ c
  step_le (v : M.Place F) (hv : v.Moving) (z : X.pt v.O)
      (hz : z.map (algebraMap v.O (M.ty F)) = x) (h : z.support ∈ D) :
    v.step ≤ c v

/-- Matches the log of a local frame, after trimming. -/
def FrameCost (x : X.pt (M.ty F)) (L : X.Line) (g : M.Cost F) : Prop :=
  ∀ (v : M.Place F) (z : X.pt v.O), z.map (algebraMap v.O (M.ty F)) = x →
    ∀ (u : X.Rawˣ), L.RegAt z.support u.val →
      v.trim (g v) = v.trim (M.logAbs (x.eval u) v)

/-- Height obtained by averaging local prices. -/
def AdelicPrice (x : X.pt (M.ty F)) (L : X.Line) (h : M.R) : Prop :=
  ∃ g : M.Cost F, M.mean g = h ∧ FrameCost x L g

/-- Sheaf version. -/
def Price (x : X.pt (M.ty F)) (L : X.Modules) (h : M.R) : Prop :=
  ∀ {A : X.Line}, Vojta.Comparison.Represents A L → AdelicPrice x A h

variable (M F)

/-- Bound for the log canonical height at a generic point of bounded degree. -/
def GenericPointInequality : Prop :=
  ∀ (_hdeg : ∃ n : ℕ, M.degree F ≤ n)
    {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} (π : X ⟶ Sp k)
    [IsProper π] [Smooth π] [IsIntegral X]
    {D : X.IdealSheafData} (_hD : Vojta.HasNormalCrossings D)
    {A : X.Modules} (_hline : Vojta.IsLine A) (_hb : Vojta.Big π A)
    {x : X.pt (M.ty F)} (_hx : x.support = genericPoint X)
    {p q : M.R} (_hp : Price x (Vojta.FixedRank.logCanonicalBundle π D) p) (_hq : Price x A q)
    {c} (_hc : ContactCost x D.support c) {ε : ℚ} (_he : 0 < ε)
    {r : M.R} (_hr : Unlimited r ∨
      (0 < topologicalKrullDim X ∧ ∃ n : ℕ, -(n : M.R) ≤ r)),
    p ≤ M.mean c + M.disc F + ε * q + r

end OAI.NumberTheory.EffectiveVojta.Geometry
end

end

section
-- merged from OAI.NumberTheory.EffectiveVojta.Geometry.HeightCosts

/-!
# Frame prices

If `x` is centered at `z`, then a nonvanishing section regular at `z.support` has
(trimmed) log size at most that of a local frame. This is enough to
identify `Price` for generating tuples. Prices for tensor quotients
follow, as does descent along a proper morphism.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Geometry
open ManySortedModel

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
  {X Y : Scheme.{0}} {x : X.pt (M.ty F)} {v : M.Place F}

public lemma exists_center {k : Type} [Field k] [NumberField k]
    (π : X ⟶ Sp k) [IsProper π] (x : X.pt (M.ty F)) (v : M.Place F) :
    ∃ z : X.pt v.O, z.map (algebraMap v.O (M.ty F)) = x := by
  let i := (π.pt x).toRingHom
  have hi (a) : i a ∈ v.O :=
    v.algebraic_mem_O (IsAlgebraic.algHom i.toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic a))
  obtain ⟨z, -, hz⟩ := (π.existsUnique_val (Sp.pt (i.codRestrict v.O hi)) x (by
    rw [Sp.pt_map]
    exact (Sp.pt_toRingHom _).symm)).exists
  exact ⟨z, hz⟩

public lemma eval_unit_ne_zero {K : Type} [Field K] (x : X.pt K) (u : X.Rawˣ) : x.eval u ≠ 0 :=
  (u.isUnit.map x.eval).ne_zero

variable {z : X.pt v.O} {L : X.Line} {s : X.Raw} {u : X.Rawˣ}

public lemma trim_eval_unit
    (hz : z.map (algebraMap v.O (M.ty F)) = x)
    (hs : X.RegAt z.support s) (hs' : IsUnit (s z.support)) :
    x.eval s ≠ 0 ∧ v.trim (M.logAbs (x.eval s) v) = 0 := by
  rw [← hz, z.eval_map_of_reg _ _ hs]
  exact (v.isUnit_O _).mp (hs'.map z.evalOs)

public lemma trim_eval_le_frame
    (hz : z.map (algebraMap v.O (M.ty F)) = x)
    (hs : L.RegAt z.support s) (hs' : x.eval s ≠ 0)
    (hu : L.RegAt z.support u.val) :
    v.trim (M.logAbs (x.eval s) v) ≤ v.trim (M.logAbs (x.eval u) v) := by
  let t := (u⁻¹).val * s
  have ht : X.RegAt z.support t := hu.frame_iff'.mp hs
  have ht' : x.eval t ≠ 0 := by
    unfold t; rw [map_mul]
    exact mul_ne_zero (eval_unit_ne_zero x _) hs'
  rw [← show u.val * t = s from u.mul_inv_cancel_left s, map_mul,
    M.logAbs_mul (eval_unit_ne_zero x _) ht', Cost.add_apply, map_add]
  refine add_le_of_nonpos_right (v.mem_O.mp ?_)
  rw [← hz, z.eval_map_of_reg _ _ ht]
  exact (z.eval t).property

private lemma trim_eval_eq_frame
    (hz : z.map (algebraMap v.O (M.ty F)) = x)
    (hs : L.RegAt z.support s) (hs' : IsUnit (s z.support))
    (hu : L.RegAt z.support u.val) :
    x.eval s ≠ 0 ∧ v.trim (M.logAbs (x.eval s) v) = v.trim (M.logAbs (x.eval u) v) := by
  let t := (u⁻¹).val * s
  have ht : X.RegAt z.support t := hu.frame_iff'.mp hs
  obtain ⟨ht', h⟩ := trim_eval_unit hz ht
    ((Pi.isUnit_iff.mp (u⁻¹).isUnit z.support).mul hs')
  rw [← show u.val * t = s from u.mul_inv_cancel_left s, map_mul,
    M.logAbs_mul (eval_unit_ne_zero x _) ht', Cost.add_apply, map_add, h, add_zero]
  exact ⟨mul_ne_zero (eval_unit_ne_zero x _) ht', rfl⟩

/-- A tuple generating `L` computes its price as projective height.
`g` is the cost of the evaluated tuple, scaled globally by `u`. -/
public lemma AdelicPrice.generated
    {ι : Type*} (s : ι → X.Raw) (reg : ∀ i, L.Reg (s i))
    (gen : ∀ p, ∃ i, IsUnit (s i p))
    (u : M.ty F) (hu : u ≠ 0)
    (g : M.Cost F) (hg : ∀ v, IsGreatest {r | ∃ i, x.eval (s i) ≠ 0 ∧
      M.logAbs (u * x.eval (s i)) v = r} (g v)) :
    AdelicPrice x L (M.mean g) := by
  refine ⟨g - M.logAbs u, ?_, ?_⟩
  · rw [M.mean_sub, M.mean_logAbs, sub_zero]
  · intro v z hz t ht
    rw [Cost.sub_apply, map_sub]
    apply le_antisymm
    · -- No section contributes more than the frame.
      obtain ⟨i, hi, he⟩ := (hg v).1
      rw [← he, M.logAbs_mul hu hi, Cost.add_apply, map_add, add_sub_cancel_left]
      exact trim_eval_le_frame hz (reg i _) hi ht
    · -- Some section contributes exactly the frame.
      obtain ⟨i, hi⟩ := gen z.support
      obtain ⟨h, he⟩ := trim_eval_eq_frame hz (reg i _) hi ht
      rw [le_sub_iff_add_le', ← he, ← map_add]
      apply v.trim_mono
      exact (hg v).2 ⟨i, h, by rw [M.logAbs_mul hu h, Cost.add_apply]⟩

open Vojta Vojta.Comparison

public lemma Price.descend (f : Y ⟶ X) [IsProper f]
    {y : Y.pt (M.ty F)} {L : X.Modules} {h : M.R}
    (hp : Price y (pb f L) h) :
    Price (f.pt y) L h := by
  intro A r
  obtain ⟨g, hg, hc⟩ := hp (r.pull f)
  refine ⟨g, hg, ?_⟩
  intro v z hz u hu
  obtain ⟨w, rfl, hw⟩ := (f.existsUnique_val z y hz.symm).exists
  rw [y.eval_pt f]
  exact hc v w hw (Units.map f.rawMap.toMonoidHom u) (hu.pull f _)

public lemma Price.cancel {L P N : X.Modules} {p n : M.R}
    (hP : Price x P p) (hN : Price x N n)
    (hNline : Vojta.IsLine N) (hiso : Nonempty (Vojta.tensor L N ≅ P)) :
    Price x L (p - n) := by
  intro A r
  obtain ⟨B, r'⟩ := isLine_iff_exists_representation.mp hNline
  obtain ⟨g, rfl, hg⟩ := hN r'
  obtain ⟨k, rfl, hk⟩ := hP ((r.mul r').trans hiso.some)
  refine ⟨k - g, M.mean_sub .., ?_⟩
  intro v z hz u hu
  obtain ⟨t, ht⟩ := B.exists_frame' z.support
  rw [Cost.sub_apply, map_sub, hg v z hz t ht, hk v z hz (u * t) (hu.mul ht),
    Units.val_mul, map_mul, M.logAbs_mul (eval_unit_ne_zero x _) (eval_unit_ne_zero x _),
    Cost.add_apply, map_add, add_sub_cancel_right]

end OAI.NumberTheory.EffectiveVojta.Geometry

end

/-!
# The generic point inequality from arithmetic Jacobians

Every rational function value has height bounded by a standard multiple
of the height `q` of a big line bundle, up to a limited term. If the
additive term `r` is unlimited, so is `H = ε * q + r`. In positive
dimension the same conclusion holds when `r` is bounded below by a
standard integer. Indeed, some rational function value at the generic
point is transcendental, so Northcott's theorem in bounded degree
forces `q` to be unlimited.

On a resolution, a logarithmic chart at the center of each place
gives two bounds. After trimming, the contact cost bounds the Jacobian
penalty. The discrepancy section compares the local frame with the
Jacobian of the chart. Averaging and applying the number field
Jacobian estimate at scale `H` gives the inequality.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.Geometry

universe u

variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
  [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]
  {k : Type} [Field k] [NumberField k]
  {X Y : Scheme.{0}}

open ManySortedModel
open Vojta.Geometry Vojta.Geometry.ArithmeticJacobian.Bridge
open OAI.NumberTheory.EffectiveVojta.Transfer

/- Compare height of a rational function via two sections t and s in A^n.
Locally bound log max with log price of local frame; saturating via
`mean_trim_le` gives the assertion. -/
private lemma big_height [M.Saturated] [IsIntegral X]
    (π : X ⟶ Sp k) [IsProper π]
    {x : X.pt (M.ty F)} (hx : x.support = genericPoint X)
    {A : X.Line} (hA : Big A) {q} (hq : AdelicPrice x A q)
    (a : X.Fn) :
    ∃ n b : ℕ, 0 < n ∧ M.height (x.evalFn hx a) ≤ n * q + b := by
  obtain ⟨n, hn, s, t, hs, ht, hs', ht'⟩ := big_eval_ratio π hx hA a
  obtain ⟨g, rfl, hg⟩ := hq
  have localBound (v : M.Place F) :
      v.trim (((M.logAbs (x.evalFn hx a) ⊔ 0) + M.logAbs (x.eval s)) v) ≤ v.trim ((n • g) v) := by
    obtain ⟨z, hz⟩ := exists_center π x v
    obtain ⟨u, hu⟩ := A.exists_frame' z.support
    have hu' : (A ^ n).RegAt z.support ((u ^ n).val) := by
      rw [Units.val_pow_eq_pow_val]
      exact hu.pow n
    have h : v.trim ((n • g) v) = v.trim (M.logAbs (x.eval ((u ^ n).val)) v) := by
      rw [Units.val_pow_eq_pow_val, map_pow, M.logAbs_apply, map_pow, M.log_pow,
        ← M.logAbs_apply, Cost.nsmul_apply, ← nsmul_eq_mul, ← nsmul_eq_mul,
        map_nsmul, map_nsmul, hg v z hz u hu]
    rw [h, Cost.add_apply, Cost.sup_apply, Cost.zero_apply]
    rcases le_or_gt (M.logAbs (x.evalFn hx a) v) 0 with hle | hpos
    · rw [sup_eq_right.mpr hle, zero_add]
      exact trim_eval_le_frame hz (hs _) hs' hu'
    · have ha : x.evalFn hx a ≠ 0 := by
        intro ha
        rw [ha, M.logAbs_zero, Cost.zero_apply] at hpos
        exact lt_irrefl _ hpos
      rw [sup_eq_left.mpr hpos.le, ← Cost.add_apply, ← M.logAbs_mul ha hs', ← ht']
      exact trim_eval_le_frame hz (ht _) (by rw [ht']; exact mul_ne_zero ha hs') hu'
  obtain ⟨b, hb⟩ := M.mean_trim_le localBound
  rw [M.mean_add, M.mean_logAbs, add_zero, ← M.height_eq_mean, M.mean_nsmul] at hb
  exact ⟨n, b, hn, hb⟩

/- H = ε q + r must be unlimited. If r is unlimited, even the comparison
with height at 0 suffices. In positive dimension, use a transcendental value
and Northcott. -/
private lemma scale [M.Saturated]
    (northcott : Northcott M F) (hdeg : ∃ n : ℕ, M.degree F ≤ n)
    [IsIntegral X] (π : X ⟶ Sp k) [IsProper π]
    {x : X.pt (M.ty F)} (hx : x.support = genericPoint X)
    {A : X.Line} (hA : Big A) {q} (hq : AdelicPrice x A q)
    {ε : ℚ} (he : 0 < ε) {r : M.R}
    (hr : Unlimited r ∨ (0 < topologicalKrullDim X ∧ ∃ n : ℕ, -(n : M.R) ≤ r)) :
    Unlimited (ε * q + r) ∧ ∀ a, Modest (ε * q + r) (M.height (x.evalFn hx a)) := by
  have he' : (0 : M.R) < ε := by exact_mod_cast he
  have hb := big_height π hx hA hq
  have hr' : ∃ n : ℕ, -(n : M.R) ≤ r :=
    hr.elim (fun h => ⟨0, by simpa using h.pos.le⟩) And.right
  obtain ⟨t, ht⟩ := hr'
  -- An upper bound on H controls all heights.
  have bound {T B : M.R} (hT : 1 ≤ T) (hm : Modest T B) (h : ε * q + r ≤ B) (a) :
      Modest T (M.height (x.evalFn hx a)) := by
    obtain ⟨n, b, -, hineq⟩ := hb a
    have hq' : q ≤ (ε : M.R)⁻¹ * (B + t) :=
      (le_inv_mul_iff₀ he').mpr (by linarith only [h, ht])
    apply Modest.of_le _ (M.height_nonneg _) (hineq.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hq' (by positivity)) _))
    rw [← Rat.cast_inv]
    exact ((Limited.natCast n).mul_modest ((Limited.ratCast _).mul_modest
      (hm.add ((Limited.natCast t).modest_of_one_le hT)))).add
      ((Limited.natCast b).modest_of_one_le hT)
  have hH : Unlimited (ε * q + r) := by
    intro m
    by_contra! h
    rcases hr with hr | ⟨hdim, -⟩
    · obtain ⟨n, b, hn, hineq⟩ := hb 0
      have hone : (1 : M.R) ≤ n := by exact_mod_cast hn
      apply not_lt_of_ge _ (hr.gt (((Limited.natCast n).mul (Limited.natCast m)).add
        ((Limited.ratCast ε).mul (Limited.natCast b))))
      linarith only [mul_le_mul_of_nonneg_left h (zero_le_one.trans hone),
        mul_nonneg he'.le ((M.height_nonneg _).trans hineq),
        le_mul_of_one_le_left hr.nonneg hone]
    · obtain ⟨a, ha⟩ := exists_transcendental_value π hdim hx
      apply ha
      apply northcott hdeg
      exact modest_one_iff.mp (bound le_rfl (Limited.natCast m).modest_one h a)
  exact ⟨hH, bound hH.one_lt.le (Modest.self hH.nonneg) le_rfl⟩

section Atlas
variable [IsIntegral Y]
  {L : Y.Line} {f : Y ⟶ X} {D : Set X} {c : M.Cost F} {y : Y.pt (M.ty F)}

private lemma trim_penalty
    (hy : y.support = genericPoint Y) (hc : ContactCost (f.pt y) D c)
    {v : M.Place F} {z : Y.pt v.O} (hz : z.map (algebraMap v.O (M.ty F)) = y)
    {n : ℕ} {a : Fin n → Y.Fn}
    (ha : z.support ∉ f ⁻¹' D → ∀ i, UnitAt z.support (a i)) :
    v.trim (penalty (y.evalFn hy ∘ a) v) ≤ v.trim (c v) := by
  have hc0 : 0 ≤ v.trim (c v) := by
    simpa using v.trim_mono (Cost.nonneg_iff.mp hc.nonneg v)
  by_cases hm : v.Moving
  · by_cases h : z.support ∈ f ⁻¹' D
    · apply (v.trim_mono (penalty_le_step ..)).trans
      exact v.trim_mono (hc.step_le v hm (f.pt z) (by rw [← Scheme.pt.pt_map, hz]) h)
    · have hi (i) : M.logAbs ((y.evalFn hy ∘ a) i) v = 0 := by
        obtain ⟨u, hu, he⟩ := ha h i
        rw [Function.comp_apply, ← he, eval_atGen, ← v.trim_moving hm (M.logAbs _ v)]
        exact (trim_eval_unit hz hu (Pi.isUnit_iff.mp u.isUnit _)).2
      rw [penalty_apply, ite_eq_left hi, map_zero]
      exact hc0
  · apply (v.trim_mono (penalty_le_step ..)).trans
    rw [v.trim_step hm]
    exact hc0

variable [CharZero Y.Fn]

private noncomputable def jac (T : Atlas L (f ⁻¹' D)) (a : T.A) :=
  T.b.det (fun i => dlog ℚ (T.f a i))

private lemma eval_frame (T : Atlas L (f ⁻¹' D))
    (hy : y.support = genericPoint Y) (a : T.A) :
    y.eval (T.frame a) = y.eval T.refFrame * y.evalFn hy (jac T a) := by
  rw [jac, ← (T.ratio a).2, eval_atGen, ← map_mul,
    T.refFrame.mul_inv_cancel_left]

/- Placewise comparison: the center chooses our chart.
Compare a local frame u downstairs to the chart frame upstairs using s. -/
private lemma local_gain
    (πY : Y ⟶ Sp k) [IsProper πY]
    (hy : y.support = genericPoint Y) (hc : ContactCost (f.pt y) D c)
    {K : X.Line} {g : M.Cost F} (hg : FrameCost (f.pt y) K g)
    (T : Atlas L (f ⁻¹' D))
    {s : Y.Raw} (hs : (L / f.lineMap K).Reg s) (hs' : y.eval s ≠ 0)
    (v : M.Place F) :
    v.trim ((g - c + M.logAbs (y.eval s) - M.logAbs (y.eval T.refFrame)) v) ≤
    v.trim (gain (y.evalFn hy ∘ jac T) (fun a => y.evalFn hy ∘ T.f a) v) := by
  obtain ⟨z, hz⟩ := exists_center πY y v
  obtain ⟨a, ha, ha'⟩ := T.cover z.support
  obtain ⟨u, hu⟩ := K.exists_frame' (f.pt z).support
  have he := hg v (f.pt z) (by rw [← Scheme.pt.pt_map, hz]) u hu
  have hpen := trim_penalty hy hc hz ha'
  have hreg : L.RegAt z.support (s * f.rawMap u) := by
    simpa only [div_mul_cancel] using (hs _).mul (hu.pull f z.support)
  have hframe := trim_eval_le_frame hz hreg
    (by rw [map_mul, ← y.eval_pt]; exact mul_ne_zero hs' (eval_unit_ne_zero _ _)) ha
  have hjac : y.evalFn hy (jac T a) ≠ 0 := (map_ne_zero _).mpr (T.det_ne_zero a)
  rw [map_mul, ← y.eval_pt, eval_frame T hy, M.logAbs_mul hs' (eval_unit_ne_zero _ _),
    M.logAbs_mul (eval_unit_ne_zero _ _) hjac, Cost.add_apply, Cost.add_apply,
    map_add, map_add, ← he] at hframe
  refine le_trans ?_ (v.trim_mono (le_gain _ _ _ a))
  rw [Function.comp_apply, Cost.sub_apply, Cost.add_apply, Cost.sub_apply,
    map_sub, map_sub, map_add, map_sub]
  linarith only [hframe, hpen]

private lemma atlas_bound
    [Algebra.EssFiniteType ℚ Y.Fn] [M.Saturated]
    (hjac : NumberFieldJacobianBound M F) (hdeg : ∃ n : ℕ, M.degree F ≤ n)
    (πY : Y ⟶ Sp k) [IsProper πY]
    (hy : y.support = genericPoint Y) (hc : ContactCost (f.pt y) D c)
    {K : X.Line} {p} (hp : AdelicPrice (f.pt y) K p)
    (T : Atlas L (f ⁻¹' D))
    {s : Y.Raw} (hs : (L / f.lineMap K).Reg s) (hs' : y.eval s ≠ 0)
    {H} (hH : Unlimited H) (hm : ∀ a, Modest H (M.height (y.evalFn hy a))) :
    p ≤ M.mean c + M.disc F + H := by
  obtain ⟨g, rfl, hg⟩ := hp
  obtain ⟨n, h⟩ := M.mean_trim_le (local_gain πY hy hc hg T hs hs')
  rw [M.mean_sub, M.mean_add, M.mean_sub, M.mean_logAbs, M.mean_logAbs,
    add_zero, sub_zero] at h
  have h' := hjac hdeg H hH _ hm T.b T.f T.nonzero (jac T) (fun _ => rfl) T.det_ne_zero
  have h'' := (h'.add ((Limited.natCast n).little hH).minor).le
  rw [sub_add_eq_add_sub, sub_le_iff_le_add'] at h''
  rw [add_assoc, ← sub_le_iff_le_add']
  exact h.trans h''

end Atlas

/-- Arithmetic Jacobian estimates imply the external geometric inequality. -/
public theorem genericPointInequality_of_numberFieldJacobianBound [M.Saturated]
    (hjac : NumberFieldJacobianBound M F) (northcott : Northcott M F) :
    GenericPointInequality M F := by
  intro hdeg k _ _ X π _ _ _ D hD A hline hb x hx p q hp hq c hc ε he r hr
  obtain ⟨A', hA'⟩ := Vojta.Comparison.isLine_iff_exists_representation.mp hline
  obtain ⟨hH, hm⟩ := scale northcott hdeg π hx
    ((hA'.big_iff π).mp hb) (hq hA') he hr
  obtain ⟨Y, _, f, _, y, hy, rfl, hsubset, _, _, L, T, s, hs, hs'⟩ :=
    resolve ((Vojta.Comparison.normalCrossings_iff π D).mp hD).1 hx
  rw [add_assoc]
  apply atlas_bound hjac hdeg (f ≫ π) hy hc
    (hp (Vojta.FixedRank.represents_logCanonicalBundle π hD)) T hs hs' hH
  intro a
  obtain ⟨b, h⟩ := hsubset (Set.mem_range_self a)
  rw [← h]
  exact hm _

end OAI.NumberTheory.EffectiveVojta.Geometry
