module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski
import OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Basic
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Defs
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Det
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Minima
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Padics.Complex
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import OAI.NumberTheory.Beal.NeutralSubstitution.Denominators
public import OAI.NumberTheory.Beal.Spectral
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm
public import OAI.NumberTheory.Transcendence.Arith.Place.Product

section
-- merged from OAI.NumberTheory.Beal.NeutralSubstitution.Minkowski

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge
open Module (finrank)

/-- A (two-entry) row. -/
abbrev Row (R : Type*) := Fin 2 → R

private theorem small {g : Place K → Row K → ℝ} (hg : Good g)
    {E} (hE : Rounds g E) :
    ∃ x ≠ 0, x ∈ ball g (cost g / 2 + (loss 2 E + fieldLoss K + mean E)) := by
  have hn : finrank K (Row K) = 2 := by simp [Row]
  have hs := (hg.sum_minHeight hE).2
  rw [hn] at hs
  norm_num [Finset.sum_range_succ] at hs
  have hm : minHeight g 0 ≤ minHeight g 1 :=
    hg.discrete.minimum_mono zero_le_one (by rw [hn]; decide)
  obtain ⟨x, -, hx, hx'⟩ := hg.discrete.exists_eq (i := 0) (by rw [hn]; decide)
  obtain ⟨c, hc, hx''⟩ := hg.represent hE x
  exact ⟨c • x, smul_ne_zero hc hx, ball_mono (by rw [hx']; linarith) hx''⟩

/-- Bounds parallel to a frame. The two rows need not be orthogonal. -/
structure Box (K : Type) where
  b : Fin 2 → Row K
  w : Fin 2 → ℝ

namespace Box

omit [NumberField K] in
/-- Standard box. -/
def std : Box K := ⟨Pi.basisFun K _, 0⟩

variable (B : Box K) (v : FinPlace K)

omit [NumberField K] in
def det : K := B.b 0 0 * B.b 1 1 - B.b 0 1 * B.b 1 0

omit [Field K] [NumberField K] in
def vol : ℝ := ∑ i, B.w i

def UnitDet : Prop := v.abv B.det = 1

def Exact : Prop := ∀ i, ∃ a : K, v.abv a = exp (B.w i)

def Contains (x : Row K) : Prop :=
  ∃ c : Fin 2 → K, (∀ i, v.abv (c i) ≤ exp (B.w i)) ∧ x = ∑ i, c i • B.b i

omit [NumberField K] in
private lemma det_eq : (Pi.basisFun K _).det B.b = B.det := by
  simp only [Pi.basisFun_repr, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, det, mul_comm]

@[simp] lemma unitDet_std : UnitDet std v := by simp [UnitDet, det, std]

omit [NumberField K] in
@[simp] lemma vol_std : (std : Box K).vol = 0 := by simp [std, vol]

@[simp] lemma exact_std : Exact std v := fun _ => ⟨1, by simp [std]⟩

lemma integral_std {x : Row K} (h : Contains std v x) (i : Fin 2) :
    v.abv (x i) ≤ 1 := by
  obtain ⟨c, hc, rfl⟩ := h
  simpa [std, Finset.sum_apply, Pi.single_apply] using hc i

local notation "stdBasis" => Pi.basisFun K (Fin 2)

private lemma gauge (hd : B.UnitDet v) :
    ∃ g, IsGauge v.place g ∧ logDet v.place g stdBasis ≤ -B.vol ∧
      (B.Exact v → ∀ x, ∃ a : K, v.abv a = g x) ∧
      (B = std → g = Gauge.sup v.place) ∧ ∀ x, g x ≤ 1 → B.Contains v x := by
  rw [UnitDet, ← det_eq] at hd
  obtain ⟨b, hb⟩ := exists_basis_det stdBasis (x := B.b) (by
    intro h
    rw [h, map_zero] at hd
    exact zero_ne_one hd)
  let g (x : Row K) := ⨆ i, exp (-B.w i) * v.abv (b.repr x i)
  have hs : IsSeminorm v.place g :=
    isSeminorm_iSup (fun i =>
      ((isSeminorm_abv v.place).comp (b.coord i)).scale (exp_pos _).le)
      (fun _ => Set.finite_range _ |>.bddAbove)
  have hl x i : v.abv (b.repr x i) ≤ exp (B.w i) * g x := by
    rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
    exact le_ciSup (f := fun i => exp (-B.w i) * v.abv (b.repr x i))
      (Set.finite_range _ |>.bddAbove) i
  obtain ⟨c, hc⟩ := exists_exp_upper (exp ∘ B.w)
  have hg : IsGauge v.place g := isGauge_of_basis hs b c fun x i =>
    (hl x i).trans (mul_le_mul_of_nonneg_right (hc i) (hs.nonneg x))
  refine ⟨g, hg, ?_, ?_, ?_, ?_⟩
  · have hd' : abv v.place ((stdBasis).det b) = 1 := by rw [hb]; exact hd
    have h := hg.logDet_change stdBasis b
    rw [hd', log_one, add_zero] at h
    rw [← h, vol, ← Finset.sum_neg_distrib]
    refine hg.logDet_le_of_basis b _ fun i => ciSup_le fun j => ?_
    by_cases h : i = j
    · simp [h]
    · simp [h, (exp_pos _).le]
  · intro e x
    choose a ha using e
    simpa [Gauge.sup, g, ha, exp_neg] using
      sup_mem_value v.place (fun i => (a i)⁻¹ * b.repr x i)
  · rintro rfl
    have hb' : b = stdBasis := DFunLike.coe_injective hb
    funext x
    simp [g, hb', std, Gauge.sup]
  · intro x hx
    exact ⟨_, fun i => (hl x i).trans (mul_le_of_le_one_right (exp_pos _).le hx),
      by rw [← hb, b.sum_repr]⟩

/-- Minkowski bound.

Given local boxes with frames of unit determinant at the finite places, find
a simultaneous nonzero row whose archimedean size (sup norm) is controlled
by mean log-volume. The constant is uniform if the radii are realizable off
a fixed finite set; the boxes are standard off a variable finite set. -/
lemma minkowski (A : Set (FinPlace K)) (hA : A.Finite) :
    ∃ C : ℝ, ∀ (F : FinPlace K → Box K),
      (∀ᶠ v in cofinite, F v = std) →
      (∀ v, (F v).UnitDet v) →
      (∀ v ∉ A, (F v).Exact v) →
      ∀ {r : Place K → ℝ} {m}, HasMean r m →
        (∀ v, r (.fin v) ≤ (F v).vol) → (∀ v, r (.inf v) ≤ 0) →
        ∃ x : Row K, x ≠ 0 ∧ (∀ v, (F v).Contains v x) ∧
          ∀ (v : InfinitePlace K) (i : Fin 2), v (x i) ≤ exp (C - m / 2) := by
  obtain ⟨E, -, -, hE⟩ := exists_roundBudget _ (hA.image Place.fin)
  refine ⟨loss 2 E + fieldLoss K + mean E, ?_⟩
  intro F hc hd he r m hm hf hi
  choose g hg hd' he' hc' hbox using fun v => (F v).gauge v (hd v)
  let G : Place K → Row K → ℝ
    | .inf v => Gauge.sup (.inf v : Place K)
    | .fin v => g v
  have hG : Good G := by
    refine good_of_eventuallyEq ?_ good_sup (Place.eventually_iff_fin.mpr ?_)
    · rintro (v | v)
      · exact isGauge_sup _
      · exact hg v
    · exact hc.mono hc'
  have hcst : cost G ≤ -m := by
    refine (hG.hasMean_logDet stdBasis).le hm.neg ?_
    rintro (v | v)
    · exact (logDet_sup_le_zero _).trans (neg_nonneg.mpr <| hi v)
    · exact (hd' v).trans (neg_le_neg (hf v))
  have heG := hE G hG.nonneg (by
    rintro (v | v) hv hi
    · simp at hi
    · exact he' v (he v fun h => hv ⟨v, h, rfl⟩))
  obtain ⟨x, hx, hx'⟩ := small hG heG
  refine ⟨x, hx, fun v => hbox v x ?_, fun v i => ?_⟩
  · simpa [arch] using hx' (.fin v)
  · refine (Gauge.le_sup (.inf v : Place K) x i).trans <|
      (hx' (.inf v)).trans <| exp_le_exp.mpr ?_
    rw [arch_eq (by simp)]
    linarith

end Box
end OAI.NumberTheory.Beal.NeutralSubstitution
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

open OAI.NumberTheory.Transcendence.Arith.Gauge Spectral

section mean

/-- A function supported at finite places in `S`. -/
def finitePart (S : Finset (FinPlace K)) (f : FinPlace K → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v ∈ S then f v else 0

lemma finitePart_mean (S : Finset (FinPlace K)) (f : FinPlace K → ℝ) :
    HasMean (finitePart S f) (∑ v ∈ S, v.place.weight * f v) := by
  have hl : Light (finitePart S f) := by
    rw [light_iff_eventually, Place.eventually_iff_fin]
    filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
    exact ite_eq_right hv
  refine ⟨hl, ?_⟩
  have hs : Function.HasFiniteSupport (fun v => v.weight * finitePart S f v) :=
    hl.hasFiniteSupport.mul_right _
  rw [mean_place, Place.finsum_split hs]
  simp only [finitePart, mul_zero, Finset.sum_const_zero, zero_add]
  rw [finsum_eq_sum_of_support_subset _ (s := S)]
  · exact Finset.sum_congr rfl fun v hv => by simp [hv]
  · intro v hv
    by_contra h
    change v ∉ S at h
    exact hv (by simp [h])

/-- A function supported over `P`. -/
def primePart (P : Finset Nat.Primes) (f : Nat.Primes → ℝ) : Place K → ℝ
  | .inf _ => 0
  | .fin v => if v.resPrime ∈ P then f v.resPrime else 0

variable (K) in
lemma primePart_mean (P : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    HasMean (primePart (K := K) P f) (∑ p ∈ P, f p) := by
  let g : Option Nat.Primes → ℝ
    | none => 0
    | some p => if p ∈ P then f p else 0
  have hs : Function.support g ⊆ ↑(P.image some) := by
    rintro (_|p) h
    · exact (h rfl).elim
    · by_cases hp : p ∈ P
      · exact Finset.mem_image_of_mem _ hp
      · exact (h (ite_eq_right hp)).elim
  have hf : Function.HasFiniteSupport g := Finset.finite_toSet _ |>.subset hs
  rw [show primePart P f = (fun v : Place K => g v.base) by funext v; cases v <;> rfl]
  refine ⟨Place.hasFiniteSupport_base hf, ?_⟩
  rw [mean_place, Place.weighted_base K hf, finsum_eq_sum_of_support_subset _ hs,
    Finset.sum_image (Option.some_injective _).injOn]
  exact Finset.sum_congr rfl fun _ hp => ite_eq_left hp

lemma finite_primes (P : Finset Nat.Primes) :
    {v : FinPlace K | v.resPrime ∈ P}.Finite :=
  P.finite_toSet.preimage' (fun p _ =>
    (FinPlace.finite_resPrime K p.val).subset fun _ h => congrArg Subtype.val h)

/-- Large denominator places avoid any exceptional set. -/
lemma denominators_eventually (I : Band) {Q : FinPlace K → Prop} (h : ∀ᶠ v in cofinite, Q v) :
    ∃ B : ℝ, ∀ D : Band, B ≤ D.lo → ∀ v, v.resPrime ∈ denominators I D → Q v := by
  obtain ⟨a, ha⟩ := ((eventually_cofinite.mp h).image
    (fun v => (v.resPrime.val : ℝ))).bddAbove
  obtain ⟨B, hB⟩ := denominators_large I (a + 1)
  refine ⟨B, fun D hD v hv => ?_⟩
  by_contra hq
  exact (hB D hD _ hv).not_gt ((ha ⟨v, hq, rfl⟩).trans_lt (lt_add_one _))

end mean

/-- Flag coefficient budgets (in log units). -/
def flagRate (F : Flag) (D : Band) (i : Fin 2) : ℝ :=
  if i = 0 then D.lo * (F.w / 2) else -D.hi * (F.w / 2)

def flagBox (F : Flag) (D : Band) : Box K :=
  ⟨fun i j => (F.mat i j : K), flagRate F D⟩

omit [NumberField K] in
lemma flagBox_det (F : Flag) (D : Band) :
    (flagBox (K := K) F D).det = 1 := by
  simpa [flagBox, Box.det, Matrix.det_fin_two] using congrArg (Int.cast (R := K)) F.det

lemma flagBox_unit (F : Flag) (D : Band) (v : FinPlace K) :
    (flagBox F D).UnitDet v := by simp [Box.UnitDet, flagBox_det]

omit [NumberField K] in
lemma flagBox_vol (F : Flag) (D : Band) :
    (flagBox (K := K) F D).vol = (D.lo - D.hi) * (F.w / 2) := by
  simp [Box.vol, flagBox, Fin.sum_univ_two, flagRate, sub_eq_add_neg, add_mul]

lemma flagBox_mono {F : Flag} {D D' : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (h : D' ≤ D) :
    (flagBox F D').Contains v x := by
  obtain ⟨c, hc, hx⟩ := hx
  refine ⟨c, fun i => (hc i).trans <| exp_le_exp.mpr ?_, hx⟩
  have hw := div_nonneg F.w_nonneg zero_le_two
  obtain ⟨hl, hu⟩ := Band.le_iff.mp h
  simp only [flagBox, flagRate]
  split <;> gcongr

lemma flagBox_bound {F : Flag} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) (i) :
    v.abv (x i) ≤ exp (D.lo * (F.w / 2)) := by
  obtain ⟨c, hc, rfl⟩ := hx
  have hb (j) : v.abv (c j * (F.mat j i : K)) ≤ exp (D.lo * (F.w / 2)) := by
    rw [map_mul]
    have hm : v.abv (F.mat j i : K) ≤ 1 := by simpa using v.abv_le_one (F.mat j i)
    refine (mul_le_of_le_one_right (v.abv.nonneg _) hm).trans <| (hc j).trans ?_
    apply exp_le_exp.mpr
    simp only [flagBox, flagRate]
    split
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right
        ((neg_nonpos.mpr D.hi_pos.le).trans D.pos.le) (div_nonneg F.w_nonneg zero_le_two)
  rw [Fin.sum_univ_two, Pi.add_apply]
  exact (v.isNonarchimedean _ _).trans (max_le (hb 0) (hb 1))

lemma flagBox_cross {F : Flag} {D : Band} {v : FinPlace K} {x : Row K}
    (hx : (flagBox F D).Contains v x) :
    v.abv (F.cross x) ≤ exp (-D.hi * (F.w / 2)) := by
  obtain ⟨c, hc, hx⟩ := hx
  have : F.cross x = c 1 := by
    have hd := flagBox_det (K := K) F D
    simp [hx, Flag.cross, flagBox, Fin.sum_univ_two, Flag.α, Box.det] at hd ⊢
    linear_combination c 1 * hd
  rw [this]
  exact hc 1

variable (s : Input K) (φ : FinPlace K → Gal(K/ℚ))

/-- Local permitted row at a denominator place. -/
def Loose (v : FinPlace K) (x : Row K) : Prop :=
  ∃ (a : K) (b : Row K), v.abv a ≤ exp (2 * log v.resPrime.val) ∧
    (∀ i, v.abv (b i) ≤ 1) ∧ ∀ i, x i = a * s.L (s.slot (φ v)) i + b i

lemma loose_of_integral {v : FinPlace K} {x : Row K} (h : ∀ i, v.abv (x i) ≤ 1) :
    Loose s φ v x :=
  ⟨0, x, by simpa using (exp_pos _).le, h, by simp⟩

lemma Loose.bound {v : FinPlace K} {x : Row K} {s : Input K} {φ}
    (hx : Loose s φ v x) (i) :
    v.abv (x i) ≤ exp (2 * log v.resPrime.val) := by
  obtain ⟨a, b, ha, hb, hx⟩ := hx
  rw [hx i]
  refine (v.isNonarchimedean _ _).trans (max_le ?_ ((hb i).trans ?_))
  · rw [map_mul]
    exact (mul_le_of_le_one_right (v.abv.nonneg _) (v.abv_le_one _)).trans ha
  · exact one_le_exp_iff.mpr (mul_nonneg zero_le_two (prime_log_pos _).le)

lemma eventually_loose_box :
    ∀ᶠ v in cofinite, ∃ B : Box K, B.UnitDet v ∧ B.Exact v ∧
      B.vol = 2 * log v.resPrime.val ∧ (∀ x, B.Contains v x → Loose s φ v x) := by
  obtain ⟨i, hi⟩ : ∃ i, (s.x i : K) ≠ 0 := by
    by_contra! h
    exact s.x_ne_zero (funext fun i => Subtype.ext (h i))
  have hu : ∀ᶠ v : FinPlace K in cofinite, ∀ τ, v.abv (s.L (s.slot τ) i) = 1 :=
    eventually_all.mpr fun τ => Place.eventually_iff_fin.mp
      (Place.eventually_one (by rw [s.slot_eq]; exact (map_ne_zero _).mpr hi))
  filter_upwards [hu] with v hv
  let B : Box K :=
    { b := ![fun j => (s.L (s.slot (φ v)) j : K), Pi.single (1-i) 1]
      w := ![2 * log v.resPrime.val, 0] }
  refine ⟨B, ?_, ?_, by simp [B, Box.vol, Fin.sum_univ_two], ?_⟩
  · fin_cases i <;> simpa [Box.UnitDet, Box.det, B] using hv (φ v)
  · intro j
    fin_cases j
    · refine ⟨((v.resPrime.val : K)⁻¹)^2, ?_⟩
      simp [v.abv_resPrime, B, two_mul, exp_add, sq, exp_log (prime_pos _)]
    · exact ⟨1, by simp [B]⟩
  · rintro x ⟨c, hc, rfl⟩
    refine ⟨c 0, c 1 • B.b 1, hc 0, ?_, fun j => by rw [Fin.sum_univ_two]; rfl⟩
    intro j
    by_cases hj : j = 1 - i
    · simpa [B, hj] using hc 1
    · simp [B, hj]

variable (S : Finset (FinPlace K)) (D : Band)

/-- The local requirements on an auxiliary row at a finite place. -/
structure Local (v : FinPlace K) (x : Row K) : Prop where
  flag : v ∈ S → (flagBox (s.flag v) D).Contains v x
  integral : v ∉ S → v.resPrime ∉ denominators s.band D → ∀ i, v.abv (x i) ≤ 1
  loose : v ∉ S → Loose s φ v x

/-- The requirements, with discount `d` at infinity. -/
structure Admits (d : ℝ) (D : Band) (x : Row K) : Prop where
  ne : x ≠ 0
  small : ∀ (v : InfinitePlace K) i, v (x i) ≤ exp (-D.hi * d)
  fin : ∀ v, Local s φ S D v x

variable {s φ S D} in
lemma Admits.restrict {d : ℝ} {D' : Band} {x : Row K} (h : Admits s φ S d D x)
    (hd : 0 ≤ d) (hD : D' ≤ D) : Admits s φ S d D' x where
  ne := h.ne
  small v i := (h.small v i).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (Band.le_iff.mp hD).2) hd))
  fin v := {
    flag hv := flagBox_mono ((h.fin v).flag hv) hD
    integral hv hp := (h.fin v).integral hv (fun he => hp (denominators_anti _ hD he))
    loose := (h.fin v).loose }

def denRate : Place K → ℝ :=
  primePart (denominators s.band D) (fun p => 2 * log p.val)

lemma denRate_mean : HasMean (denRate s D) (2 * denLog s.band D) := by
  rw [denLog, Finset.mul_sum]
  exact primePart_mean K _ _

lemma denRate_nonneg (v : FinPlace K) : 0 ≤ denRate s D (.fin v) := by
  rw [denRate, primePart]
  split
  · exact mul_nonneg zero_le_two (prime_log_pos _).le
  · exact le_rfl

variable {s φ S D} in
lemma Local.bound {v : FinPlace K} {x : Row K} (h : Local s φ S D v x) (hv : v ∉ S) (i) :
    v.abv (x i) ≤ exp (denRate s D (.fin v)) := by
  rw [denRate, primePart]
  split
  · exact (h.loose hv).bound _
  · rw [exp_zero]
    exact h.integral hv ‹_› _

def flagTotal : ℝ := ∑ v ∈ S, v.place.weight * ((s.flag v).w / 2)

def flagPart : Place K → ℝ := finitePart S (fun v => (s.flag v).w / 2)

lemma flagPart_mean : HasMean (flagPart s S) (flagTotal s S) := finitePart_mean S _

lemma one_box_bound :
    ∃ C B : ℝ, ∀ (D : Band), B ≤ D.lo → ∀ (d : ℝ),
      C - (2 * denLog s.band D + (D.lo - D.hi) * flagTotal s S) / 2 ≤ -D.hi * d →
      ∃ x, Admits s φ S d D x := by
  obtain ⟨C, hC⟩ := Box.minkowski _ S.finite_toSet
  have hns := S.finite_toSet.eventually_cofinite_notMem
  obtain ⟨B, hB⟩ := denominators_eventually s.band (hns.and (eventually_loose_box s φ))
  refine ⟨C, B, ?_⟩
  intro D hD d hd
  have h (v : FinPlace K) :
      ∃ F : Box K, F.UnitDet v ∧ (v ∉ S → F.Exact v) ∧
        denRate s D (.fin v) + (D.lo - D.hi) * flagPart s S (.fin v) ≤ F.vol ∧
        (v ∉ S → v.resPrime ∉ denominators s.band D → F = Box.std) ∧
        (∀ x, F.Contains v x → Local s φ S D v x) := by
    simp only [denRate, primePart, flagPart, finitePart]
    by_cases hp : v.resPrime ∈ denominators s.band D
    · obtain ⟨hn, F, hu, he, hv, hl⟩ := hB D hD v hp
      change v ∉ S at hn
      refine ⟨F, hu, fun _ => he, by simp [hp, hn, hv], by simp [hp], fun x hx => ?_⟩
      exact ⟨fun h => (hn h).elim, fun _ h => (h hp).elim, fun _ => hl _ hx⟩
    by_cases hv : v ∈ S
    · refine ⟨flagBox (s.flag v) D, flagBox_unit .., by simp [hv],
        by simp [hv, hp, flagBox_vol], by simp [hv], fun x hx => ?_⟩
      exact ⟨fun _ => hx, fun h => (h hv).elim, fun h => (h hv).elim⟩
    · refine ⟨Box.std, by simp, by simp, by simp [hv, hp], by simp, fun x hx => ?_⟩
      have hi := Box.integral_std _ hx
      exact ⟨fun h => (hv h).elim, fun _ _ => hi, fun _ => loose_of_integral _ _ hi⟩
  choose F hu he hv hs hl using h
  obtain ⟨x, hx, hf, hi⟩ := hC F
    ((hns.and ((finite_primes _).eventually_cofinite_notMem)).mono
      (fun v h => hs v h.1 h.2))
    hu he ((denRate_mean s D).add ((flagPart_mean s S).const_mul (D.lo - D.hi))) hv
    (by simp [denRate, primePart, flagPart, finitePart])
  exact ⟨x, hx, fun v i => (hi v i).trans (exp_le_exp.mpr hd), fun v => hl v _ (hf v)⟩

open scoped Topology

/-- For any discount strictly below the width, we get an auxiliary row on
every sufficiently narrow and high band. -/
lemma admits_one (hpnt : PrimeEstimate.Result) {d : ℝ} (hd : d < s.band.width) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ hg : 0 < g,
      ∀ᶠ t in atTop, ∃ x, Admits s φ S d (logBand hg t) x := by
  obtain ⟨C, B, h⟩ := one_box_bound s φ S
  have hnear : ∀ᶠ g in 𝓝 (0 : ℝ),
      0 - (2 * (1 / s.band.lo - exp g / s.band.hi) +
        (1 - exp g) * flagTotal s S) / 2 < -exp g * d := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simp [Band.width] at hd ⊢
    linarith
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (hnear.and (gt_mem_nhds s.band.len_pos))]
    with g hg'
  intro hg
  have hlim := (tendsto_const_nhds (x := C) |>.div_atTop tendsto_exp_atTop).sub
    ((((denLog_limit hpnt s.band hg hg'.2).const_mul 2).add_const
      ((1 - exp g) * flagTotal s S)).div_const 2)
  filter_upwards [hlim.eventually_le_const hg'.1,
    tendsto_exp_atTop.eventually (eventually_ge_atTop B)] with t ht hB
  refine h _ hB _ ?_
  rw [logBand_lo, logBand_hi]
  field_simp at ht ⊢
  linarith

end OAI.NumberTheory.Beal.NeutralSubstitution
