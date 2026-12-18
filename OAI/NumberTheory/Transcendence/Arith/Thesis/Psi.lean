module

public import OAI.NumberTheory.Transcendence.Arith.Thesis.Local
public import OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
public import OAI.NumberTheory.Transcendence.Arith.Place.Product
public import Mathlib.MeasureTheory.Group.FundamentalDomain
import OAI.NumberTheory.Transcendence.Arith.Adele.Ray

section
-- merged from OAI.NumberTheory.Transcendence.Arith.Thesis.Global

/-! # Global tests and twists

Tests here are pure tensors, basic at almost every place.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace RProd

/- Elementary helpers -/

open scoped RestrictedProduct

lemma continuous_tensor {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {A : (i : ι) → Set (X i)} {M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M]
    (ha : ∀ i, IsOpen (A i)) (f : ∀ i, X i → M) (hc : ∀ i, Continuous (f i))
    (h : ∀ᶠ i in cofinite, ∀ x ∈ A i, f i x = 1) :
    Continuous (fun x : Πʳ i, [X i, A i] => ∏ᶠ i, f i (x i)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let S := {i | x i ∈ A i ∧ ∀ y ∈ A i, f i y = 1}
  have hs : Sᶜ.Finite := x.2.and h
  have nh : {y : Πʳ i, [X i, A i] | ∀ i ∈ S, y i ∈ A i} ∈ 𝓝 x :=
    (RestrictedProduct.isOpen_forall_imp_mem ha).mem_nhds fun i hi => hi.1
  have hf : Continuous (fun y : Πʳ i, [X i, A i] => ∏ i ∈ hs.toFinset, f i (y i)) :=
    continuous_finsetProd _ fun i _ => (hc i).comp (RestrictedProduct.continuous_eval i)
  refine hf.continuousAt.congr ?_
  filter_upwards [nh] with y hy
  refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
  rw [hs.coe_toFinset]
  intro i hi his
  exact hi (his.2 _ (hy i his))

end RProd

namespace Adele

instance : MeasurableSpace (Adele K) := borel _
instance : BorelSpace (Adele K) := ⟨rfl⟩

lemma eventually_norm_le (x : Adele K) : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1 := by
  filter_upwards [x.eventually_mem, Place.eventually_not_isInf] with v h hv
  exact (v.mem_subring _).mp h hv

/-- Product of local size bounds. -/
def height (x : Adele K) : ℝ := ∏ᶠ v, max 1 (Place.moduleCharacter v (x v))

@[fun_prop] lemma continuous_height : Continuous (height (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subring (fun v x => max 1 (Place.moduleCharacter v x))
  · intro v; fun_prop
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  exact max_eq_left (pow_le_one₀ (norm_nonneg x) ((v.mem_subring _).mp hx hv))

lemma finite_height (x : Adele K) :
    HasFiniteMulSupport (fun v => max 1 (Place.moduleCharacter v (x v))) :=
  show ∀ᶠ v in cofinite, max 1 (Place.moduleCharacter v (x v)) = 1 by
    filter_upwards [x.eventually_norm_le] with v hv
    exact max_eq_left (pow_le_one₀ (norm_nonneg _) hv)

lemma one_le_height (x : Adele K) : 1 ≤ x.height :=
  one_le_finprod (fun _ => le_max_left ..)

lemma height_pos (x : Adele K) : 0 < x.height :=
  zero_lt_one.trans_le x.one_le_height

end Adele

namespace Idele

instance : MeasurableSpace (Idele K) := borel _
instance : BorelSpace (Idele K) := ⟨rfl⟩

lemma eventually_norm_eq (t : Idele K) : ∀ᶠ v in cofinite, ‖(t v).val‖ = 1 := by
  filter_upwards [t.eventually_mem, Place.eventually_not_isInf] with v h hv
  exact (v.mem_subgroup _).mp h hv

lemma finite_moduleCharacter (t : Idele K) :
    HasFiniteMulSupport (fun v : Place K => v.moduleCharacter (t v)) :=
  show ∀ᶠ v : Place K in cofinite, v.moduleCharacter (t v) = 1 by
    filter_upwards [t.eventually_norm_eq] with v hv
    simp [Place.moduleCharacter_def, hv]

/-- Idelic norm. -/
def moduleCharacter : Idele K →* ℝ where
  toFun t := ∏ᶠ v : Place K, v.moduleCharacter (t v)
  map_one' := by
    change ∏ᶠ v : Place K, v.moduleCharacter 1 = 1
    simp
  map_mul' t u := by
    change ∏ᶠ v : Place K, v.moduleCharacter ((t v).val * (u v).val) = _
    simp_rw [map_mul]
    exact finprod_mul_distrib t.finite_moduleCharacter u.finite_moduleCharacter

lemma moduleCharacter_def (t : Idele K) :
    moduleCharacter t = ∏ᶠ v : Place K, v.moduleCharacter (t v) := rfl

lemma moduleCharacter_pos (t : Idele K) : 0 < moduleCharacter t :=
  lt_of_le_of_ne (finprod_nonneg fun _ => Place.moduleCharacter_nonneg ..)
    ((Group.isUnit t).map moduleCharacter).ne_zero.symm

@[fun_prop] lemma continuous_moduleCharacter : Continuous (moduleCharacter (K := K)) := by
  apply RProd.continuous_tensor Place.isOpen_subgroup
    (fun v x => v.moduleCharacter x)
  · intro v; fun_prop
  filter_upwards [Place.eventually_not_isInf] with v hv x hx
  rw [Place.moduleCharacter_def, (v.mem_subgroup _).mp hx hv, one_pow]

@[simp] lemma moduleCharacter_diag (x : Kˣ) : moduleCharacter (diag x) = 1 := by
  simp_rw [moduleCharacter_def, diag_apply_val, Place.moduleCharacter_def, Place.norm_algebraMap]
  exact Place.finprod_abv_pow_deg x.ne_zero

@[simp] lemma moduleCharacter_single (v : Place K) (x : v.Completionˣ) :
    moduleCharacter (single v x) = v.moduleCharacter x := by
  rw [moduleCharacter_def, finprod_eq_single _ v, single_same]
  intro w h
  rw [single_ne h, Units.val_one, map_one]

/-- Normalized on some compact neighborhood box (suffices by uniqueness of Haar
up to scale). -/
def CorrectVolume (μ : Measure (Idele K)) : Prop :=
  ∃ B : ∀ v : Place K, Set v.Completionˣ, (∀ v, IsCompact (B v)) ∧
    (∀ v, B v ∈ 𝓝 1) ∧ (∀ᶠ v in cofinite, B v = v.subgroup) ∧
    μ {x | ∀ v, x v ∈ B v} = ∏ᶠ v : Place K, v.dmul (B v)

/-- Restricted product multiplicative Haar. -/
def dmul (K : Type*) [Field K] [NumberField K] : Measure (Idele K) :=
  if h : ∃ μ : Measure (Idele K), μ.IsHaarMeasure ∧ CorrectVolume μ
  then h.choose else Measure.haar

instance : (dmul K).IsHaarMeasure := by
  unfold dmul
  split
  · next h => exact h.choose_spec.1
  · infer_instance

variable (K) in
/-- Choice of fundamental domain for principal ideles. -/
def fund : Set (Idele K) :=
  Classical.epsilon fun s => IsFundamentalDomain ((diag (K := K)).range) s (dmul K)

variable (K) in
def classSlice : Measure (Idele K) :=
  (dmul K).restrict (fund K)

/-- Periodization along principal ideles. -/
def periodize {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (f : Idele K → E) (t : Idele K) : E :=
  ∑' x : Kˣ, f (t * diag x)

end Idele

namespace Thesis

variable (K) in
abbrev Tests := ∀ v : Place K, v.Completion → ℂ

/-- Pure tensor. -/
def tensor {M : Type*} [CommMonoid M]
    (f : ∀ v : Place K, v.Completion → M) (x : Adele K) : M :=
  ∏ᶠ v, f v (x v)

def tensorMul {M : Type*} [CommMonoid M]
    (f : ∀ v : Place K, v.Completionˣ → M) (t : Idele K) : M :=
  ∏ᶠ v, f v (t v)

structure Test (f : Tests K) : Prop where
  each : ∀ v : Place K, v.Test (f v)
  basic : ∀ᶠ v in cofinite, f v = v.basic

def hat (f : Tests K) : Tests K :=
  fun v => v.fourier (f v)

def dilate (f : Tests K) (t : Idele K) : Tests K :=
  fun v x => f v ((t v).val * x)

variable {f : Tests K}

lemma Test.eventually_one (hf : Test f) :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, f v x = 1 := by
  filter_upwards [hf.basic, Place.eventually_not_isInf] with v hv hv' x hx
  rw [hv]
  exact Place.basic_eq_one _ ((v.mem_subring _).mp hx hv')

lemma Test.finite (hf : Test f) (x : Adele K) :
    HasFiniteMulSupport (fun v => f v (x v)) :=
  show ∀ᶠ v in cofinite, f v (x v) = 1 by
    filter_upwards [hf.eventually_one, x.eventually_mem] with v hv hx
    exact hv _ hx

lemma Test.continuous (hf : Test f) : Continuous (tensor f) :=
  RProd.continuous_tensor Place.isOpen_subring f (fun v => (hf.each v).continuous) hf.eventually_one

lemma Test.dilate (hf : Test f) (t : Idele K) : Test (Thesis.dilate f t) where
  each v := (hf.each v).dilate (t v)
  basic := by
    filter_upwards [hf.basic, t.eventually_norm_eq] with v hv ht
    funext x
    rw [Thesis.dilate, hv, Place.basic_dilate _ ht]

/-- Theta sum, including zero. -/
def theta (f : Tests K) (t : Idele K) : ℂ :=
  ∑' x : K, tensor f (t.toAdele * algebraMap K (Adele K) x)

end Thesis

namespace Thesis

def unitOf {F : Type*} [GroupWithZero F] (x : F) : Fˣ :=
  if h : x ≠ 0 then Units.mk0 x h else 1

@[simp] lemma unitOf_val {F : Type*} [GroupWithZero F] (x : Fˣ) :
    unitOf x.val = x := by
  rw [unitOf, dite_eq_left x.ne_zero]; exact Units.ext rfl

lemma val_unitOf {F : Type*} [GroupWithZero F] {x : F} (hx : x ≠ 0) :
    (unitOf x).val = x := by
  rw [unitOf, dite_eq_left hx]; rfl

lemma continuousAt_unitOf {F : Type*} [NormedField F] {x : F} (hx : x ≠ 0) :
    ContinuousAt unitOf x := by
  rw [Units.isEmbedding_val₀.isInducing.continuousAt_iff]
  exact continuousAt_id.congr (by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (val_unitOf hy).symm)

end Thesis
open Thesis

namespace CFT

/-- Test on local units. -/
def Char.unitTest (v : Place K) (χ : Char v.Completionˣ) (x : v.Completion) : ℂ :=
  if ‖x‖ = 1 then (χ (unitOf x) : ℂ) else 0

lemma Char.unitTest_val (v : Place K) (χ : Char v.Completionˣ) (x : v.Completionˣ) :
    χ.unitTest v x = if ‖x.val‖ = 1 then (χ x : ℂ) else 0 := by simp [unitTest]

lemma Char.test_unitTest (v : FinPlace K) (χ : Char (Place.fin v).Completionˣ) :
    (Place.fin v).Test (χ.unitTest (Place.fin v)) := by
  constructor
  · rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : ‖x‖ = 1
    · have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by simp [hx])
      have ho : IsOpen (Metric.sphere (0 : (Place.fin v).Completion) 1) :=
        IsUltrametricDist.isOpen_sphere _ one_ne_zero
      filter_upwards [ho.mem_nhds (x := x) (by simpa),
        (continuousAt_unitOf hx0).eventually
          (χ.locallyConstant.eventually_eq (unitOf x))] with y hy hχ
      simp [unitTest,hx,show ‖y‖ = 1 by simpa using hy,hχ]
    filter_upwards [continuous_norm.continuousAt.eventually (eventually_ne_nhds hx)]
      with y hy
    simp [unitTest,hx,hy]
  · refine .of_support_subset_isCompact (isCompact_sphere 0 1) ?_
    intro x hx
    by_contra hn
    exact hx (ite_eq_right (by simpa using hn))

namespace Hecke

variable (ψ : Hecke K)

/-- χ times |·|^s. -/
def zetaTwist (s : ℂ) : Idele K →* ℂ where
  toFun t := (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s
  map_one' := by simp
  map_mul' t u := by
    rw [map_mul, map_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
      (Idele.moduleCharacter_pos _).le (Idele.moduleCharacter_pos _).le]
    exact mul_mul_mul_comm (ψ t : ℂ) (ψ u : ℂ) _ _

lemma zetaTwist_apply (s : ℂ) (t) :
    ψ.zetaTwist s t = (ψ t : ℂ) * (Idele.moduleCharacter t : ℂ)^s := rfl

@[fun_prop] lemma continuous_zetaTwist (s : ℂ) : Continuous (ψ.zetaTwist s) :=
  (continuous_subtype_val.comp ψ.continuous).mul
    ((Complex.continuous_ofReal.comp Idele.continuous_moduleCharacter).cpow continuous_const
      (fun t => Complex.ofReal_mem_slitPlane.mpr (Idele.moduleCharacter_pos t)))

@[simp] lemma zetaTwist_diag (s) (x : Kˣ) : ψ.zetaTwist s (Idele.diag x) = 1 := by
  simp [zetaTwist_apply]

def localTwist (v : Place K) (s : ℂ) : v.Completionˣ →* ℂ :=
  (ψ.zetaTwist s).comp (Idele.single v)

lemma localTwist_apply (v : Place K) (s) (x) :
    ψ.localTwist v s x = (ψ.component v x : ℂ) * (v.moduleCharacter x : ℂ)^s := by
  rw [localTwist, MonoidHom.comp_apply, zetaTwist_apply, Idele.moduleCharacter_single]
  rfl

@[fun_prop] lemma continuous_localTwist (v : Place K) (s : ℂ) :
    Continuous (ψ.localTwist v s) :=
  (ψ.continuous_zetaTwist s).comp (Idele.continuous_single v)

/-- Local zeta integral. -/
def localZeta (v : Place K) (f : v.Completion → ℂ) (s : ℂ) : ℂ :=
  ∫ x : v.Completionˣ, f x * ψ.localTwist v s x ∂v.dmul

end Hecke
end CFT
end OAI.NumberTheory.Transcendence.Arith
end
end

end

/-! # Global additive character and separation

We use archimedean coordinates given by ordinary field trace; they suffice to
prove separation modulo the principal adeles and boundedness of local dual
balls. Also prove existence of compact representatives.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K]

open Function

namespace Thesis

/-- Product of the archimedean completions. -/
abbrev ArchPart (K : Type*) [Field K] [NumberField K] :=
  ∀ w : InfinitePlace K, (Place.inf w).Completion

namespace ArchPart

open Place.Infinity

def tr (x : ArchPart K) : ℝ :=
  ∑ w, localTrace w (x w)

@[fun_prop] lemma continuous_tr : Continuous (tr (K := K)) := by
  unfold tr; fun_prop

lemma tr_diag (x : K) :
    tr (algebraMap K (ArchPart K) x) = Algebra.trace ℚ K x := by
  have emb : (Algebra.trace ℚ K x : ℝ) = ∑ σ : K →+* ℂ, (σ x).re := by
    have h := trace_eq_sum_embeddings (K := ℚ) (x := x) ℂ
    rw [← (RingHom.equivRatAlgHom K ℂ).sum_comp (fun σ => σ x)] at h
    simpa using congrArg Complex.re h
  rw [emb, tr, ← Finset.sum_fiberwise _ InfinitePlace.mk (fun σ => (σ x).re)]
  refine Finset.sum_congr rfl fun w _ => ?_
  change _ * (embedding w (algebraMap K _ x)).re = _
  rw [embedding_algebraMap, ← InfinitePlace.card_filter_mk_eq w, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun σ h => ?_
  rw [← (Finset.mem_filter.mp h).2]
  rcases InfinitePlace.embedding_mk_eq σ with h|h
  · rw [h]
  · rw [h]; rfl

lemma expand {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℚ K) (x : ArchPart K) :
    ∑ i, tr (x * algebraMap K _ (b i)) • algebraMap K _ (b.traceDual i) = x := by
  refine (Place.denseRange_algebraMap_pi Place.inf_injective).induction_on x
    (isClosed_eq (by fun_prop) continuous_id) ?_
  intro y
  have e := congrArg (algebraMap K (ArchPart K)) (b.traceDual.sum_repr y)
  simpa only [← map_mul, tr_diag, map_sum, Module.Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, map_rat_smul, Rat.cast_smul_eq_qsmul] using e

def denomBound (v : FinPlace K) : ℝ :=
  max 1 (⨆ i, v.abv ((integralBasis K).traceDual i))

lemma one_le_denomBound (v : FinPlace K) : 1 ≤ denomBound v := le_max_left ..

lemma eventually_denomBound : ∀ᶠ v : FinPlace K in cofinite, denomBound v = 1 := by
  have h : ∀ᶠ v : FinPlace K in cofinite, ∀ i, v.abv ((integralBasis K).traceDual i) ≤ 1 :=
    eventually_all.mpr fun i =>
      Place.eventually_iff_fin.mp (Place.eventually_le_one ((integralBasis K).traceDual i))
  filter_upwards [h] with v hv
  exact max_eq_left (ciSup_le hv)

lemma of_integral_trace (x : ArchPart K)
    (h : ∀ a : 𝓞 K, phase (tr (x * algebraMap K _ (a : K))) = 1) :
    ∃ y : K, algebraMap K _ y = x ∧
      ∀ v : FinPlace K, ‖algebraMap K v.place.Completion y‖ ≤ denomBound v := by
  choose z hz using fun i => (phase_eq_one _).mp (h ((RingOfIntegers.basis K) i))
  refine ⟨∑ i, z i • (integralBasis K).traceDual i, ?_, fun v => ?_⟩
  · rw [map_sum]
    refine Eq.trans ?_ (expand (integralBasis K) x)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, integralBasis_apply, hz, Int.cast_smul_eq_zsmul]
  · rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (zero_le_one.trans (one_le_denomBound v)) fun i _ => ?_
    rw [map_zsmul]
    refine (IsUltrametricDist.norm_zsmul_le ..).trans ?_
    rw [Place.norm_algebraMap]
    exact le_max_of_le_right (le_ciSup (finite_range (fun i => v.abv ((integralBasis K).traceDual i))).bddAbove i)

variable (K) in
lemma compact_reps :
    ∃ s : Set (ArchPart K), IsCompact s ∧
      ∀ x, ∃ a : 𝓞 K, x - algebraMap K _ (a : K) ∈ s := by
  let g (r : Module.Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ) : ArchPart K :=
    ∑ i, r i • algebraMap K _ ((integralBasis K) i)
  refine ⟨g '' Icc 0 1, isCompact_Icc.image ?_, fun x => ?_⟩
  · unfold g; fun_prop
  let c := fun i => tr (x * algebraMap K _ ((integralBasis K).traceDual i))
  refine ⟨∑ i, ⌊c i⌋ • (RingOfIntegers.basis K) i, fun i => Int.fract (c i),
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩
  have hc : g c = x := by
    simpa only [Module.Basis.traceDual_traceDual] using expand (integralBasis K).traceDual x
  unfold g
  simp_rw [Int.fract, sub_smul, Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) hc ?_
  simp only [integralBasis_apply, map_zsmul, map_sum,
    Int.cast_smul_eq_zsmul]

end ArchPart

lemma phase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phase.map_add_eq_mul, ih]

lemma outside_finset {ι : Type*} {P : ι → Prop} (h : ∀ᶠ i in cofinite, P i) :
    ∃ s : Finset ι, ∀ i ∉ s, P i := by
  have hf : {i | ¬P i}.Finite := h
  exact ⟨hf.toFinset, by simp⟩

lemma prod_psiFin {x : ∀ v : FinPlace K, (Place.fin v).Completion} {y : K}
    (hx : ∀ᶠ v in cofinite, ‖x v‖ ≤ 1) (hy : Congruent y x) :
    ∏ᶠ v, psiFin v (x v) = phase (-(Algebra.trace ℚ K y : ℝ)) := by
  obtain ⟨s,hs⟩ := outside_finset hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)]
  swap
  · intro v hv
    by_contra hn
    exact hv (psiFin_eq_one _ _ (hs v hn))
  choose z hz using fun v => exists_representative v (x v)
  have hsum : Congruent (∑ v ∈ s, z v) x := by
    intro w
    have h : ‖algebraMap K _ (∑ v ∈ s, z v) - (if w ∈ s then x w else 0)‖ ≤ 1 := by
      rw [map_sum, ← Finset.sum_pi_single, ← Finset.sum_sub_distrib]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
        (fun v _ => hz v w)
    by_cases hw : w ∈ s
    · rwa [ite_eq_left hw] at h
    rw [ite_eq_right hw, sub_zero] at h
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h (by rw [norm_neg]; exact hs w hw))
  rw [hy.phase_eq hsum, map_sum, Rat.cast_sum, ← Finset.sum_neg_distrib, phase_sum]
  exact Finset.prod_congr rfl fun v _ => psiFin_eq _ _ (hz v)

end Thesis
open Thesis

namespace Adele

lemma eventually_norm_le_fin (x : Adele K) :
    ∀ᶠ v : FinPlace K in cofinite, ‖x (.fin v)‖ ≤ 1 :=
  Place.eventually_iff_fin.mp x.eventually_norm_le

lemma eventually_psi :
    ∀ᶠ v : Place K in cofinite, ∀ x ∈ v.subring, v.psi x = 1 :=
  Place.eventually_iff_fin.mpr (Eventually.of_forall fun w x hx =>
    Place.psi_fin_eq_one w x ((Place.mem_subring_fin ..).mp hx))

lemma finite_psi (x : Adele K) :
    HasFiniteMulSupport (fun v => Place.psi v (x v)) :=
  show ∀ᶠ v : Place K in cofinite, v.psi (x v) = 1 by
    filter_upwards [eventually_psi, x.eventually_mem] with v hv hx
    exact hv _ hx

def psi : AddChar (Adele K) ℂ where
  toFun x := ∏ᶠ v, Place.psi v (x v)
  map_zero_eq_one' := by
    change ∏ᶠ v : Place K, v.psi 0 = 1
    simp
  map_add_eq_mul' x y := by
    change ∏ᶠ v, Place.psi v (x v + y v) = _
    simp_rw [AddChar.map_add_eq_mul]
    exact finprod_mul_distrib x.finite_psi y.finite_psi

lemma psi_def (x : Adele K) :
    psi x = ∏ᶠ v, Place.psi v (x v) := rfl

@[fun_prop] lemma continuous_psi : Continuous (psi (K := K)) :=
  RProd.continuous_tensor Place.isOpen_subring _ Place.continuous_psi eventually_psi

@[simp] lemma norm_psi (x : Adele K) : ‖psi x‖ = 1 := by
  change (normHom : ℂ →*₀ ℝ) (psi x) = _
  rw [psi_def, map_finprod _ x.finite_psi]
  simp

@[simp] lemma psi_single (v : Place K) (x) : psi (single v x) = v.psi x := by
  rw [psi_def, finprod_eq_single _ v, single_same]
  intro w hw
  rw [single_ne hw, AddChar.map_zero_eq_one]

def archPart : Adele K →ₐ[K] ArchPart K where
  toFun x w := x (.inf w)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma psi_of_congruent (x : Adele K) (y : K)
    (h : Congruent y (fun v => x (.fin v))) :
    psi x = phase (ArchPart.tr (archPart x) - Algebra.trace ℚ K y) := by
  rw [psi_def, Place.finprod_split x.finite_psi, sub_eq_add_neg,
    AddChar.map_add_eq_mul, ArchPart.tr, phase_sum, ← prod_psiFin x.eventually_norm_le_fin h]
  rfl

@[simp] lemma psi_diag (x : K) : psi (algebraMap K (Adele K) x) = 1 := by
  rw [psi_of_congruent _ x, AlgHom.commutes, ArchPart.tr_diag, sub_self, AddChar.map_zero_eq_one]
  intro v
  simp

/-- Integral at all finite places. -/
def FinIntegral (x : Adele K) : Prop :=
  ∀ v : FinPlace K, ‖x (.fin v)‖ ≤ 1

variable {x y : Adele K}

lemma exists_finIntegral (x : Adele K) :
    ∃ a : K, FinIntegral (x - algebraMap K _ a) := by
  obtain ⟨a,h⟩ := exists_congruent _ x.eventually_norm_le_fin
  exact ⟨a, fun v => (norm_sub_rev ..).trans_le (h v)⟩

lemma finIntegral_diag (a : 𝓞 K) :
    FinIntegral (algebraMap K (Adele K) (a : K)) := by
  intro v
  simpa using v.abv_le_one a

lemma FinIntegral.sub (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x-y) := by
  intro v
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ (- y (.fin v))).trans
    (max_le (hx v) ((norm_neg _).trans_le (hy v)))

lemma FinIntegral.mul (hx : FinIntegral x) (hy : FinIntegral y) :
    FinIntegral (x*y) := fun v =>
  (norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (hx v)).trans (hy v))

lemma FinIntegral.psi_eq (hx : FinIntegral x) : psi x = phase (ArchPart.tr (archPart x)) := by
  rw [psi_of_congruent _ 0]
  · simp
  intro v
  simpa using hx v

variable (K) in
lemma compact_reps :
    ∃ s : Set (Adele K), IsCompact s ∧ ∀ x, ∃ a, x - algebraMap K _ a ∈ s := by
  obtain ⟨s,hc,hs⟩ := ArchPart.compact_reps K
  let U : ∀ v : Place K, Set v.Completion
    | .fin w => (Place.fin w).subring
    | .inf w => (fun x : ArchPart K => x w) '' s
  refine ⟨pi U, isCompact_pi ?_ ?_, fun x => ?_⟩
  · rintro (w|w)
    · exact hc.image (continuous_apply w)
    · exact (Place.fin w).isCompact_subring (by simp)
  · exact Place.eventually_iff_fin.mpr (Eventually.of_forall fun _ => Subset.rfl)
  obtain ⟨a,ha⟩ := exists_finIntegral x
  obtain ⟨b,hb⟩ := hs (archPart (x - algebraMap K _ a))
  refine ⟨a + (b : K), ?_⟩
  rw [map_add, ← sub_sub]
  rintro (w|w)
  · exact ⟨_,hb,rfl⟩
  · exact (Place.mem_subring_fin ..).mpr (ha.sub (finIntegral_diag b) w)

/-- Criterion for being principal up to finite-place error, using integral
frequencies only. -/
lemma near_principal (x : Adele K)
    (h : ∀ a : 𝓞 K, psi (x * algebraMap K _ (a : K)) = 1) :
    ∃ z : K, archPart x = algebraMap K _ z ∧
      ∀ v : FinPlace K, ‖x (.fin v) - algebraMap K _ z‖ ≤ ArchPart.denomBound v := by
  obtain ⟨a,ha⟩ := exists_finIntegral x
  have tr (b : 𝓞 K) : phase (ArchPart.tr
      (archPart (x - algebraMap K _ a) * algebraMap K _ (b : K))) = 1 := by
    rw [← archPart.commutes (b : K), ← map_mul,
      ← (ha.mul (finIntegral_diag b)).psi_eq,
      sub_mul, AddChar.map_sub_eq_div, h b, ← map_mul, psi_diag, div_one]
  obtain ⟨y,hy,hv⟩ := ArchPart.of_integral_trace _ tr
  refine ⟨a+y, ?_, fun v => ?_⟩
  · rw [map_add,hy,map_sub,AlgHom.commutes,add_sub_cancel]
  rw [map_add, ←sub_sub, sub_eq_add_neg (_ - _)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · exact (ha v).trans (ArchPart.one_le_denomBound v)
  · exact (norm_neg _).trans_le (hv v)

lemma norm_le_of_orthogonal (x : Adele K) (hx : archPart x = 0)
    (h : ∀ a : 𝓞 K, psi (x * algebraMap K _ (a : K)) = 1)
    (v : FinPlace K) :
    ‖x (.fin v)‖ ≤ ArchPart.denomBound v := by
  obtain ⟨z,hz,hv⟩ := near_principal x h
  have hz0 := (algebraMap K (ArchPart K)).injective (hz.symm.trans (hx.trans (map_zero _).symm))
  simpa [hz0] using hv v

lemma psi_separates (x : Adele K)
    (h : ∀ a : K, psi (x * algebraMap K _ a) = 1) :
    ∃ z : K, algebraMap K _ z = x := by
  obtain ⟨z,hz,-⟩ := near_principal x (fun a => h a)
  refine ⟨z, (sub_eq_zero.mp ?_).symm⟩
  let y := x - algebraMap K _ z
  have hy : archPart y = 0 := by rw [map_sub, hz, AlgHom.commutes, sub_self]
  change y = 0
  apply ext
  rintro (w|w)
  · exact congrFun hy w
  change y (.fin w) = 0
  have hb (a : K) : ‖y (.fin w)‖ * w.abv a ≤ ArchPart.denomBound w := by
    have hx : archPart (y * algebraMap K _ a) = 0 := by rw [map_mul,hy,zero_mul]
    have h' := norm_le_of_orthogonal _ hx (by
      intro b
      unfold y
      rw [mul_assoc, ← map_mul, sub_mul, AddChar.map_sub_eq_div, h, ← map_mul, psi_diag, div_one]) w
    simpa using h'
  by_contra hn
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt
    (ArchPart.denomBound w / ‖y (.fin w)‖) w.one_lt_step
  obtain ⟨a,ha⟩ := w.exists_abv_eq_step_zpow n
  rw [zpow_natCast] at ha
  rw [← ha, div_lt_iff₀' (norm_pos_iff.mpr hn)] at hn'
  exact hn'.not_ge (hb a)

end Adele

namespace Place

open Metric

variable (w : FinPlace K)

lemma norm_le_of_mem_dualBall (x : (fin w).Completion) (h : x ∈ (fin w).dualBall) :
    ‖x‖ ≤ ArchPart.denomBound w := by
  rw [← Adele.single_same (fin w) x]
  apply Adele.norm_le_of_orthogonal
  · funext v
    exact Adele.single_ne (by simp) x
  · intro a
    rw [mul_comm, Adele.mul_single, Adele.psi_single, mul_comm]
    exact h _ (Adele.finIntegral_diag a w)

lemma closedBall_subset_dualBall :
    closedBall 0 1 ⊆ (fin w).dualBall := by
  intro x hx y hy
  have hx' : ‖x‖ ≤ 1 := by simpa using hx
  exact psi_fin_eq_one w _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hx').trans hy))

lemma eventually_dualBall :
    ∀ᶠ w : FinPlace K in cofinite, (fin w).dualBall = closedBall 0 1 := by
  filter_upwards [ArchPart.eventually_denomBound] with w hw
  refine Subset.antisymm ?_ (closedBall_subset_dualBall w)
  intro x hx
  simpa [hw] using norm_le_of_mem_dualBall w x hx

lemma isCompact_dualBall : IsCompact (fin w).dualBall := by
  apply (isCompact_closedBall 0 (ArchPart.denomBound w)).of_isClosed_subset
  · unfold dualBall
    simp_rw [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  · intro x hx
    simpa using norm_le_of_mem_dualBall w x hx

lemma exists_dual_radius :
    ∃ a : (fin w).Completionˣ, (fin w).dualBall = closedBall 0 ‖a.val‖ := by
  have h1 : 1 ∈ (fin w).dualBall := closedBall_subset_dualBall w (by simp)
  obtain ⟨x,hx,h⟩ := (isCompact_dualBall w).exists_isMaxOn ⟨1,h1⟩ continuous_norm.continuousOn
  have hx' : 1 ≤ ‖x‖ := by simpa using h h1
  have hx0 := zero_lt_one.trans_le hx'
  have hxne := norm_pos_iff.mp hx0
  refine ⟨Units.mk0 x hxne, Subset.antisymm ?_ ?_⟩
  · intro y hy; simpa using h hy
  · intro y hy z hz
    have hb : ‖y / x‖ ≤ 1 := by
      rw [norm_div, div_le_one hx0]; simpa using hy
    rw [show y*z = x*(y/x*z) by field_simp]
    exact hx _ ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hz))

private lemma normalize_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let c := ENNReal.ofReal (positiveOrOne (Real.sqrt (a*b))⁻¹)
    c.toReal * a * (c.toReal * b) = 1 := by
  have hp : 0 < Real.sqrt (a*b) := by positivity
  dsimp
  rw [positiveOrOne, ite_eq_left (inv_pos.mpr hp), ENNReal.toReal_ofReal (inv_pos.mpr hp).le,
    mul_mul_mul_comm, ← sq, inv_pow, Real.sq_sqrt (mul_pos ha hb).le,
    inv_mul_cancel₀ (mul_pos ha hb).ne']

lemma dx_dualBall :
    (fin w).dx.real (closedBall 0 1) * (fin w).dx.real (fin w).dualBall = 1 := by
  let μ : Measure (fin w).Completion := Measure.addHaar
  have hp := measure_closedBall_pos μ 0 zero_lt_one
  have hd := hp.trans_le (measure_mono (closedBall_subset_dualBall w))
  rw [dx, finDx]
  rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply]
  apply normalize_eq
  · exact ENNReal.toReal_pos hp.ne' measure_closedBall_lt_top.ne
  · exact ENNReal.toReal_pos hd.ne' (isCompact_dualBall w).measure_lt_top.ne

lemma eventually_dx :
    ∀ᶠ w : FinPlace K in cofinite, (fin w).dx (closedBall 0 1) = 1 := by
  filter_upwards [eventually_dualBall] with w hw
  have h := dx_dualBall w
  rw [hw] at h
  rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def]
  nlinarith [show 0 ≤ (fin w).dx.real (closedBall 0 1) from measureReal_nonneg]

lemma eventually_dx_subring :
    ∀ᶠ v : Place K in cofinite, v.dx (v.subring : Set _) = 1 := by
  apply eventually_iff_fin.mpr
  filter_upwards [eventually_dx] with w hw
  have e : ((fin w).subring : Set (fin w).Completion) = closedBall 0 1 := by ext; simp
  rwa [e]

end Place
end OAI.NumberTheory.Transcendence.Arith
