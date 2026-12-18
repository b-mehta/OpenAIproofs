module

import OAI.NumberTheory.Transcendence.Curves.Punctured
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Defs
import Mathlib.Topology.Separation.Lemmas
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Comparison

section
-- merged from OAI.NumberTheory.Transcendence.Curves.Integrals.PathMatrix

/-!
# Comparison matrices for paths on a punctured line

Take finitely many distinct punctures, with one form `dz/(z-p)` per
puncture. We define an ordinary (non-tangential) comparison matrix in
this de Rham basis by prescribing the rational structure its columns
span, the rational span of path holonomies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Set

variable {α : Type} (p : α ↪ ℂ)

/-- Domain of the line punctured at the image of `p`. -/
def poleDomain : Set ℂ := (Set.range p)ᶜ

theorem mem_poleDomain (z : ℂ) :
    z ∈ poleDomain p ↔ ∀ a, z ≠ p a := by
  simp [poleDomain, eq_comm]

theorem ne_pole (z : poleDomain p) (a) : (z : ℂ) ≠ p a :=
  (mem_poleDomain ..).mp z.prop a

theorem poleDomain_open [Finite α] : IsOpen (poleDomain p) :=
  (Set.finite_range _).isClosed.isOpen_compl

instance [Finite α] : IsAnalyticCurve (poleDomain p) :=
  .of_isOpen (poleDomain_open p)

instance [Finite α] : PathConnectedSpace (poleDomain p) := by
  let S := (Set.finite_range p).toFinset
  have : poleDomain p = U S := by simp [poleDomain, U, S]
  rw [this]
  infer_instance

/-- The alphabet `dz/(z-p)`. -/
def poleForm (a : α) : OneForm (poleDomain p) :=
  OneForm.ofFun (fun z => ((z : ℂ) - p a)⁻¹) Subtype.val
    (fun _ => (regAt_subtype_val.sub regAt_const).inv (sub_ne_zero.mpr (ne_pole _ _ _)))
    (fun _ => regAt_subtype_val)

theorem poleForm_eval (a : α) {f : ℂ → poleDomain p} {z}
    (hf : HolAt f z) :
    (poleForm p a).eval f z =
      deriv (fun t => (f t : ℂ)) z / ((f z : ℂ) - p a) := by
  rw [poleForm, OneForm.ofFun, OneForm.mul_eval, OneForm.d_eval _ _ hf,
    div_eq_inv_mul]
  rfl

/-- Punctured-line path holonomy. -/
abbrev poleHolonomy {x y : poleDomain p} (b : Bound) (γ : πpath x y) : Series ℂ α b :=
  holonomy b (poleForm p) γ

end OAI.NumberTheory.Transcendence.Curves
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Curves.Integrals.Pole

/-!
# Punctured line matrices

We compute the integrals of dlog and deduce existence of path matrices in
the Tate triangular shape.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic Topology Filter unitInterval

variable {C : Type*} [TopologicalSpace C] [Plots C] {x y : C}

namespace HasPathDerivAt

variable {F : PathFn x ℂ} {ω : (ℂ → C) → ℂ → ℂ}

theorem chain {γ : πpath x y} (h : HasPathDerivAt F γ ω)
    {f : ℂ → ℂ} {d} (hf : HasDerivAt f d (F γ)) :
    HasPathDerivAt (fun _ δ => f (F δ)) γ (fun p z => d * ω p z) := by
  obtain ⟨g, hg, h⟩ := h
  refine ⟨_, hg.comp f, ?_⟩
  rintro p t rfl hp
  exact (hg.self.symm ▸ hf : HasDerivAt f d (g (p t))).comp t (h rfl hp)

theorem branch_continuousAt [IsAnalyticCurve C] {T : Type*} [TopologicalSpace T]
    {p : T → C} {q : ∀ t, πpath x (p t)} {t : T}
    (h : HasPathDerivAt F (q t) ω) (hp : ContinuousAt p t) (hq : BranchAt p q t) :
    ContinuousAt (fun u => F (q u)) t := by
  obtain ⟨g, hg, h⟩ := h
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (p t)
  have : ContinuousAt g (p t) := by
    refine ((h (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
      (e.continuousAt he)).congr ?_
    filter_upwards [e.eventually_left_inv he] with _ h
    exact congrArg g h
  exact (this.comp hp).congr (EventuallyEq.symm (hg.branch hq))

end HasPathDerivAt

@[simp] theorem iteratedIntegral_cast (γ : πpath x y)
    {x' y' : C} (hx : x' = x) (hy : y' = y) (l) :
    iteratedIntegral (γ.cast hx hy) l = iteratedIntegral γ l := by
  subst_vars
  simp

namespace OneForm

/-- Logarithmic differential. -/
def dlog (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0) : OneForm C :=
  mul _ (fun z => (hf z).inv (hne z)) (d f hf)

variable (f : C → ℂ) (hf : ∀ z, HolAt f z) (hne : ∀ z, f z ≠ 0)

theorem dlog_eval {p : ℂ → C} {t} (hp : HolAt p t) :
    (dlog f hf hne).eval p t = deriv (f ∘ p) t / f (p t) := by
  rw [dlog, mul_eval, d_eval _ _ hp, div_eq_inv_mul]

variable [IsAnalyticCurve C]

theorem exp_dlog (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [dlog f hf hne]) = f y / f x := by
  have : Complex.exp (-iteratedIntegral γ [dlog f hf hne]) * f y = f x := by
    revert y
    apply PathFn.unique_all
    · simp
    intro y γ
    refine ⟨_, ?_, .const ..⟩
    refine (((single_deriv ..).chain ((hasDerivAt_id' _).neg.cexp)).mul
      (pathDeriv_of_hol f hf _)).congr ?_
    rintro p t rfl hp
    rw [dlog, mul_eval]
    field_simp [hne]
    simp
  rw [eq_div_iff (hne x), ← this, Complex.exp_neg]
  simp

theorem integral_dlog (p : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) = f (p t) / f (p 0)) :
    iteratedIntegral (.mk p) [dlog f hf hne] = l 1 - l 0 := by
  let g (t) := iteratedIntegral (.mk (p.subpath 0 t)) [dlog f hf hne] - (l t - l 0)
  have hg : Continuous g :=
    Continuous.sub (continuous_iff_continuousAt.mpr (fun t => (single_deriv ..).branch_continuousAt
      (p.continuous.continuousAt) (branchAt_subpath p 0 t))) (hl.sub continuous_const)
  have h : Set.range g ⊆ Set.range (fun n : ℤ => n * tatePeriod) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (g t) = 1 from
      Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (by rw [exp_dlog, he]))
    exact ⟨n, hn.symm⟩
  have eq : g 1 = g 0 :=
    Set.Countable.isTotallyDisconnected (Set.countable_range _) _ h (isPreconnected_range hg)
      (Set.mem_range_self _) (Set.mem_range_self _)
  simpa [g, sub_eq_zero] using eq

end OneForm

theorem single_conjugate [IsAnalyticCurve C] (γ : πpath x y) (δ : πpath y y) (ω) :
    iteratedIntegral ((γ.trans δ).trans γ.symm) [ω] = iteratedIntegral δ [ω] := by
  rw [single_trans, single_trans, add_comm (iteratedIntegral γ _),
    add_assoc, ← single_trans]
  simp

section

variable {α : Type} (p : α ↪ ℂ)

theorem poleForm_eq_dlog (i : α) :
    poleForm p i =
      OneForm.dlog (fun z : poleDomain p => (z : ℂ) - p i)
        (fun _ => regAt_subtype_val.sub regAt_const)
        (fun z => sub_ne_zero.mpr (ne_pole p z i)) := by
  ext f t hf
  rw [OneForm.dlog_eval _ _ _ hf, poleForm_eval _ _ hf]
  simp only [Function.comp_def, deriv_sub_const]

variable [Finite α] {x y : poleDomain p}

theorem exp_single_pole (i) (γ : πpath x y) :
    Complex.exp (iteratedIntegral γ [poleForm p i]) =
      ((y : ℂ) - p i) / ((x : ℂ) - p i) := by
  rw [poleForm_eq_dlog, OneForm.exp_dlog]

theorem single_pole_log (i) (γ : Path x y) (l : I → ℂ) (hl : Continuous l)
    (he : ∀ t, Complex.exp (l t - l 0) =
      ((γ t : ℂ) - p i) / ((γ 0 : ℂ) - p i)) :
    iteratedIntegral (.mk γ) [poleForm p i] = l 1 - l 0 := by
  rw [poleForm_eq_dlog]
  exact OneForm.integral_dlog _ _ _ _ _ hl he

/-- Dlog vanishes around a loop whose image lies in an open disk disjoint from the pole. -/
theorem single_pole_small (i) (γ : Path x x) (a : ℂ)
    (h : ∀ t, ‖(γ t : ℂ) - a‖ < ‖a - p i‖) :
    iteratedIntegral (.mk γ) [poleForm p i] = 0 := by
  have ha : 0 < ‖a - p i‖ := lt_of_le_of_lt (norm_nonneg _) (h 0)
  have h' := norm_pos_iff.mp ha
  let f (z : poleDomain p) := ((z : ℂ) - p i)/(a - p i)
  have hf (z) : f z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (ne_pole p z i)) h'
  rw [single_pole_log p i γ (fun t => Complex.log (f (γ t)))]
  · simp
  · refine (show Continuous (f ∘ γ) by unfold f; fun_prop).clog (fun t => ?_)
    have : ‖f (γ t) - 1‖ < 1 := by
      rw [show f (γ t) - 1 = ((γ t : ℂ) - a)/(a - p i) by unfold f; field_simp; ring]
      rw [norm_div]
      exact (div_lt_one ha).mpr (h t)
    exact Complex.ball_one_subset_slitPlane (by rw [Metric.mem_ball, dist_eq_norm]; exact this)
  · intro t
    rw [Complex.exp_sub, Complex.exp_log (hf _), Complex.exp_log (hf _)]
    exact div_div_div_cancel_right₀ h' _ _

variable [DecidableEq α]

theorem PositiveAround.single_pole (i j : α) (γ : πpath x x)
    (h : PositiveAround (p j) γ) :
    iteratedIntegral γ [poleForm p i] = if i = j then tatePeriod else 0 := by
  split
  · subst j
    obtain ⟨u, y, a, q, hu, -, hq, rfl⟩ := h 1 one_pos
    rw [single_conjugate, single_pole_log p _ _ (fun t => tatePeriod * (t : ℝ)) (by fun_prop)]
    · simp
    intro t
    rw [hq, hq]
    simp [tatePeriod, mul_div_cancel_left₀ _ hu]
  · rename_i ne
    obtain ⟨u, y, a, q, -, hu, hq, rfl⟩ :=
      h ‖p j - p i‖ (norm_pos_iff.mpr (sub_ne_zero.mpr (p.injective.ne (Ne.symm ne))))
    rw [single_conjugate]
    apply single_pole_small _ _ _ (p j)
    intro t
    simpa [hq, Complex.norm_exp] using hu

theorem exists_normal_pole_basis [FreeLine] :
    ∃ b : PathBasis (poleDomain p) α, ∀ (x) (i j : α),
      iteratedIntegral (b.gen x j) [poleForm p i] = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := FreeLine.positive (poleDomain p) p rfl
  exact ⟨b, fun x i j => PositiveAround.single_pole p _ _ _ (h x j)⟩

end

end OAI.NumberTheory.Transcendence.Curves
end
end

end

/-!
# Comparison for punctured lines

We bridge dlog holonomy on the punctured plane with algebraic path comparisons
on the corresponding affine curve. The dlog forms around the punctures give a
basis of de Rham cohomology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic KaehlerDifferential Polynomial

variable {α k : Type} [Field k] (p : α ↪ k)

/-- Map punctures through an embedding. -/
def poleMap {K : Type} [Field K] (ι : k →+* K) : α ↪ K :=
  p.trans ⟨ι, ι.injective⟩

@[simp] theorem poleMap_apply {K : Type} [Field K] (ι : k →+* K) (i) :
    poleMap p ι i = ι (p i) := rfl

variable [Finite α]

/-- Algebraic line punctured at specified rational points. -/
def poleLine : Line k := .punctured (Set.finite_range p).toFinset

theorem poleLine_eval {M : Type*} [CommRing M] (ι : k →+* M) (z : M) :
    IsUnit ((poleLine p).d.eval₂ ι z) ↔ ∀ i, IsUnit (z - ι (p i)) := by
  simp [poleLine, Line.punctured, eval₂_finsetProd]

/-- Point of the punctured line. -/
def polePt {M : Type*} [CommRing M] (ι : k →+* M) (z : M)
    (hz : ∀ i, IsUnit (z - ι (p i))) : Sol ι (poleLine p).R :=
  (poleLine p).eval ι z ((poleLine_eval ..).mpr hz)

@[simp] theorem polePt_t {M : Type*} [CommRing M] (ι : k →+* M) (z : M) (hz) :
    polePt p ι z hz (poleLine p).t = z :=
  Line.eval_t ..

theorem isUnit_t_sub {M : Type*} [CommRing M] {ι : k →+* M}
    (x : Sol ι (poleLine p).R) (i : α) : IsUnit (x (poleLine p).t - ι (p i)) :=
  (poleLine_eval ..).mp (Line.eval_isUnit _ x) i

/-- The unit vanishing at the puncture in the ambient affine line. -/
def poleUnit (i : α) : (poleLine p).Rˣ :=
  (isUnit_t_sub p (ι := algebraMap k (poleLine p).R)
    ⟨RingHom.id _, fun _ => rfl⟩ i).unit

theorem poleUnit_val (i : α) :
    (poleUnit p i : (poleLine p).R) = (poleLine p).t - algebraMap _ _ (p i) := rfl

/-- The dlog letters. -/
def poleDlog (i : α) : Ω[(poleLine p).R⁄k] :=
  (poleUnit p i)⁻¹.val • D k _ (poleLine p).t

variable (ι : k →+* ℂ)

theorem U_poleLine :
    U ((poleLine p).poles ι) = poleDomain (poleMap p ι) := by
  ext
  simp only [U, Set.mem_compl_iff, Finset.mem_coe, Line.mem_poles,
    mem_poleDomain, poleMap_apply]
  simpa only [isUnit_iff_ne_zero, sub_ne_zero] using poleLine_eval p ι _

/-- Homeomorphism on points. -/
def poleEquiv : Sol ι (poleLine p).R ≃ₜ poleDomain (poleMap p ι) where
  toFun x := ⟨x (poleLine p).t, (mem_poleDomain ..).mpr fun i =>
    sub_ne_zero.mp (isUnit_t_sub p x i).ne_zero⟩
  invFun z := polePt p ι z (fun i => (sub_ne_zero.mpr (ne_pole _ z i)).isUnit)
  left_inv _ := Line.sol_ext _ (polePt_t ..)
  right_inv _ := Subtype.ext (polePt_t ..)
  continuous_toFun := (Sol.continuous_apply _).subtype_mk _
  continuous_invFun := by
    have : Topology.IsOpenEmbedding (fun x : Sol ι (poleLine p).R => x (poleLine p).t) :=
      (Sol.polynomialHomeo ι).isOpenEmbedding.comp
        (Sol.isOpenEmbedding_restrict_away _ (poleLine p).d)
    rw [this.isInducing.continuous_iff]
    exact (continuous_subtype_val : Continuous (Subtype.val : poleDomain (poleMap p ι) → ℂ)).congr
      (fun z => (polePt_t p ι z.val _).symm)

theorem poleEquiv_apply (x) :
    (poleEquiv p ι x : ℂ) = x (poleLine p).t := rfl

theorem hol_poleEquiv (x) : HolAt (poleEquiv p ι) x :=
  (Sol.regAt_apply _ _).subtype_mk _

theorem pathConnected_poleLine : PathConnectedSpace (Sol ι (poleLine p).R) :=
  (poleEquiv p ι).symm.surjective.pathConnectedSpace (poleEquiv p ι).symm.continuous

variable {ι}

theorem oneForm_poleDlog (i) :
    oneForm ι (poleDlog p i) =
      OneForm.pull _ (hol_poleEquiv p ι) (poleForm (poleMap p ι) i) := by
  ext f z hf
  have := (hol_poleEquiv p ι _).comp hf
  have hi : f z ((poleUnit p i)⁻¹).val = (f z (poleLine p).t - ι (p i))⁻¹ := by
    rw [← show f z (poleUnit p i).val = f z (poleLine p).t - ι (p i) from by simp [poleUnit_val]]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ this, div_eq_inv_mul, poleDlog,
    oneForm_eval_smul, oneForm_eval_D _ hf, hi]
  rfl

section

variable [CurveTopo]

attribute [local instance] analyticCurve

theorem poleHolonomy_map {x y : Sol ι (poleLine p).R} (γ : πpath x y) (b : Bound) :
    poleHolonomy (poleMap p ι) b (γ.map (poleEquiv p ι)) =
      regularHolonomy (poleDlog p) b γ := by
  rw [poleHolonomy, holonomy_map _ _ _ _ (hol_poleEquiv p ι)]
  unfold regularHolonomy
  congr 1
  exact funext fun _ => (oneForm_poleDlog p _).symm

variable [DecidableEq α] [FreeLine] (ι)

theorem poleLine_normal :
    ∃ b : PathBasis (Sol ι (poleLine p).R) α, ∀ x i j,
      b.firstPeriod (poleDlog p) x i j = if i = j then tatePeriod else 0 := by
  obtain ⟨b, h⟩ := exists_normal_pole_basis (poleMap p ι)
  refine ⟨b.comapHomeo (poleEquiv p ι), fun x i j => ?_⟩
  have := poleHolonomy_map p ((b.comapHomeo (poleEquiv p ι)).gen x j) .top
  rw [b.map_comapHomeo_gen] at this
  rw [← h (poleEquiv p ι x)]
  replace this := congrArg (fun s => s [i]) this.symm
  have t : Bound.top.Allows [i].length := trivial
  rw [regularHolonomy_apply _ _ t, poleHolonomy, holonomy_apply _ _ t] at this
  exact this

omit [DecidableEq α] in
include ι in
theorem poleDlog_basis [Perfect] : IsFormBasis (poleDlog p) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨b, h⟩ := poleLine_normal p ι
  have := pathConnected_poleLine p ι
  obtain ⟨_, hh⟩ := b.exists_isFormBasis
  have := Module.Finite.of_basis hh.basis
  let x : Sol ι (poleLine p).R := Classical.ofNonempty
  have hi : LinearIndependent k (fun i => classOf k _ (poleDlog p i)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf j
    let g := (LoopChar.eval (b.gen x j)).comp (HdR.integral x)
    have hg (i) : g (classOf k _ (poleDlog p i)) = if i = j then tatePeriod else 0 :=
      h x i j
    replace hf := congrArg g hf
    simp only [map_sum, map_smulₛₗ, hg, map_zero, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hf
    exact (map_eq_zero _).mp ((mul_eq_zero.mp hf).resolve_right tatePeriod_ne_zero)
  exact ⟨hi, hi.span_eq_top_of_card_eq_finrank' (by rw [b.finrank_hdR, Nat.card_eq_fintype_card])⟩

end

end OAI.NumberTheory.Transcendence.Curves
