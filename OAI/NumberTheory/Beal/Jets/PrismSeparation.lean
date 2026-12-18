module

public import OAI.NumberTheory.Beal.Jets.FontaineBase
public import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
public import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import OAI.NumberTheory.Beal.Jets.Prism
public import OAI.NumberTheory.Beal.Jets.PrismLift
public import OAI.NumberTheory.Transcendence.AffineSol
public import OAI.NumberTheory.Transcendence.Arith.Local.Basic
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import OAI.NumberTheory.Transcendence.Curves.Cover.BaseChange
public import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Norm

section
-- merged from OAI.NumberTheory.Beal.Jets.PrismTensor

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open NumberField Module
open OAI.NumberTheory.Transcendence Arith

abbrev Branch (p : Nat.Primes) (K : Type) [Field K] := K →+* ℂ_[p]

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

/-! ## Arithmetic embeddings -/

lemma branch_norm (σ : Branch p K) (x : 𝓞 K) : ‖σ x‖ ≤ 1 := by
  rw [← PPlace.abv_ofHom p]
  exact (PPlace.ofHom p σ).val.abv_le_one x

omit [NumberField K] in
def restriction (σ : Branch p K) : 𝓞 K →+* ℂ_[p] :=
  σ.comp (algebraMap (𝓞 K) K)

lemma branch_ext {σ τ : Branch p K} (h : ∀ x : 𝓞 K, σ x = τ x) : σ = τ :=
  IsFractionRing.ringHom_ext (A := 𝓞 K) h

variable (p K) in
lemma branch_card : Fintype.card (Branch p K) = finrank ℤ (𝓞 K) := by
  rw [RingOfIntegers.rank]
  exact NumberField.Embeddings.card ..

variable (p K) in
def arithBasis : Basis (Branch p K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (Fintype.equivFinOfCardEq (branch_card p K)).symm

lemma branch_det [DecidableEq (Branch p K)] :
    (Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)).det ^ 2 =
      (discr K : ℂ_[p]) := by
  let s (σ : Branch p K) : Sol (Int.castRingHom ℂ_[p]) (𝓞 K) :=
    ⟨restriction σ, fun x => by rw [eq_intCast (algebraMap ℤ (𝓞 K)) x, map_intCast]; rfl⟩
  have hs : Sol.IsSplitting s := .of_injective
    (fun _ _ h => branch_ext (fun x => congrArg (fun t => t x) h)) (branch_card ..)
  exact (hs.discr (arithBasis p K)).symm.trans (by rw [discr_eq_discr]; rfl)

open IsLocalRing in
lemma unram_ext (hd : ‖(discr K : ℂ_[p])‖ = 1)
    {σ τ : Branch p K} (h : ∀ x : 𝓞 K, ‖σ x - τ x‖ < 1) : σ = τ := by
  classical
  let s (σ : Branch p K) : Sol (Int.castRingHom (OC p)) (𝓞 K) :=
    ⟨(restriction σ).codRestrict _ (branch_norm σ),
      fun x => by rw [eq_intCast (algebraMap ℤ (𝓞 K)) x, map_intCast]; rfl⟩
  have hs : Sol.IsSplitting s := by
    rw [Sol.IsSplitting.iff_isUnit_det (arithBasis p K), Local.isUnit_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    change ‖algebraMap (OC p) ℂ_[p] _‖ ^ 2 = 1
    rw [RingHom.map_det, ← norm_pow]
    exact (congrArg norm branch_det).trans hd
  apply (hs.map (residue (OC p))).injective
  refine Sol.ext (fun x => ?_)
  rw [Sol.map_apply, Sol.map_apply, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    Local.mem_maximalIdeal_iff_norm]
  exact h x

/-! ## Tensor extension -/

open scoped TensorProduct

variable (F : Fontaine p)

section
omit [NumberField K]

variable (K) in
abbrev R := F.A ⊗[ℤ] 𝓞 K

variable (K) in
def incl := algebraMap F.A (F.R K)

variable (K) in
def const : 𝓞 K →+* F.R K :=
  Algebra.TensorProduct.includeRight.toRingHom

variable {S : Type} [CommRing S]

def pair (f : F.A →+* S) (g : 𝓞 K →+* S) : F.R K →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

@[simp] lemma pair_incl (f : F.A →+* S) (g : 𝓞 K →+* S) (x) :
    F.pair f g (F.incl K x) = f x := by
  change f x * g 1 = _
  simp

@[simp] lemma pair_const (f : F.A →+* S) (g : 𝓞 K →+* S) (x) :
    F.pair f g (F.const K x) = g x := by
  change f 1 * g x = _
  simp

lemma pair_ext {f g : F.R K →+* S}
    (hi : ∀ x, f (F.incl K x) = g (F.incl K x))
    (hc : ∀ x, f (F.const K x) = g (F.const K x)) : f = g :=
  Algebra.TensorProduct.ringHom_ext (RingHom.ext hi) (RingHom.ext hc)

def ev (s : ℕ) (σ : Branch p K) : F.R K →+* ℂ_[p] :=
  F.pair (F.atShift s) (restriction σ)

@[simp] lemma ev_incl (s) (σ : Branch p K) (x) :
    F.ev s σ (F.incl K x) = F.atShift s x := F.pair_incl ..

@[simp] lemma ev_const (s) (σ : Branch p K) (x) :
    F.ev s σ (F.const K x) = σ x := F.pair_const ..

end

lemma norm_ev_le (s) (σ : Branch p K) (x) : ‖F.ev s σ x‖ ≤ 1 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    change ‖F.atShift s a * σ b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (F.norm_atShift_le ..)).trans (branch_norm ..)
  | add x y hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

lemma norm_ev_le_of_dvd (s) (σ : Branch p K) {x y} (h : x ∣ y) :
    ‖F.ev s σ y‖ ≤ ‖F.ev s σ x‖ := by
  obtain ⟨_, rfl⟩ := h
  rw [map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_ev_le ..)

variable (K) in
def basis : Basis (Branch p K) F.A (F.R K) :=
  (arithBasis p K).baseChange F.A

lemma basis_apply (τ : Branch p K) :
    F.basis K τ = F.const K (arithBasis p K τ) :=
  Basis.baseChange_apply ..

omit [NumberField K] in
def point (s) (σ : Branch p K) : Sol (F.atShift s) (F.R K) :=
  ⟨F.ev s σ, F.ev_incl s σ⟩

variable (K) in
lemma split (s) : Sol.IsSplitting (F.point (K := K) s) := by
  refine .of_injective ?_ (finrank_eq_card_basis (F.basis K)).symm
  intro σ τ h
  apply branch_ext
  intro x
  rw [← F.ev_const s σ, ← F.ev_const s τ]
  exact congrArg (fun t => t (F.const K x)) h

lemma norm_prod_ev (s) (x : F.R K) :
    ∏ σ, ‖F.ev s σ x‖ = ‖F.atShift s (Algebra.norm F.A x)‖ := by
  rw [(F.split K s).norm, norm_prod]
  rfl

variable (K) in
def xi (s : ℕ) := F.incl K (F.ξ s)

omit [NumberField K] in
lemma norm_ev_xi_succ (s) (σ : Branch p K) :
    ‖F.ev (s+1) σ (F.xi K s)‖ = ‖(p.val : ℂ_[p])‖ := by
  rw [xi, ev_incl, F.norm_succ_ξ]

lemma xi_dvd (s) (x : F.R K) (h : ∀ σ, F.ev s σ x = 0) : F.xi K s ∣ x := by
  rw [← (F.basis K).sum_repr x]
  refine Finset.dvd_sum fun τ _ => ?_
  rw [Algebra.smul_def _ ((F.basis K) τ)]
  apply dvd_mul_of_dvd_left
  apply map_dvd (F.incl K)
  apply F.dvd_of_atShift
  rw [← (F.split K s).isChange.basis_repr,
    show Sol.evalMap (F.point s) x = 0 from funext h, map_zero]
  rfl

variable (K) in
lemma xi_regular (s) : F.xi K s ∈ nonZeroDivisors _ := by
  rw [mem_nonZeroDivisors_iff_left, xi, incl]
  intro x hx
  rw [← Algebra.smul_def, smul_eq_zero] at hx
  exact hx.resolve_left (F.ξ_ne _)

lemma unit_of_prod (s) (x : F.R K) (h : 1 ≤ ∏ σ, ‖F.ev s σ x‖) : IsUnit x := by
  rw [norm_prod_ev] at h
  have hu := F.unit_atShift ((F.norm_atShift_le ..).antisymm h)
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det, Module.End.isUnit_iff] at hu
  obtain ⟨y, hy⟩ := hu.2 1
  exact isUnit_iff_dvd_one.mpr ⟨y, hy.symm⟩

lemma kernel_prod_bound {s} {σ : Branch p K} {x}
    (h : F.ev s σ x = 0) : ∏ τ, ‖F.ev (s+1) τ x‖ ≤ ‖(p.val : ℂ_[p])‖ := by
  obtain ⟨z,hz⟩ : F.ξ s ∣ Algebra.norm F.A x := by
    apply F.dvd_of_atShift
    rw [(F.split K s).norm]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) h
  rw [norm_prod_ev, hz, map_mul, norm_mul, norm_succ_ξ]
  exact mul_le_of_le_one_right (norm_nonneg _) (F.norm_atShift_le ..)

/-- The specialization determinant is no larger than that of the integral basis. -/
lemma ev_det_bound [DecidableEq (Branch p K)] (s) (x : Branch p K → F.R K) :
    ‖(Matrix.of fun σ τ => F.ev s σ (x τ)).det‖ ^ 2 ≤ ‖(discr K : ℂ_[p])‖ := by
  let E := Matrix.of fun σ τ : Branch p K => σ (arithBasis p K τ)
  let M := Matrix.of fun σ τ => (F.basis K).repr (x τ) σ
  have h : (Matrix.of fun σ τ => F.ev s σ (x τ)) = E * (F.atShift s).mapMatrix M := by
    ext σ τ
    rw [Matrix.of_apply, Matrix.mul_apply, ← (F.basis K).sum_repr (x τ), map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def _ (F.basis K j)]
    change F.ev _ _ (F.incl K _ * _) = _
    rw [map_mul, ev_incl, basis_apply, ev_const, mul_comm]
    rfl
  have he : E.det ^ 2 = discr K := branch_det
  rw [h, Matrix.det_mul, ← RingHom.map_det, norm_mul, mul_pow, ← norm_pow E.det, he]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (F.norm_atShift_le ..))

end Fontaine
end OAI.NumberTheory.Beal.Jets
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace Fontaine

open NumberField OAI.NumberTheory.Transcendence.Arith

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]

def Match (σ τ : Branch p K) :=
  ∀ x : 𝓞 K, ‖τ x - σ x ^ p.val‖ < 1

private lemma residue_trans {x y z : ℂ_[p]} (hx : ‖x-y‖ < 1) (hy : ‖z-y‖ < 1) :
    ‖x-z‖ < 1 := by
  rw [show x-z = _ from (sub_add_sub_cancel x y z).symm]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
    (max_lt hx ((norm_sub_rev ..).trans_lt hy))

omit [NumberField K] in
lemma Match.overlap {σ τ υ : Branch p K} (ht : Match σ τ) (hu : Match σ υ)
    (x : 𝓞 K) : ‖τ x - υ x‖ < 1 :=
  residue_trans (ht x) (hu x)

private def v (σ : Branch p K) : FinPlace K := (PPlace.ofHom p σ).val

@[simp] private lemma v_abv (σ : Branch p K) x : (v σ).abv x = ‖σ x‖ :=
  PPlace.abv_ofHom ..

private lemma Match.place {σ τ : Branch p K} (h : Match σ τ) : v σ = v τ := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  refine Ideal.IsMaximal.eq_of_le inferInstance (v τ).isPrime.ne_top (fun x hx => ?_)
  rw [← FinPlace.abv_lt_one_iff, v_abv] at hx ⊢
  have hlt : ‖σ x ^ p.val‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx p.prop.ne_zero
  rw [← sub_add_cancel (τ x) (σ x ^ p.val)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (h x) hlt)

section Inertia

variable [IsGalois ℚ K]

private lemma card_inertia (P : FinPlace K) :
    Nat.card (P.asIdeal.inertia Gal(K/ℚ)) = P.e := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn (P.asIdeal.under ℤ),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P.asIdeal Gal(K/ℚ)]
  rfl

private lemma card_match (σ : Branch p K) :
    Nat.card {τ // Match σ τ} ≤ (v σ).e := by
  rcases isEmpty_or_nonempty {τ // Match σ τ} with h|⟨⟨τ,ht⟩⟩
  · simp
  let := τ.toAlgebra
  let e : Branch p K ≃ Gal(K/ℚ) :=
    (RingHom.equivRatAlgHom K ℂ_[p]).trans (Normal.algHomEquivAut ℚ ℂ_[p] K)
  have he υ x : τ (e υ x) = υ x := RingHom.congr_fun (e.symm_apply_apply υ) x
  rw [ht.place, ← card_inertia]
  have hm υ (hu : Match σ υ) : e υ ∈ (v τ).asIdeal.inertia Gal(K/ℚ) := by
    intro x
    change _ ∈ (v τ).asIdeal
    rw [← FinPlace.abv_lt_one_iff, v_abv]
    change ‖τ (e υ x - x)‖ < 1
    rw [map_sub, he]
    exact hu.overlap ht x
  exact Nat.card_le_card_of_injective (fun υ => ⟨_, hm υ υ.property⟩)
    (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))

end Inertia

private def radius (σ : Branch p K) := (v σ).step⁻¹

private lemma rad_pos (σ : Branch p K) : 0 < radius σ :=
  inv_pos.mpr (v σ).step_pos

private lemma rad_lt (σ : Branch p K) : radius σ < 1 :=
  inv_lt_one_of_one_lt₀ (v σ).one_lt_step

private lemma rad_pow (σ : Branch p K) :
    radius σ ^ (v σ).e = ‖(p.val : ℂ_[p])‖ := by
  rw [radius, inv_pow, FinPlace.step_pow_e, Local.norm_p, v, (PPlace.ofHom p σ).property]

private lemma rad_attained (σ : Branch p K) : ∃ x : 𝓞 K, ‖σ x‖ = radius σ := by
  obtain ⟨x,hx⟩ := (v σ).valuation_exists_uniformizer' K
  refine ⟨x, ?_⟩
  rw [← v_abv, radius, ← zpow_neg_one, FinPlace.abv_eq_step_zpow_iff]
  exact hx

variable (F : Fontaine p)

/-- vanishing test element -/
def test (s : ℕ) (σ : Branch p K) (x : 𝓞 K) : F.R K :=
  F.const K x - F.incl K (F.br s (σ x))

lemma ev_test (s) (σ τ : Branch p K) (x) :
    F.ev s τ (F.test s σ x) = τ x - σ x := by
  rw [test, map_sub, ev_const, ev_incl, F.br_spec _ (branch_norm ..)]

lemma ev_test_self (s) (σ : Branch p K) (x) :
    F.ev s σ (F.test s σ x) = 0 := by rw [ev_test, sub_self]

lemma ev_succ_test (s) (σ τ : Branch p K) (x) :
    F.ev (s+1) τ (F.test s σ x) = τ x - σ x ^ p.val := by
  rw [test, map_sub, ev_const, ev_incl, F.br_succ _ (branch_norm ..)]

open Filter in
/-- A mismatch detector. -/
private lemma mismatch (s) {σ τ : Branch p K} (h : ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ F.ev (s+1) τ x = 1 ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ < radius σ := by
  have : ∃ y : 𝓞 K, 1 ≤ ‖τ y - σ y ^ p.val‖ := by
    unfold Match at h
    simpa using h
  obtain ⟨y,hy⟩ := this
  rw [← F.ev_succ_test s] at hy
  let c := (F.ev (s+1) τ (F.test s σ y))⁻¹
  have hc : ‖c‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy
  let z := F.test s σ y * F.incl K (F.br (s+1) c)
  have hp : ∀ᶠ n : ℕ in atTop, ∀ υ, Match σ υ → ‖F.ev (s+1) υ z‖ ^ n < radius σ := by
    refine eventually_all.mpr (fun υ => eventually_all.mpr (fun hu => ?_))
    apply (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ?_).eventually
      (gt_mem_nhds (rad_pos σ))
    calc
      _ ≤ ‖F.ev (s+1) υ (F.test s σ y)‖ := F.norm_ev_le_of_dvd _ _ (dvd_mul_right ..)
      _ < 1 := by rw [ev_succ_test]; exact hu _
  obtain ⟨n,hn,hp'⟩ := ((eventually_gt_atTop 0).and hp).exists
  refine ⟨z ^ n, ?_, ?_, fun υ hu => by rw [map_pow, norm_pow]; exact hp' υ hu⟩
  · rw [map_pow, show F.ev s σ z = 0 by rw [map_mul, ev_test_self, zero_mul], zero_pow hn.ne']
  · rw [map_pow, map_mul, ev_incl, F.br_spec _ hc,
      mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hy)), one_pow]

private lemma separate (s) (σ : Branch p K) (T : Finset (Branch p K))
    (h : ∀ τ ∈ T, ¬ Match σ τ) :
    ∃ x, F.ev s σ x = 0 ∧ (∀ τ ∈ T, F.ev (s+1) τ x = 1) ∧
       ∀ υ, Match σ υ → ‖F.ev (s+1) υ x‖ = radius σ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := rad_attained σ
    refine ⟨F.test s σ y, F.ev_test_self .., by simp, fun υ hu => ?_⟩
    have h' : ‖υ y‖ = radius σ := by rwa [← v_abv, ← hu.place, v_abv]
    rw [ev_succ_test, norm_sub_of_lt, h']
    rw [norm_pow, hy, h']
    simpa using pow_lt_pow_right_of_lt_one₀ (rad_pos σ) (rad_lt σ) p.prop.one_lt
  | @insert τ T _ ih =>
    obtain ⟨x,hx,hxT,hxm⟩ := ih (fun υ hu => h _ (Finset.mem_insert_of_mem hu))
    obtain ⟨y,hy,hyt,hym⟩ := F.mismatch s (h _ (Finset.mem_insert_self τ T))
    refine ⟨x - (x-1)*y, by simp [hx,hy], ?_, ?_⟩
    · intro υ hu
      rcases Finset.mem_insert.mp hu with rfl|hu
      · simp [hyt]
      · simp [hxT _ hu]
    · intro υ hu
      rw [map_sub, norm_sub_of_lt, hxm _ hu]
      rw [hxm _ hu]
      exact (F.norm_ev_le_of_dvd _ _ (dvd_mul_left ..)).trans_lt (hym _ hu)

variable [IsGalois ℚ K]

private lemma candidate (s) (σ : Branch p K) :
    ∃ x, F.ev s σ x = 0 ∧ (∏ τ, ‖F.ev (s+1) τ x‖) = ‖(p.val : ℂ_[p])‖ := by
  classical
  obtain ⟨x,hx,hxt,hxm⟩ := F.separate s σ (Finset.univ.filter (fun τ => ¬ Match σ τ))
    (fun τ ht => (Finset.mem_filter.mp ht).2)
  refine ⟨x,hx,(F.kernel_prod_bound hx).antisymm ?_⟩
  rw [← rad_pow σ, ← Fintype.prod_subtype_mul_prod_subtype (Match σ)]
  have h1 (τ : {τ // Match σ τ}) := hxm τ τ.property
  have h2 (τ : {τ // ¬ Match σ τ}) := hxt τ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,τ.property⟩)
  simp only [h1,h2,norm_one,Finset.prod_const,one_pow,mul_one,Finset.card_univ]
  apply pow_le_pow_of_le_one (rad_pos σ).le (rad_lt σ).le
  simpa [Nat.card_eq_fintype_card] using card_match σ

variable (K) in
/-- Factorization theorem. -/
lemma factor (s) :
    ∃ e : Branch p K → F.R K, F.xi K s = ∏ σ, e σ ∧ ∀ σ, F.ev s σ (e σ) = 0 := by
  classical
  choose e he hp using F.candidate (K := K) s
  -- Their product divisible by ξ; and the forward-shift test
  -- detects that the quotient has to be a unit.
  obtain ⟨u,hu⟩ := F.xi_dvd s (∏ σ, e σ) (fun σ => by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ _) (he σ))
  have hu' : IsUnit u := by
    apply F.unit_of_prod (s+1)
    have h : (∏ τ, ‖F.ev (s+1) τ (∏ σ, e σ)‖) =
        ‖(p.val : ℂ_[p])‖ ^ Fintype.card (Branch p K) := by
      simp only [map_prod,norm_prod]
      rw [Finset.prod_comm]
      simp only [hp,Finset.prod_const,Finset.card_univ]
    rw [hu] at h
    simp only [map_mul,norm_mul,norm_ev_xi_succ,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ] at h
    exact (mul_eq_left₀ (pow_pos (normP_pos p) _).ne').mp h |>.ge
  -- Absorb the unit in any branch.
  obtain ⟨z,hz⟩ := isUnit_iff_dvd_one.mp hu'
  let τ : Branch p K := Classical.ofNonempty
  refine ⟨fun σ => e σ * (if σ = τ then z else 1), ?_, fun σ => by rw [map_mul, he, zero_mul]⟩
  rw [Finset.prod_mul_distrib, hu, mul_assoc, Fintype.prod_ite_eq', ← hz, mul_one]

end Fontaine
end OAI.NumberTheory.Beal.Jets
