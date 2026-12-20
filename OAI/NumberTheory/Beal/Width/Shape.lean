module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import OAI.NumberTheory.ABC.LogRootDiscriminant
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import OAI.NumberTheory.Beal.Packet
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section
-- merged from OAI.NumberTheory.Beal.Width.Sphere

noncomputable section

namespace OAI.NumberTheory.Beal.Width
open NumberField Module Matrix Filter MeasureTheory Real
open scoped Topology Pointwise Kronecker

/-! ### Integer vectors counted for a real matrix -/

section Ellipsoid
variable {ι : Type} [Fintype ι]

private theorem count_convex {s : Set (ι → ℝ)} (hk : IsCompact s) (hc : Convex ℝ s)
    (hz : 0 ∈ s) {L : ℝ} (hL : 0 ≤ L) (hv : L < volume.real s) :
    ∀ᶠ t : ℝ in atTop, ∃ S : Finset (ι → ℤ),
      L * t ^ Fintype.card ι < S.card ∧
        ∀ a ∈ S, (fun i => (a i : ℝ)) ∈ t • s := by
  have hm : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • s ⊆ y • s := by
    rintro x y hx hxy _ ⟨u, hu, rfl⟩
    have hy := hx.trans_le hxy
    refine ⟨_, hc.smul_mem_of_zero_mem hz hu
      ⟨div_nonneg hx.le hy.le, (div_le_one hy).mpr hxy⟩, ?_⟩
    simp only [smul_smul, mul_div_cancel₀ _ hy.ne']
  have lim := tendsto_card_div_pow_atTop_volume' s hk.isBounded hk.measurableSet
    (hc.addHaar_frontier _) hm
  filter_upwards [eventually_gt_atTop 0, lim.eventually (lt_mem_nhds hv)] with t ht h
  let A := s ∩ t⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))
  have ha : L * t ^ Fintype.card ι < Nat.card A := (lt_div_iff₀ (pow_pos ht _)).mp h
  have haf := (Nat.card_pos_iff.mp
    (Nat.cast_pos.mp ((mul_nonneg hL (pow_pos ht _).le).trans_lt ha))).2
  let := Fintype.ofFinite A
  have key (x : A) (i : ι) : ∃ n : ℤ, (n : ℝ) = (t • x.1) i := by
    have hx := (Set.mem_inv_smul_set_iff₀ ht.ne' _ _).mp x.2.2
    simpa using ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ _).mp hx i
  choose a he using key
  have inj : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    exact smul_right_injective _ ht.ne' (funext fun i => by simp only [← he, h])
  refine ⟨Finset.univ.map ⟨a, inj⟩, by simpa [Nat.card_eq_fintype_card] using ha, ?_⟩
  intro z hz
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz
  exact ⟨x, x.2.1, (funext (he x)).symm⟩

variable [Nonempty ι] [DecidableEq ι]

private theorem volume_ellipsoid {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((toLin' M) ⁻¹' (WithLp.toLp 2 ⁻¹'
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) r))) =
        |M.det|⁻¹ * (r ^ (2 * k) * (π ^ k / k.factorial)) := by
  rw [Measure.real, Measure.addHaar_preimage_linearMap _ (by rwa [LinearMap.det_toLin']),
    LinearMap.det_toLin', abs_inv,
    (PiLp.volume_preserving_toLp ι).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    InnerProductSpace.volume_closedBall_of_dim_even (E := EuclideanSpace ℝ ι)
      (finrank_euclideanSpace.trans hk),
    finrank_euclideanSpace, hk,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]

private theorem count_ellipsoid {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ} (hL : 0 ≤ L)
    (hv : L < |M.det|⁻¹ * (r ^ (2 * k) * (π ^ k / k.factorial))) :
    ∀ᶠ t : ℝ in atTop, ∃ S : Finset (ι → ℤ),
      L * t ^ (2 * k) < S.card ∧
        ∀ a ∈ S, ∑ i, ((M *ᵥ fun j => (a j : ℝ)) i) ^ 2 ≤ (t * r) ^ 2 := by
  let e := (M.toLinearEquiv' (M.invertibleOfIsUnitDet (Ne.isUnit hM))).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv ι ℝ).symm
  let s := e ⁻¹' Metric.closedBall 0 r
  have hk' : IsCompact s := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hc : Convex ℝ s :=
    (convex_closedBall (0 : EuclideanSpace ℝ ι) r).linear_preimage e.toLinearMap
  have hz : 0 ∈ s := by simpa [s] using hr
  rw [← volume_ellipsoid hM hk hr] at hv
  filter_upwards [eventually_gt_atTop 0, count_convex hk' hc hz hL hv] with t ht h
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨S, by rwa [← hk], ?_⟩
  intro a ha
  suffices h : ‖e (fun j => (a j : ℝ))‖ ^ 2 ≤ (t * r) ^ 2 by
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h
  obtain ⟨x, hx, he⟩ := hs a ha
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← he, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) ht.le

end Ellipsoid

/-! ### Real domain coordinates on algebraic integers -/

variable (K : Type) [Field K] [NumberField K]
local notation "ΣK" => K →+* ℂ

open scoped ComplexConjugate

private def fold (z : ℂ) : ℝ := z.re + z.im

private theorem fold_pair (z w : ℂ) :
    ((fold z * fold w : ℝ) : ℂ) + ((fold (conj z) * fold (conj w) : ℝ) : ℂ) =
      conj z * w + conj (conj z) * conj w := by
  apply Complex.ext <;> simp [fold] <;> ring

private theorem sum_fold (x y : K) :
    ((∑ σ : ΣK, fold (σ x) * fold (σ y) : ℝ) : ℂ) =
      ∑ σ : ΣK, conj (σ x) * σ y := by
  let e := (ComplexEmbedding.involutive_conjugate K).toPerm
  let f (σ : ΣK) := ((fold (σ x) * fold (σ y) : ℝ) : ℂ)
  let g (σ : ΣK) := conj (σ x) * σ y
  rw [Complex.ofReal_sum]
  have h : ∑ σ, (f σ + f (e σ)) = ∑ σ, (g σ + g (e σ)) :=
    Finset.sum_congr rfl fun σ _ => fold_pair (σ x) (σ y)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e, Equiv.sum_comp e,
    ← two_mul, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h

private theorem sum_fold_sq (x : K) :
    ∑ σ : ΣK, fold (σ x) ^ 2 = ∑ σ : ΣK, ‖σ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [← pow_two, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    using sum_fold K x x

private def base : Basis ΣK ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (equivReindex K).symm

private theorem basis_apply (i σ : ΣK) :
    basisMatrix K i σ = σ (base K i) := by
  rw [basisMatrix, of_apply, canonicalEmbedding.latticeBasis_apply, integralBasis_apply,
    base, Basis.reindex_apply]
  rfl

private def Rmat : Matrix ΣK ΣK ℝ :=
  of fun σ i => fold (σ (base K i))

private theorem Rmat_gram [DecidableEq ΣK] :
    Complex.ofRealHom.mapMatrix ((Rmat K)ᵀ * Rmat K) =
      (basisMatrix K)ᵀᴴ * (basisMatrix K)ᵀ := by
  ext1 i j
  simp only [RingHom.mapMatrix_apply, map_apply, Complex.ofRealHom_eq_coe, Matrix.mul_apply,
    conjTranspose_apply, transpose_apply, basis_apply]
  exact sum_fold K (base K i) (base K j)

private theorem Rmat_det [DecidableEq ΣK] :
    |(Rmat K).det| ^ 2 = |(discr K : ℝ)| := by
  have h := congrArg (fun A => ‖det A‖) (Rmat_gram K)
  simp only [← RingHom.map_det, det_mul, det_conjTranspose, det_transpose,
    Complex.ofRealHom_eq_coe, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    norm_star, ← pow_two] at h
  rw [← abs_pow, h, ← norm_pow, ← discr_eq_basisMatrix_det_sq, Complex.norm_intCast]

private theorem Rmat_mulVec (a : ΣK → ℤ) (σ : ΣK) :
    (Rmat K *ᵥ fun i => (a i : ℝ)) σ = fold (σ ((base K).equivFun.symm a)) := by
  let f := ((Complex.reAddGroupHom + Complex.imAddGroupHom).comp
    (σ.comp (algebraMap (𝓞 K) K)).toAddMonoidHom)
  change ∑ i, f (base K i) * (a i : ℝ) = f _
  rw [Basis.equivFun_symm_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul, mul_comm]

/-- Turn integer coordinates into a vector of algebraic integers. -/
private def pack (n : ℕ) : (Fin n × ΣK → ℤ) ↪ (Fin n → 𝓞 K) where
  toFun a i := (base K).equivFun.symm (fun j => a (i, j))
  inj' _ _ h := funext fun (i,j) =>
    congrFun ((base K).equivFun.symm.injective (congrFun h i)) j

private def block (n : ℕ) : Matrix (Fin n × ΣK) (Fin n × ΣK) ℝ :=
  1 ⊗ₖ Rmat K

private theorem block_det [DecidableEq ΣK] (k : ℕ) :
    |(block K (2 * k)).det| = |(discr K : ℝ)| ^ k := by
  rw [block, det_kronecker, det_one, one_pow, one_mul, abs_pow, Fintype.card_fin, pow_mul, Rmat_det]

private theorem block_mulVec {n : ℕ} (a : Fin n × ΣK → ℤ) (i : Fin n) (σ : ΣK) :
    (block K n *ᵥ fun j => (a j : ℝ)) (i, σ) = fold (σ (pack K n a i)) := by
  refine Eq.trans ?_ (Rmat_mulVec K (fun j => a (i, j)) σ)
  simp [block, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-! ### Sharp volume constant -/

@[expose] public def sphereTerm : ℝ :=
  OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - log (2 * π * exp 1) / 2

private def normalizedVol (ε : ℝ) (n : ℕ) : ℝ :=
  (exp (2 * ε - 1) * n) ^ n / n.factorial

private theorem tendsto_normalizedVol {ε : ℝ} (hε : 0 < ε) :
    Tendsto (normalizedVol ε) atTop atTop := by
  have pos (n : ℕ) (hn : 0 < n) : 0 < normalizedVol ε n := by
    unfold normalizedVol
    positivity
  have ev : ∀ᶠ n in atTop, 0 < normalizedVol ε n ∧
      exp ε * normalizedVol ε n ≤ normalizedVol ε (n + 1) := by
    have hx : exp ε < exp (2 * ε - 1) * exp 1 := by
      rw [← exp_add, exp_lt_exp, sub_add_cancel, two_mul]
      exact lt_add_of_pos_right _ hε
    filter_upwards [eventually_gt_atTop 0,
      ((tendsto_one_add_div_pow_exp 1).const_mul _).eventually (lt_mem_nhds hx)] with n hn h
    change exp ε < exp (2 * ε - 1) * (1 + 1 / (n : ℝ)) ^ n at h
    refine ⟨pos n hn, (mul_le_mul_of_nonneg_right h.le (pos n hn).le).trans_eq ?_⟩
    rw [normalizedVol, normalizedVol, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    rw [← mul_pow]
    congr 1
    field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  apply (tendsto_add_atTop_iff_nat N).mp
  refine tendsto_atTop_of_geom_le (hN _ (by omega)).1 (one_lt_exp_iff.mpr hε) (fun n => ?_)
  rw [add_right_comm]
  exact (hN _ (by omega)).2

local notation "eK" => finrank ℚ K

private theorem abs_discr_pos : 0 < |(discr K : ℝ)| :=
  abs_pos.mpr (by exact_mod_cast discr_ne_zero K)

private def radius (ε : ℝ) (n : ℕ) : ℝ :=
  exp (sphereTerm K + ε) * √(2 * (n : ℝ))

private theorem volume_eq [DecidableEq ΣK] (k : ℕ) (ε : ℝ) :
    |(block K (2 * k)).det|⁻¹ * (radius K ε (k * eK) ^ (2 * (k * eK)) *
      (π ^ (k * eK) / (k * eK).factorial)) =
      normalizedVol ε (k * eK) := by
  have h : |(discr K : ℝ)| ^ k = exp (OAI.NumberTheory.ABC.logRootDiscriminant K) ^ (k * eK) := by
    have he : (eK : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
    rw [mul_comm k, pow_mul, ← exp_nat_mul, OAI.NumberTheory.ABC.logRootDiscriminant, mul_div_cancel₀ _ he,
      exp_log (abs_discr_pos K)]
  rw [block_det, h, pow_mul _ 2, ← mul_div_assoc, ← mul_div_assoc, ← inv_pow, ← mul_pow,
    ← mul_pow, normalizedVol]
  congr 2
  rw [radius, mul_pow, sq_sqrt (by positivity), ← exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (sphereTerm K + ε) =
      OAI.NumberTheory.ABC.logRootDiscriminant K + (2 * ε - 1) - log (2 * π) by
        rw [sphereTerm, log_mul (by positivity) (exp_ne_zero _), log_exp]; push_cast; ring,
    exp_sub, exp_add, exp_log (by positivity)]
  field_simp

/-! ### Conclusion -/

open scoped BigOperators

/-- Mean square size, over coordinate and embedding. -/
@[expose] public def ms {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → 𝓞 K) : ℝ :=
  𝔼 i, 𝔼 σ : K →+* ℂ, ‖σ (x i)‖ ^ 2

variable {K} in
public theorem ms_eq_sum {n : ℕ} (x : Fin n → 𝓞 K) :
    ms x = (∑ i, ∑ σ : ΣK, ‖σ (x i)‖ ^ 2) / (n * eK) := by
  simp only [ms, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Embeddings.card,
    ← Finset.sum_div, div_div, mul_comm (eK : ℝ)]

private theorem ms_pack {n : ℕ} (a : Fin n × ΣK → ℤ) :
    ms (pack K n a) =
      (∑ i, ((block K n *ᵥ fun j => (a j : ℝ)) i) ^ 2) / (n * eK) := by
  rw [ms_eq_sum, Fintype.sum_prod_type]
  simp only [block_mulVec, sum_fold_sq]

/-- With a fixed positive shaping slack, some fixed even block length gives
arbitrarily prescribed excess factor `L` in sphere count at all large scales. -/
public theorem exists_sphere_block {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ in atTop,
      ∃ S : Finset (Fin (2 * k) → 𝓞 K),
        L * (t ^ (2 * eK)) ^ k < S.card ∧
          ∀ x ∈ S, ms x ≤ (t * exp (sphereTerm K + ε)) ^ 2 := by
  classical
  have he : 0 < eK := Module.finrank_pos
  obtain ⟨k, hk, hv⟩ : ∃ k : ℕ, 0 < k ∧ L < normalizedVol ε (k * eK) := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      ((tendsto_normalizedVol hε).eventually (eventually_gt_atTop L))
    exact ⟨k + 1, Nat.succ_pos _, hk _ ((Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ he))⟩
  refine ⟨k, hk, ?_⟩
  have hM : (block K (2 * k)).det ≠ 0 := abs_pos.mp (by
    rw [block_det]
    exact pow_pos (abs_discr_pos K) _)
  have hd : Fintype.card (Fin (2 * k) × ΣK) = 2 * (k * eK) := by
    rw [Fintype.card_prod, Fintype.card_fin, Embeddings.card, mul_assoc]
  have := Fintype.card_pos_iff.mp (hd.symm ▸ show 0 < 2 * (k * eK) by positivity)
  rw [← volume_eq K] at hv
  filter_upwards [count_ellipsoid hM hd (by unfold radius; positivity) hL hv] with t h
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨S.map (pack K _), ?_, ?_⟩
  · rwa [Finset.card_map, ← pow_mul, mul_assoc, mul_comm eK]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    rw [ms_pack, div_le_iff₀ (by positivity)]
    refine (hs a ha).trans_eq ?_
    rw [radius, ← mul_assoc, mul_pow, sq_sqrt (by positivity)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]

end OAI.NumberTheory.Beal.Width
end

end

noncomputable section

namespace OAI.NumberTheory.Beal.Width

open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators

/-! ### Projecting the candidate set -/

section Project
open scoped Classical

section

variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]

private def miss (p : X → Y) (y : Y) : ℝ := @ite _ (y ∈ Set.range p) (Classical.propDecidable _) 0 1

/-- Centered collision kernel. -/
private def ker (x y : Y) : ℝ := (if x = y then (Fintype.card Y : ℝ) else 0) - 1

private theorem expect_ker (x : Y) : 𝔼 y, ker x y = 0 := by
  have : Nonempty Y := ⟨x⟩
  rw [Fintype.expect_eq_sum_div_card]
  simp [ker, Finset.sum_sub_distrib]

private theorem correlate_ker (x z : Y) : 𝔼 y, ker x y * ker z y = ker x z := by
  have : Nonempty Y := ⟨x⟩
  simp only [ker.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, expect_ker, sub_zero,
    mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    mul_div_cancel_right₀ _ (by positivity)]

private theorem miss_le (p : X → Y) :
    𝔼 y, miss p y ≤ 𝔼 x, 𝔼 z, ker (p x) (p z) := by
  calc
    _ ≤ 𝔼 y, (𝔼 x, ker (p x) y) ^ 2 := by
      refine Finset.expect_le_expect (fun y _ => ?_)
      unfold miss
      split
      · exact sq_nonneg _
      · rename_i h
        have hn (x) : p x ≠ y := fun he => h ⟨x, he⟩
        simp [ker, hn]
    _ = _ := by
      simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl (fun x _ => ?_)
      rw [Finset.expect_comm]
      simp only [correlate_ker]

private theorem exists_projection {I : Type} [Fintype I] [Nonempty I] (p : I → X → Y)
    (h : ∀ x z, x ≠ z → 𝔼 i, ker (p i x) (p i z) = 0) :
    ∃ i, 𝔼 y, miss (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
  have aux : 𝔼 i, 𝔼 y, miss (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
    refine (Finset.expect_le_expect (fun i _ => miss_le (p i))).trans ?_
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty (fun x _ => ?_)
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Fintype.sum_eq_single x (fun z hz => h x z (Ne.symm hz))]
    simp [ker]
  simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty aux

omit [Fintype X] [Nonempty X] in
private theorem exists_pair [AddCommGroup Y] {p : X → Y} (h : 𝔼 y, miss p y < 1 / 2)
    (z : Y) : ∃ x y, p x - p y = z := by
  have h₁ : 𝔼 y, (miss p (z + y) + miss p y) < 1 := by
    rw [Finset.expect_add_distrib,
      Fintype.expect_equiv (Equiv.addLeft z) (fun i => miss p (z + i)) (miss p) (fun _ => rfl)]
    exact (add_lt_add h h).trans_eq (add_halves _)
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty h₁
  unfold miss at hy
  split_ifs at hy with h₁ h₂ <;> try norm_num at hy
  obtain ⟨y', rfl⟩ := h₂
  obtain ⟨x, hx⟩ := h₁
  exact ⟨x, y', sub_eq_iff_eq_add.mpr hx⟩

end

private theorem expect_ker_zero {I Y : Type} [Fintype I] [AddCommGroup I]
    [Fintype Y] [AddCommGroup Y] (f g : I → Y)
    (h : ∀ y, ∃ j, ∀ i, g (i + j) - f (i + j) = g i - f i + y) :
    𝔼 i, ker (f i) (g i) = 0 := by
  have e (y : Y) : 𝔼 i, ker (f i) (g i + y) = 𝔼 i, ker (f i) (g i) := by
    obtain ⟨j, hj⟩ := h y
    refine Fintype.expect_equiv (Equiv.addRight j) _ _ (fun i => ?_)
    have he : f i = g i + y ↔ f (i + j) = g (i + j) := by
      rw [eq_comm, ← sub_eq_zero, add_sub_right_comm, ← hj, sub_eq_zero, eq_comm]
    simp [ker, he]
    split <;> simp_all
  rw [← Fintype.expect_const (ι := Y) (𝔼 i, ker (f i) (g i)),
    ← Finset.expect_congr rfl (fun y _ => e y), Finset.expect_comm]
  have a (i : I) : 𝔼 y, ker (f i) (g i + y) = 0 :=
    (Fintype.expect_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)).trans (expect_ker (f i))
  simp_rw [a, Fintype.expect_const]

private theorem matrix_project {X F : Type} [Fintype X] [Nonempty X] [Field F] [Fintype F]
    {q d : ℕ} (v : X → Fin q → F) (hv : Function.Injective v) :
    ∃ M : Matrix (Fin d) (Fin q) F,
      𝔼 y, miss (fun x => M *ᵥ v x) y ≤ (Fintype.card F : ℝ) ^ d / Fintype.card X := by
  rw [show (Fintype.card F : ℝ) ^ d = Fintype.card (Fin d → F) by simp]
  apply exists_projection
  intro x z h
  apply expect_ker_zero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv.ne h.symm)
  intro y
  let T : Matrix (Fin d) (Fin q) F :=
    of fun i j' => if j' = j then y i / (v z j - v x j) else 0
  have hT : T *ᵥ (v z - v x) = y := by
    funext i
    simpa [mulVec, dotProduct, T, ite_mul] using div_mul_cancel₀ (y i) (sub_ne_zero.mpr hj)
  refine ⟨T, fun M => ?_⟩
  simp only [← mulVec_sub]
  rw [add_mulVec, hT]

end Project

/-! ### Auxiliary prime -/

variable {K : Type} [Field K] [NumberField K]

local notation "eK" => finrank ℚ K
local notation "ΣK" => K →+* ℂ

@[expose] public section

/-- Residue field. -/
def Res (v : FinPlace K) : Type := 𝓞 K ⧸ v.asIdeal

namespace Res

variable (v : FinPlace K)

instance : Field (Res v) := Ideal.Quotient.field _

instance : Fintype (Res v) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot)

theorem card : Fintype.card (Res v) = Ideal.absNorm v.asIdeal :=
  (Nat.card_eq_fintype_card (α := Res v)).symm.trans (Ideal.absNorm_eq_natCard v.asIdeal).symm

def red : 𝓞 K →+* Res v := Ideal.Quotient.mk v.asIdeal

theorem red_surjective : Function.Surjective (red v) := Ideal.Quotient.mk_surjective

theorem red_eq_zero {x : 𝓞 K} : red v x = 0 ↔ x ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem

end Res

end

/-- Width at the auxiliary prime. -/
@[expose] public def start (v : FinPlace K) : ℝ :=
  log (Fintype.card (Res v)) / (2 * eK)

private theorem start_pow (v : FinPlace K) :
    exp (start v) ^ (2 * eK) = Fintype.card (Res v) := by
  have he : 0 < eK := Module.finrank_pos
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, start, mul_div_cancel₀ _ (by positivity),
    exp_log (by positivity)]

private theorem choose_prime {D : ℕ} (hD : 0 < D) {P : ℝ → Prop}
    (h : ∀ᶠ t in atTop, P t) :
    ∃ v : FinPlace K, (D : 𝓞 K) ∉ v.asIdeal ∧ P (exp (start v)) := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt (t ^ (2 * eK))
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (D + N + 1)
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨v, hv⟩ := Classical.ofNonempty (α := PPlace K p)
  refine ⟨v, ?_, ht _ ?_⟩
  · rw [v.natCast_mem, hv]
    exact fun h => (Nat.le_of_dvd hD h).not_gt (by omega)
  · have le : N ≤ Fintype.card (Res v) := by
      rw [Res.card, v.absNorm_eq, hv]
      exact (show N ≤ p by omega).trans (Nat.le_self_pow (by have := v.f_pos; omega) p)
    by_contra! h
    exact hN.not_ge (by
      calc
        _ ≤ exp (start v) ^ (2 * eK) := by rw [start_pow]; exact_mod_cast le
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h.le _)

private theorem vanish_short {v : FinPlace K} {x : 𝓞 K} (hx : Res.red v x = 0)
    {r : ℝ} (h : ∀ σ : ΣK, ‖σ x‖ ≤ r) (hr : r < exp (start v) ^ 2) : x = 0 := by
  by_contra hne
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hne
  suffices (Ideal.absNorm v.asIdeal : ℝ) < Ideal.absNorm v.asIdeal from (lt_irrefl _ this)
  calc
    _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hn)
        (by simpa only [Int.natCast_natAbs] using
          Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem ((Res.red_eq_zero v).mp hx)))
    _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : K))‖ := by
      rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
    _ ≤ r ^ eK := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => h σ.toRingHom)).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
    _ < (exp (start v) ^ 2) ^ eK :=
      pow_lt_pow_left₀ hr ((norm_nonneg _).trans (h Classical.ofNonempty)) Module.finrank_pos.ne'
    _ = _ := by rw [← pow_mul, start_pow, Res.card]

/-! ### Candidates -/

variable {q : ℕ}

/-- Embedding on integers. -/
@[expose] public def embO (σ : ΣK) : 𝓞 K →+* ℂ :=
  σ.comp (algebraMap _ _)

/-- Mean-square size with margin. -/
@[expose] public def power (B : ℝ) (x : Fin q → 𝓞 K) : ℝ :=
  𝔼 i, 𝔼 σ : ΣK, (1 + (‖embO σ (x i)‖ + B) ^ 2)

/-- Coordinate size. -/
@[expose] public def Small (C : ℝ) (x : Fin q → 𝓞 K) : Prop :=
  ∀ i, ∀ σ : ΣK, ‖embO σ (x i)‖ ≤ C

omit [NumberField K] in
private theorem Small.sub {C : ℝ} {x y : Fin q → 𝓞 K}
    (hx : Small C x) (hy : Small C y) : Small (2 * C) (x - y) := by
  intro i σ
  rw [Pi.sub_apply, map_sub, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hx i σ) (hy i σ))

private theorem power_sub {B : ℝ} (hB : 0 ≤ B) (x y : Fin q → 𝓞 K) :
    power B (x - y) ≤ 2 * (power B x + power B y) := by
  have h (z w : ℂ) :
      1 + (‖z - w‖ + B) ^ 2 ≤ 2 * (1 + (‖z‖ + B) ^ 2 + (1 + (‖w‖ + B) ^ 2)) := by
    have e : ‖z - w‖ + B ≤ (‖z‖ + B) + (‖w‖ + B) := by linarith [norm_sub_le z w]
    linarith only [(pow_le_pow_left₀ (by positivity) e 2).trans add_sq_le]
  simp only [power, ← Finset.expect_add_distrib, Finset.mul_expect, Pi.sub_apply, map_sub]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => h _ _

private theorem small_of_ms {W : ℝ} (hW : 0 ≤ W) {x : Fin q → 𝓞 K}
    (hx : ms x ≤ W ^ 2) : Small (W * √((q : ℝ) * eK)) x := by
  intro i σ
  have hq := i.pos
  have he : 0 < eK := Module.finrank_pos
  rw [ms_eq_sum, div_le_iff₀ (by positivity)] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  refine le_trans ?_ hx
  exact (Finset.single_le_sum (f := fun τ : ΣK => ‖τ (x i)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ σ)).trans (Finset.single_le_sum
    (f := fun i => ∑ τ : ΣK, ‖τ (x i)‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

private theorem power_bound [NeZero q] {C B : ℝ} (hB : 0 ≤ B) {x : Fin q → 𝓞 K}
    (h : Small C x) : power B x ≤ ms x + (1 + B ^ 2 + 2 * C * B) := by
  calc
    _ ≤ 𝔼 i, 𝔼 σ : ΣK, (‖embO σ (x i)‖ ^ 2 + (1 + B ^ 2 + 2 * C * B)) := by
      unfold power
      refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
      linarith only [mul_le_mul_of_nonneg_right (h i σ) hB]
    _ = _ := by
      rw [Finset.expect_congr rfl (fun _ _ => Finset.expect_add_distrib ..),
        Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_const]
      rfl

private theorem enlarge {A A' : ℝ} (hA : 0 < A) (h : A < A') (B C : ℝ) :
    ∀ᶠ t in atTop, (t * A) ^ 2 + (1 + B ^ 2 + 2 * (t * C) * B) ≤ (t * A') ^ 2 := by
  have hp := sub_pos.mpr (pow_lt_pow_left₀ h hA.le two_ne_zero)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((1 + B ^ 2 + 2 * C * B) / (A' ^ 2 - A ^ 2))] with t ht h
  have ht' := zero_le_one.trans ht
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h) ht',
    le_mul_of_one_le_left (show 0 ≤ 1 + B ^ 2 by positivity) ht]

private structure Candidates (v : FinPlace K) (B L W C : ℝ) (q d : ℕ) where
  X : Type
  [fin : Fintype X]
  vec : X ↪ (Fin q → 𝓞 K)
  size : L * (Fintype.card (Res v) : ℝ) ^ d ≤ Fintype.card X
  small x : Small C (vec x)
  bound x : power B (vec x) ≤ W ^ 2

attribute [instance] Candidates.fin

private theorem exists_candidates {D : ℕ} (hD : 0 < D) {B L ε : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hε : 0 < ε) :
    ∃ (v : FinPlace K), (D : 𝓞 K) ∉ v.asIdeal ∧
    ∃ C : ℝ, 0 ≤ C ∧ 2 * C < exp (start v) ^ 2 ∧
    ∃ k : ℕ, 0 < k ∧
      Nonempty (Candidates v B L (exp (start v) * exp (sphereTerm K + ε)) C (2 * k) k) := by
  obtain ⟨k, hk, hs⟩ := exists_sphere_block K (half_pos hε) hL
  let A := exp (sphereTerm K + ε / 2)
  let C := A * √(((2 * k : ℕ) : ℝ) * eK)
  have hA : A < exp (sphereTerm K + ε) := exp_lt_exp.mpr (by linarith)
  obtain ⟨v, hv, ht, he, S, hS, hms⟩ := choose_prime (K := K) hD
    ((eventually_gt_atTop (2 * C)).and ((enlarge (exp_pos _) hA B C).and hs))
  let t := exp (start v)
  have hsmall x (hx : x ∈ S) : Small (t * C) x := by
    unfold C
    rw [← mul_assoc]
    exact small_of_ms (by positivity) (hms x hx)
  refine ⟨v, hv, t * C, by positivity, ?_, k, hk, ?_⟩
  · rw [mul_left_comm, pow_two]
    exact mul_lt_mul_of_pos_left ht (exp_pos _)
  · have : NeZero (2 * k) := ⟨by positivity⟩
    exact ⟨{ X := S
             vec := Function.Embedding.subtype _
             size := by rw [Fintype.card_coe, ← start_pow]; exact hS.le
             small := fun x => hsmall _ x.2
             bound := fun x => (power_bound hB (hsmall _ x.2)).trans
               ((add_le_add_left (hms _ x.2) _).trans he) }⟩

section
variable {v : FinPlace K} {B L W C : ℝ} {d : ℕ}

private theorem Candidates.repeatBlock (s : Candidates v B L W C q d)
    (hL : 1 ≤ L) {m : ℕ} (hm : 0 < m) :
    Nonempty (Candidates v B L W C (m * q) (m * d)) := by
  let e : Fin (m * q) ≃ Fin m × Fin q := finProdFinEquiv.symm
  let u (x : Fin m → s.X) (i : Fin (m * q)) := s.vec (x (e i).1) (e i).2
  have hu : Function.Injective u := by
    intro x y h
    funext j
    apply s.vec.injective
    funext k
    simpa [u] using congrFun h (e.symm (j, k))
  refine ⟨⟨_, ⟨u, hu⟩, ?_, fun x i => s.small _ _, ?_⟩⟩
  · rw [mul_comm m d, pow_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hL hm.ne') (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hL) (by positivity)) s.size _
  · intro x
    have : NeZero m := ⟨hm.ne'⟩
    calc
      _ = 𝔼 j, power B (s.vec (x j)) := by
        unfold power
        rw [← Finset.expect_product' (ι := Fin m), Finset.univ_product_univ]
        exact Fintype.expect_equiv e _ _ (fun _ => rfl)
      _ ≤ _ := Finset.expect_le Finset.univ_nonempty (fun _ _ => s.bound _)

private theorem Candidates.inj_mod (s : Candidates v B L W C q d)
    (hshort : 2 * C < exp (start v) ^ 2) :
    Function.Injective (fun x i => Res.red v (s.vec x i)) := by
  intro x y h
  apply s.vec.injective
  funext i
  exact sub_eq_zero.mp (vanish_short
    (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun h i))
    ((s.small x).sub (s.small y) i) hshort)

/-- Short vectors representing every target after matrix and reduction. -/
private theorem Candidates.encode (s : Candidates v B L W C q d)
    (hB : 0 ≤ B) (hL : 2 < L) (hC : 0 ≤ C) (hshort : 2 * C < exp (start v) ^ 2) :
    ∃ (T : Matrix (Fin d) (Fin q) (Res v))
      (f : (Fin d → Res v) → Fin q → 𝓞 K),
      (∀ y, T *ᵥ (fun i => Res.red v (f y i)) = y) ∧
      (∀ y, Small (2 * C) (f y)) ∧
      𝔼 y, power B (f y) ≤ (1 + 3 * L⁻¹) * W ^ 2 := by
  have hL' := two_pos.trans hL
  have : Nonempty s.X := Fintype.card_pos_iff.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) s.size))
  obtain ⟨T, h⟩ := matrix_project (d := d) _ (s.inj_mod hshort)
  let P (x : Fin q → 𝓞 K) := T *ᵥ (fun i => Res.red v (x i))
  let p (x : s.X) := P (s.vec x)
  have hm : 𝔼 y, miss p y ≤ L⁻¹ := h.trans (by
    rw [← one_div, div_le_div_iff₀ (by positivity) hL', one_mul, mul_comm]
    exact s.size)
  have e (y : Fin d → Res v) :
      ∃ z, P z = y ∧ Small (2 * C) z ∧ power B z ≤ (1 + 3 * miss p y) * W ^ 2 := by
    unfold miss
    by_cases hy : y ∈ Set.range p
    · rw [ite_eq_left hy, mul_zero, add_zero, one_mul]
      obtain ⟨x, rfl⟩ := hy
      exact ⟨s.vec x, rfl, fun i σ => (s.small x i σ).trans (by linarith only [hC]), s.bound x⟩
    · rw [ite_eq_right hy]
      have hl : L⁻¹ < 1 / 2 := by rw [← one_div]; exact one_div_lt_one_div_of_lt two_pos hL
      obtain ⟨a, b, rfl⟩ := exists_pair (hm.trans_lt hl) y
      refine ⟨_, ?_, (s.small a).sub (s.small b), ?_⟩
      · simp only [P, p, Pi.sub_apply, map_sub, ← mulVec_sub]
        rfl
      · exact (power_sub hB _ _).trans (by linarith only [s.bound a, s.bound b])
  choose f hf hsmall hpow using e
  refine ⟨T, f, hf, hsmall, (Finset.expect_le_expect (fun y _ => hpow y)).trans ?_⟩
  rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  gcongr

end

/-! ### Shape and existence -/

variable {v : FinPlace K} {D : ℕ}

/-- Initial leaf and pre-matrix data. -/
public structure Shape (v : FinPlace K) (D q : ℕ) where
  d : ℕ
  len : q = 2 * d
  M : Matrix (Fin q) (Fin q) (𝓞 K)
  sig : (Fin d → Res v) → Fin q → 𝓞 K
  target x (i : Fin q) :
    Res.red v ((M *ᵥ sig x) i) = if h : i.val < d then x ⟨i, h⟩ else 0
  sub_dvd x i : (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i

namespace Shape

variable (S : Shape v D q)

@[expose] public def leaf : Leaf K q := ⟨_, S.sig⟩

public theorem width (hq : 0 < q) : S.leaf.width = start v := by
  have hd : 0 < S.d := Nat.pos_of_mul_pos_left (S.len ▸ hq)
  have he : 0 < eK := Module.finrank_pos
  change log (Fintype.card (Fin S.d → Res v)) / (q * (eK : ℝ)) = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, start]
  rw [show (q : ℝ) = 2 * S.d by exact_mod_cast S.len]
  field_simp

public structure Bounds (B ε C : ℝ) : Prop where
  mat i : Small C (S.M i)
  signal x : Small C (S.sig x)
  power_le : 𝔼 x, power B (S.sig x) ≤ exp (start v + sphereTerm K + ε) ^ 2

end Shape

private theorem lift_matrix (h : (D : 𝓞 K) ∉ v.asIdeal) :
    ∃ C : ℝ, ∀ {q d : ℕ} (T : Matrix (Fin d) (Fin q) (Res v)),
      ∃ M : Matrix (Fin q) (Fin q) (𝓞 K),
        (∀ i, Small C (M i)) ∧
        (∀ x i, (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i) ∧
        ∀ x (i : Fin q), Res.red v ((M *ᵥ x) i) =
          if h : i.val < d then (T *ᵥ (fun j => Res.red v (x j))) ⟨i, h⟩ else 0 := by
  have hn : (Res.red v (D : 𝓞 K)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mt (Res.red_eq_zero v).mp h)
  have hlift (y : Res v) : ∃ z, Res.red v z = y ∧ (D : 𝓞 K) ^ 2 ∣ z := by
    obtain ⟨a, ha⟩ := Res.red_surjective v (y / (Res.red v (D : 𝓞 K)) ^ 2)
    exact ⟨_ * a, by rw [map_mul, map_pow, ha, mul_div_cancel₀ _ hn], dvd_mul_right _ _⟩
  choose f hf hdvd using hlift
  obtain ⟨C, hC⟩ := Finite.exists_le fun (x : Res v × ΣK) => ‖embO x.2 (f x.1)‖
  refine ⟨1 + C, fun {q d} T => ?_⟩
  let I : Matrix (Fin q) (Fin q) (𝓞 K) := 1
  let F := of fun i j => f ((if h : (i : Fin q).val < d then T ⟨i, h⟩ j else 0) -
    Res.red v (I i j))
  refine ⟨I + F, fun i j σ => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [Matrix.add_apply, map_add]
    refine (norm_add_le ..).trans (add_le_add ?_ (hC (_, σ)))
    simp only [I, Matrix.one_apply]
    split <;> simp
  · rw [add_mulVec, show I = 1 from rfl, one_mulVec, Pi.add_apply, add_sub_cancel_left]
    simp only [mulVec, dotProduct, F, of_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hdvd _) _
  · simp only [mulVec, dotProduct, Matrix.add_apply, F, of_apply, map_sum, map_mul, map_add, hf,
      add_sub_cancel]
    by_cases hi : i.val < d <;> simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    rfl

/-- Shapes in every positive multiple of a certain block length, with a fixed
auxiliary prime and uniform bounds on entries. -/
public theorem exists_shapes (hD : 0 < D) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (v : FinPlace K) (C : ℝ), 0 ≤ C ∧ ∃ b : ℕ, 0 < b ∧
      ∀ m : ℕ, 0 < m → ∃ S : Shape v D (m * b), S.Bounds B ε C := by
  obtain ⟨L, hL, hLe⟩ : ∃ L : ℝ, 2 < L ∧ 1 + 3 * L⁻¹ ≤ exp ε := by
    have he := one_lt_exp_iff.mpr hε
    obtain ⟨L, hL⟩ := exists_gt (max 2 (3 / (exp ε - 1)))
    obtain ⟨h₂, h₃⟩ := max_lt_iff.mp hL
    refine ⟨L, h₂, ?_⟩
    rw [← div_eq_mul_inv, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (two_pos.trans h₂),
      mul_comm]
    exact ((div_lt_iff₀ (sub_pos.mpr he)).mp h₃).le
  obtain ⟨v, hv, C, hC, hshort, k, hk, ⟨s⟩⟩ :=
    exists_candidates (K := K) hD hB (two_pos.trans hL).le (half_pos hε)
  obtain ⟨R, hR⟩ := lift_matrix hv
  refine ⟨v, max R (2 * C), le_max_of_le_right (by positivity),
    2 * k, by positivity, fun m hm => ?_⟩
  obtain ⟨s'⟩ := s.repeatBlock (one_lt_two.trans hL).le hm
  obtain ⟨T, f, hf, hsmall, hp⟩ := s'.encode hB hL hC hshort
  obtain ⟨M, hM, hdvd, ht⟩ := hR T
  refine ⟨⟨m * k, mul_left_comm .., M, f, fun x i => by rw [ht, hf], hdvd⟩, ?_⟩
  refine ⟨fun i j σ => le_max_of_le_left (hM i j σ),
    fun x i σ => le_max_of_le_right (hsmall x i σ),
    hp.trans ((mul_le_mul_of_nonneg_right hLe (sq_nonneg _)).trans_eq ?_)⟩
  rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring

end OAI.NumberTheory.Beal.Width
