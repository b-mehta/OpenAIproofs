module

public import OAI.NumberTheory.Transcendence.Arith.Gauge.Det
public import OAI.NumberTheory.Transcendence.Arith.Gauge.Operations
/-!
# Pivot bases for a test gauge

A pivot basis consists of vectors mapped to an echelon basis of the test image.
We give an exchange lemma: update one pivot row, changing the basis by rank one.
Applications include

* a Plücker-type bound (all test entries of any pivot basis),
* existence of a small pivot basis locally,
* clipping arguments (controlling costs and rank).

Compare also the existing minor and interpolation lemmas in
`OAI.NumberTheory.Transcendence.MatrixApprox.Factor`, for a normed field/matrix formulation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {I J : Type*}

/-- In a pivot basis all coordinate functionals are among the tests. -/
def Pivot (f : V →ₗ[K] (J → K)) (b : Basis I K V) : Prop :=
  ∀ i, ∃ j, ∀ x, f x j = b.repr x i

variable [Fintype I] [DecidableEq I]

private theorem basis_exchange (b : Basis I K V) (f : V →ₗ[K] (J → K))
    (i : I) (j : J) (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V,
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  let t (k : I) := (f (b k) j - if k = i then 1 else 0) / f (b i) j
  let A (k : I) := b k - t k • b i
  have ho (k) (hk : k ≠ i) (l) : b.repr (A l) k = b.repr (b l) k := by
    simp [A, Finsupp.single_apply, Ne.symm hk]
  have hd : b.det A = (f (b i) j)⁻¹ := by
    have hm : b.toMatrix A =
        (b.toMatrix b).updateRow i (fun k => b.repr (A k) i) := by
      ext k l
      rw [Matrix.updateRow_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
      split
      · next he => rw [he]
      · next he => exact ho _ he _
    rw [Basis.det_apply, hm, ← Matrix.cramer_transpose_apply]
    simp [Matrix.cramer_one, A, t]
    field_simp; ring
  obtain ⟨a, ha⟩ := exists_basis_det b (hd.trans_ne (inv_ne_zero h))
  refine ⟨a, ?_, ?_, by rw [ha, hd], fun k => by simp [ha, A, t]⟩
  · have he : (LinearMap.proj j).comp f = a.coord i := by
      apply a.ext
      intro k
      rw [Basis.coord_apply, Basis.repr_self_apply, ha]
      simp [A, t, div_mul_cancel₀ _ h]
    exact fun x => LinearMap.congr_fun he x
  · intro k hk
    have he : b.coord k = a.coord k := by
      apply a.ext
      intro l
      rw [Basis.coord_apply, Basis.coord_apply, a.repr_self_apply, ha,
        ho _ hk, b.repr_self_apply]
    exact fun x => LinearMap.congr_fun he x

variable {f : V →ₗ[K] (J → K)} {b : Basis I K V}

theorem Pivot.exchange (hb : Pivot f b) {i : I} {j : J} (h : f (b i) j ≠ 0) :
    ∃ a : Basis I K V, Pivot f a ∧
      (∀ x, f x j = a.repr x i) ∧
      (∀ k, k ≠ i → ∀ x, b.repr x k = a.repr x k) ∧
      b.det a = (f (b i) j)⁻¹ ∧
      ∀ k, b k - a k = ((f (b k) j - if k = i then 1 else 0) / f (b i) j) • b i := by
  obtain ⟨a, ha, ho, hm⟩ := basis_exchange b f i j h
  refine ⟨a, fun k => ?_, ha, ho, hm⟩
  by_cases hk : k = i
  · subst k; exact ⟨_, ha⟩
  · obtain ⟨l, hl⟩ := hb k
    exact ⟨l, fun x => (hl x).trans (ho k hk x)⟩

omit [DecidableEq I] in
theorem exists_pivot (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a := by
  suffices ∀ s : Finset I, ∃ a : Basis I K V, ∀ i ∈ s, ∃ j, ∀ x, f x j = a.repr x i by
    simpa [Pivot] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp⟩
  | insert i s hi ih =>
    obtain ⟨b', hb⟩ := ih
    have : ∃ j, f (b' i) j ≠ 0 := by
      by_contra! h
      exact b'.ne_zero i (hf (by rw [map_zero]; exact funext h))
    obtain ⟨j, h⟩ := this
    obtain ⟨a, ha, ho, -⟩ := basis_exchange b' f i j h
    refine ⟨a, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨_, ha⟩
    obtain ⟨l, hl⟩ := hb k hk
    exact ⟨l, fun x => (hl x).trans (ho k (by rintro rfl; contradiction) x)⟩

omit [DecidableEq I] in
theorem finite_pivot [Finite J] : Set.Finite {b : Basis I K V | Pivot f b} := by
  let T := {b : Basis I K V // Pivot f b}
  choose j hj using (fun b : T => b.property)
  have hin : Function.Injective j := by
    intro b c h
    have he (x) (i) : b.val.repr x i = c.val.repr x i := by rw [← hj, ← hj, h]
    apply Subtype.ext
    ext i
    exact b.val.ext_elem (fun k => by rw [b.val.repr_self_apply, he, c.val.repr_self_apply])
  exact Finite.of_injective _ hin

omit [DecidableEq I] in
theorem exists_pivot_small [Finite J] (α : AbsoluteValue K ℝ)
    (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i j, α (f (a i) j) ≤ 1 := by
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image _
    (fun a : Basis I K V => α (b.det a)) finite_pivot (exists_pivot b hf)
  change Pivot f a at ha
  refine ⟨a, ha, fun i j => ?_⟩
  by_cases h : f (a i) j = 0
  · rw [h, map_zero]; exact zero_le_one
  obtain ⟨c, hc, -, -, hd, -⟩ := ha.exchange h
  specialize hmin c hc
  rw [← Basis.det_mul_det b a c, hd, map_mul, map_inv₀, ← div_eq_mul_inv,
    le_div_iff₀ (α.pos h)] at hmin
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (α.pos (b.isUnit_det a).ne_zero)

theorem exists_retraction [Finite J] [DecidableEq J] (α : AbsoluteValue K ℝ)
    (f : V →ₗ[K] (J → K)) (hf : Function.Injective f) :
    ∃ p : (J → K) →ₗ[K] V, (∀ x, p (f x) = x) ∧
      (∀ j i, α (f (p (Pi.single j 1)) i) ≤ 1) ∧
      (∀ j i, α ((Pi.single j (1 : K) : J → K) i - f (p (Pi.single j 1)) i) ≤ 1) := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hle⟩ := exists_pivot_small α (Module.finBasis K V) hf
  choose σ hσ using ha
  have hinj : σ.Injective := fun i k h => by
    have := (hσ i (a k)).symm.trans (h ▸ hσ k (a k))
    simp [Finsupp.single_apply] at this
    exact this.symm
  refine ⟨a.equivFun.symm.toLinearMap ∘ₗ LinearMap.funLeft K K σ, fun x => by simp [hσ], ?_⟩
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Basis.equivFun_symm_apply, LinearMap.funLeft_apply]
  refine forall_and.1 fun j => forall_and.1 fun i => ?_
  by_cases hj : ∃ k, σ k = j
  · obtain ⟨k, rfl⟩ := hj
    rw [Fintype.sum_eq_single k fun l hl => by simp [hinj.ne hl]]
    by_cases hi : i = σ k
    · subst hi
      simp [hσ]
    · simp [hi, hle]
  · simp only [not_exists] at hj
    simp [hj, Pi.single_apply, apply_ite α, ite_le_one]

/-! ## Determinant bound for free entries -/

omit [Fintype I] [DecidableEq I] in
theorem Pivot.le_test [Finite J] (hb : Pivot f b) (v : P) (x : V) (i) :
    abv v (b.repr x i) ≤ test v f x := by
  obtain ⟨j, hj⟩ := hb i
  rw [← hj]
  exact Gauge.le_test ..

omit [Fintype I] [DecidableEq I] in
theorem Pivot.injective (hb : Pivot f b) : Function.Injective f := by
  intro x y h
  apply b.ext_elem
  intro i
  obtain ⟨j, hj⟩ := hb i
  rw [← hj, ← hj, h]

variable [Finite J]

theorem Pivot.logDet_lower (hb : Pivot f b) (v : P) :
    0 ≤ logDet v (test v f) b + finrank K V * arch v (log (finrank K V)) := by
  have h := le_logDet_of_repr_const (v := v) (g := test v f) b 0
    (fun x i => by rw [exp_zero, one_mul]; exact hb.le_test ..)
  linear_combination h

theorem Pivot.entry_le (hb : Pivot f b) (v : P) (i j) :
    abv v (f (b i) j) ≤
      exp (logDet v (test v f) b + finrank K V * arch v (log (finrank K V))) := by
  by_cases h : f (b i) j = 0
  · rw [h, map_zero]; exact (exp_pos _).le
  obtain ⟨c, hc, -, -, hd, -⟩ := hb.exchange h
  have h' := hc.logDet_lower v
  rw [(isGauge_test v hb.injective).logDet_change b c, hd, map_inv₀, log_inv] at h'
  rw [← log_le_iff_le_exp ((abv v).pos h)]
  linear_combination h'

omit [DecidableEq I] in
theorem exists_pivot_unit (v : P) (b : Basis I K V) (hf : Function.Injective f) :
    ∃ a : Basis I K V, Pivot f a ∧ ∀ i, test v f (a i) ≤ 1 := by
  obtain ⟨a, ha, hs⟩ := exists_pivot_small (abv v) b hf
  exact ⟨a, ha, fun i => test_le zero_le_one (hs i)⟩

omit [DecidableEq I] in
theorem Pivot.exists_height_bound [Laws P] (hb : Pivot f b) :
    ∃ E : P → ℝ,
      HasMean E (cost (fun v : P => test v f) + finrank K V * log (finrank K V)) ∧
      (∀ v, 0 ≤ E v) ∧ ∀ v i j, abv v (f (b i) j) ≤ exp (E v) := by
  exact ⟨_, ((good_test hb.injective).hasMean_logDet b).add
    ((hasMean_arch _).const_mul _), hb.logDet_lower, hb.entry_le⟩

/-! ## Tensor tests -/

theorem tensor_test_le (hf : Function.Injective f) {v : P} {h : W → ℝ}
    (hh : IsSeminorm v h) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ j, h (evalLeft ((LinearMap.proj j).comp f) z) ≤ C) :
    tensor v (test v f) h z ≤ exp (arch v (log (finrank K V))) * C := by
  have := FiniteDimensional.of_injective f hf
  obtain ⟨a, ha, hs⟩ := exists_pivot_unit v (Module.finBasis K V) hf
  conv_lhs => rw [← sum_evalLeft a z]
  conv_rhs => rw [Module.finrank_eq_card_basis a]
  apply (isSeminorm_tensor ..).sum_bound' hC
  intro i
  refine ((isSeminorm_test v f).tensor_tmul_le hh ..).trans ?_
  obtain ⟨j, hj⟩ := ha i
  rw [← show (LinearMap.proj j).comp f = a.coord i from LinearMap.ext hj]
  exact (mul_le_mul (hs i) (hz j) (hh.nonneg _) zero_le_one).trans_eq (one_mul _)

variable {L : Type*} [Finite L]

theorem tensor_test_test_le (hf : Function.Injective f) (g : W →ₗ[K] (L → K))
    (t : J → L → V ⊗[K] W →ₗ[K] K)
    (ht : ∀ j k x y, t j k (x ⊗ₜ y) = f x j * g y k)
    (v : P) (z : V ⊗[K] W) {C : ℝ} (hC : 0 ≤ C) (hz : ∀ j k, abv v (t j k z) ≤ C) :
    tensor v (test v f) (test v g) z ≤ exp (arch v (log (finrank K V))) * C := by
  refine tensor_test_le hf (isSeminorm_test ..) z hC (fun j => test_le hC fun k => ?_)
  have h (u : V ⊗[K] W) : g (evalLeft ((LinearMap.proj j).comp f) u) k = t j k u := by
    induction u with
    | tmul x y => simp [ht]
    | add x y hx hy => simp [hx, hy]
  rw [h]
  exact hz ..

end OAI.NumberTheory.Transcendence.Arith.Gauge
