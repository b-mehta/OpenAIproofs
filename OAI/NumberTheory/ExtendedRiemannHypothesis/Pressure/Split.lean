module

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.PiTopology

section
-- merged from OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

@[expose] public section

set_option autoImplicit false
noncomputable section
open Function

variable {σ τ R : Type*}

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries

/-- Glue two multi-indices. -/
def sumIndex : ((σ →₀ ℕ) × (τ →₀ ℕ)) ≃+ (σ ⊕ τ →₀ ℕ) where
  toEquiv := Finsupp.sumFinsuppEquivProdFinsupp.symm
  map_add' x y := by ext i; cases i <;> rfl

@[simp] lemma sumIndex_inl (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inl i) = x.1 i := rfl
@[simp] lemma sumIndex_inr (x : (σ →₀ ℕ) × (τ →₀ ℕ)) (i) : sumIndex x (.inr i) = x.2 i := rfl

lemma sumIndex_zero (i : σ →₀ ℕ) (j : τ →₀ ℕ) : sumIndex (i, j) = 0 ↔ i = 0 ∧ j = 0 := by
  rw [EmbeddingLike.map_eq_zero_iff]
  simp

open Finset in
private lemma antidiag [DecidableEq σ] [DecidableEq τ] [AddCommMonoid R]
    (i : σ →₀ ℕ) (j : τ →₀ ℕ) (f : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) → R) :
    ∑ p ∈ antidiagonal (sumIndex (i, j)), f p =
      ∑ a ∈ antidiagonal i, ∑ b ∈ antidiagonal j,
        f (sumIndex (a.1, b.1), sumIndex (a.2, b.2)) := by
  symm; rw [← sum_product']

  refine sum_equiv ((Equiv.prodProdProdComm ..).trans
    (Equiv.prodCongr sumIndex.toEquiv sumIndex.toEquiv)) ?_ (fun _ _ ↦ rfl)
  simp [← map_add]

section
variable [CommSemiring R]

def sumFn (f : MvPowerSeries (σ ⊕ τ) R) : MvPowerSeries σ (MvPowerSeries τ R) :=
  fun i j ↦ coeff (sumIndex (i, j)) f

/-- Two blocks of variables, with the first block outermost. -/
def sumEquiv : MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ R) where
  toFun := sumFn
  invFun g k := coeff (sumIndex.symm k).2 (coeff (sumIndex.symm k).1 g)
  left_inv f := by
    ext k
    change f (sumIndex (sumIndex.symm k)) = f k
    rw [sumIndex.apply_symm_apply]
  right_inv g := by
    ext i j
    change g (sumIndex.symm (sumIndex (i, j))).1 (sumIndex.symm (sumIndex (i, j))).2 = g i j
    rw [sumIndex.symm_apply_apply]
  map_add' _ _ := rfl
  map_mul' f g := by
    classical
    apply MvPowerSeries.ext; intro i
    apply MvPowerSeries.ext; intro j
    conv => rhs; rw [coeff_mul, map_sum]; simp only [coeff_mul]
    exact (coeff_mul (sumIndex (i, j)) f g).trans (antidiag ..)
  commutes' r := by
    classical
    rw [algebraMap_apply, algebraMap_apply, algebraMap_apply]
    ext i j
    change coeff (sumIndex (i, j)) (C r) = coeff j (coeff i (C (C r)))
    simp only [coeff_C, sumIndex_zero]
    split_ifs <;> simp_all [coeff_C]

lemma ext_blocks {f g : MvPowerSeries σ (MvPowerSeries τ R)}
    (h : ∀ i j, coeff j (coeff i f) = coeff j (coeff i g)) : f = g :=
  ext (fun i ↦ ext (h i))

@[simp] lemma coeff_sumEquiv (f : MvPowerSeries (σ ⊕ τ) R) (i j) :
    coeff j (coeff i (sumEquiv f)) = coeff (sumIndex (i, j)) f := rfl

@[simp] lemma sumEquiv_monomial (i : σ →₀ ℕ) (j : τ →₀ ℕ) (x : R) :
    sumEquiv (monomial (sumIndex (i, j)) x) = monomial i (monomial j x) := by
  classical
  apply ext_blocks; intro k l
  by_cases e : k = i <;> simp [coeff_monomial, e]

lemma sumIndex_single_left (i : σ) (k : ℕ) :
    sumIndex (Finsupp.single i k, (0 : τ →₀ ℕ)) = Finsupp.single (.inl i) k := by
  classical ext x; cases x <;> simp [Finsupp.single_apply]

@[simp] lemma sumEquiv_X_inl (i : σ) :
    sumEquiv (R := R) (τ := τ) (X (.inl i)) = X i := by
  rw [X, ← sumIndex_single_left, sumEquiv_monomial, X]
  change monomial _ (C 1) = _
  rw [map_one]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
end
end

end

/-!
# Extracting a block of power-series variables (right block outermost)

A version of `sumEquiv` useful for extracting coefficients
in fresh variables added to an existing system. Includes a pure-tensor
coefficient rule over a commutative semiring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

open MvPowerSeries

variable {σ τ R : Type*} [CommSemiring R]

/-- Collect the fresh variables on the outside. -/
def sumEquivRight :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries τ (MvPowerSeries σ R) :=
  (renameEquiv R (Equiv.sumComm σ τ)).trans sumEquiv

lemma coeff_sumEquivRight (a : MvPowerSeries (σ ⊕ τ) R) (s t) :
    coeff s (coeff t (sumEquivRight a)) = coeff (sumIndex (s, t)) a := by
  rw [sumEquivRight, AlgEquiv.trans_apply, coeff_sumEquiv, renameEquiv_apply]
  let e := Equiv.sumComm σ τ
  have h : (sumIndex (s, t)).embDomain e.toEmbedding = sumIndex (t, s) := by
    rw [Finsupp.embDomain_eq_mapDomain]
    ext i
    obtain ⟨i, rfl⟩ := e.surjective i
    refine (Finsupp.mapDomain_apply_of_injective e.injective _ i).trans ?_
    cases i <;> rfl
  rw [← h]
  exact coeff_embDomain_rename e.toEmbedding _ _

@[simp] lemma sumEquivRight_X_inr (j : τ) :
    sumEquivRight (X (Sum.inr j) : MvPowerSeries (σ ⊕ τ) R) = X j := by
  simp [sumEquivRight]

private lemma map_inl (s : σ →₀ ℕ) :
    s.mapDomain Sum.inl = sumIndex (s, (0 : τ →₀ ℕ)) := by
  ext (i|i)
  · exact Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ i
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)

@[simp] lemma sumEquivRight_rename_inl [Finite σ] (a : MvPowerSeries σ R) :
    sumEquivRight (τ := τ) (rename Sum.inl a) = C a := by
  classical
  apply ext_blocks
  intro t s
  rw [coeff_sumEquivRight, coeff_rename, coeff_C]
  split
  · subst t
    rw [Finset.sum_eq_single s]
    · simp [map_inl]
    · simp [map_inl]
  · rw [map_zero]
    rw [Finset.sum_eq_zero]
    simp [map_inl]
    grind

private lemma map_inr (t : τ →₀ ℕ) :
    t.mapDomain Sum.inr = sumIndex ((0 : σ →₀ ℕ), t) := by
  ext (i|i)
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  · exact Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ i

@[simp] lemma sumEquivRight_rename_inr [Finite τ] (a : MvPowerSeries τ R) :
    sumEquivRight (σ := σ) (rename Sum.inr a) = map C a := by
  classical
  apply ext_blocks
  intro t s
  rw [coeff_sumEquivRight, coeff_rename, coeff_map, coeff_C]
  split
  · subst s
    rw [Finset.sum_eq_single t]
    · simp [map_inr]
    · simp [map_inr]
  · rw [Finset.sum_eq_zero]
    simp [map_inr]
    grind

lemma coeff_block_mul [Finite σ] [Finite τ] (s t)
    (a : MvPowerSeries σ R) (b : MvPowerSeries τ R) :
    coeff (sumIndex (s, t)) (rename Sum.inl a * rename Sum.inr b) =
      coeff s a * coeff t b := by
  rw [← coeff_sumEquivRight, map_mul, sumEquivRight_rename_inl,
    sumEquivRight_rename_inr, coeff_C_mul, coeff_map, coeff_mul_C]

end OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks
