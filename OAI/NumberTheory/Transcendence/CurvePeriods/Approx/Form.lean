module

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.NoetherNormalization
import OAI.NumberTheory.Transcendence.Shared.AffineDimension
import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Polynomial.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Approximation for a form

We pass to germs along an ultrafilter. A too-good approximation
implies, by applying the subspace property degree by degree, an
impossible scaling inequality on the dimensions of graded pieces
of an auxiliary algebra.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form

open Filter Module

section Growth

open MvPolynomial

variable {k A ι : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι]

lemma finrank_box (d n : ℕ) :
    finrank k (restrictTotalDegree (Fin d) k n) ≤ (n+1)^d := by
  refine (Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree _ _ n)).trans ?_
  unfold restrictDegree
  rw [finrank_eq_nat_card_basis (basisRestrictSupport _ _)]
  rw [← show Nat.card (Fin d → Fin (n+1)) = (n+1)^d by simp [Nat.card_eq_fintype_card]]
  exact Nat.card_le_card_of_injective (fun x i ↦ ⟨x.val i, Nat.lt_succ_of_le (x.property i)⟩)
    fun _ _ h ↦ Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))

lemma growth (g : ι → A) {D : ℕ} (hdim : ringKrullDim A ≤ D) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ U : Submodule k A, Module.Finite k U ∧
      finrank k U ≤ C * (n+1)^D ∧
      ∀ t ≤ n, ∀ w : Fin t → ι, (∏ i, g (w i)) ∈ U := by
  obtain ⟨d,f,hf,hm⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨p,hp⟩ := Ideal.exists_maximal A
  let R := MvPolynomial (Fin d) k
  let : Algebra R A := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun _ ↦ (f.commutes _).symm
  have : Module.Finite R A := hm
  rw [(AffineDimension.dimension_of_normalization p d f hf
    (Algebra.IsIntegral.isIntegral (R := R))).2] at hdim
  obtain ⟨r,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := A)
  have gen (x : A) : ∃ c : Fin r → R, ∑ i, c i • v i = x :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (hv.symm ▸ Submodule.mem_top)
  obtain ⟨c,hc⟩ := gen 1
  choose a ha using fun i j ↦ gen (g i * v j)
  obtain ⟨b,hb⟩ := ((Set.finite_range fun i ↦ totalDegree (c i)).union
    (Set.finite_range fun t : ι × Fin r × Fin r ↦ totalDegree (a t.1 t.2.1 t.2.2))).bddAbove
  have repr (t) (w : Fin t → ι) : ∃ e : Fin r → R,
      ∑ i, e i • v i = ∏ i, g (w i) ∧ ∀ i, totalDegree (e i) ≤ b*(t+1) := by
    induction t with
    | zero => exact ⟨c, by rwa [Fin.prod_univ_zero], fun i ↦ (hb (Or.inl ⟨i,rfl⟩)).trans (by simp)⟩
    | succ t ih =>
      obtain ⟨e,he,hle⟩ := ih (fun i ↦ w i.succ)
      refine ⟨fun i ↦ ∑ j, e j * a (w 0) j i, ?_, fun i ↦ totalDegree_finsetSum_le fun j _ ↦ ?_⟩
      · simp_rw [Fin.prod_univ_succ, ← he, Finset.mul_sum, Finset.sum_smul, mul_smul,
          mul_smul_comm]
        exact Finset.sum_comm.trans (by simp_rw [← Finset.smul_sum, ha])
      · exact (totalDegree_mul _ _).trans (by nlinarith [hle j, hb (Or.inr ⟨⟨w 0,j,i⟩,rfl⟩)])
  refine ⟨r * (b+1)^d, fun n ↦ ⟨LinearMap.range ((Fintype.linearCombination R v).restrictScalars k
    ∘ₗ LinearMap.piMap fun _ ↦ (restrictTotalDegree (Fin d) k (b*(n+1))).subtype), inferInstance,
    (LinearMap.finrank_range_le _).trans ?_, fun t ht w ↦ ?_⟩⟩
  · simpa [finrank_pi_fintype, mul_assoc] using Nat.mul_le_mul_left r ((finrank_box _ _).trans <|
      (Nat.pow_le_pow_left (show _ ≤ (b+1)*(n+1) by nlinarith) d).trans <| (mul_pow ..).trans_le <|
        Nat.mul_le_mul_left _ <| Nat.pow_le_pow_right n.succ_pos (by exact_mod_cast hdim))
  · exact (repr t w).elim fun e ⟨he, h⟩ ↦ ⟨fun i ↦ ⟨e i,(mem_restrictTotalDegree _ _ _).mpr
      ((h i).trans (by gcongr))⟩, by simpa [Fintype.linearCombination_apply] using he⟩

end Growth

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form
