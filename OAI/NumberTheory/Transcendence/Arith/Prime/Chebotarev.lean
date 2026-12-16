module

public import OAI.NumberTheory.Transcendence.Arith.CFT.SpecUpper
public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
import OAI.NumberTheory.Transcendence.Arith.Prime.Density
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal
import OAI.NumberTheory.Transcendence.Arith.CFT.Dual
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Henselian

/-!
# Upper norm inequality and (topological) Chebotarev

Assembly steps:

* `CFT.UpperNorm` (assuming `Thesis.LTheory`). For the Hecke characters of
  the norm quotient, impose value 1.
  `PrimeDensity.orthogonality` computes the Dirichlet density. On the other hand
  the resulting set includes all primes below degree-one primes of L, giving
  the upper norm inequality.
* `Local.FrobeniusDensity` (assuming `Thesis.LTheory` and `CFT.Reciprocity`).
  This topological version of Chebotarev is an existence/density-of-elements
  statement, not an asymptotic. Reduce to an abelian extension with prescribed
  values of Galois characters on Frobenius elements of degree-one primes.
  Reciprocity converts this to prescribing values of Hecke characters, then
  the analytic existence argument applies.
-/

noncomputable section

open Filter Topology Set NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith
open PrimeDensity

/-! ### Upper bound on norm index -/

namespace CFT

/-- A mean can increase by at most the field degree if pulling back
a nonnegative function (or taking a minorant). -/
private lemma le_pullback {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] {f : FinPlace K → ℂ} {g : FinPlace L → ℂ} {x y : ℂ}
    (hf : HasMean f x) (hg : HasMean g y) (hn : ∀ v, 0 ≤ (f v).re)
    (h : ∀ w, (g w).re ≤ (f (w.comap (algebraMap K L))).re) :
    y.re ≤ Module.finrank K L * x.re := by
  refine le_of_tendsto_of_tendsto
    ((Complex.continuous_re.tendsto _).comp hg.tendsto)
    (((Complex.continuous_re.tendsto _).comp hf.tendsto).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin,
    scale_tendsto.eventually (eventually_ge_atTop 0)] with s (hs : 1 < s) hscale
  dsimp
  rw [Complex.div_ofReal_re, Complex.div_ofReal_re, ← mul_div_assoc,
    Complex.re_tsum (hg.summable hs), Complex.re_tsum (hf.summable hs)]
  apply div_le_div_of_nonneg_right _ hscale
  obtain ⟨sum, le⟩ := pullback_bound L (f := fun v => (f v * weight s v).re)
    (by
      intro v
      simpa [Complex.mul_re] using mul_nonneg (hn v) (weight_pos s v).le)
    ((hf.summable hs).map Complex.reCLM Complex.reCLM.continuous)
  refine le_trans (Summable.tsum_le_tsum ?_ ?_ sum) le
  · intro w
    let i := algebraMap K L
    let v := w.comap i
    change _ ≤ (_ * weight s v : ℂ).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    refine mul_le_mul (h w) ?_ (weight_pos s w).le (hn _)
    rw [weight, weight, FinPlace.absNorm_relF (show w.comap i = v from rfl)]
    have hz := HeightOneSpectrum.one_lt_absNorm v
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (zero_lt_one.trans hz))
      (by exact_mod_cast Nat.le_self_pow (FinPlace.relF_pos i w).ne' _)
      (neg_nonpos.mpr (zero_lt_one.trans hs).le)
  · exact (hg.summable hs).map Complex.reCLM Complex.reCLM.continuous

public theorem UpperNorm.assemblyStep [Thesis.LTheory.{0}] : UpperNorm := by
  intro K L _ _ _ _ _ _ hopen
  let i := algebraMap K L
  let U := Idele.diag.range ⊔ (Idele.normMap i).range
  have hd : Idele.diag.range ≤ U := le_sup_left
  have hu : IsOpen (U : Set (Idele K)) := Subgroup.isOpen_mono le_sup_right hopen
  have := Idele.finiteIndex hu hd

  -- Density of the primes where all characters take value 1.
  let A := Hecke.ann U
  have hcard : Nat.card A = U.index := Hecke.card_ann hu hd
  have : Finite A := Nat.finite_of_card_ne_zero (hcard ▸ Subgroup.FiniteIndex.index_ne_zero)
  suffices (1 : ℂ).re ≤ Module.finrank K L * ((Nat.card A : ℂ)⁻¹).re by
    rw [hcard, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.one_re,
      ← div_eq_mul_inv, one_le_div (Nat.cast_pos.mpr (hcard ▸ Nat.card_pos))] at this
    exact_mod_cast this
  -- These include the contractions of all primes of absolute local degree one.
  refine le_pullback (orthogonality A.subtype A.subtype_injective 1)
    ((hasMean_one (K := L)).degreeOne (by simp))
    (by
      intro
      split <;> simp) fun w => ?_
  rcases ne_or_eq w.deg 1 with hw | hw
  · simp [hw, apply_ite Complex.re, ite_nonneg]

  -- At local degree one every element is a norm.
  let v := w.comap i
  have hcv : (Place.fin w).comap i = Place.fin v := FinPlace.over rfl
  have hr : (Place.fin w).relDeg i = 1 :=
    Nat.eq_one_of_mul_eq_one_left ((Place.deg_eq hcv).symm.trans hw)
  have hm : varpi v ∈ U := le_sup_right (a := Idele.diag.range)
    ⟨Idele.single _ (Place.mapUnits hcv v.uniformizer), by
      rw [Idele.normMap_single hcv, Place.normMap_mapUnits, hr, pow_one, varpi]⟩
  rw [ite_eq_left hw, ite_eq_left]
  exact fun a => Hecke.mem_ann.mp a.prop hm

end CFT


end OAI.NumberTheory.Transcendence.Arith
