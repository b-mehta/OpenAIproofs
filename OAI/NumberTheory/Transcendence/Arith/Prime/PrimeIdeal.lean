module

public import OAI.NumberTheory.Transcendence.Arith.Thesis.L
public import OAI.NumberTheory.Transcendence.Arith.Place.Below
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Prime ideal theorem

Here in the form counting primes of degree 1. We need the Dedekind
zeta function (`Thesis.LTheory`) with simple pole. Use the classical
3-4-1 trick for nonvanishing on the edge. Mathlib's Wiener–Ikehara theorem
(`WienerIkehara.tendsto_sum_div`) gives the last step to the natural mean.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter
open scoped Topology Classical

universe u

variable (K : Type u) [Field K] [NumberField K]

@[expose] public def ones (p : Nat.Primes) : Finset (FinPlace K) :=
  (pPlaces K p.val).filter (fun v => v.f = 1)

namespace Analytic

variable {K}

def normReal (v : FinPlace K) : ℝ := v.asIdeal.absNorm

theorem norm_eq (v : FinPlace K) :
    normReal v = (v.resPrime.val : ℝ) ^ v.f := by
  rw [normReal, v.absNorm_eq, Nat.cast_pow]

theorem norm_two (v : FinPlace K) : 2 ≤ normReal v := by
  unfold normReal
  exact_mod_cast (show 2 ≤ v.asIdeal.absNorm from NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem norm_pos (v : FinPlace K) : 0 < normReal v :=
  lt_of_lt_of_le (by norm_num) (norm_two v)

def x (v : FinPlace K) (s : ℂ) := Complex.exp (-s * Real.log (normReal v))

theorem x_bound (v : FinPlace K) {s : ℂ} {r : ℝ} (h : r ≤ s.re) :
    ‖x v s‖ ≤ normReal v ^ (-r) := by
  rw [x, Complex.norm_exp, Real.rpow_def_of_pos (norm_pos v), Real.exp_le_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re]
  rw [mul_comm]
  gcongr
  exact Real.log_nonneg (by linarith [norm_two v])

/-! ### Higher powers -/

def R (p : Nat.Primes) := 8 * (p.val : ℝ) ^ (-(3/2 : ℝ))

theorem R_sum : Summable R :=
  ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).subtype _).mul_left 8

def fiberEquiv (K : Type u) [Field K] [NumberField K] :
    ((p : Nat.Primes) × ↥(pPlaces K p.val)) ≃ FinPlace K :=
  (Equiv.sigmaCongrRight fun _ => Equiv.subtypeEquivRight fun _ =>
    mem_pPlaces.trans Subtype.ext_iff.symm).trans (Equiv.sigmaFiberEquiv FinPlace.resPrime)

theorem fiberSum {f : FinPlace K → ℂ} {z} (h : HasSum f z) :
    HasSum (fun p : Nat.Primes => ∑ v ∈ pPlaces K p.val, f v) z := by
  refine ((fiberEquiv K).hasSum_iff.mpr h).sigma fun p => ?_
  rw [← Finset.sum_attach]
  exact hasSum_fintype _

variable (K)

theorem card_bound (p : Nat.Primes) :
    ((pPlaces K p.val).card : ℝ) ≤ Module.finrank ℚ K := by
  have : Fact p.val.Prime := ⟨p.prop⟩
  exact_mod_cast card_pPlaces_le K p.val

variable [Thesis.LTheory.{u}]

/-! ### Residues -/

omit [Thesis.LTheory.{u}] in
theorem expansion {f : ℂ → ℂ} {s : ℂ} (h : MeromorphicAt f s)
    {m : ℤ} (hm : meromorphicOrderAt f s = (m : WithTop ℤ)) :
    ∃ g : ℂ → ℂ, ContinuousAt g s ∧
      ∀ᶠ z in 𝓝[≠] s, logDeriv f z = m / (z-s) + g z := by
  obtain ⟨a, ha, hn, he⟩ := (meromorphicOrderAt_eq_int_iff h).mp hm
  change f =ᶠ[𝓝[≠] s] (fun z => (z-s) ^ m * a z) at he
  refine ⟨logDeriv a, (ha.deriv.div ha hn).continuousAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_eventually_nhdsWithin.2 he,
    ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (ha.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
    with z hz he hd hn
  have hz' : z - s ≠ 0 := sub_ne_zero.mpr hz
  have he' : f =ᶠ[𝓝 z] (fun t => (t-s)^m * a t) := by
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hz)] at he
  rw [logDeriv_apply, he'.deriv_eq, he'.self_of_nhds, ← logDeriv_apply,
    logDeriv_fun_mul (f := fun t => (t-s)^m) z (zpow_ne_zero _ hz') hn _ hd.differentiableAt,
    logDeriv_fun_zpow (by fun_prop)]
  · simp [logDeriv_apply, div_eq_mul_inv]
  · fun_prop (disch := exact Or.inl hz')

end Analytic

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
