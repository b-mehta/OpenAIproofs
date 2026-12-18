module

public import OAI.NumberTheory.Beal.Residue
import OAI.NumberTheory.Beal.Residue.Norm
import Mathlib.NumberTheory.Bertrand
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
public import OAI.NumberTheory.Beal.Rate
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic.DeriveFintype
public import OAI.NumberTheory.Beal.Angle
public import OAI.NumberTheory.Beal.Band
public import OAI.NumberTheory.Beal.Cone.Environment
public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.Calibration.SweepProtocol
import OAI.NumberTheory.Transcendence.Arith.Place.Value
public import OAI.NumberTheory.Beal.Calibration.SweepDefinitions
public import OAI.NumberTheory.Beal.ProbeCalculus.Series

section
-- merged from OAI.NumberTheory.Beal.Calibration.SweepPrime

public section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

open OAI.NumberTheory.Transcendence.Arith Filter

namespace Sweep

/-- Desired properties of a sweep place. -/
structure PrimeOK (g : Rate) (v : FinPlace K) : Prop where
  large : exp (2 * g.r 70000) ≤ v.resPrime.val
  small : ∀ (σ : K →+* ℂ) (z : ModO K (v.resPrime.val ^ 2)),
    ‖σ (ModO.rep (RingOfIntegers.basis K) z)‖ ≤ exp (g.r 490000)

variable {g : Rate} {v : FinPlace K}

theorem PrimeOK.hi (hp : PrimeOK g v) :
    exp (g.r 70000) ≤ exp (-(g.r 70000)) * v.resPrime.val := by
  have : exp (g.r 70000) = exp (-(g.r 70000)) * exp (2 * g.r 70000) := by
    rw [← exp_add]
    congr 1
    ring
  rw [this]
  gcongr
  exact hp.large

private theorem place_exists (K : Type) [Field K] [NumberField K]
    {x : ℝ} (hx : 1 ≤ x) :
    ∃ v : FinPlace K, x < v.resPrime.val ∧ (v.resPrime.val : ℝ) ≤ 2 * x := by
  obtain ⟨p, hp, p₁, p₂⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊
    (Nat.floor_pos.mpr hx).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ : PPlace K p := Classical.ofNonempty
  refine ⟨v, ?_⟩
  rw [hv]
  have h0 : 0 ≤ x := zero_le_one.trans hx
  refine ⟨(Nat.floor_lt h0).mp p₁, ?_⟩
  trans 2 * (⌊x⌋₊ : ℝ)
  · exact_mod_cast p₂
  · gcongr
    exact Nat.floor_le h0

private theorem scale_gap (g : Rate) : 6 * g.r 70000 ≤ g.r 490000 := by
  calc
    _ ≤ g.r 1 * g.r 70000 := by gcongr; exact (by norm_num : (6 : ℝ) ≤ 10^30).trans g.big.le
    _ = g.r (1 + 70000) := (g.r_add ..).symm
    _ ≤ _ := g.r_strictMono.monotone (by decide)

theorem prime_exists (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∀ᶠ g : Rate in atTop, ∃ v : FinPlace K, N < v.resPrime.val ∧ PrimeOK g v := by
  let C := ModO.repConstant (RingOfIntegers.basis K)
  have ht : Tendsto (fun g : Rate => exp (2 * g.r 70000)) atTop atTop :=
    tendsto_exp_atTop.comp ((Rate.tendsto_atTop (by norm_num)).const_mul_atTop (by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop (N : ℝ)),
    ht.eventually (eventually_ge_atTop (4 * C))] with g hg hc
  obtain ⟨v, hv, hv'⟩ := place_exists K
    (show 1 ≤ exp (2 * g.r 70000) from one_le_exp_iff.mpr (by positivity))
  refine ⟨v, Nat.cast_lt.mp (hg.trans_lt hv), hv.le, fun σ z => ?_⟩
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  calc
    _ ≤ C * ((v.resPrime.val ^ 2 : ℕ) : ℝ) := ModO.norm_rep_le ..
    _ ≤ C * (2 * exp (2 * g.r 70000)) ^ 2 := by
      rw [Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hv' _) (ModO.repConstant_nonneg _)
    _ = (4 * C) * exp (2 * g.r 70000) ^ 2 := by ring
    _ ≤ exp (2 * g.r 70000) * exp (2 * g.r 70000) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = exp (6 * g.r 70000) := by rw [sq, ← exp_add, ← exp_add]; congr 1; ring
    _ ≤ exp (g.r 490000) := exp_le_exp.mpr (scale_gap g)

end Sweep
end OAI.NumberTheory.Beal.Calibration
end
end

end

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open Sweep OAI.NumberTheory.Transcendence.Arith Filter

variable {g : Rate} {v : FinPlace K}

/-- We can insist on an unramified prime. -/
theorem prime_unramified (K : Type) [Field K] [NumberField K] :
    ∀ᶠ g in atTop, ∃ v : FinPlace K, v.abv (discr K) = 1 ∧ PrimeOK g v := by
  have h : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one
      (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hb := (eventually_cofinite.mp h).image (fun v => v.resPrime.val)
  obtain ⟨N, hN⟩ := hb.bddAbove
  filter_upwards [prime_exists K N] with g hg
  obtain ⟨v, hv, hp⟩ := hg
  exact ⟨v, of_not_not fun h' => hv.not_ge (hN ⟨v, h', rfl⟩), hp⟩

/-- Tile noise: one residue class mod the square. -/
abbrev tile (v : FinPlace K) : Noise K where
  α := ModO K (v.resPrime.val ^ 2)
  fin := by
    have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
    infer_instance
  play := ModO.rep (RingOfIntegers.basis K)

/-- Containing band. -/
def span (g : Rate) : Band where
  lo := exp (-(g.r 70000))
  hi := exp (g.r 70000)
  pos := exp_pos _
  lt := exp_lt_exp.mpr (neg_lt_self_iff.mpr (g.r_pos _))

theorem span_simple (hp : PrimeOK g v) :
    (span g).hi ≤ v.resPrime.val * (span g).lo := by
  rw [mul_comm]
  exact hp.hi

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J}

theorem Valid.slot_le (hs : s.Valid g) (j : J) :
    (s.reb j).slot.band ≤ span g :=
  Band.le_iff.mpr ⟨hs.freq_lo j, hs.freq_hi j⟩

theorem Valid.slot_disjoint (hs : s.Valid g) {j k : J} (hne : j ≠ k)
    (hσ : (s.reb j).slot.σ = (s.reb k).slot.σ) :
    Disjoint ((s.reb j).slot.band : Set ℝ) ((s.reb k).slot.band : Set ℝ) := by
  rw [Set.disjoint_left]
  intro x hj hk
  rcases hs.apart j k hne with h | h | h
  · exact h.2 hσ
  · exact hj.2.not_ge (h.trans hk.1)
  · exact hk.2.not_ge (h.trans hj.1)

theorem Valid.slot_injective (hs : s.Valid g) :
    Function.Injective (fun j => (s.reb j).slot) := by
  intro j k h
  change (s.reb j).slot = (s.reb k).slot at h
  by_contra hne
  have hd := hs.slot_disjoint hne (congrArg Slot.σ h)
  rw [h, Set.disjoint_left] at hd
  exact hd (Band.lo_mem _) (Band.lo_mem _)

theorem Valid.spacious (hs : s.Valid g) : 4 * g.r 12000 ≤ s.top := by
  rw [hs.top]
  calc
    _ ≤ g.r 1 * g.r 12000 := by
      gcongr
      exact (by norm_num : (4 : ℝ) ≤ 10^30).trans g.big.le
    _ ≤ g.r 200000 := by rw [← g.r_add]; exact g.r_strictMono.monotone (by decide)

theorem Valid.base_le_top (hs : s.Valid g) : s.base ≤ s.top := by
  rw [hs.top]
  exact hs.base.2.trans (g.r_strictMono.monotone (by decide))

theorem Valid.mix_norm (hs : s.Valid g) (hp : PrimeOK g v)
    (σ : K →+* ℂ) (i : Fin q) (y : s.Assign (tile v)) (a : A) :
    ‖σ (s.mix (tile v) i y a)‖ ≤
      exp (2 * (s.P.leaf a).width + (g.r 10 + 1)) := by
  set M := 2 * (s.P.leaf a).width + g.r 10
  have h : g.r 490000 ≤ M := by
    unfold M
    linarith [(hs.width a).1, g.r_pos 490000, g.r_pos 10]
  change ‖σ ((s.output i y.1 a : K) + ((tile v).vec i y.2 a : K))‖ ≤ _
  rw [map_add, ← add_assoc]
  refine (norm_add_le ..).trans ((add_le_add ((hs.tame a).output ..)
    ((hp.small ..).trans (exp_le_exp.mpr h))).trans ?_)
  change exp M + exp M ≤ exp (M + 1)
  rw [exp_add M 1, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (exp_pos M).le

def error (s : SweepData K q A J) (g : Rate) (c e : ℝ) : ℝ :=
  g.r (-9_000_000) * (finrank ℚ K * g.r 600000) +
    (g.r 6000 + g.r (-9_000_000)) * c +
    Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) +
    e / s.P.angle.ω

/-- The entropy part of the estimate: noisy taps with acceptable errors. -/
def NoiseEstimate (K : Type) [Field K] [NumberField K] (g : Rate) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (s : SweepData K q A J) (_ : s.Valid g) {v : FinPlace K} (_ : PrimeOK g v)
    {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] (L : Series u),
    ∃ c e : ℝ, 0 ≤ c ∧ s.error g c e ≤ g.r 7500 ∧ s.NoiseBound (tile v) L c e

end SweepData
end OAI.NumberTheory.Beal.Calibration
