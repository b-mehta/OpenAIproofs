module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Hecke L-functions — interface

Chosen as a meromorphic continuation of the Euler product (with fallback), unique
as meromorphic function in normal form; value at a pole defined to be zero.
`Thesis.LTheory` is the assembly node giving the continuation and its properties.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

universe u

variable {K : Type u} [Field K] [NumberField K]

namespace CFT.Hecke

variable (ψ : Hecke K) (S : Finset (FinPlace K))

/-- The inverse local Euler factor. Arithmetic-Frobenius normalization. -/
def eulerDen (v : FinPlace K) (s : ℂ) : ℂ :=
  1 - (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)

/-- Specification of the (S-imprimitive) L-function. -/
structure IsL (f : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn f univ
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (f s)

/-- Hecke L-function omitting primes in S. -/
def L : ℂ → ℂ :=
  if h : ∃ f, ψ.IsL S f then h.choose else 0

structure LProperties : Prop where
  isL (S : Finset (FinPlace K)) : ψ.IsL S (ψ.L S)
  excise (S : Finset (FinPlace K)) (s : ℂ) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s
  analytic (S : Finset (FinPlace K)) (s : ℂ) : (ψ = 1 → s ≠ 1) → AnalyticAt ℂ (ψ.L S) s
  ne (S : Finset (FinPlace K)) (s : ℂ) : 1 < s.re → ψ.L S s ≠ 0
  order (S : Finset (FinPlace K)) : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0
  ne_special [IsTotallyReal K] (n : ℤ) :
    n ≤ 0 → (∀ v, ψ.parity v = (-1)^(1-n)) → ψ.L ∅ n ≠ 0
  den_ne (v : FinPlace K) (s : ℂ) : s.re ≠ 0 → ψ.eulerDen v s ≠ 0

lemma eulerDen_zero (v) : ψ.eulerDen v 0 = 1 - (ψ.euler v : ℂ) := by
  simp [eulerDen]

lemma analyticAt_eulerDen (v : FinPlace K) (s : ℂ) : AnalyticAt ℂ (ψ.eulerDen v) s := by
  have h : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  unfold eulerDen
  simp_rw [Complex.cpow_def_of_ne_zero h]
  fun_prop

end CFT.Hecke

class Thesis.LTheory : Prop where
  properties : ∀ {K : Type u} [Field K] [NumberField K] (ψ : CFT.Hecke K), ψ.LProperties

namespace CFT.Hecke

variable [Thesis.LTheory.{u}] (ψ : Hecke K) (S : Finset (FinPlace K))

lemma L_properties : ψ.LProperties := Thesis.LTheory.properties _

lemma isL_L : ψ.IsL S (ψ.L S) := ψ.L_properties.isL S

lemma L_meromorphicNFOn : MeromorphicNFOn (ψ.L S) univ :=
  (ψ.isL_L S).nf

lemma L_meromorphicNFAt (s) : MeromorphicNFAt (ψ.L S) s :=
  ψ.L_meromorphicNFOn S (mem_univ _)

lemma L_meromorphicAt (s) : MeromorphicAt (ψ.L S) s :=
  (ψ.L_meromorphicNFAt S s).meromorphicAt

lemma L_meromorphicOn : MeromorphicOn (ψ.L S) univ :=
  fun s _ => ψ.L_meromorphicAt S s

lemma L_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (ψ.L S s) :=
  (ψ.isL_L S).euler s hs

lemma L_empty_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => (ψ.eulerDen v s)⁻¹) (ψ.L ∅ s) := by
  simpa using ψ.L_hasProd ∅ hs

lemma L_excision (s) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  ψ.L_properties.excise S s

lemma L_analyticAt {s} (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s :=
  ψ.L_properties.analytic S s h

lemma L_ne_zero {s : ℂ} (hs : 1 < s.re) : ψ.L S s ≠ 0 :=
  ψ.L_properties.ne S s hs

lemma L_order_one : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 :=
  ψ.L_properties.order S

lemma eulerDen_ne_zero (v) {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen v s ≠ 0 :=
  ψ.L_properties.den_ne v s hs

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
