module

public import OAI.NumberTheory.EffectiveVojta.Transfer.DensityBound
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Positivity

/-!
# Abstract cost system; a density controlling countably many costs

We isolate what is needed for Loeb measure and integration:
a module of internal finitely supported functions (costs),
an internal positive linear functional (mean),
ability to clip on internal sets, and countable saturation on
costs and places.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

structure Costs (R A P : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A] where
  mean : A →ₗ[R] R
  mean_mono : Monotone mean
  eval : P → A →ₗ[R] R
  le : ∀ {x y}, x ≤ y ↔ ∀ v, eval v x ≤ eval v y
  clip : ∀ x b, ∃ y, ∀ v, eval v y = if 0 < eval v b then eval v x else 0
  satCost : ∀ (a : ℕ → A) (r : R),
    (∀ n : ℕ, ∃ d, ∀ i < n, a i ≤ d ∧ mean d ≤ r) →
    ∃ d, ∀ i, a i ≤ d ∧ mean d ≤ r
  satPlace : ∀ (b : ℕ → A), (∀ n : ℕ, ∃ v, ∀ i < n, 0 < eval v (b i)) →
    ∃ v, ∀ i, 0 < eval v (b i)

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable (L : Costs R A P)

/-- Nonnegative cost of limited mass. -/
structure Density where
  d : A
  nonneg : 0 ≤ d
  finite : Limited (L.mean d)

namespace Costs

lemma eval_mono (v : P) : Monotone (L.eval v) :=
  fun _ _ h => L.le.mp h v

lemma eval_nonneg {x : A} (hx : 0 ≤ x) (v : P) : 0 ≤ L.eval v x := by
  simpa only [map_zero] using L.eval_mono v hx

lemma mean_nonneg {x : A} (hx : 0 ≤ x) : 0 ≤ L.mean x := by
  simpa only [map_zero] using L.mean_mono hx

lemma abs_le_iff {x y : A} :
    |x| ≤ y ↔ ∀ v, |L.eval v x| ≤ L.eval v y := by
  rw [abs_le', L.le, L.le, ← forall_and]
  simp only [map_neg, abs_le']

/-- A common density controlling countably many costs of limited L¹ norm.
We can even arrange that costs among these of infinitesimal norm have
infinitesimal scaled value at **every** spot. -/
theorem exists_density {ι : Type*} [Countable ι] [Nonempty ι] (x : ι → A)
    (hx : ∀ i, Limited (L.mean |x i|)) {δ : R} (hδ : 0 < δ) (ht : Tiny δ) :
    ∃ D : Density L, ∀ i, Controlled D.d (x i) ∧
      (Tiny (L.mean |x i|) → ∀ v, 0 < L.eval v D.d → Tiny (L.eval v (x i) / L.eval v D.d)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  let c (k : ℕ) : R := 2 ^ k * max (L.mean |x (e k)|) δ
  have hc k : 0 < c k := by positivity
  have ha k v : 0 ≤ L.eval v ((c k)⁻¹ • |x (e k)|) := by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 (hc k)).le (L.eval_nonneg (abs_nonneg _) v)
  obtain ⟨d, hd⟩ := L.satCost (fun k => (c k)⁻¹ • |x (e k)|) 2 fun n =>
    ⟨∑ k ∈ Finset.range n, (c k)⁻¹ • |x (e k)|, fun i hi => ⟨L.le.2 fun v => by
      rw [map_sum]
      exact Finset.single_le_sum (fun k _ => ha k v) (Finset.mem_range.2 hi), by
      rw [map_sum]
      refine (Finset.sum_le_sum fun k _ => ?_).trans
        (b := ∑ k ∈ Finset.range n, (1 / 2 : R) ^ k) ?_
      · rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ (hc k)]
        simp [c, mul_comm (2 ^ k : R)]
      rw [Finset.range_eq_Ico]
      exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans_eq (by norm_num)⟩⟩
  have key k v : L.eval v |x (e k)| ≤ c k * L.eval v d :=
    (inv_mul_le_iff₀ (hc k)).1 (by simpa using L.le.1 (hd k).1 v)
  have hd0 : 0 ≤ d := (L.le.2 fun v => by simpa using ha 0 v).trans (hd 0).1
  refine ⟨⟨d, hd0, (Limited.ofNat 2).of_le (L.mean_nonneg hd0) (hd 0).2⟩, fun i => ?_⟩
  obtain ⟨k, rfl⟩ := he i
  have h2 : Limited ((2 : R) ^ k) := (Limited.ofNat 2).pow k
  obtain ⟨N, hN⟩ := h2.mul ((hx (e k)).max ht.limited)
  refine ⟨⟨N, L.le.2 fun v => ?_⟩, fun hm v hv => (h2.mul_little (hm.max ht)).of_abs_le ?_⟩
  · rw [map_nsmul, nsmul_eq_mul]
    exact (key k v).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hN)
      (L.eval_nonneg hd0 v))
  rw [abs_div, abs_of_pos hv, abs_of_pos (hc k), div_le_iff₀ hv]
  exact (L.abs_le_iff.1 le_rfl v).trans (key k v)

end Costs

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
