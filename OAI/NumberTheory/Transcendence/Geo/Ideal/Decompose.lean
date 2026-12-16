module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.FG
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Length

/-!
# Decomposing Cartier divisors

A Cartier divisor supported in a finite union of integral effective Cartier
divisors is a product of their powers, exponents given by colengths at the
generic points (assuming no repeats).
-/

public section

open CategoryTheory TopologicalSpace
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X : Scheme.{u}} {I J K : X.IdealSheafData} {ι : Type*}
variable {D : ι → X.IdealSheafData}

lemma isCartier_prod {s : Finset ι} (h : ∀ i ∈ s, (D i).IsCartier) :
    (∏ i ∈ s, D i).IsCartier := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isCartier_top
  | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma mem_support_prod {s : Finset ι} {x : X} :
    x ∈ (∏ i ∈ s, D i).support ↔ ∃ i ∈ s, x ∈ (D i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact not_false
  | insert i s hi ih => simp [hi, ← ih]; rfl

lemma le_iff_support [IsReduced J.subscheme] : I ≤ J ↔ J.support ≤ I.support := by
  refine ⟨fun h => support_antitone h, fun h => ?_⟩
  calc I ≤ J.subschemeι.ker := by
        rw [← comap_eq_bot_iff, ← support_eq_top_iff, support_comap]
        exact eq_top_iff.mpr fun x _ => h (J.range_subschemeι.le (Set.mem_range_self _))
       _ = J := ker_subschemeι _

lemma vanishingIdeal_support_of_reduced (J : X.IdealSheafData) [IsReduced J.subscheme] :
    vanishingIdeal J.support = J :=
  le_antisymm (le_iff_support.mpr (SetLike.coe_injective (coe_support_vanishingIdeal _)).ge)
    (le_support_iff_le_vanishingIdeal.mp le_rfl)

variable [IsLocallyNoetherian X]

lemma IsCartier.of_support_le (h : J.IsCartier) (hs : I.support ≤ J.support)
    (hp : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier := by
  refine ⟨I.fg, fun x => ?_⟩
  obtain ⟨a,ha⟩ := hp x
  obtain ⟨b,hb,he⟩ := h.exists_stalk x
  have g := stalk_mono (le_support_iff_le_vanishingIdeal.mp hs) x
  rw [vanishingIdeal_support, stalk_radical,ha,he] at g
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (g (Ideal.subset_span rfl))
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hn
  exact ⟨a,(mul_mem_nonZeroDivisors.mp (hc.symm ▸ pow_mem hb n)).2,ha⟩

end AlgebraicGeometry.Scheme.IdealSheafData
