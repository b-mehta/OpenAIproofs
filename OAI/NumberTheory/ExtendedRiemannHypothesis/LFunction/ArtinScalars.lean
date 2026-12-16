module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Rank
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Flat.Basic

/-! # Euler polynomials under change of coefficients

Pass from a complex representation to an algebraic model over Qbar,
and compare Euler polynomials on inertia-invariants in this model
with their counterparts on the original representation.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Artin
open Polynomial

variable {k K G : Type} [Field k] [Field K] [Algebra k K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CharZero k] [CharZero K]

variable (k) in
/-- Descend the character of an Artin representation to a model over the smaller field. -/
theorem exists_character_model [CompactSpace G] [IsAlgClosed k] (B : Artin K G) :
    ∃ A : Artin k G, (A.baseChange K).character = B.character := by
  induction B using Artin.induction_on with
  | zero => exact ⟨.null _ _, (isAdditive_baseChange k G K).base.trans character_null.symm⟩
  | irred B hB =>
    obtain ⟨i, h⟩ := Irr.baseChange_surjective (k := k) K (Irr.ofRep _ hB)
    exact ⟨i.rep, congrArg Irr.character h⟩
  | prod B C hB hC =>
    obtain ⟨A, e⟩ := hB
    obtain ⟨D, e'⟩ := hC
    refine ⟨A.prod D, ((isAdditive_baseChange k G K).prod A D).trans ?_⟩
    rw [e, e', character_prod]
  | iso B C i hB =>
    obtain ⟨A, e⟩ := hB
    exact ⟨A, e.trans (character_iso _ _ i)⟩

variable [CompactSpace G] {A : Artin k G} {B : Artin K G}

open scoped TensorProduct in
/-- Compatibility of Euler polynomials with a model.

We identify the invariant spaces by base change, intertwining the operators. -/
theorem map_eulerWith
    (h : (A.baseChange K).character = B.character)
    (H : Subgroup G) [CompactSpace H] (g : G) (hg : g ∈ Subgroup.normalizer H) :
    (A.eulerWith H g hg).map (algebraMap k K) = B.eulerWith H g hg := by
  obtain ⟨e⟩ := (iso_iff _ _).mpr h
  let i := (A.invariants H).subtype
  let F : K ⊗[k] (A.invariants H) →ₗ[K] B.V := e.toLinearMap ∘ₗ i.baseChange K
  have equivariant (a : G) :
      B.ρ a ∘ₗ F = e.toLinearMap ∘ₗ (A.ρ a ∘ₗ i).baseChange K := by
    rw [LinearMap.baseChange_comp, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      ← e.isIntertwining' a]
    rfl
  have hF (x) : F x ∈ B.invariants H := (mem_invariants _ _).mpr fun a ha => by
    have hid : A.ρ a ∘ₗ i = i := LinearMap.ext fun y => (A.mem_invariants _).mp y.prop a ha
    rw [← LinearMap.comp_apply, equivariant a, hid]
  let f := F.codRestrict _ hF
  have inj : Function.Injective f := fun _ _ he => (e.toLinearEquiv.injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective)) congr($he.1)
  let t := LinearEquiv.ofBijective f ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simpa [← A.invariants_rank_baseChange H K] using (isAdditive_invariants H).congr h)).mp inj⟩
  have hc : B.onInvariants H g hg = t.conj ((A.onInvariants H g hg).baseChange K) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := t.surjective y
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, t.symm_apply_apply]
    refine Subtype.ext ((LinearMap.congr_fun (equivariant g) x).trans ?_)
    rw [show A.ρ g ∘ₗ i = i ∘ₗ A.onInvariants H g hg from rfl, LinearMap.baseChange_comp]
    rfl
  rw [eulerWith, eulerWith, hc, t.charpoly_conj, LinearMap.charpoly_baseChange]
  ext
  rw [coeff_map, coeff_reverse, coeff_reverse, natDegree_map, coeff_map]

end OAI.NumberTheory.ExtendedRiemannHypothesis
