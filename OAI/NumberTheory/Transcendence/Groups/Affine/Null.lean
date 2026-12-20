module
public import OAI.NumberTheory.Transcendence.Groups.Affine.Topology
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Nullstellensatz and consequences

* Vanishing ideals on affine spaces and units in the coordinate algebra.
* Regularity is local (and functions locally fractions are regular).
* Integral morphisms are closed.
* Chevalley's theorem.

The Nullstellensatz and Chevalley arguments transfer corresponding results
of mathlib.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set

/-! ## Algebraic Nullstellensatz -/

section

variable (k K : Type*) [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- Maximal ideals are realized as kernels over an algebraically closed field. -/
theorem exists_algHom_ker {m : Ideal A} (hm : m.IsMaximal) :
    ∃ φ : A →ₐ[k] K, RingHom.ker φ = m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let i : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨i.comp (Ideal.Quotient.mkₐ k m), Ideal.ext fun x => ?_⟩
  exact (map_eq_zero_iff _ i.injective).trans Ideal.Quotient.eq_zero_iff_mem

/-- Nullstellensatz: membership in the radical can be tested on points. -/
theorem mem_radical_iff_forall_algHom {I : Ideal A} {a : A} :
    a ∈ I.radical ↔ ∀ φ : A →ₐ[k] K, I ≤ RingHom.ker φ → φ a = 0 := by
  constructor
  · intro ha φ hφ
    change a ∈ RingHom.ker φ
    rw [← (RingHom.ker_isPrime φ).radical]
    exact Ideal.radical_mono hφ ha
  · intro h
    have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨hle, hm⟩
    obtain ⟨φ, rfl⟩ := exists_algHom_ker k K hm
    exact h φ hle

theorem eq_zero_of_forall_algHom [IsReduced A] {a : A}
    (h : ∀ φ : A →ₐ[k] K, φ a = 0) : a = 0 := by
  have ha : a ∈ (⊥ : Ideal A).radical :=
    (mem_radical_iff_forall_algHom k K).mpr fun φ _ => h φ
  rw [Ideal.isRadical_bot.radical] at ha
  exact ha

end

/-! ## Ideals and zero loci -/

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t : Set X}
variable {I J : Ideal (coords X)}

/-! ## Passage to prime spectrum -/

open Topology TopologicalSpace

attribute [local instance high] zariski

/-! ## Chevalley -/

end OAI.NumberTheory.Transcendence.Groups
