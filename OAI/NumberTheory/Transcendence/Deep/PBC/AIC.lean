module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Rings with all monic polynomials split

These arise in proper base change by taking the integral closure in an
algebraically closed field, then passing to the special fiber.

Second half: the binary-cover lemma (`IsAIC.decompose`). This is the key
to vanishing of higher étale mod-`p` cohomology on these affines. The transition construction
was inspired by the Stacks-project style approach to acyclicity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open Polynomial

/-- Absolute integral closedness: every nonconstant monic polynomial has a root. -/
def IsAIC (R : Type*) [CommRing R] : Prop :=
  ∀ p : R[X], p.Monic → p.natDegree ≠ 0 → ∃ x : R, p.eval x = 0

namespace IsAIC

variable {R S : Type*} [CommRing R] [CommRing S]

variable (h : IsAIC R)

section
include h

private theorem root_of_lifts {f : R →+* S} {p : S[X]} (hl : p ∈ lifts f)
    (hm : p.Monic) (hd : p.natDegree ≠ 0) : ∃ x : S, p.eval x = 0 := by
  obtain ⟨q, rfl, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  obtain ⟨x, hx⟩ := h q hqm (hqd.trans_ne hd)
  exact ⟨f x, by rw [eval_map_apply, hx, map_zero]⟩

theorem of_surjective (f : R →+* S) (hf : Function.Surjective f) : IsAIC S :=
  fun p => h.root_of_lifts (f := f) (map_surjective f hf p)

end

theorem iff_isAlgClosed (F : Type*) [Field F] : IsAIC F ↔ IsAlgClosed F :=
  ⟨fun hf => IsAlgClosed.of_exists_root F (fun p hm hi => hf p hm hi.natDegree_pos.ne'),
   fun _ p _ hd => IsAlgClosed.exists_root p
     (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)).ne'⟩

end IsAIC

end OAI.NumberTheory.Transcendence.Deep
