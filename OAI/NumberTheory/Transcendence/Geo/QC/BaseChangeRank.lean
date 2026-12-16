module

public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension tests for scalar extension

Two more lemmas in the interface of `BaseChange`, used e.g. in paper 1
(de Rham comparison).
-/

namespace OAI.NumberTheory.Transcendence.IsBC

section Rank
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
    [StrongRankCondition R] [StrongRankCondition S]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

/-- Scalar extension doesn't change the rank of a free module. -/
public theorem finrank_eq [Module.Free R M] {σ : R →+* S} {f : M → N} (h : IsBC σ f) :
    Module.finrank S N = Module.finrank R M := by
  let := σ.toAlgebra
  obtain ⟨e, _⟩ := h.exists_equiv rfl
  rw [← e.finrank_eq, Module.finrank_baseChange]

end Rank

end OAI.NumberTheory.Transcendence.IsBC
