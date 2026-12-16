module

public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.GroupTheory.Index
public import OAI.NumberTheory.Transcendence.Groups.Group.Relations

/-!
# Residual motion

In place of a uniform index and independence hypothesis on Galois images as in
Paper 4's definition of a loop-presented system, one can ask for a weaker
motion property, an asymptotic Zariski density. We introduce it here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Arith.Local Matrix MvPolynomial Filter

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Asymptotic motion hypothesis. For each integral polynomial not vanishing
on G, for large primes admitting an embedding of a fixed number field, the polynomial
is residually nonvanishing somewhere on the image. -/
def Motion (G : Subgroup (GL n ℂ)) (S : Set Nat.Primes)
    {A : Type} (ρ : ↥S × A → GL n ℂ) : Prop :=
  ∀ f : MvPolynomial (n × n) ℤ, (∃ g ∈ G, aeval (fun ij => g.val ij.1 ij.2) f ≠ 0) →
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧
      ∀ᶠ p : S in cofinite, (K →+* ℚ_[p.val.val]) →
        ∃ σ : A, ∃ g : GL n ℤ_[p.val.val],
          GeneralLinearGroup.map (stdEmbInt _) g = ρ (p, σ) ∧
          IsUnit (aeval (fun ij => g.val ij.1 ij.2) f)

namespace Motion

variable {G : Subgroup (GL n ℂ)} {S : Set Nat.Primes}
    {A : Type} {ρ : ↥S × A → GL n ℂ}

theorem mono_right (h : Motion G S ρ) {B : Type} {ρ' : ↥S × B → GL n ℂ}
    (hρ : ∀ᶠ p : S in cofinite, ∀ σ, ∃ τ, ρ' (p, τ) = ρ (p, σ)) :
    Motion G S ρ' := by
  intro f hf
  obtain ⟨K, hK, hk⟩ := h f hf
  refine ⟨K, hK, ?_⟩
  filter_upwards [hk, hρ] with p hp h'p ι
  obtain ⟨σ, g, hg, hu⟩ := hp ι
  obtain ⟨τ, hτ⟩ := h'p σ
  exact ⟨τ, g, hg.trans hτ.symm, hu⟩

end Motion

end OAI.NumberTheory.Transcendence.Groups
