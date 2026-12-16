module

public import OAI.NumberTheory.ABC.Decoder.PacketStrong
public import OAI.NumberTheory.ABC.Transport.BoxSpec
public import OAI.NumberTheory.ABC.Transport.Defs
public import OAI.NumberTheory.ABC.Cost.TailSplit
import OAI.NumberTheory.ABC.Transport.Good
public import OAI.NumberTheory.ABC.Assembly.Estimates
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Network application: splitting the transport error

The common initial transport guarantees a small rank even *after
stacking* its propagated errors for different labels. This step uses
integer masks throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

open Decoder Transport Cost Filter Real
open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

/-- Split the transport error of a composition with a common initial transport. -/
theorem split_of_composition {σ : Scale} {M D I : Type}
    [Monoid M] [Fintype D] [Finite I]
    {P : PacketSys M}
    {x y : D → M} {z : I → Fin σ.n → D → M}
    {via : Matrix D D ℤ} {leg : I → Fin σ.n → Matrix D D ℤ}
    {h : ℝ} {h' : I → Fin σ.n → ℝ}
    (via_good : Good P x y via h (exp (-σ.lam * σ.B)))
    (leg_good : ∀ i j, Good P y (z i j) (leg i j) (h' i j) (exp (-σ.kappa * σ.B))) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ x)
          ((P p).F ∘ z i j)
          (red p (leg i j * via))) := by
  filter_upwards [via_good.eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (leg_good i j).eventually_leaks] with p hv hl
  intro inst j
  let mid := (P p).F ∘ y
  let δ := discrepancy ((P p).F ∘ x) mid (red p via)
  let δ' (i : I) := discrepancy mid
    ((P p).F ∘ z i j)
    (red p (leg i j))
  let L (i : I) := red p (leg i j) ⊗ₖ (1 : Matrix (P p).V (P p).V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (red p via ⊗ₖ (1 : Matrix (P p).B (P p).B (ZMod p)))),
    ?_, ?_, ?_⟩
  · intro i
    simp only [red_mul]
    exact discrepancy_mul _ mid _ _ _
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (vcat L * δ)
    exact LowRank.mul_left (@hv inst) _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (hl i j) _

end OAI.NumberTheory.ABC.Assembly
