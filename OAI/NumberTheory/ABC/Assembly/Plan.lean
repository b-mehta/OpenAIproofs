module

public import OAI.NumberTheory.ABC.Scale
public import OAI.NumberTheory.ABC.Polar.Moments

/-!
# Route planning for assembly

All these choices can be made in terms of the seed alone, before choosing
the probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC.Assembly

variable {σ : Scale}

/-- Compatible multiplicity parameters, with subexponential growth
in `T`. (The square is just a convenient polynomial.) -/
structure Fits (σ : Scale) (T q : ℕ) : Prop where
  two_le_q : 2 ≤ q
  q_le : q ≤ T ^ 2
  lo : σ.gamma * σ.n * q ≤ T
  hi : (T : ℝ) ≤ 2 * σ.gamma * σ.n * q

end OAI.NumberTheory.ABC.Assembly
