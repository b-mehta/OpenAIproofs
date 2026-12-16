module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Weyl
public import OAI.NumberTheory.Transcendence.Arith.Adelic.Defs
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Degree

/-!
# Norm and height budgets for commands

Copying entries through an affine polynomial action: the source bound a
gives the bound d(a + log(1+N)) on logs, for local size (archimedean) or
logarithmic affine height. Here d is degree and N the number of variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Matrix MatrixApprox PolyAction Fintype
open Real (log exp)
open scoped Kronecker

namespace Exponential.Lift
variable {m n K : Type*} [CommSemiring K]

namespace Layout
variable (L : Layout) {H : Type} [DecidableEq H]

lemma card_XY :
    card L.XY = L.n ^ (card L.Lens * card L.V + card L.V * card L.Col) := by
  rw [card_prod, pow_add, card_congr (Matrix.of (m := L.Lens)).symm,
    card_congr (Matrix.of (m := L.V)).symm]
  simp only [card_fun, Zn, ZMod.card, pow_mul']

end Layout
end Exponential.Lift
end OAI.NumberTheory.Transcendence
