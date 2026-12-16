module

public import OAI.NumberTheory.ABC.Witt.Defs
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# High-index projection statements

The lemma on projection of points of high index (paper §3, `wit:zero`).
We use integer `A`, `δ = 1` and perfect field of characteristic `p`.
`BadBound` is the univariate consequence needed for the construction
of the probes. No algebraic closure is needed here.

For proofs see `ABC.Zero.Main`.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Zero

open OAI.NumberTheory.ABC.Witt Filter

/-- Cost of a single-variable slot elimination. -/
def jump (a : ℕ) := (a + 1) * a

/-- Cost of reducing the level by one on `b` variables. -/
def rise (b a : ℕ) := 2 * (b + 1) * jump^[b] a

end OAI.NumberTheory.ABC.Zero
