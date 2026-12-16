module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

/-!
# The modular j function

The normalization used here is the modular invariant with Fourier expansion
`q⁻¹ + 744 + ...`, not `j/1728`. Derivatives use the upper half-plane coordinate:
ordinary `d/dτ`, not divided by `2πi`.

`JTheory` exposes the basic uniformizing properties, for use e.g. in
constructing modular curves.
-/

open UpperHalfPlane ModularForm MatrixGroups

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- Klein's modular invariant. -/
def j (τ : ℍ) : ℂ :=
  E₄ τ ^ 3 / ModularForm.discriminant τ

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
