module

public import OAI.NumberTheory.Transcendence.Arcs.Blocks
public import OAI.NumberTheory.Transcendence.Arcs.Pairing

/-!
# Block diagonal pairings

* `Blocks.Splits` for spaces stable under the componentwise action.
* `BlockPairing` extends `Blocks` and `Pairing`. `parts`: the tuple of alternating pairings.
* `BlockPairing.Triple`: spaces closed under a ternary product defined using this tuple.
* `BlockPairing.Tied`: equivalence relation tying blocks by equality of forms on a subspace.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs
open Matrix
open scoped ComplexConjugate

variable {ι I : Type*} {V : Submodule ℂ (ι → ℂ)}

namespace Blocks

variable {x y : ι → ℂ} {S : Blocks ι I}

/-- Stable by all componentwise scalars. -/
def Splits (S : Blocks ι I) (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ (c : I → ℂ) ⦃x⦄, x ∈ V → S.scale c x ∈ V

end Blocks

/-- A pairing and a decomposition into pairwise orthogonal blocks. -/
@[ext] structure BlockPairing (ι I : Type*) extends Blocks ι I, Pairing ι where
  aligned : toBlocks.Aligned mat

namespace BlockPairing
open Pairing Blocks

section
variable [Fintype ι] (ω : BlockPairing ι I)

variable (x y : ι → ℂ)

variable {x y}

/-- Component areas of a period vector. -/
def areas (p : ι → ℂ) (i : I) : ℝ := ω.area (ω.atBlock i p)

end

end BlockPairing
end OAI.NumberTheory.Transcendence.Arcs
