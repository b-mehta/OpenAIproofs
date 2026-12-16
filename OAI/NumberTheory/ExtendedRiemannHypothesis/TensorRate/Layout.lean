module

public import OAI.NumberTheory.Transcendence.Tensor.Layout.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor

variable {S X Y K : Type}

structure Factors (K : Type) (L : Layout S X) where
  entry : S → X → K
  at_leg (s : S) : L.At s (entry s)

variable {L : Layout S X} {M : Layout S Y}

/-- Their product. -/
def Factors.val [Fintype S] [CommMonoid K] (f : Factors K L) (x : X) : K :=
  ∏ s, f.entry s x

/-- One matrix per site. -/
abbrev LegMaps (K : Type) (L : Layout S X) (M : Layout S Y) :=
  Factors K (L.prod M)

/-- Applying matrices: restriction X→Y. -/
def send [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) (y : Y) :=
  ∑ x, t x * f.val (x,y)

/-- One leg at each site. -/
abbrev cart (A : S → Type) := Layout.pi (fun s => Layout.atom s (A s))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
