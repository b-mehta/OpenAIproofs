module

import OAI.NumberTheory.Transcendence.Groups.Affine.Null
public import OAI.NumberTheory.Transcendence.Groups.Group.Basic

/-!
# Images of homomorphisms of algebraic groups

* Closedness via Chevalley's theorem.
* Commutation with Zariski closure and identity component.
* Consequences for extensions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set

variable {X Y : Type} [Preaffine X] [Group X] [Preaffine Y] [Group Y]
variable [Affine X] [ZFiniteType Y] [ZSeparated Y] [RegularMul Y] [RegularInv Y]
variable {G H : Subgroup X} {f : X →* Y}

/-! ## Closedness -/

theorem ZClosed.map (hG : ZClosed (G : Set X)) (hf : Regular f) :
    ZClosed (G.map f : Set Y) :=
  ZConstructible.zClosed_subgroup (hG.zConstructible.image hf)

end OAI.NumberTheory.Transcendence.Groups
