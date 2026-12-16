module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu

/-!
# Restriction and transport of coordinate legs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

variable {K S T I X Y Z : Type} [Field K]

namespace Copy

/-! ## Working with Raw and Obj -/

section
variable [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
  {x : X → K} {y : Y → K}

lemma res_pull {f : Y → X} (hf : M.Local L f) (h : ∀ j, y j = x (f j)) :
    (lot L x).Res (lot M y) := by
  rw [funext h]
  exact Layout.res_pull x hf

end

section legs
variable {D : I → Type}

lemma legs_supp {x : I → S} {s : Set S} (h : ∀ i, x i ∈ s) : (legs D x).supp ⊆ s := by
  rintro z ⟨_,_,g⟩
  by_contra n
  exact g (fun i e => (n (e ▸ h i)).elim)

end legs

end Copy

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
