module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Reindex
public import OAI.NumberTheory.Transcendence.Curves.GM.Basic

/-!
# The Kummer matrix is a path matrix

In length one on Gm with dlog and a path giving the desired logarithm.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.GM

open Complex Matrix MixedTate

def letter : Word Unit 1 := ⟨[()], le_rfl⟩
def empty : Word Unit 1 := ⟨[], Nat.zero_le _⟩

@[simp] theorem val_letter : letter.val = [()] := rfl
@[simp] theorem val_empty : empty.val = [] := rfl

@[elab_as_elim] theorem casesWord {motive : Word Unit 1 → Prop}
    (h : motive letter) (g : motive empty) (w : Word Unit 1) : motive w := by
  rcases w with ⟨_ | ⟨⟨⟩, _ | _⟩, hw⟩
  · exact g
  · exact h
  · simp at hw

def wordEquiv : Fin 2 ≃ Word Unit 1 where
  toFun := ![letter, empty]
  invFun w := if w = letter then 0 else 1
  left_inv i := by fin_cases i <;> simp [show empty ≠ letter by decide]
  right_inv w := by cases w using casesWord <;> simp [show empty ≠ letter by decide]

@[simp] theorem wordEquiv_zero : wordEquiv 0 = letter := rfl
@[simp] theorem wordEquiv_one : wordEquiv 1 = empty := rfl
@[simp] theorem wordEquiv_symm_letter : wordEquiv.symm letter = 0 := wordEquiv.symm_apply_apply 0
@[simp] theorem wordEquiv_symm_empty : wordEquiv.symm empty = 1 := wordEquiv.symm_apply_apply 1

variable (ℓ : ℂ)

def matrix : TMatrix (Word Unit 1) :=
  (TMatrix.step 0 ℓ).reindex wordEquiv

theorem matrix_apply (i j) :
    (matrix ℓ).P i j =
      !![tatePeriod, ℓ; 0, 1] (wordEquiv.symm i) (wordEquiv.symm j) := by
  simp [matrix, TMatrix.reindex_apply, TMatrix.step_P]

end OAI.NumberTheory.Transcendence.Curves.GM
