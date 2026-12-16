module

public import OAI.NumberTheory.Transcendence.Groups.Tangent.Vector
public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Semisimple

/-!
# Regular representations

* Invariant subspaces and complement criterion for semisimplicity.
* Regularity of operations; bridge with regular homomorphisms to GL.
* Linear reductivity: image, fixed points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Function Matrix Module Representation

/-! ## Abstract representations -/

variable {X Y : Type} [Preaffine X] [Preaffine Y]
  {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
  {n : Type} [Fintype n] [DecidableEq n]

/-! ## Closedness -/

theorem VRegular.zClosed_eq {f g : X → V} (hf : VRegular f) (hg : VRegular g) :
    ZClosed {x | f x = g x} := by
  have he (x) : f x = g x ↔ ∀ l : Dual ℂ V, l (f x) = l (g x) :=
    ⟨fun h l => congrArg l h, ext_by_dual⟩
  simp_rw [he]
  exact zClosed_setOf_forall fun l => (hf l).zClosed_eq (hg l)

theorem VRegular.zClosed_mem {f : X → V} (hf : VRegular f) (P : Submodule ℂ V) :
    ZClosed {x | f x ∈ P} := by
  simp_rw [← Submodule.Quotient.mk_eq_zero P]
  exact (hf.map P.mkQ).zClosed_eq vRegular_const

end OAI.NumberTheory.Transcendence.Groups
