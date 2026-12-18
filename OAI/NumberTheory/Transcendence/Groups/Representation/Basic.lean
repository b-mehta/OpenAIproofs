module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.NumberTheory.Transcendence.Groups.Affine.Regular
public import Mathlib.Algebra.DualNumber
public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Semisimple

section
-- merged from OAI.NumberTheory.Transcendence.Groups.Tangent.Vector

/-!
# Vector-valued regular functions

`VRegular` means regular after composing with any linear functional.
This is the criterion for regularity in any (linear) affine coordinates on a
finite-dimensional vector space, and does not require specifying such coordinates.
It is useful e.g. for representations.

For a tangent vector D, we provide the vector-valued version `D.deriv f`
of the derivative `D.eval`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Module

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]

def VRegular (f : X → V) : Prop :=
  ∀ l : Dual ℂ V, Regular fun x => l (f x)

variable {f : X → V} {g : X → W}

theorem vRegular_const {v : V} : VRegular (fun _ : X => v) :=
  fun _ => regular_const

theorem vRegular_complex {f : X → ℂ} : VRegular f ↔ Regular f := by
  refine ⟨fun h => h LinearMap.id, fun h l => ?_⟩
  exact (h.smul (regular_const (y := l 1))).congr fun _ => by rw [← map_smul, smul_eq_mul, mul_one]

namespace VRegular

theorem map (hf : VRegular f) (L : V →ₗ[ℂ] W) :
    VRegular fun x => L (f x) := fun l => hf (l.comp L)

theorem congr (hf : VRegular f) {f' : X → V} (h : ∀ x, f x = f' x) : VRegular f' :=
  funext h ▸ hf

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → V}
    (hf : ∀ i ∈ s, VRegular (f i)) :
    VRegular fun x => ∑ i ∈ s, f i x := fun l => by
  simp only [map_sum]
  exact regular_finsetSum s fun i hi => hf i hi l

end VRegular

theorem vRegular_pi {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)] {f : X → ∀ i, A i} :
    VRegular f ↔ ∀ i, VRegular fun x => f x i := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨fun h i => h.map (LinearMap.proj i), fun h => ?_⟩
  have hv : VRegular fun x => ∑ i, Pi.single i (f x i) :=
    VRegular.sum fun i _ => (h i).map (LinearMap.single ℂ A i)
  exact hv.congr fun _ => LinearMap.sum_single_apply _ _

theorem vRegular_pi_complex {ι : Type} [Finite ι] {f : X → ι → ℂ} :
    VRegular f ↔ Regular f := by
  simp only [vRegular_pi, vRegular_complex, regular_pi_iff]

theorem Regular.vPi {ι : Type} [Finite ι] {f : X → ι → ℂ}
    (hf : Regular f) : VRegular f := vRegular_pi_complex.mpr hf

theorem ext_by_dual {a b : V} (h : ∀ l : Dual ℂ V, l a = l b) : a = b :=
  sub_eq_zero.mp <| (forall_dual_apply_eq_zero_iff ℂ _).mp fun l => by rw [map_sub, h, sub_self]

end OAI.NumberTheory.Transcendence.Groups
end

end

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
