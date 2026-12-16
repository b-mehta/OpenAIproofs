module

public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import OAI.NumberTheory.Transcendence.Shared.Smooth
import Mathlib.RingTheory.Smooth.Flat
public import OAI.NumberTheory.Transcendence.Groups.Affine.Units
import OAI.NumberTheory.Transcendence.Groups.Affine.Null
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Mathlib.GroupTheory.Index

/-!
# Smoothness and descent for algebraic groups

* Generic smoothness for dominant maps.
* Smoothness of surjective homomorphisms.
* Descent of regular functions constant on fibers.

The last uses faithfully flat descent and reducedness of the tensor square,
a consequence of smooth base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set Function

variable {X Y : Type} [Preaffine X] [Preaffine Y]

attribute [local instance] RingHom.ker_isPrime

section

variable [Affine X] [ZFiniteType Y]

private theorem coord_jacobson : IsJacobsonRing (coords X) :=
  isJacobsonRing_of_finiteType (A := ℂ)

end

section

variable [Group X] [Group Y] [RegularMul X] [RegularMul Y]

/-- Pullback along left multiplication. -/
def leftTranslation (a : X) : coords X ≃ₐ[ℂ] coords X :=
  AlgEquiv.ofAlgHom
    ((regular_const (y := a)).mul regular_id').pull
    ((regular_const (y := a⁻¹)).mul regular_id').pull
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (inv_mul_cancel_left _ _)))
    (by
      apply AlgHom.ext; intro g
      exact Subtype.ext (funext fun x => congrArg g.val (mul_inv_cancel_left _ _)))

theorem exists_leftTranslation_ideal [Affine X] {p q : Ideal (coords X)}
    (hp : p.IsMaximal) (hq : q.IsMaximal) :
    ∃ a, p = q.comap (leftTranslation a).toRingEquiv := by
  obtain ⟨x, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hq
  refine ⟨x * y⁻¹, Ideal.ext fun g => ?_⟩
  change g.val x = 0 ↔ g.val (x * y⁻¹ * y) = 0
  simp

variable [Affine X]

theorem Regular.smooth_of_dense [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hd : zClosure (range f) = univ) : hf.pull.toRingHom.Smooth := by
  let := hf.pullAlgebra
  have := coord_jacobson (X := X)
  have : Algebra.FinitePresentation (coords Y) (coords X) :=
    RingHom.finitePresentation_algebraMap.mp hf.pull_finitePresentation
  apply smooth_of_homogeneous (R := coords Y) (S := coords X) (hf.injective_pull_iff.mpr hd)
  intro p q hp hq
  obtain ⟨a, ha⟩ := exists_leftTranslation_ideal hp hq
  refine ⟨(leftTranslation (f a)).toRingEquiv, (leftTranslation a).toRingEquiv, fun g => ?_, ha⟩
  exact Subtype.ext (funext fun x => congrArg g.val (map_mul f a x))

theorem Regular.smooth_of_surjective [ZFiniteType Y] {f : X →* Y} (hf : Regular f)
    (hs : Surjective f) : hf.pull.toRingHom.Smooth :=
  hf.smooth_of_dense (by simp [range_eq_univ.mpr hs])

end

section

variable [Affine Y]

theorem Regular.faithfullyFlat_of_flat {f : X → Y} (hf : Regular f)
    (hs : Surjective f) (h : hf.pull.toRingHom.Flat) :
    hf.pull.toRingHom.FaithfullyFlat := by
  let := hf.pullAlgebra
  have : Module.Flat (coords Y) (coords X) := h
  change Module.FaithfullyFlat (coords Y) (coords X)
  constructor
  intro p hp
  obtain ⟨y, rfl⟩ := isMaximal_iff_ker_point.mp hp
  obtain ⟨x, rfl⟩ := hs y
  rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
  exact ne_top_of_le_ne_top (isMaximal_ker_point x).ne_top
    (Ideal.map_le_iff_le_comap.mpr (fun _ hz => hz))

variable [Affine X]

open scoped TensorProduct in
private theorem descent_aux (R S : Type) [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S]
    [Algebra.FiniteType ℂ S] [IsReduced S] [Algebra.Smooth R S] [Module.FaithfullyFlat R S]
    (b : S)
    (h : ∀ u v : S →ₐ[ℂ] ℂ, (∀ a : R, u (algebraMap R S a) = v (algebraMap R S a)) → u b = v b) :
    b ∈ range (algebraMap R S) := by
  have : Algebra.FiniteType ℂ (S ⊗[R] S) := .trans (S := S) inferInstance inferInstance
  have := isReduced_of_smooth S (S ⊗[R] S)
  let i : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeLeft
  let j : S →ₐ[R] S ⊗[R] S := Algebra.TensorProduct.includeRight
  apply (Algebra.IsEffective.of_faithfullyFlat R S b).mp
  apply eq_zero_of_forall_algHom ℂ ℂ
  intro φ
  change φ (i b - j b) = _
  rw [map_sub, sub_eq_zero]
  exact h (φ.comp (i.restrictScalars ℂ)) (φ.comp (j.restrictScalars ℂ)) fun a =>
    congrArg φ ((i.commutes a).trans (j.commutes a).symm)

theorem Regular.range_pull_of_smooth {f : X → Y} (hf : Regular f) (hs : Surjective f)
    (h : hf.pull.toRingHom.Smooth) (b : coords X) :
    b ∈ range hf.pull ↔ ∀ x x', f x = f x' → b.val x = b.val x' := by
  constructor
  · rintro ⟨a, rfl⟩ x x' hx
    exact congrArg a.val hx
  intro hb
  let := hf.pullAlgebra
  have := hf.pullAlgebra_tower
  have : Algebra.Smooth (coords Y) (coords X) := h
  have : Module.FaithfullyFlat (coords Y) (coords X) := hf.faithfullyFlat_of_flat hs h.flat
  apply descent_aux (coords Y) (coords X) b
  intro u v he
  obtain ⟨x, rfl⟩ := point_surjective u
  obtain ⟨x', rfl⟩ := point_surjective v
  exact hb x x' (point_injective (AlgHom.ext he))

theorem Regular.of_comp_smooth {Z : Type} [Preaffine Z] {f : X → Y} {g : Y → Z}
    (hf : Regular f) (hs : Surjective f) (h : hf.pull.toRingHom.Smooth)
    (hg : Regular (g ∘ f)) : Regular g := by
  intro b hb
  obtain ⟨a, ha⟩ := (hf.range_pull_of_smooth hs h ⟨_, hg hb⟩).mpr
    (fun _ _ hx => congrArg (b ∘ g) hx)
  have he : a.val = b ∘ g := hs.injective_comp_right (congrArg Subtype.val ha)
  rw [← he]
  exact a.prop

end

section

variable [Group X] [Group Y] [RegularMul X] [RegularMul Y] [Affine X] [Affine Y]

/-- A function whose pullback along a surjective morphism of affine groups
is regular is itself regular. -/
theorem Regular.of_comp_surjective {Z : Type} [Preaffine Z] {f : Y → Z}
    (q : X →* Y) (hq : Regular q) (hs : Surjective q) (hf : Regular (f ∘ q)) :
    Regular f :=
  hq.of_comp_smooth hs (hq.smooth_of_surjective hs) hf

variable {Z : Type} [Preaffine Z] [Group Z]

theorem Regular.liftOfSurjective {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    Regular (f.liftOfSurjective hs ⟨g, h⟩) :=
  Regular.of_comp_surjective f hf hs (hg.congr fun x =>
    (f.liftOfRightInverse_comp_apply _ (rightInverse_surjInv hs) ⟨g, h⟩ x).symm)

theorem Regular.exists_factor {f : X →* Y} (hf : Regular f) (hs : Surjective f)
    {g : X →* Z} (hg : Regular g) (h : f.ker ≤ g.ker) :
    ∃ k : Y →* Z, Regular k ∧ k.comp f = g :=
  ⟨_, hf.liftOfSurjective hs hg h, f.liftOfRightInverse_comp _ (rightInverse_surjInv hs) ⟨g, h⟩⟩

end

end OAI.NumberTheory.Transcendence.Groups
