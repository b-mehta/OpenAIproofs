module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Sp
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-! # Evaluating ideal sheaves at points -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

open Scheme IdealSheafData

namespace Sp

lemma stalk_ideal (I : Ideal R) (x : Sp R) :
    (ideal I).stalk x = I.map ((Sp R).ptOs x).toRingHom := by
  let U : (Sp R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have e : (ideal I).ideal U = I.map global.toRingHom := by
    rw [ideal_eq]
    exact (equivOfIsAffine.apply_symm_apply (I.comap global.symm)).trans
      (Ideal.map_comap_of_equiv global).symm
  rw [← map_germOs_ideal _ U x trivial, e, Ideal.map_map]
  exact congrArg (fun φ : R →+* _ ↦ I.map φ)
    (RingHom.ext fun r ↦ (raw_eq_germ r x).symm.trans (raw_apply r x))

lemma ideal_injective : Function.Injective (ideal (A := A)) :=
  ideal.injective

end Sp

namespace Scheme.IdealSheafData

/-- Evaluation (pullback) at an affine point. -/
def eval (I : X.IdealSheafData) (a : X.pt A) : Ideal A :=
  Sp.ideal.symm (I.comap a.hom)

variable (I J : X.IdealSheafData)

lemma ideal_eval (a : X.pt A) : Sp.ideal (I.eval a) = I.comap a.hom :=
  Sp.ideal.apply_symm_apply _

lemma eval_map (a : X.pt A) (φ : A →+* B) :
    I.eval (a.map φ) = (I.eval a).map φ := by
  apply Sp.ideal_injective
  rw [ideal_eval, ← Sp.comap_ideal, ideal_eval, pt.hom_map, comap_comp]

variable [IsLocalRing A]

lemma eval_eq (a : X.pt A) :
    I.eval a = (I.stalk a.support).map a.evalOs := by
  let b := Sp.pt (RingHom.id A)
  have e : a = a.hom.pt b := a.pt_hom_id.symm
  conv_rhs => rw [e, pt.evalOs_pt]
  change _ = (I.stalk (a.hom b.support)).map (b.evalOs.comp (a.hom.mapOs b.support))
  rw [← Ideal.map_map, ← stalk_comap, ← ideal_eval, Sp.stalk_ideal, Ideal.map_map]
  have : b.evalOs.comp ((Sp A).ptOs b.support).toRingHom = RingHom.id A := by
    rw [← Sp.toRingHom_map, b.ptOs_map_evalOs]
    exact Sp.toRingHom_pt _
  rw [this, Ideal.map_id]

lemma eval_eq' (a : X.pt A) (x : X) (h : a.support = x) :
    I.eval a = (I.stalk x).map (a.evalOs' x h) := by
  subst x
  exact eval_eq ..

@[simp]
lemma eval_ptOs (x : X) : I.eval (X.ptOs x) = I.stalk x := by
  rw [eval_eq' _ _ x (pt.support_ptOs x), pt.evalOs'_ptOs, Ideal.map_id]

lemma eval_ne_top_iff (a : X.pt A) :
    I.eval a ≠ ⊤ ↔ a.support ∈ I.support := by
  let x : Sp A := IsLocalRing.closedPoint A
  have : a.support ∈ I.support ↔
      x ∈ (I.comap a.hom).support := by
    rw [support_comap]; rfl
  rw [this, ← ideal_eval, Sp.mem_support_ideal]
  exact ⟨IsLocalRing.le_maximalIdeal, fun h => ne_top_of_le_ne_top x.isPrime.ne_top h⟩

end Scheme.IdealSheafData

end AlgebraicGeometry
