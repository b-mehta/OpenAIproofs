module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangentDefs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! # Two descriptions of relative tangent vectors

Lifts to dual numbers, and the dual of the module of differentials
at the given point. Consequences including finite dimensionality and
compatibility with field extension in the essentially finite type case.
-/

@[expose] public section
noncomputable section

open Function

variable {R A k ℓ : Type*} [CommRing R] [CommRing A] [CommRing k] [CommRing ℓ]

section dualNumbers

open scoped DualNumber
open TrivSqZeroExt

namespace DualNumber

/-- Reduction modulo ε. -/
def red (k : Type*) [CommRing k] : k[ε] →+* k :=
  (fstHom k k k).toRingHom

@[simp] lemma red_algebraMap (a : k) : red k (algebraMap k k[ε] a) = a :=
  (fstHom k k k).commutes _

lemma red_surjective : Surjective (red k) :=
  fun x ↦ ⟨_, red_algebraMap x⟩

lemma red_nilpotent : IsNilpotent (RingHom.ker (red k)) :=
  ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩

@[simp] lemma fst_self_algebraMap (a : k) : fst (algebraMap k k[ε] a) = a := rfl
@[simp] lemma snd_self_algebraMap (a : k) : snd (algebraMap k k[ε] a) = 0 := rfl
end DualNumber

namespace RingHom

variable {f : R →+* A} {x : A →+* k}

namespace Tangent

/-- The dual-numbers lift associated to a tangent vector. -/
def dualHom (v : f.Tangent x) : A →+* k[ε] where
  toFun a := ⟨x a, v a⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · exact map_mul x a b
    · change v (a * b) = x a * v b + v a * x b
      rw [leibniz, mul_comm (v a)]

variable (v : f.Tangent x)

@[simp] lemma fst_dualHom (a : A) : TrivSqZeroExt.fst (v.dualHom a) = x a := rfl
@[simp] lemma snd_dualHom (a : A) : TrivSqZeroExt.snd (v.dualHom a) = v a := rfl

lemma red_comp_dualHom : (DualNumber.red k).comp v.dualHom = x := RingHom.ext fun _ ↦ rfl

lemma dualHom_comp : v.dualHom.comp f = (algebraMap k _).comp (x.comp f) := by
  ext <;> simp

lemma dualHom_injective : Injective (dualHom : f.Tangent x → _) :=
  fun _ _ h ↦ ext fun a ↦ congrArg TrivSqZeroExt.snd (RingHom.congr_fun h a)

lemma exists_dualHom (g : A →+* k[ε]) (hg : (DualNumber.red k).comp g = x)
    (h : g.comp f = (algebraMap k _).comp (x.comp f)) :
    ∃ v : f.Tangent x, v.dualHom = g := by
  have h1 (a) : TrivSqZeroExt.fst (g a) = x a := RingHom.congr_fun hg _
  have h2 (r) : g (f r) = algebraMap k _ (x (f r)) := RingHom.congr_fun h _
  refine ⟨mk (fun a ↦ TrivSqZeroExt.snd (g a)) (by simp) (by simp [h1, mul_comm]) (by simp [h2]), ?_⟩
  ext <;> simp [h1]

end Tangent

variable {ι : Type*} {z : ι → A}

lemma FormalCoord.surjective_evalPi (hf : f.FormalCoord z) (x : A →+* k) :
    Surjective (Tangent.evalPi f x z) := by
  intro w
  obtain ⟨b, hb, hr, hz⟩ := hf.lift (p := DualNumber.red k)
    DualNumber.red_surjective DualNumber.red_nilpotent
    (r := (algebraMap k _).comp (x.comp f)) (a := x)
    (RingHom.ext fun _ ↦ DualNumber.red_algebraMap _)
    (fun i ↦ ⟨x (z i), w i⟩) (fun _ ↦ rfl)
  obtain ⟨v, rfl⟩ := Tangent.exists_dualHom b hb hr
  exact ⟨v, funext fun i ↦ congrArg TrivSqZeroExt.snd (hz i)⟩

lemma UnramCoord.ext_tangent (hf : f.UnramCoord z) {v w : f.Tangent x}
    (h : ∀ i, v (z i) = w (z i)) : v = w := by
  refine Tangent.dualHom_injective (hf.ext (p := DualNumber.red k)
    DualNumber.red_nilpotent
    (v.red_comp_dualHom.trans w.red_comp_dualHom.symm)
    (v.dualHom_comp.trans w.dualHom_comp.symm) (fun i ↦ ?_))
  ext <;> simp [h]

lemma FormalChart.bijective_evalPi (hf : f.FormalChart z) (x : A →+* k) :
    Bijective (Tangent.evalPi f x z) :=
  ⟨fun _ _ h ↦ hf.unramCoord.ext_tangent (congrFun h), hf.formalCoord.surjective_evalPi _⟩

end RingHom

end dualNumbers

open scoped KaehlerDifferential TensorProduct

namespace RingHom.Tangent

section Kaehler

variable [Algebra R A] [Algebra A k]

variable (R A k) in
/-- A tangent vector pairs with differentials. -/
def cotangentEquiv :
    (Ω[A⁄R] →ₗ[A] k) ≃ₗ[k] (algebraMap R A).Tangent (algebraMap A k) := by
  letI : Algebra R k := ((algebraMap A k).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A k := .of_algebraMap_eq' rfl
  let e := KaehlerDifferential.linearMapEquivDerivation R A (M := k)
  let e' : (Ω[A⁄R] →ₗ[A] k) ≃ₗ[k] Derivation R A k :=
    { e with
      map_smul' := fun c D ↦ Derivation.ext fun a ↦ rfl }
  exact e'.trans (derivationEquiv R A k).symm

lemma cotangentEquiv_apply (φ : Ω[A⁄R] →ₗ[A] k) (a : A) :
    cotangentEquiv R A k φ a = φ (KaehlerDifferential.D R A a) := rfl

variable (R A k) in
/-- Tangent vectors are dual to the fiber of the module of differentials. -/
def dualEquiv :
    Module.Dual k (k ⊗[A] Ω[A⁄R]) ≃ₗ[k] (algebraMap R A).Tangent (algebraMap A k) :=
  (LinearMap.liftBaseChangeEquiv k).symm.trans (cotangentEquiv R A k)

end Kaehler

end RingHom.Tangent
