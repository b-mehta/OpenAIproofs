module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.Near
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Prod
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map

/-!
# Finite products of sheaf modules

We give `ModSh.pi` and `ModSh.prod` with stalks the pointwise products,
and associated linear maps, universal properties and extensionality.
Implementation: we make the constructors reducible for the stalks,
but `implicit_reducible` for the sheets, to ease typeclass inference.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X : Site} {R : RingSh X}
variable {ι : Type*} [Finite ι]

section Pi

@[implicit_reducible] def piImpl (M : ι → ModSh R) : ModSh R where
  stalk p := ∀ i, M i p
  sheets := Sheets.pi fun i ↦ (M i).sheets
  good_zero i := (M i).good_zero
  good_neg hx i := (M i).good_neg (hx i)
  good_add hx hy i := (M i).good_add (hx i) (hy i)
  good_smul ha hx i := (M i).good_smul ha (hx i)

abbrev pi (M : ι → ModSh R) : ModSh R :=
  { piImpl M with
    stalk := fun p ↦ ∀ i, M i p
    instAddCommGroup := fun p ↦ inferInstanceAs (AddCommGroup (∀ i, M i p))
    instModule := fun p ↦ inferInstanceAs (Module (R p) (∀ i, M i p)) }

variable (M : ι → ModSh R)
lemma sheets_pi : (pi M).sheets = Sheets.pi fun i ↦ (M i).sheets := rfl

def proj (i : ι) : (pi M).Hom (M i) where
  stalk _ := LinearMap.proj i
  good _ _ h := h i

variable {M} {N : ModSh R} {M' : ι → ModSh R}

def Hom.piMap (f : ∀ i, (M i).Hom (M' i)) : (ModSh.pi M).Hom (ModSh.pi M') where
  stalk p := LinearMap.piMap (fun i ↦ f i p)
  good _ _ h i := (f i).good (h i)

section

variable (M) {D : X.pt → Type*} (d : Sheets D)

def piOver : (pi M).Over d ≃ₗ[R.Over d] (∀ i, (M i).Over d) where
  __ := LinearMap.pi (fun i ↦ (proj M i).over d)
  invFun s := ⟨fun p x i ↦ s i p x, fun _ _ h i ↦ (s i).map h⟩
  left_inv _ := rfl
  right_inv _ := rfl

def piSec (U : X.Obj) : (pi M).Sec U ≃ₗ[R.Sec U] (∀ i, (M i).Sec U) :=
  piOver M _

end

end Pi

end OAI.NumberTheory.Transcendence.ModSh
