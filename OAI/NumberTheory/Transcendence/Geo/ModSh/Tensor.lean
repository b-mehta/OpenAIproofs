module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Coact
public import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Data.Fintype.EquivFin

/-!
# Tensor product of sheaf modules

We give `M.tensor N` with stalks the tensor products, and universal
pairing `M.tmul N`. To construct the sheaf we give a coaction,
using that `Site.G` carries pointwise bilinear maps to bilinear maps.

Like many sheaf constructions, the stalk type is reducible. In particular,
the usual tensor product notation `x ⊗ₜ[R p] y` is available. For `simp`,
beware that discrimination-tree indexing doesn't always identify
`M.tensor N p` with `M p ⊗[R p] N p`. `rw` or `simp -index only` may help.
For new definitions, e.g. maps between tensors, for best results try to
add simp lemmas computing the stalk attribute itself (e.g. the linear map)
rather than the application.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

open Site
open scoped TensorProduct

variable {X : Site} {R : RingSh X}

namespace Tensor

variable (M : ModSh R) (N : ModSh R)

def delta (p : X.pt) :
    M p ⊗[R p] N p →ₛₗ[R.coact p] G (fun q ↦ M q ⊗[R q] N q) p :=
  (TensorProduct.lift (G.mapBilinear (fun q ↦ TensorProduct.mk (R q) (M q) (N q)))).comp
    (TensorProduct.map (M.coact p) (N.coact p))

lemma delta_tmul (p : X.pt) (x : M p) (y : N p) :
    delta M N p (x ⊗ₜ[R p] y) =
      G.map₂ (fun q a b ↦ a ⊗ₜ[R q] b) (M.coact p x) (N.coact p y) := by
  rw [delta, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
  exact G.mapBilinear_apply ..

lemma coaction : G.IsCoaction (fun p ↦ delta M N p) := by
  refine ModSh.isCoaction_of_span _ _
    (fun p ↦ TensorProduct.span_tmul_eq_top (R p) (M p) (N p)) ?_
  rintro p _ ⟨x, y, rfl⟩
  exact coherentAt_of_map₂ _ M.sheets N.sheets (fun q a b ↦ a ⊗ₜ[R q] b)
    (delta_tmul M N) p x y

end Tensor

section

variable (M : ModSh R) (N : ModSh R)

abbrev tensor : ModSh R :=
  ofCoact _ (Tensor.coaction M N)

lemma coact_tmul (p : X.pt) (x : M p) (y : N p) :
    (M.tensor N).coact p (x ⊗ₜ[R p] y) =
      G.map₂ (fun q a b ↦ a ⊗ₜ[R q] b) (M.coact p x) (N.coact p y) := by
  unfold tensor; rw [coact_ofCoact]
  exact Tensor.delta_tmul M N p x y

lemma map₂_tmul :
    M.sheets.Map₂ N.sheets (M.tensor N).sheets (fun p x y ↦ x ⊗ₜ[R p] y) :=
  (Sheets.map₂_iff_coact ..).mpr (coact_tmul M N)

def tmul : M.Pairing N (M.tensor N) where
  stalk p := TensorProduct.mk (R p) (M p) (N p)
  good := map₂_tmul M N

end

variable {M : ModSh R} {N : ModSh R} {P : ModSh R}

/-- Test a morphism from tensor product on generators. -/
lemma tensor_map_iff (f : ∀ p, M p ⊗[R p] N p →ₗ[R p] P p) :
    (M.tensor N).sheets.Map P.sheets (fun p ↦ f p) ↔
      M.sheets.Map₂ N.sheets P.sheets (fun p x y ↦ f p (x ⊗ₜ[R p] y)) := by
  constructor
  · intro h _ _ _ hx hy
    exact h (map₂_tmul M N hx hy)
  · exact (M.tensor N).map_of_span₂ P (RingSh.Hom.id R) f (map₂_tmul M N)
      (fun p ↦ TensorProduct.span_tmul_eq_top (R p) (M p) (N p))

def Pairing.lift (b : M.Pairing N P) : (M.tensor N).Hom P where
  stalk p := TensorProduct.lift (b p)
  good := (tensor_map_iff _).mpr (by simp only [TensorProduct.lift.tmul]; exact b.good)

@[simp] lemma Pairing.lift_stalk (b : M.Pairing N P) (p : X.pt) :
    b.lift p = TensorProduct.lift (b p) := rfl

lemma Pairing.lift_tmul (b : M.Pairing N P)
    (p : X.pt) (x : M p) (y : N p) :
    b.lift p (x ⊗ₜ[R p] y) = b p x y :=
  TensorProduct.lift.tmul x y

def Hom.curry (f : (M.tensor N).Hom P) : M.Pairing N P where
  stalk p := TensorProduct.curry (f p)
  good := (tensor_map_iff _).mp f.good

@[simp] lemma Hom.curry_apply (f : (M.tensor N).Hom P) (p : X.pt) (x : M p) (y : N p) :
    f.curry p x y = f p (x ⊗ₜ[R p] y) := rfl

lemma Hom.tensor_ext {f g : (M.tensor N).Hom P}
    (h : ∀ p (x : M p) (y : N p), f p (x ⊗ₜ[R p] y) = g p (x ⊗ₜ[R p] y)) :
    f = g :=
  Hom.ext (funext fun p ↦ TensorProduct.ext' (h p))

@[simp] lemma Hom.lift_curry (f : (M.tensor N).Hom P) : f.curry.lift = f :=
  Hom.tensor_ext (by intro p x y; rw [Pairing.lift_tmul]; rfl)

@[simp] lemma Pairing.curry_lift (b : M.Pairing N P) : b.lift.curry = b := by
  ext
  simp

variable {M' : ModSh R} {N' : ModSh R}

def Hom.tensor (f : M.Hom M') (g : N.Hom N') :
    (M.tensor N).Hom (M'.tensor N') where
  stalk p := TensorProduct.map (f p) (g p)
  good := (tensor_map_iff _).mpr (by
    simp only [TensorProduct.map_tmul]
    exact fun _ _ _ hx hy ↦ map₂_tmul M' N' (f.good hx) (g.good hy))

def Equiv.tensor (f : M.Equiv M') (g : N.Equiv N') :
    (M.tensor N).Equiv (M'.tensor N') where
  stalk p := TensorProduct.congr (f p) (g p)
  good := (f.toHom.tensor g.toHom).good

/-! ## Semilinear maps on tensors -/

namespace Pairing

variable (b : M.Pairing N P) {P' : ModSh R}

def flip : N.Pairing M P where
  stalk p := (b p).flip
  good _ _ _ hx hy := b.good hy hx

variable {D : X.pt → Type*}

def over (d : Sheets D) :
    M.Over d →ₗ[R.Over d] N.Over d →ₗ[R.Over d] P.Over d := by
  refine LinearMap.mk₂ _ (fun s t ↦
    ⟨fun p x ↦ b p (s p x) (t p x), fun _ _ h ↦ b.good (s.map h) (t.map h)⟩)
    ?_ ?_ ?_ ?_
  · intro _ _ _; ext p x; exact map_add ((b p).flip _) _ _
  · intro _ _ _; ext p x; exact map_smul ((b p).flip _) _ _
  · intro _ _ _; ext p x; exact map_add (b p _) _ _
  · intro _ _ _; ext p x; exact map_smul (b p _) _ _

def sec (U : X.Obj) :
    M.Sec U →ₗ[R.Sec U] N.Sec U →ₗ[R.Sec U] P.Sec U :=
  b.over _

end Pairing

end OAI.NumberTheory.Transcendence.ModSh
