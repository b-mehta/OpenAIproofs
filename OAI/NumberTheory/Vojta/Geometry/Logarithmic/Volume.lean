module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.AffineChart
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Cotangent

/-! # Volumes of coordinate tuples -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {f : X ⟶ S} {p : Y ⟶ X} {g : Y ⟶ S} {n : ℕ}

/-- Smooth of relative dimension n. -/
structure SmoothN (f : X ⟶ S) (n : ℕ) : Prop where
  smooth : Smooth f
  rdim : ∀ x, f.rdim x = n

namespace SmoothN

lemma exists_chart (h : SmoothN f n) (x : X) : ∃ z : Fin n → X.Os x, f.Chart x z :=
  have := h.smooth
  h.rdim x ▸ (f.smoothAt x).exists_chart

lemma cot (h : SmoothN f n) : (cotangent f).VBOfRank n :=
  have := h.smooth
  cotangent.vb h.rdim

lemma precomp (h : SmoothN f n) (p : Y ⟶ X) [Etale p] : SmoothN (p ≫ f) n :=
  have := h.smooth
  ⟨inferInstance, fun y => by rw [p.rdim_comp, h.rdim, p.rdim_of_etale, zero_add]⟩

def volume (h : SmoothN f n) (x : X) (z : Fin n → X.Os x) : X.Os x :=
  h.cot.volume x (cotangent.dx f x ∘ z)

lemma volume_chart (h : SmoothN f n) {x : X} {z : Fin n → X.Os x} (c : f.Chart x z) :
    IsUnit (h.volume x z) :=
  h.cot.isUnit_volume_iff _ |>.mpr ⟨_, funext (cotangent.basis_apply c)⟩

def jacobian (h : SmoothN f n) (k : SmoothN g n) (w : p ≫ f = g) : Y.Raw :=
  (cotangent.mapOver w).jacobian h.cot k.cot

variable (h : SmoothN f n) (k : SmoothN g n)

lemma reg_jacobian (w : p ≫ f = g) :
    (canonical g / p.lineMap (canonical f)).Reg (h.jacobian k w) :=
  (cotangent.mapOver w).reg_jacobian h.cot k.cot

lemma volume_pull (w : p ≫ f = g) (y : Y) (z : Fin n → X.Os (p y)) :
    k.volume y (p.mapOs y ∘ z) = h.jacobian k w y * p.mapOs y (h.volume (p y) z) := by
  rw [volume, volume, jacobian, ← (cotangent.mapOver w).volume_comp]
  exact congrArg (k.cot.volume y) (funext fun i => (cotangent.mapOver_dx w y (z i)).symm)

lemma isUnit_jacobian (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) :
    IsUnit (h.jacobian k w y) :=
  have := h.smooth
  ((cotangent.mapOver w).isUnit_jacobian_iff h.cot k.cot y).mpr (cotangent.isBC_of_etaleAt w hp)

lemma volume_etale (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) (z : Fin n → X.Os (p y)) :
    Associated (p.mapOs y (h.volume (p y) z)) (k.volume y (p.mapOs y ∘ z)) := by
  rw [h.volume_pull k w, mul_comm]
  exact associated_mul_unit_right _ _ (h.isUnit_jacobian k w hp)

end SmoothN

variable {K : Type} [Field K]

/-- SNC and smooth of relative dimension n. -/
structure SNCN (f : X ⟶ Sp K) (D : Set X) (n : ℕ) : Prop where
  snc : SNC f D
  dim : SmoothN f n

end OAI.NumberTheory.Vojta.Geometry
