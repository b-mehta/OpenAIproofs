module

public import OAI.NumberTheory.Transcendence.Geo.Limit.Base
public import OAI.NumberTheory.Transcendence.Geo.Spectral.Basic
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Basic
public import OAI.NumberTheory.Transcendence.Geo.Topos.CxSh
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Points and topology of approximation towers

A good tower is a limit of spectral spaces, hence we can test patch
emptiness on the limit. As an application we show that a jointly
surjective family of fp morphisms spreads to a jointly surjective
family at a finite stage.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Filter AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u

variable {I : Type u} [Preorder I] [OrderTop I] (X : Tower I)


variable [Stages I] [X.Good]

open Topology

variable {X}

/-! ## Opens -/

variable (X)

lemma descends_open (U : (X.obj ⊤).Opens) (h : IsCompact (U : Set (X.obj ⊤))) :
    ∀ᶠ i in stages I, ∃ V : (X.obj i).Opens, IsCompact (V : Set (X.obj i)) ∧
      X.map le_top ⁻¹ᵁ V = U := by
  have {i j} (f : i ⟶ j) : IsAffineHom (X.diagram.map f) := Good.affine _
  obtain ⟨i,V,hV,e⟩ := exists_preimage_eq X.diagram X.cone X.isLimit U h
  exact (eventually_ge_stages i.unop.property).mono fun _ g =>
    ⟨X.map g ⁻¹ᵁ V, QuasiCompact.isCompact_preimage (f := X.map g) _ V.isOpen hV,
      by rw [← Scheme.Hom.comp_preimage, map_comp]; exact e⟩

end OAI.NumberTheory.Transcendence.Spread.Tower
