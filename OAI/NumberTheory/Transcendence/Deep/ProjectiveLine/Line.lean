module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Chart
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global

/-! # Projective line and coordinates

`ProjectiveLine S` is the relative projective line, an abbreviation for
`S ⨯ PSpace (Fin 2)`. This file provides an API including
* `π`, projection, and `map`, base change
* `chart S i`, the open of nonvanishing i-th coordinate (i = 0, 1)
* `ofAffine S i`, open immersion of affine line onto the i-th chart
* `ofPoly R i`, similarly with Spec polynomial ring as source
* `mk`, `Lands.coord`: morphisms landing in a chart ↔ global sections
* `zero`, `infty`, closed immersions complementary to chart one, zero resp.

Signs/order: chart 0 contains zero, coordinate x₁/x₀.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- Projective line over a base scheme. -/
abbrev ProjectiveLine (S : Scheme.{0}) : Scheme.{0} := S ⨯ PSpace (Fin 2)

namespace ProjectiveLine

variable {S T X Y : Scheme.{0}}

/-- Projection of the projective line. -/
def π (S : Scheme.{0}) : ProjectiveLine S ⟶ S := prod.fst

instance : IsProper (π S) := by unfold π; infer_instance

instance : IsProjective (π S) := by
  refine ⟨Fin 2, inferInstance, prod.snd, ?_⟩
  rw [π, prod.lift_fst_snd]
  infer_instance

lemma hom_ext {f g : X ⟶ ProjectiveLine S}
    (h : f ≫ π S = g ≫ π S)
    (h' : f ≫ prod.snd = g ≫ prod.snd) : f = g :=
  prod.hom_ext h h'

/-! ## Charts -/

/-- The open of nonvanishing i-th coordinate. -/
def chart (S : Scheme.{0}) (i : Fin 2) : (ProjectiveLine S).Opens :=
  PSpace.relChart S i

/-- That a morphism lands in the i-th chart. -/
def Lands (f : X ⟶ ProjectiveLine S) (i : Fin 2) : Prop :=
  ⊤ ≤ f ⁻¹ᵁ chart S i

variable {i j : Fin 2}

lemma Lands.mem {f : X ⟶ ProjectiveLine S} (h : Lands f i) (x : X) :
    f x ∈ chart S i :=
  h (show x ∈ (⊤ : X.Opens) from trivial)

lemma Lands.comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) :
    Lands (g ≫ f) i :=
  fun x _ => h.mem (g x)

/-! ## Coordinates -/

lemma rev_ne (i : Fin 2) : i.rev ≠ i := by revert i; decide

lemma eq_rev_of_ne (h : i ≠ j) : j = i.rev := by revert i j; decide

/-- Coordinate section (ratio) on a chart. -/
def ratio (S : Scheme.{0}) (i : Fin 2) : Γ(ProjectiveLine S, chart S i) :=
  PSpace.relRatio S i i.rev

/-- The coordinate of a morphism landing in a chart. -/
def Lands.coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) : Γ(X, ⊤) :=
  f.appLE _ _ h (ratio S i)

lemma coord_congr {f g : X ⟶ ProjectiveLine S} (e : f = g)
    (hf : Lands f i) (hg : Lands g i) : hf.coord = hg.coord := by
  subst e
  rfl

lemma coord_comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) :
    (h.comp g).coord = g.appTop h.coord :=
  (Scheme.Hom.appLE_appTop_apply ..).symm

lemma Lands.ext {f g : X ⟶ ProjectiveLine S} (hf : Lands f i) (hg : Lands g i)
    (h : f ≫ π S = g ≫ π S)
    (c : hf.coord = hg.coord) : f = g := by
  refine PSpace.hom_ext_relChart i hf hg h fun j hj => ?_
  rw [eq_rev_of_ne (Ne.symm hj)]
  exact c

/-! ## The affine line as a chart -/

/-- Inclusion of the i-th affine chart. -/
def ofAffine (S : Scheme.{0}) (i : Fin 2) : 𝔸(Unit; S) ⟶ ProjectiveLine S :=
  AffineSpace.reindex (fun _ => ()) S ≫ PSpace.ofAffine S i

private lemma lands_PSpace (S : Scheme.{0}) (i : Fin 2) :
    Lands (S := S) (PSpace.ofAffine S i) i :=
  (PSpace.preimage_ofAffine S i).ge

lemma lands_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    Lands (ofAffine S i) i :=
  (lands_PSpace S i).comp _

@[reassoc (attr := simp)] lemma ofAffine_π (S : Scheme.{0}) (i : Fin 2) :
    ofAffine S i ≫ π S = 𝔸(Unit; S) ↘ S := by
  rw [ofAffine, π, Category.assoc, PSpace.ofAffine_fst, AffineSpace.reindex_over]

lemma coord_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    (lands_ofAffine S i).coord = AffineSpace.coord S () := by
  have h : (lands_PSpace S i).coord =
      AffineSpace.coord S (⟨i.rev, rev_ne i⟩ : {j // j ≠ i}) :=
    PSpace.ofAffine_ratio S i ⟨i.rev, rev_ne i⟩
  unfold ofAffine
  rw [coord_comp (lands_PSpace S i), h, AffineSpace.reindex_appTop_coord]

/-! ## Constructor -/

/-- Morphism to the projective line with a specified coordinate. -/
def mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) : X ⟶ ProjectiveLine S :=
  AffineSpace.homOfVector f (fun _ => x) ≫ ofAffine S i

lemma lands_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    Lands (mk i f x) i :=
  (lands_ofAffine ..).comp _

@[reassoc (attr := simp)] lemma mk_π (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    mk i f x ≫ π S = f := by
  rw [mk, Category.assoc, ofAffine_π, AffineSpace.homOfVector_over]

lemma coord_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    (lands_mk i f x).coord = x := by
  unfold mk
  rw [coord_comp (lands_ofAffine ..), coord_ofAffine, AffineSpace.homOfVector_appTop_coord]

lemma Lands.mk_coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) :
    mk i (f ≫ π S) h.coord = f :=
  (lands_mk ..).ext h (mk_π ..) (coord_mk ..)

@[reassoc] lemma comp_mk (i : Fin 2) (g : Y ⟶ X) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    g ≫ mk i f x = mk i (g ≫ f) (g.appTop x) := by
  refine ((lands_mk ..).comp g).ext (lands_mk ..) ?_ ?_
  · rw [Category.assoc, mk_π, mk_π]
  · rw [coord_comp (lands_mk ..), coord_mk, coord_mk]

lemma mk_inj (i : Fin 2) (f g : X ⟶ S) (x y : Γ(X, ⊤)) :
    mk i f x = mk i g y ↔ f = g ∧ x = y := by
  constructor
  · intro h
    refine ⟨(mk_π i f x).symm.trans ?_, ?_⟩
    · rw [h, mk_π]
    · simpa only [coord_mk] using coord_congr h (lands_mk ..) (lands_mk ..)
  · rintro ⟨rfl, rfl⟩
    rfl

end ProjectiveLine

end AlgebraicGeometry
