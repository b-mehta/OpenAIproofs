module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Basic
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map

/-!
# Sheaves of CDGAs

A `CDGASh` consists of a CDGA at each stalk with sheets so that
algebraic operations are sheaf morphisms and degree predicates
define subsheaves (`Sheets.Open`). In particular there is the
degree-zero sheaf of rings, and a sheaf of modules in each degree.

We use maps across sites:

* `Map f A B`: a map from `A` to `B`, over a fixed geometric map `f`
  (which goes backwards).
* `Hom A B`: over identity.
* `Arrow A B`: bundles the geometric map. Useful to express naturality
  even when geometric maps are only propositionally equal.
* `Map.comp` for composition. Use `Map.pre`/`Map.post` for composing
  with a vertical (`Hom`) map, keeping prior geometric base.
* `Arrow.ext`, or `Map.arrow_ext_raw` using products of stalks.

Implementation: as with `CDGA` and `ModSh`, recommend
`@[implicit_reducible] def` rather than `abbrev` for constructors
of `CDGASh`, so for example the `Sheets.Additive` instance synthesizes.
For computations with composite `app`s it may help to set
`attribute [local implicit_reducible] Geom.comp Geom.id`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v

structure CDGASh (S : Site.{u}) where
  stalk : S.pt → CDGA.{v}
  sheets : Sheets (fun p => stalk p)
  additive : sheets.Additive
  hasMul : sheets.HasMul
  open_deg (i : ℤ) : sheets.Open (fun p x => x ∈ (stalk p).deg i)
  map_sign : sheets.Map sheets (fun p => (stalk p).sign)
  map_d : sheets.Map sheets (fun p => (stalk p).d)

namespace CDGASh

variable {S : Site} {T : Site} {U : Site} {V : Site}

attribute [instance] additive hasMul

section
variable (A : CDGASh S)

/-- Sheets in a given degree. -/
@[implicit_reducible]
def pieceSheets (i : ℤ) : Sheets (fun p => (A.stalk p).Piece i) :=
  A.sheets.induceOpen (fun _ => GA.Piece.val) (fun _ => GA.Piece.val_injective)
    ((A.open_deg i).congr (fun _ _ => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, by
      rintro ⟨x, rfl⟩; exact x.property⟩))

lemma map_piece_val (i : ℤ) : (A.pieceSheets i).Map A.sheets (fun _ => GA.Piece.val) :=
  fun _ _ h => h

instance pieceSheets_additive (i : ℤ) : (A.pieceSheets i).Additive where
  zero _ := A.sheets.good_zero _
  add _ _ _ h k := (A.map_piece_val i h).add (A.map_piece_val i k)
  neg _ _ h := (A.map_piece_val i h).neg

end

/-! ## Maps and arrows -/

/-- Map across a fixed geometric base. -/
structure Map (f : Geom T S) (A : CDGASh S) (B : CDGASh T) where
  app (p : T.pt) : (A.stalk (f p)).Hom (B.stalk p)
  map : (f.pullSheets A.sheets).Map B.sheets (fun p => (app p).f)

end CDGASh

end OAI.NumberTheory.Transcendence
