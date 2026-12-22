module

public import OAI.NumberTheory.Transcendence.Geo.Log.AssocSh
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf

/-!
# Log schemes

`LogSch` bundles a small scheme with a Zariski log structure, no further
hypotheses. We give the category, log pullback (`LogSch.pull`) and its
cartesian property, and the trivial log structure `LogSch.units`.

`LogFam S` is the category of log schemes over S. `A.Map B u` are morphisms
over varying base, `DMap` for diagrams thereof.

Morphisms `f` have fields `f.hom`, `f.log`. Use `f.rawMap` on discontinuous
monoid sections and `f.hom.rawMap` on discontinuous ring sections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry Filter Topology

namespace PrelogSh

section Top

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : RingSh (TopSite X)} {B : RingSh (TopSite Y)}
variable {P : PrelogSh A} {Q : PrelogSh B}
variable {f : C(Y, X)} {a : RingSh.Map (TopSite.map f) A B}

abbrev RegAt (P : PrelogSh A) := P.sheets.RegAt
lemma Map.regAt (φ : P.Map Q a) {y : Y} {m : P.Raw} (h : P.RegAt (f y) m) :
    Q.RegAt y (φ.rawMap m) :=
  φ.good.regAt (h.pull f)

lemma exists_regAt (P : PrelogSh A) {x : X} (m : P.M x) :
    ∃ s, P.RegAt x s ∧ s x = m :=
  P.sheets.exists_regAt m

end Top

section Scheme

variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {g : Z ⟶ Y}
variable {P : PrelogSh X.𝒪} {Q : PrelogSh Y.𝒪} {R : PrelogSh Z.𝒪}

def Map.schemeComp (ψ : Q.Map R g.map𝒪) (φ : P.Map Q f.map𝒪) :
    P.Map R (g ≫ f).map𝒪 where
  stalk z := ((ψ.stalk z).comp (φ.stalk (g z))).ofEq (g.comp_mapOs f z).symm
  good := Sheets.map_pull_iff.mpr fun _ _ h => ψ.regAt (φ.regAt h)

def Map.schemeId (P : PrelogSh X.𝒪) : P.Map P (𝟙 X : X ⟶ X).map𝒪 where
  stalk x := (Prelog.Hom.id (P.stalk x)).ofEq (Scheme.Hom.id_mapOs x).symm
  good := Sheets.map_pull_iff.mpr fun _ _ h => h

end Scheme

end PrelogSh

/-- A scheme equipped with a Zariski log structure. -/
structure LogSch where
  X : Scheme.{0}
  log : PrelogSh.{0,0,0} X.𝒪
  isLog : log.IsLog

namespace LogSch

structure Hom (S T : LogSch) where
  hom : S.X ⟶ T.X
  log : T.log.Map S.log hom.map𝒪

instance : Quiver LogSch := ⟨Hom⟩

variable {S T U : LogSch}

abbrev PL (S : LogSch) := S.log.bundle
abbrev M (S : LogSch) := S.log.M
abbrev α (S : LogSch) := S.log.α

abbrev site (S : LogSch) := TopSite S.X

abbrev Hom.geom (f : S ⟶ T) : Geom S.site T.site := TopSite.map f.hom.cts

abbrev Hom.pl (f : S ⟶ T) : T.PL.Map S.PL f.geom := f.log.bundle

def Hom.rawMap (f : S ⟶ T) : T.log.Raw →* S.log.Raw := f.log.rawMap

@[ext] lemma Hom.ext {f g : S ⟶ T} (h : f.hom = g.hom)
    (h' : ∀ m, f.rawMap m = g.rawMap m) : f = g := by
  rcases f with ⟨f, φ⟩; rcases g with ⟨g, ψ⟩
  cases h
  cases PrelogSh.Map.ext_raw (φ := φ) (φ' := ψ) h'
  rfl

instance : LargeCategory LogSch where
  id _ := ⟨𝟙 _, .schemeId _⟩
  comp f g := ⟨f.hom ≫ g.hom, f.log.schemeComp g.log⟩
  id_comp _ := Hom.ext (Category.id_comp _) (fun _ => rfl)
  comp_id _ := Hom.ext (Category.comp_id _) (fun _ => rfl)
  assoc _ _ _ := Hom.ext (Category.assoc ..) (fun _ => rfl)

@[simp] lemma comp_geom (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).geom = g.geom.comp f.geom := TopSite.map_comp g.hom.cts f.hom.cts

namespace Hom

def IsStrict (f : S ⟶ T) : Prop := f.log.IsStrict

end Hom

variable {X Y Z : Scheme.{0}}

@[implicit_reducible]
def units (X : Scheme.{0}) : LogSch :=
  ⟨X, .units _, PrelogSh.units_isLog _⟩

def unitsMap (f : X ⟶ Y) : units X ⟶ units Y :=
  ⟨f, PrelogSh.unitsMap f.map𝒪⟩

lemma unitsMap_strict (f : X ⟶ Y) : (unitsMap f).IsStrict :=
  PrelogSh.unitsMap_strict f.map𝒪

lemma toUnits_ext {f g : S ⟶ units X} (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨f, φ⟩; rcases g with ⟨g, ψ⟩
  cases h
  cases S.isLog.unique_units φ ψ
  rfl

end LogSch

/-- A log scheme over a fixed log base.

Lightweight version of `Over`, with cross-base morphisms `Map` over
a specified base morphism. The actual Hom type is the special case
`Map ... (𝟙 _)`. -/
structure LogFam (S : LogSch) where
  total : LogSch
  π : total ⟶ S

namespace LogFam

variable {S T U : LogSch}

abbrev X (A : LogFam S) := A.total.X
abbrev log (A : LogFam S) := A.total.log
@[ext]
structure Map (A : LogFam S) (B : LogFam T) (u : S ⟶ T) where
  hom : A.total ⟶ B.total
  w : hom ≫ B.π = A.π ≫ u

variable {A A' : LogFam S} {B B' : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}

end LogFam

end OAI.NumberTheory.Transcendence
