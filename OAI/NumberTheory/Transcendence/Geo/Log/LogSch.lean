module

public import OAI.NumberTheory.Transcendence.Geo.Log.AssocSh
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf

/-!
# Log schemes

`LogSch` bundles a small scheme with a Zariski log structure, no further
hypotheses. We give the category, log pullback (`LogSch.pull`) and its
cartesian property, as well as trivial and divisorial examples.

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
lemma raw_regAt {x : X} {m : P.Raw} (h : P.RegAt x m) : A.RegAt x (P.raw m) :=
  P.good.regAt h

lemma Map.regAt (φ : P.Map Q a) {y : Y} {m : P.Raw} (h : P.RegAt (f y) m) :
    Q.RegAt y (φ.rawMap m) :=
  φ.good.regAt (h.pull f)

lemma exists_regAt (P : PrelogSh A) {x : X} (m : P.M x) :
    ∃ s, P.RegAt x s ∧ s x = m :=
  P.sheets.exists_regAt m

lemma isOpenSub_of_eventually {S : ∀ x, Submonoid (A x)}
    (h : ∀ x s, A.RegAt x s → s x ∈ S x → ∀ᶠ y in 𝓝 x, s y ∈ S y) :
    IsOpenSub S := by
  intro x a ha
  obtain ⟨s, hs, rfl⟩ := A.sheets.exists_regAt a
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (hs.eventually.and (h x s hs ha))
  let V : TopologicalSpace.Opens X := ⟨U, ho⟩
  have hreg : A.RegOn V s := fun _ hy => (hu hy).1
  exact ⟨V, ⟨hx⟩, _, hreg.good, rfl, fun _ hy => (hu hy.down).2⟩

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

def toUnits (S : LogSch) (f : S.X ⟶ X) : S ⟶ units X :=
  ⟨f, PrelogSh.fromUnits S.isLog _⟩

lemma toUnits_ext {f g : S ⟶ units X} (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨f, φ⟩; rcases g with ⟨g, ψ⟩
  cases h
  cases S.isLog.unique_units φ ψ
  rfl

/-- Triviality at a point. -/
def TrivialAt (S : LogSch) (x : S.X) : Prop := ∀ m, IsUnit (S.α x m)

lemma trivialAt_units (X : Scheme.{0}) (x : X) : (units X).TrivialAt x :=
  fun _ => Units.isUnit _

section Divisorial

variable (X)

/-- The divisorial submonoid: germs invertible over a prescribed set. -/
def divisorialSub (U : Set X) (x : X) : Submonoid (X.Os x) where
  carrier := {a | ∃ s, X.RegAt x s ∧ s x = a ∧ ∀ᶠ y in 𝓝 x, y ∈ U → IsUnit (s y)}
  one_mem' := ⟨1, X.regAt_one x, rfl, Eventually.of_forall fun _ _ => isUnit_one⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl, es⟩ ⟨t, ht, rfl, et⟩
    refine ⟨s * t, hs.mul ht, rfl, ?_⟩
    filter_upwards [es, et] with _ h h' hy using (h hy).mul (h' hy)

lemma mem_divisorialSub (U : Set X) {x : X} {s : X.Raw} (hs : X.RegAt x s) :
    s x ∈ divisorialSub X U x ↔ ∀ᶠ y in 𝓝 x, y ∈ U → IsUnit (s y) := by
  refine ⟨?_, fun h => ⟨s, hs, rfl, h⟩⟩
  rintro ⟨t, ht, e, h⟩
  filter_upwards [ht.eventuallyEq hs e, h] with y ey hy
  rwa [← ey]

lemma mem_divisorialSub_of_isUnit (U : Set X) {x : X} {a : X.Os x} (ha : IsUnit a) :
    a ∈ divisorialSub X U x := by
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact ⟨s, hs, rfl, (hs.eventually_isUnit ha).mono fun _ h _ => h⟩

lemma divisorialSub_open (U : Set X) :
    PrelogSh.IsOpenSub (A := X.𝒪) (divisorialSub X U) := by
  refine PrelogSh.isOpenSub_of_eventually fun x s hs h => ?_
  have hs' := X.regAt_𝒪.mp hs
  have hu := (mem_divisorialSub X U hs').mp h
  filter_upwards [hs'.eventually, hu.eventually_nhds] with y hy h
  exact ⟨s, hy, rfl, h⟩

/-- Log structure of functions invertible over `U`. -/
@[implicit_reducible]
def divisorial (U : Set X) : LogSch where
  X := X
  log := .submonoid _ (divisorialSub_open X U)
  isLog := PrelogSh.submonoid_isLog _ _
    (fun _ u => mem_divisorialSub_of_isUnit X U u.isUnit)

lemma divisorial_injective (U : Set X) : (divisorial X U).log.Injective :=
  PrelogSh.submonoid_injective _ (divisorialSub_open X U)

lemma trivialAt_divisorial {U : Set X} {x : X} (hx : x ∈ U) :
    (divisorial X U).TrivialAt x := by
  rintro ⟨a, s, hs, rfl, h⟩
  exact h.self_of_nhds hx

variable {X} {U : Set X} {V : Set Y} {W : Set Z}

/-- A scheme map sending `U` into the trivial locus lifts (uniquely) to a
morphism from the divisorial log structure. -/
def fromDivisorial (T : LogSch) (f : X ⟶ T.X)
    (h : ∀ x ∈ U, T.TrivialAt (f x)) : divisorial X U ⟶ T where
  hom := f
  log := PrelogSh.Map.ofInj _ (fun x m => ⟨f.mapOs x (T.α (f x) m), by
      obtain ⟨s, hs, rfl⟩ := T.log.exists_regAt m
      refine ⟨f.rawMap (T.log.raw s),
        (T.X.regAt_𝒪.mp (PrelogSh.raw_regAt hs)).map f x, rfl, ?_⟩
      exact Eventually.of_forall fun y hy => (h y hy (s (f y))).map (f.mapOs y)⟩)
    (fun _ _ => rfl) (divisorial_injective X U)

def divisorialMap (f : X ⟶ Y) (h : Set.MapsTo f U V) :
    divisorial X U ⟶ divisorial Y V :=
  fromDivisorial _ f (fun _ hx => trivialAt_divisorial Y (h hx))

end Divisorial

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

attribute [reassoc] Map.w

def Map.comp (g : B.Map C v) (f : A.Map B u) : A.Map C (u ≫ v) :=
  ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.w, f.w_assoc]⟩

def Map.castBase (f : A.Map B u) {u' : S ⟶ T} (e : u = u') : A.Map B u' :=
  ⟨f.hom, e ▸ f.w⟩

instance : LargeCategory (LogFam S) where
  Hom A B := A.Map B (𝟙 _)
  id _ := ⟨𝟙 _, by simp⟩
  comp f g := (g.comp f).castBase (Category.id_comp _)
  id_comp _ := Map.ext (Category.id_comp _)
  comp_id _ := Map.ext (Category.comp_id _)
  assoc _ _ _ := Map.ext (Category.assoc ..)

section Diagram

variable {J I : Type*} [Category* J] [Category* I]

/-- Natural family morphism over a map of bases. -/
@[ext]
structure DMap (F : J ⥤ LogFam S) (G : J ⥤ LogFam T) (u : S ⟶ T) where
  app (i : J) : (F.obj i).Map (G.obj i) u
  naturality {i j : J} (a : i ⟶ j) :
    (F.map a).hom ≫ (app j).hom = (app i).hom ≫ (G.map a).hom

attribute [reassoc] DMap.naturality

end Diagram

end LogFam

end OAI.NumberTheory.Transcendence
