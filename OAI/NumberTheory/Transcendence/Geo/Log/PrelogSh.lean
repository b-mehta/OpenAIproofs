module

public import OAI.NumberTheory.Transcendence.Geo.Log.Prelog
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map

/-!
# Sheaf pre-log structures

All on concrete sites. `P : PrelogSh A` has `P.stalk p : Prelog (A p)`,
with sheets on the monoids `P.M`. `P.IsLog` is the usual log condition
(checked on stalks; we also prove on sections). Over any ringed geometry
`a : RingSh.Map f A B`, a morphism is `φ : P.Map Q a`; `φ.stalk p`
is the pre-log ring morphism and `φ.map p` the monoid morphism.
`φ.rawMap` works like `RingSh.Map.rawMap`, allowing commutative square statements
without base equality transports.

Use `def`, not abbrev, when defining a `PrelogSh` (compare `RingSh` advice).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

universe u v w

structure PrelogSh {X : Site.{u}} (A : RingSh.{u,v} X) where
  stalk (p : X.pt) : Prelog.{v,w} (A p)
  sheets : Sheets (fun p => (stalk p).M)
  hasMul : sheets.HasMul
  good : sheets.Map A.sheets (fun p => (stalk p).α)

attribute [instance] PrelogSh.hasMul

namespace PrelogSh

variable {X : Site} {Y : Site} {Z : Site}
variable {A : RingSh X} {B : RingSh Y} {C : RingSh Z}
variable {f : Geom Y X} {g : Geom Z Y}

variable (P : PrelogSh A)

abbrev M (p : X.pt) := (P.stalk p).M
abbrev α (p : X.pt) := (P.stalk p).α

def IsLog : Prop := ∀ p, (P.stalk p).IsLog

abbrev Fam := X.Fam P.M
abbrev Good {U : X.Obj} := P.sheets.Good (U := U)
abbrev Raw := ∀ p, P.M p

/-- `α` on discontinuous sections. -/
def raw : P.Raw →* A.Raw where
  toFun x p := P.α p (x p)
  map_one' := funext fun p => map_one (P.α p)
  map_mul' _ _ := funext fun p => map_mul (P.α p) _ _

def Injective : Prop := ∀ p, Function.Injective (P.α p)

/-- Morphism over a ringed geometry. -/
@[ext]
structure Map (Q : PrelogSh B) (a : RingSh.Map f A B) where
  stalk (p : Y.pt) : (P.stalk (f p)).Hom (Q.stalk p) (a p)
  good : (f.pullSheets P.sheets).Map Q.sheets (fun p => (stalk p).map)

variable {P}
variable {Q : PrelogSh B} {R : PrelogSh C}
variable {a : RingSh.Map f A B} {b : RingSh.Map g B C}

namespace Map

variable (ψ : Q.Map R b) (φ : P.Map Q a)

abbrev map (p : Y.pt) := (φ.stalk p).map

lemma comm (p : Y.pt) (m : P.M (f p)) :
    Q.α p (φ.map p m) = a p (P.α (f p) m) :=
  (φ.stalk p).comm m

def rawMap : P.Raw →* Q.Raw where
  toFun x p := φ.map p (x (f p))
  map_one' := funext fun p => map_one (φ.map p)
  map_mul' _ _ := funext fun p => map_mul (φ.map p) _ _

lemma rawMap_apply (x : P.Raw) (p : Y.pt) :
    φ.rawMap x p = φ.map p (x (f p)) := rfl

@[simp] lemma comm_raw (x : P.Raw) :
    Q.raw (φ.rawMap x) = a.rawMap (P.raw x) :=
  funext fun p => φ.comm p _

def stalk' (p : Y.pt) (q : X.pt) (e : f p = q) :
    (P.stalk q).Hom (Q.stalk p) (a.stalk' p q e) := by
  subst q
  exact φ.stalk p

lemma rawMap_apply' (x : P.Raw) (p : Y.pt) (q : X.pt) (e : f p = q) :
    φ.rawMap x p = (φ.stalk' p q e).map (x q) := by subst q; rfl

lemma stalk'_eq_of_rawMap {f' : Geom Y X} {a' : RingSh.Map f' A B}
    (φ' : P.Map Q a') (h : ∀ x, φ.rawMap x = φ'.rawMap x)
    (p : Y.pt) (q : X.pt) (e : f p = q) (e' : f' p = q) :
    (φ.stalk' p q e).map = (φ'.stalk' p q e').map := by
  classical
  ext m
  have H := congrFun (h (Function.update 1 q m)) p
  rwa [φ.rawMap_apply' _ _ _ e, φ'.rawMap_apply' _ _ _ e', Function.update_self] at H

lemma ext_raw {φ φ' : P.Map Q a} (h : ∀ x, φ.rawMap x = φ'.rawMap x) : φ = φ' :=
  Map.ext (funext fun p => Prelog.Hom.ext (φ.stalk'_eq_of_rawMap φ' h p _ rfl rfl))

def comp (ψ : Q.Map R b) (φ : P.Map Q a) : P.Map R (b.comp a) where
  stalk p := (ψ.stalk p).comp (φ.stalk (g p))
  good := φ.good.pull_trans ψ.good

def ofInj (a : RingSh.Map f A B) (i : ∀ p, P.M (f p) → Q.M p)
    (h : ∀ p m, Q.α p (i p m) = a p (P.α (f p) m)) (hinj : Q.Injective) :
    P.Map Q a where
  stalk p := Prelog.Hom.ofInj (i p) (h p) (hinj p)
  good := by
    intro _ _ hg
    exact Q.good.reflect hinj <|
      (a.good (f.pull_map P.good hg)).congr fun p _ => (h p _).symm

end Map

section Inj

variable (L : ∀ p, Prelog (A p))
variable (hi : ∀ p, Function.Injective (L p).α)

/-- Every element occurs in a section with regular α. -/
def HasSections : Prop :=
  ∀ (p : X.pt) (m : (L p).M), ∃ (U : X.Obj) (x : X.ptOver U p)
    (s : X.Fam (fun q => (L q).M) U), A.Good (fun q y => (L q).α (s q y)) ∧ s p x = m

variable (hs : HasSections L)

include hi hs in
@[implicit_reducible]
def ofInj : PrelogSh A where
  stalk := L
  sheets := {
    Good := fun s => A.Good (fun q y => (L q).α (s q y))
    res f _ h := A.sheets.res f h
    locality h := A.sheets.locality h
    exists_good m := hs _ m
    local_eq h h' _ x e := by
      obtain ⟨V, y, i, e, hh⟩ := A.sheets.local_eq h h' x (congrArg _ e)
      exact ⟨V, y, i, e, fun q z => hi q (hh q z)⟩ }
  hasMul := {
    one _ := A.good_one.congr fun p _ => (map_one (L p).α).symm
    mul _ _ _ h h' := (A.good_mul h h').congr fun p _ => (map_mul (L p).α _ _).symm }
  good _ _ h := h

end Inj

section Sub

variable (S : ∀ p, Submonoid (A p))

def IsOpenSub : Prop :=
  ∀ (p : X.pt) (a : A p), a ∈ S p → ∃ (U : X.Obj) (x : X.ptOver U p)
    (s : A.Fam U), A.Good s ∧ s p x = a ∧ ∀ q y, s q y ∈ S q

@[implicit_reducible]
def submonoid (h : IsOpenSub S) : PrelogSh A :=
  ofInj (fun p => Prelog.submonoid (S p)) (fun _ => Subtype.val_injective) fun p m => by
    obtain ⟨U, x, s, hs, hx, h⟩ := h p _ m.property
    exact ⟨U, x, fun q y => ⟨_, h q y⟩, hs, Subtype.ext hx⟩

lemma submonoid_injective (h) : (submonoid S h).Injective :=
  fun _ => Subtype.val_injective

lemma submonoid_isLog (h) (hu : ∀ p (u : (A p)ˣ), (u : A p) ∈ S p) :
    (submonoid S h).IsLog :=
  fun p => Prelog.submonoid_isLog (hu p)

end Sub

lemma hasSections_units (A : RingSh X) :
    HasSections (fun p => Prelog.units (A p)) := by
  intro p u
  change (A p)ˣ at u
  obtain ⟨U, x, s, hs, hx⟩ := A.sheets.exists_good (u : A p)
  obtain ⟨V, y, i, rfl, t, ht, hy⟩ := A.sheets.exists_good_over x (↑u⁻¹ : A p)
  obtain ⟨W, z, j, rfl, h⟩ := A.sheets.local_eq
    (A.good_mul (hs.res i) ht) A.good_one y
    (by change s _ _ * t p y = 1; rw [hx, hy, Units.mul_inv])
  exact ⟨W, z, fun q w => Units.mkOfMulEqOne _ _ (h q w),
    (hs.res i).res j, Units.ext hx⟩

/-- Units log structure. -/
@[implicit_reducible]
def units (A : RingSh X) : PrelogSh A :=
  ofInj (fun p => Prelog.units (A p)) (fun _ => Units.val_injective) (hasSections_units A)

lemma units_isLog (A : RingSh X) : (units A).IsLog :=
  fun p => Prelog.units_isLog (A p)

lemma units_injective (A : RingSh X) : (units A).Injective :=
  fun _ => Units.val_injective

def unitsMap (a : RingSh.Map f A B) : (units A).Map (units B) a :=
  Map.ofInj a (fun p => Units.map (a p)) (fun _ _ => rfl) (units_injective B)

namespace IsLog

variable (h : P.IsLog)

include h in
lemma good_of_units {U : X.Obj} {s : P.Fam U}
    (hs : A.Good (fun p x => P.α p (s p x)))
    (hu : ∀ p x, IsUnit (P.α p (s p x))) : P.Good s := by
  apply P.sheets.locality
  intro p x
  obtain ⟨V, y, i, rfl, t, ht, e⟩ := P.sheets.exists_good_over x (s p x)
  obtain ⟨W, z, j, rfl, he⟩ := A.sheets.local_eq (hs.res i) (P.good ht) y
    (congrArg _ e.symm)
  refine ⟨W, z, j ≫ i, X.map_comp .., (ht.res j).congr fun q w => ?_⟩
  rw [X.map_comp]
  exact ((h q).inj (hu q _) (he q w)).symm

lemma good_unit : (units A).sheets.Map P.sheets (fun p => (h p).unit) := by
  intro U s hs
  apply h.good_of_units
  · exact ((units A).good hs).congr fun p _ => ((h p).α_unit _).symm
  · exact fun p _ => (((h p).α_unit _).symm ▸ Units.isUnit _)

lemma raw_unique_of_units (hq : Q.IsLog) (hu : ∀ p m, IsUnit (P.α p m))
    {f' : Geom Y X} {a' : RingSh.Map f' A B}
    (φ : P.Map Q a) (φ' : P.Map Q a') (he : ∀ s, a.rawMap s = a'.rawMap s)
    (m : P.Raw) : φ.rawMap m = φ'.rawMap m := by
  funext p
  apply (hq p).inj
  · rw [Map.rawMap_apply, Map.comm]; exact (hu _ _).map _
  · change Q.raw _ p = Q.raw _ p
    rw [Map.comm_raw, Map.comm_raw, he]

lemma unique_units (hq : Q.IsLog) (φ φ' : (units A).Map Q a) : φ = φ' :=
  Map.ext_raw (hq.raw_unique_of_units (fun _ _ => Units.isUnit _) φ φ' (fun _ => rfl))

end IsLog

def fromUnits (hq : Q.IsLog) (a : RingSh.Map f A B) : (units A).Map Q a where
  stalk p := Prelog.unitsHom (hq p) (a p)
  good := hq.good_unit.comp (unitsMap a).good

end PrelogSh

/-- A sheaf of pre-log rings, bundled. -/
structure PLRingSh (X : Site.{u}) where
  A : RingSh.{u,v} X
  log : PrelogSh.{u,v,w} A

variable {X : Site} {Y : Site} {Z : Site}
variable {f : Geom Y X} {g : Geom Z Y}

abbrev PrelogSh.bundle {A : RingSh X} (P : PrelogSh A) : PLRingSh X := ⟨A, P⟩

namespace PLRingSh

variable (P : PLRingSh X)

abbrev stalk (p : X.pt) : PLRing := (P.log.stalk p).bundle

abbrev raw : PLRing where
  A := P.A.Raw
  log := { M := P.log.Raw, α := P.log.raw }

structure Map (Q : PLRingSh Y) (f : Geom Y X) where
  ring : RingSh.Map f P.A Q.A
  log : P.log.Map Q.log ring

namespace Map

variable {P}
variable {Q : PLRingSh Y} {R : PLRingSh Z}

abbrev stalk (φ : P.Map Q f) (p : Y.pt) : (P.stalk (f p)).Hom (Q.stalk p) :=
  (φ.log.stalk p).bundle

abbrev raw (φ : P.Map Q f) : P.raw.Hom Q.raw :=
  ⟨φ.ring.rawMap, φ.log.rawMap, φ.log.comm_raw⟩

@[ext] lemma ext {φ φ' : P.Map Q f} (h : φ.raw = φ'.raw) : φ = φ' := by
  rcases φ with ⟨a, u⟩
  rcases φ' with ⟨b, v⟩
  obtain rfl : a = b := RingSh.Map.ext_raw (DFunLike.congr_fun (congrArg PLRing.Hom.ring h))
  obtain rfl : u = v := PrelogSh.Map.ext_raw (DFunLike.congr_fun (congrArg PLRing.Hom.map h))
  rfl

def comp (ψ : Q.Map R g) (φ : P.Map Q f) : P.Map R (f.comp g) := ⟨_, ψ.log.comp φ.log⟩

end Map

end PLRingSh

variable {A : RingSh X} {B : RingSh Y} {P : PrelogSh A} {Q : PrelogSh B}

abbrev PrelogSh.Map.bundle {a : RingSh.Map f A B} (φ : P.Map Q a) :
    P.bundle.Map Q.bundle f := ⟨a, φ⟩

end OAI.NumberTheory.Transcendence
