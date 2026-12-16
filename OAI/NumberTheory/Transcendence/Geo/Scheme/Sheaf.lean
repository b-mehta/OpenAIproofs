module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Stalk

/-!
# The ringed space of a scheme

* `X.𝒪` : the structure sheaf as a `RingSh`. Thus a sheaf of modules
  on `X` can be presented by `ModSh X.𝒪`.
* `f.map𝒪` : the induced morphism of ringed spaces
* `X.secEquiv` : recovers Mathlib sections via `X.𝒪.Sec`,
  compatibly with restrictions and maps
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{0})

def germData : RingSh.GermData X.Os where
  RegAt := X.RegAt
  congr := RegAt.congr
  eventually := RegAt.eventually
  exists_regAt := X.exists_regAt
  local_eq := RegAt.eventuallyEq
  zero := X.regAt_zero _
  one := X.regAt_one _
  add := RegAt.add
  neg := RegAt.neg
  mul := RegAt.mul

/-- The structure sheaf. -/
@[implicit_reducible]
def 𝒪 : RingSh (TopSite X) :=
  X.germData.ringSh

instance (M : ModSh X.𝒪) (x : X) : Module (X.Os x) (M x) := M.instModule x


lemma regAt_𝒪 {x : X} {s : X.Raw} : X.𝒪.RegAt x s ↔ X.RegAt x s :=
  X.germData.regAt_ringSh

lemma regOn_𝒪 {W : Set X} {s : X.Raw} : X.𝒪.RegOn W s ↔ X.RegOn W s :=
  ⟨fun h _ hx ↦ X.regAt_𝒪.mp (h hx), fun h _ hx ↦ X.regAt_𝒪.mpr (h _ hx)⟩

variable {X}

lemma RegAt.to𝒪 {x : X} {s : X.Raw} (h : X.RegAt x s) : X.𝒪.RegAt x s :=
  X.regAt_𝒪.mpr h

lemma RegOn.to𝒪 {W : Set X} {s : X.Raw} (h : X.RegOn W s) : X.𝒪.RegOn W s :=
  X.regOn_𝒪.mpr h

lemma RegAt.smul {M : ModSh X.𝒪} {x : X} {s : X.Raw} {t : M.Raw}
    (h : X.RegAt x s) (ht : M.RegAt x t) :
    M.RegAt x (s • t) := h.to𝒪.smul ht

variable {Y Z : Scheme.{0}}

namespace Hom

variable (f : X ⟶ Y)

/-- Underlying continuous map. -/
abbrev cts : C(X, Y) := f.base.hom

/-- The induced map of structure sheaves. -/
@[implicit_reducible]
def map𝒪 : RingSh.Map (TopSite.map f.cts) Y.𝒪 X.𝒪 where
  stalk := f.mapOs
  good := Sheets.map_pull_iff.mpr fun x _ hs ↦
    X.regAt_𝒪.mpr ((Y.regAt_𝒪.mp hs).map f x)

lemma map𝒪_comp (g : Y ⟶ Z) :
    (f ≫ g).map𝒪 = f.map𝒪.topComp g.map𝒪 :=
  RingSh.Map.ext (funext (f.comp_mapOs g))

end Hom

variable (X)

/-- A regular function viewed as a section. -/
def toSec (U : X.Opens) (s : Γ(X, U)) : X.𝒪.Sec U :=
  X.𝒪.sheets.mkSec (fun x hx ↦ X.germOs U x hx.down s) <|
    (X.regOn_rawOf U s).to𝒪.good.congr fun _ hx ↦ X.rawOf_apply s hx.down

/-- View a section as a regular function. -/
def fromSec (U : X.Opens) (s : X.𝒪.Sec U) : Γ(X, U) :=
  (X.regOn_𝒪.mp s.regOn_extend).sectionOf

@[simp] lemma germOs_fromSec (U : X.Opens) (s : X.𝒪.Sec U) (x : X) (hx : x ∈ U) :
    X.germOs U x hx (X.fromSec U s) = s x ⟨hx⟩ :=
  ((X.regOn_𝒪.mp s.regOn_extend).germOs_sectionOf x hx).trans (s.extend_of_mem hx)

/-- Ring identification on sections. -/
def secEquiv (U : X.Opens) : Γ(X, U) ≃+* X.𝒪.Sec U where
  toFun := X.toSec U
  invFun := X.fromSec U
  left_inv s := X.germOs_ext fun x hx ↦ X.germOs_fromSec U _ x hx
  right_inv s := by ext x hx; exact X.germOs_fromSec U s x hx.down
  map_add' _ _ := by ext x hx; exact map_add (X.germOs U x hx.down) _ _
  map_mul' _ _ := by ext x hx; exact map_mul (X.germOs U x hx.down) _ _

lemma secEquiv_res {U V : X.Opens} (i : V ⟶ U) (s : Γ(X, U)) :
    X.secEquiv V (X.presheaf.map i.op s) = (X.secEquiv U s).res i := by
  ext x hx
  exact X.germOs_res i x hx.down s

variable {X}

lemma Hom.secEquiv_app (f : X ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) :
    X.secEquiv (f ⁻¹ᵁ U) (f.app U s) = f.map𝒪.app U (Y.secEquiv U s) := by
  ext x hx
  exact (f.mapOs_germOs U x hx.down s).symm

end AlgebraicGeometry.Scheme
