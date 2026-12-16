module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Top
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Map

/-!
# Maps of modules on spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
  {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {g : C(Y, Z)}
  {φ : RingSh.Map (TopSite.map f) S R}
variable {U : Opens X} {V : Opens Y} {x : X} {W : Set X}

def TopSite.secLE (h : U ≤ Opens.comap f V) : ((map f).over V).Sec U :=
  Sheets.mkSec _ (fun _ hx ↦ ⟨h hx.down⟩) trivial

namespace RingSh.Map

variable (φ)

lemma regAt {s : S.Raw} (h : S.RegAt (f x) s) : R.RegAt x (φ.rawMap s) :=
  φ.good.regAt (h.pull f)

/-- Restriction to any pair of opens. -/
def appLE (h : U ≤ Opens.comap f V) : S.Sec V →+* R.Sec U :=
  φ.sec (TopSite.secLE h)

def app (V : Opens Y) : S.Sec V →+* R.Sec (Opens.comap f V) :=
  φ.appLE le_rfl

/-- Composition, strictly over the composite continuous map. -/
def topComp (ψ : Map (TopSite.map g) T S) : Map (TopSite.map (g.comp f)) T R where
  stalk x := (φ x).comp (ψ (f x))
  good := Sheets.map_pull_iff.mpr fun _ _ h ↦ φ.regAt (ψ.regAt h)

end RingSh.Map

namespace ModSh.Map

variable (u : Map φ N M)

lemma regAt {s : N.Raw} (h : N.RegAt (f x) s) : M.RegAt x (u.rawMap s) :=
  u.good.regAt (h.pull f)

end ModSh.Map

namespace RingSh

abbrev onSet (R : RingSh (TopSite X)) (W : Set X) : RingSh (TopSite W) :=
  (TopSite.subtype W).pullRing R

end RingSh

namespace ModSh

abbrev onSet (M : ModSh R) (W : Set X) : ModSh (R.onSet W) :=
  (TopSite.subtype W).pullMod M

variable {P : ModSh R}

def HomRegOn.onSet {u : ∀ x, M x →ₗ[R x] P x} (h : M.HomRegOn P W u) :
    (M.onSet W).Hom (P.onSet W) where
  stalk x := u x
  good := Sheets.map_pull_iff.mpr fun x s hs ↦
    Sheets.RegAt.pull (b := P.sheets) (x := x) (TopSite.val W)
      (s := fun y ↦ u y (s y)) (h x.property hs)

lemma homRegOn_iff_map {u : ∀ x, M x →ₗ[R x] P x} (ho : IsOpen W) :
    M.HomRegOn P W u ↔
      (M.onSet W).sheets.Map (P.onSet W).sheets (fun x ↦ u x) := by
  refine ⟨fun h ↦ h.onSet.good, ?_⟩
  intro h x hx s hs
  apply Sheets.regAt_of_pull (TopSite.val W) ⟨x,hx⟩
    (ho.isOpenMap_subtype_val.nhds_le _)
  let w : W := ⟨x, hx⟩
  have hs' : M.sheets.RegAt ((TopSite.val W) w) s := hs
  have hp := Sheets.RegAt.pull (TopSite.val W) (x := w) hs'
  exact h.regAt hp

lemma Hom.exists_extend (v : (M.onSet W).Hom (P.onSet W)) (ho : IsOpen W) :
    ∃ u : ∀ x, M x →ₗ[R x] P x, M.HomRegOn P W u ∧
      ∀ (x : W) t, u x t = v x t := by
  classical
  let u (x : X) : M x →ₗ[R x] P x :=
    if h : x ∈ W then v ⟨x,h⟩ else 0
  have e : ∀ (x : W) t, u x t = v x t := by
    rintro ⟨x,h⟩ t
    simp only [u, dite_eq_left h]
  exact ⟨u, (homRegOn_iff_map ho).mpr fun _ _ hs ↦
    (v.good hs).congr (fun _ _ ↦ (e _ _).symm), e⟩

end ModSh

end OAI.NumberTheory.Transcendence
