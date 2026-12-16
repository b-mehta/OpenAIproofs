module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Multi
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Generates
public import OAI.NumberTheory.Transcendence.Geo.Wedge.Basic

/-!
# Exterior powers of sheaf modules

`M.exterior n` with stalks the exterior powers (`Wedge`); universal
alternating map `M.wedgeSh n`. Also the functor on Homs and ordinary or
relative Maps, and exterior multiplication `M.wedgeMul`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.ModSh

open Site (G)
open Wedge (wedge)

variable {X : Site} {R : RingSh X}

section

variable (M : ModSh R) (n : ℕ)

namespace Exterior

def delta (p : X.pt) :
    Wedge (R p) n (M p) →ₛₗ[R.coact p] G (fun q ↦ Wedge (R q) n (M q)) p :=
  Wedge.liftComp (M.coact p) (G.mapAlt (fun q ↦ wedge (R q) n))

lemma delta_wedge (p : X.pt) (v : Fin n → M p) :
    delta M n p (wedge (R p) n v) =
      G.map (fun q ↦ wedge (R q) n) ((pi (fun _ : Fin n ↦ M)).coact p v) := by
  rw [delta, Wedge.liftComp_wedge, coact_pi]
  rfl

lemma coaction : G.IsCoaction (fun p ↦ delta M n p) :=
  isCoaction_of_map_span (delta M n) (pi (fun _ : Fin n ↦ M)).sheets
    (fun p ↦ wedge (R p) n) (delta_wedge M n) (fun _ ↦ Wedge.wedge_span ..)

end Exterior

abbrev exterior : ModSh R :=
  ofCoact _ (Exterior.coaction M n)

def wedgeSh : M.Alt (M.exterior n) (Fin n) where
  stalk p := wedge (R p) n
  good := (Sheets.map_iff_coact ..).mpr fun p v ↦ by
    change (M.exterior n).coact p _ = _
    unfold exterior
    rw [coact_ofCoact]
    exact Exterior.delta_wedge M n p v

lemma generates_wedge :
    Generates (M.exterior n) (pi (fun _ : Fin n ↦ M)).sheets (fun p ↦ wedge (R p) n) :=
  ⟨(M.wedgeSh n).good, fun _ ↦ Wedge.wedge_span ..⟩

end

variable {M : ModSh R} {N : ModSh R} {n : ℕ}

def Alt.lift (f : M.Alt N (Fin n)) : (M.exterior n).Hom N where
  stalk p := Wedge.lift (f p)
  good := ((M.generates_wedge n).map_iff N _).mpr (by
    simp only [Wedge.lift_wedge]
    exact f.good)

lemma Alt.lift_wedge (f : M.Alt N (Fin n)) (p : X.pt) (v : Fin n → M p) :
    f.lift p (wedge (R p) n v) = f p v :=
  Wedge.lift_wedge ..

lemma Hom.exterior_ext {f g : (M.exterior n).Hom N}
    (h : ∀ p v, f p (wedge (R p) n v) = g p (wedge (R p) n v)) :
    f = g :=
  Hom.ext (funext fun p ↦ Wedge.ext (h p))

@[simp] lemma Alt.postcomp_lift (f : M.Alt N (Fin n)) :
    (M.wedgeSh n).postcomp f.lift = f := by
  ext p v
  exact f.lift_wedge p v

@[simp] lemma Alt.lift_postcomp (f : (M.exterior n).Hom N) :
    ((M.wedgeSh n).postcomp f).lift = f :=
  Hom.exterior_ext fun _ _ ↦ Alt.lift_wedge ..

def Hom.exterior (f : M.Hom N) (n : ℕ) : (M.exterior n).Hom (N.exterior n) where
  stalk p := Wedge.map n (f p)
  good := ((M.generates_wedge n).map_iff _ _).mpr (by
    simp only [Wedge.map_wedge]
    exact ((N.wedgeSh n).precomp f).good)

section

variable (M) {a b : ℕ}

def exteriorZero : (M.exterior 0).Equiv R.self where
  stalk p := Wedge.zeroEquiv (R p) (M p)
  good := ((M.generates_wedge 0).map_iff R.self
    (fun p ↦ (Wedge.zeroEquiv (R p) (M p)).toLinearMap)).mpr (by
      simp only [LinearEquiv.coe_coe, Wedge.zeroEquiv_wedge]
      exact fun _ _ _ ↦ R.good_one)

def wedgeMul (h : a + b = n) : (M.exterior a).Pairing (M.exterior b) (M.exterior n) where
  stalk p := Wedge.mul h
  good := ((M.generates_wedge a).map₂_iff (M.generates_wedge b) _ _).mpr (by
    simp only [Wedge.mul_wedge]
    intro U v w hv hw
    apply (M.wedgeSh n).good
    intro i
    simp only [Function.comp_apply]
    cases Fin.cast h.symm i using Fin.addCases with
    | left j => simpa using hv j
    | right j => simpa using hw j)

end

namespace Map

variable {Y : Site} {S : RingSh Y} {A : ModSh S} {f : Geom X Y} {φ : RingSh.Map f S R}

lemma exterior_map_iff (u : ∀ p, Wedge (S (f p)) n (A (f p)) →ₛₗ[φ p] M p) :
    (f.pullSheets (A.exterior n).sheets).Map M.sheets (fun p ↦ u p) ↔
      (ModSh.pi (fun _ : Fin n ↦ f.pullMod A)).sheets.Map M.sheets
        (fun p v ↦ u p (wedge (S (f p)) n v)) := by
  rw [(A.generates_wedge n).map_pull_iff M φ u, sheets_pi, Geom.pull_pi]
  exact Iff.rfl

def exterior (u : Map φ A M) (n : ℕ) : Map φ (A.exterior n) (M.exterior n) where
  stalk p := Wedge.mapₛₗ n (u p)
  good := (exterior_map_iff _).mpr (by
    simp only [Wedge.mapₛₗ_wedge]
    exact fun _ _ h ↦ (M.wedgeSh n).good (fun i ↦ u.good (h i)))

end Map
end OAI.NumberTheory.Transcendence.ModSh
