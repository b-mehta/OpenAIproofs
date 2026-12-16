module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Line
public import OAI.NumberTheory.Transcendence.Geo.ModSh.TopMap

/-!
# Pullback of line bundles

The discontinuous framing model makes this strictly functorial.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open LineBundle Filter Topology

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)} {T : RingSh (TopSite Z)}
variable {f : C(X, Y)} {g : C(Y, Z)}
variable (φ : RingSh.Map (TopSite.map f) S R) (ψ : RingSh.Map (TopSite.map g) T S)
variable {x : X} {U : Set X} {L L' : LineBundle S}

namespace RingSh.Map

def lineAtlas (L : LineBundle S) : LineBundle.Atlas R where
  Frame x v := ∃ u : S.Rawˣ, L.RegAt (f x) u ∧ Units.map φ.rawMap.toMonoidHom u = v
  eventually := by
    rintro x _ ⟨u, hu, rfl⟩
    exact (f.continuous.continuousAt.eventually hu.eventually).mono fun _ h => ⟨u, h, rfl⟩
  cover x := by
    obtain ⟨u, hu⟩ := L.exists_frame (f x)
    exact ⟨_, u, hu, rfl⟩
  compat := by
    rintro x _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    have := φ.regAt (hu.frame_iff.mp hv)
    rw [← map_inv]
    rwa [map_mul] at this

theorem regAt_lineAtlas {s : S.Raw} (hs : L.RegAt (f x) s) :
    (φ.lineAtlas L).line.RegAt x (φ.rawMap s) := by
  obtain ⟨u, hu⟩ := L.exists_frame (f x)
  rw [((φ.lineAtlas L).regAt_line ⟨u, hu, rfl⟩).frame_iff, ← map_inv]
  have := φ.regAt (hu.frame_iff.mp hs)
  rwa [map_mul] at this

def lineMap : LineBundle S →* LineBundle R where
  toFun L := (φ.lineAtlas L).line
  map_one' := ext_frame fun x => ⟨1,
    by simpa only [map_one, Units.val_one] using φ.regAt_lineAtlas (LineBundle.regAt_one S (f x)),
    LineBundle.regAt_one R x⟩
  map_mul' L M := ext_frame fun x => by
    obtain ⟨u, hu⟩ := L.exists_frame (f x)
    obtain ⟨v, hv⟩ := M.exists_frame (f x)
    exact ⟨Units.map φ.rawMap.toMonoidHom (u * v),
      φ.regAt_lineAtlas (hu.mul hv),
      by rw [map_mul]; exact (φ.regAt_lineAtlas hu).mul (φ.regAt_lineAtlas hv)⟩

theorem regAt_lineMap {s : S.Raw} (hs : L.RegAt (f x) s) :
    (φ.lineMap L).RegAt x (φ.rawMap s) :=
  φ.regAt_lineAtlas hs

theorem reg_lineMap {s : S.Raw} (hs : L.Reg s) :
    (φ.lineMap L).Reg (φ.rawMap s) :=
  fun x => φ.regAt_lineMap (hs (f x))

@[simp]
theorem topComp_lineMap :
    (φ.topComp ψ).lineMap = φ.lineMap.comp ψ.lineMap := by
  apply MonoidHom.ext
  intro L
  exact ext_frame fun x =>
    let ⟨u, hu⟩ := L.exists_frame (g (f x))
    ⟨Units.map (φ.topComp ψ).rawMap.toMonoidHom u,
      (φ.topComp ψ).regAt_lineMap hu, φ.regAt_lineMap (ψ.regAt_lineMap hu)⟩

/-- Pullback comparison map. On stalks it is the ring map, so identifies
the target with base change of the source. -/
def mapLine (L : LineBundle S) :
    ModSh.Map φ L.toMod (φ.lineMap L).toMod where
  stalk x := {
    toFun := φ x
    map_add' := map_add _
    map_smul' := fun _ _ => map_mul (φ x) _ _ }
  good := Sheets.map_pull_iff.mpr fun _ _ hs => φ.regAt_lineMap hs

end RingSh.Map

end OAI.NumberTheory.Transcendence
