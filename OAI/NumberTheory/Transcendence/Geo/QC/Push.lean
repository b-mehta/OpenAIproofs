module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Push
public import OAI.NumberTheory.Transcendence.Geo.ModSh.BC
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import OAI.NumberTheory.Transcendence.Geo.QC.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import OAI.NumberTheory.Transcendence.Geo.Point.Local

/-!
# Pushforward, pullback and coherence

* Preservation wrappers for pullbacks (`Map.IsBC.qc`, etc.).
* Scheme pushforward preserves quasi-coherence for qcqs morphisms;
  coherence for finite morphisms.
* Commuting pullback with pushforward along a closed embedding (a
  pointwise base-change criterion).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

namespace ModSh
namespace Map

section pull
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {φ : RingSh.Map (TopSite.map f) S R}
variable {u : Map φ N M}

lemma isPullOn (u : Map φ N M) {W : Set X}
    (hu : ∀ x ∈ W, OAI.NumberTheory.Transcendence.IsBC (φ x) (u x)) :
    N.IsPullOn M W f (fun x => φ x) (fun x => u x) where
  continuousAt _ _ := f.continuous.continuousAt
  map_zero _ := map_zero _
  regAt_ring _ _ hs := φ.regAt hs
  regAt _ _ hs := u.regAt hs
  bc x hx := ⟨φ x, rfl, hu x hx⟩

namespace IsBC

lemma isPullOn (h : u.IsBC) :
    N.IsPullOn M Set.univ f (fun x => φ x) (fun x => u x) :=
  u.isPullOn fun _ _ => h _

end IsBC

end pull

end Map

end ModSh

end OAI.NumberTheory.Transcendence
