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
