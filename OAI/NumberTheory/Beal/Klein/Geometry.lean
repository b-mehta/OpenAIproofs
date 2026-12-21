module
public import OAI.NumberTheory.Beal.Klein.Theory
import OAI.NumberTheory.Beal.Klein.GeometryLift
import OAI.NumberTheory.Beal.Klein.GeometrySaturation
import OAI.NumberTheory.Beal.Klein.RealGeometry
public import OAI.NumberTheory.Beal.Klein.Definitions
import OAI.NumberTheory.Beal.Klein.Lattice

/-!
## Lattice and geometry for the Klein argument

Part of the finite exclusion of (3,4,7).

* `RealGeometry` finds short vectors using only oriented basis changes.
* `GeometryChart`, `GeometryLift` implement the IVT construction.
* `GeometrySaturation` controls physical coordinates at valuations of ℝ.
  We use an explicit Bézout identity in the chart, uniformly at all primes including 7
  by rescaling by a cube root of 7.
* `GeometrySaturation` also gives the canonical lattice lemma.
  Gamma is the 1/108-scaled lattice intersected with local physical lattices at 2 and 3
  (`Geo.gamma_iff`).
* `GeometrySaturation` gives consequences of the mod-p saturation test.
-/

namespace OAI.NumberTheory.Beal.Klein

public theorem geometryTheory [PhysicalTheory] : GeometryTheory where
  lift := Geo.lift
  short L h := by
    obtain ⟨U, hU, h1, h2⟩ := hermite L (by rw [Mat.det_of_vol h, delta_sq])
    exact ⟨U, hU, h1, fun hx => h2 (hx.trans (PhysicalTheory.upper _).1)⟩
  good := Geo.good
  obstruction := Geo.obstruction
  coords := Geo.coords

end OAI.NumberTheory.Beal.Klein
