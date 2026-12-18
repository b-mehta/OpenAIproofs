module

public import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingDefs
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.RingTheory.LocalRing.Module
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent
import OAI.NumberTheory.Transcendence.Geo.Smooth.TangentDefs
public import OAI.NumberTheory.Transcendence.Geo.QC.Defs
import OAI.NumberTheory.Transcendence.Geo.QC.Finite

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Log.StrictBasis

/-! # Bases of relative differentials from coordinates -/

public section
noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Diff Module

namespace RingHom.FormalChart

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
variable {f : A →+* B} {ι : Type*} {z : ι → B}

/-- Basis for ordinary relative differentials. -/
def ordBasis (h : f.FormalChart z) (φ : P.Hom Q f) : Basis ι B (rel φ).ordinary.Omega :=
  letI := f.toAlgebra
  ((show (algebraMap A B).FormalChart z from h).basis).map (ordEquiv (A := A) φ)

/-- Basis for strict relative differentials. -/
def relBasis (h : f.FormalChart z) {φ : P.Hom Q f} (s : φ.IsStrict) :
    Basis ι B (rel φ).Omega :=
  letI := f.toAlgebra
  ((show (algebraMap A B).FormalChart z from h).basis).map (relEquiv (A := A) s)

lemma relBasis_apply (h : f.FormalChart z) {φ : P.Hom Q f} (s : φ.IsStrict) (i) :
    h.relBasis s i = (rel φ).dx (z i) := by
  let := f.toAlgebra
  unfold relBasis
  rw [Basis.map_apply, basis_apply, relEquiv_D]

end RingHom.FormalChart
end
end

end

section
-- merged from OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth

/-! # Relative differentials of a strict smooth morphism

Stalkwise coordinate bases, rank bounds, and spanning by global
differentials on affines.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace LogFam

open Module

variable {S : LogSch} (A : LogFam S) {x : A.X}

/-- A coordinate basis for the strict relative differentials. -/
def strictBasis (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.Os x}
    (c : A.π.hom.Chart x z) : Basis ι (A.X.Os x) (A.diff.stalk x).Omega :=
  c.formal.relBasis s

lemma strictBasis_apply (s : (A.π.log.stalk x).IsStrict) {ι : Type*} {z : ι → A.X.Os x}
    (c : A.π.hom.Chart x z) (i) :
    A.strictBasis s c i = (A.diff.stalk x).dx (z i) :=
  c.formal.relBasis_apply s i

end LogFam
end OAI.NumberTheory.Transcendence
end
end

end

/-! # The bundle of relative differentials for a strict smooth morphism -/

public section

namespace OAI.NumberTheory.Transcendence.LogFam

open AlgebraicGeometry CategoryTheory Topology Filter

variable {S : LogSch} (A : LogFam S)

lemma freeAt_of_strict {x : A.X}
    (h : ∀ᶠ y in 𝓝 x, (A.π.log.stalk y).IsStrict)
    (sm : A.π.hom.SmoothAt x) :
    A.diff.omega.FreeAt x (Fin (A.π.hom.rdim x)) := by
  obtain ⟨z,r,c⟩ := sm.exists_chart_raw
  refine ModSh.freeAt_iff_basis.mpr
    ⟨fun i y => (A.diff.stalk y).dx (z i y), ?_, ?_⟩
  · intro i
    exact A.diff.map_dx.regAt (A.X.regAt_𝒪.mpr (r i))
  · filter_upwards [c.eventually z r, h] with y c h
    exact ⟨A.strictBasis h c, A.strictBasis_apply h c⟩

end OAI.NumberTheory.Transcendence.LogFam
