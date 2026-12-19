module

public import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
public import OAI.NumberTheory.Transcendence.Curves.Cover.Analytic
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.UnitInterval
public import OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.FiveLemma

/-!
# Topology of smooth affine curves

Using shrinking and a slit partition, decompose complex points into a union of
two opens, each (like the intersection) a finite disjoint union of contractible
opens. Apply bipartite path calculation and Mayer–Vietoris for Betti cohomology.
-/

@[expose] public section
noncomputable section

open Set Function Topology

namespace OAI.NumberTheory.Transcendence.Curves
open Bipartite

theorem FreeCover.assemblyStep : FreeCover where
  basis_card {k} _ {L} A ι _ := by
    have m x := (A.proj ι x).property
    have op := (L.poles ι).finite_toSet.isClosed.isOpen_compl
    refine rank_cover (f:=A.z) _ ((A.isLocalHomeomorph_z ι).continuous) m
      (.of_isCoveringMap_subtype op m (A.isCoveringMap ι))
      (fun z _ => A.finite_fiber ι z) _ ?_
    intro z hz
    change Nat.card (A.Fiber ι z) = _
    rw [Nat.card_eq_fintype_card]
    exact A.card_fiber (mt (L.mem_poles ..).mpr hz)

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

theorem Projection.covering_over (P : Projection k A) (σ : k →+* ℂ) :
    IsCoveringMapOn (P.z (ι:=σ)) (U (P.L.poles σ)) := by
  let e := (Sol.isOpenEmbedding_restrict_away P.B P.s).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (P.range_restrict σ))
  have op : IsOpen (U (P.L.poles σ)) := (P.L.poles σ).finite_toSet.isClosed.isOpen_compl
  refine .of_isCoveringMap_restrictPreimage _ op (op.preimage (P.isProperMap σ).continuous)
    ((IsCoveringMap.comp_homeomorph_iff e).mp ?_)
  convert P.B.isCoveringMap σ using 1
  funext y
  exact Subtype.ext (P.z_restrict y)

open Analytic in
theorem Bipartite.smooth_split [SmoothCurve k A] [CurveTopo] [Shrinking] (σ : k →+* ℂ) :
    ∃ (U V : Set (Sol σ A)) (L R E : Type), Finite L ∧ Finite R ∧ Finite E ∧
      Nonempty (Split U V L R E) := by
  have : CManifold (Sol σ A) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨e, he⟩ := CurveTopo.chart x
    exact ⟨_, (e.hasDim_iff he).mp (hasDim_cdim _)⟩
  have := CManifold.slc (Sol σ A)
  have := σ.charZero
  obtain ⟨P, -⟩ := Shrinking.projection k A ∅
  have pr := P.isProperMap σ
  exact split_ramified (P.L.poles σ) pr.continuous pr.isClosedMap P.finite_fiber (P.covering_over σ)

theorem FreeCurve.assemblyStep [CurveTopo] [Shrinking] : FreeCurve where
  exists_basis A _ _ _ _ σ _ := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨D⟩⟩ := smooth_split (A:=A) σ
    obtain ⟨α, h, b, -⟩ := D.rank
    exact ⟨α, h, b⟩

end OAI.NumberTheory.Transcendence.Curves
