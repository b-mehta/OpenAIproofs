module

public import OAI.NumberTheory.Transcendence.Geo.QC.AffineModel
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.Proj.Extension
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Quasi-coherence on affine opens

* `IsAffineOpen.affineData`: the homeomorphism to Spec of
  our concrete section ring and localization property.
* `ModSh.extends_of_qcAt`: clear denominators of sections over qcqs.
* `ModSh.secModels_iff_qcAt`: on an affine, quasi-coherence is
  equivalent to being modeled by the module of sections.
* As consequences: exactness of sections and detection of exactness;
  finite generation; pullback and scalar extension; stability under
  kernels and cokernels. On locally Noetherian schemes we characterize
  finite presentation too.

All uses of affineness of a scheme open, and of local Noetherianity,
use the Mathlib definitions. We start with a couple of lemmas for the
ringed space generality.
-/

@[expose] public section
noncomputable section

open TopologicalSpace Filter Topology Function OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry

variable {X : Scheme.{0}} {U : X.Opens}

/-- On an affine open of a scheme, identification with Spec of the ring of sections. -/
def IsAffineOpen.affineData (hU : IsAffineOpen U) : X.𝒪.AffineData U where
  toSpec :=
    let e : U ≃ₜ PrimeSpectrum Γ(X, U) := hU.isoSpec.hom.homeomorph
    e.trans (PrimeSpectrum.homeomorphOfRingEquiv (X.secEquiv U))
  loc x := by
    let := (X.𝒪.germ U x ⟨x.property⟩).toAlgebra
    let e := (X.secEquiv U).symm
    change IsLocalization ((hU.primeIdealOf x).asIdeal.primeCompl.comap e) (X.𝒪 x)
    apply (IsLocalization.isLocalization_iff_of_base_ringEquiv _ _ e).mpr
    rw [Submonoid.map_comap_eq_self_of_surjective e.surjective]
    exact hU.isLocalization_stalk x

end AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
namespace ModSh

section twist

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)} {M : ModSh R}

lemma extends_iff_twistExtension {U : Set X} {a : R.Raw} :
    M.Extends U a ↔ TwistExtension (fun _ ↦ M.sheets)
      (fun n x s ↦ (a x) ^ n • s) U {x | IsUnit (a x)} := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro _ s t hs ht e
      obtain ⟨n, hn⟩ := h.kill (hs.sub ht)
        (fun x hx hx' ↦ sub_eq_zero.mpr (e x ⟨hx, hx'⟩))
      refine ⟨n, fun x hx ↦ ?_⟩
      rw [← sub_eq_zero, ← smul_sub]
      exact hn x hx
    · intro _ s hs
      obtain ⟨n, t, ht, e⟩ := h.extend hs
      exact ⟨n, t, ht, fun x hx ↦ e x hx.1 hx.2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro s hs e
      obtain ⟨n, hn⟩ := h.inj (k := 0) hs (M.regOn_zero U) fun x hx ↦ e x hx.1 hx.2
      exact ⟨n, fun x hx ↦ (hn x hx).trans (smul_zero _)⟩
    · intro s hs
      obtain ⟨n, t, ht, e⟩ := h.surj (k := 0) hs
      exact ⟨n, t, ht, fun x hx hx' ↦ e x ⟨hx, hx'⟩⟩

lemma extends_of_local {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    {a : R.Raw} (ha : R.RegOn U a)
    (loc : ∀ x ∈ U, ∀ W ∈ 𝓝 x, ∃ V : Opens X, IsCompact (V : Set X) ∧
      x ∈ V ∧ ↑V ⊆ W ∧ M.Extends V a) :
    M.Extends U a := by
  refine extends_iff_twistExtension.mpr <| TwistExtension.of_loc ho hc hs ?_
    (fun n _ _ hx _ ht ↦ ((ha hx).pow n).smul ht) ?_
  · intros; rw [pow_add, mul_smul]
  · intro W hW hWU x hx
    obtain ⟨V, hV, hx', hVW, h⟩ := loc x (hWU hx) W (hW.mem_nhds hx)
    exact ⟨V, V.isOpen, hV, hVW, hx', extends_iff_twistExtension.mp h⟩

end twist

open AlgebraicGeometry
variable {X : Scheme.{0}} {M : ModSh X.𝒪} {x : X}

lemma exists_affine {W : Set X} (h : W ∈ 𝓝 x) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ ↑V ⊆ W := by
  obtain ⟨V, hV, hx, hVW⟩ := exists_isAffineOpen_mem_and_subset
    (U := ⟨_, isOpen_interior⟩) (mem_interior_iff_mem_nhds.mpr h)
  exact ⟨V, hV, hx, hVW.trans interior_subset⟩

/-- Clear denominators for a quasi-coherent sheaf over a qcqs open. -/
lemma extends_of_qcAt {U : Set X}
    (ho : IsOpen U) (hc : IsCompact U) (hs : IsQuasiSeparated U)
    (hq : ∀ x ∈ U, M.QCAt x)
    {a : X.𝒪.Raw} (ha : X.𝒪.RegOn U a) :
    M.Extends U a := by
  refine extends_of_local ho hc hs ha (fun x hx W hW ↦ ?_)
  obtain ⟨_, _, _, hN, hp⟩ := hq x hx
  obtain ⟨V, hV, hx', hle⟩ := exists_affine (inter_mem (inter_mem hW hN) (ho.mem_nhds hx))
  have hm := (hp.mono (fun _ hy ↦ (hle hy).1.2)).secModels hV.affineData
  exact ⟨V, hV.isCompact, hx', fun _ hy ↦ (hle hy).1.1,
    hm.extends_on hV.affineData (fun _ hy ↦ ha (hle hy).2)⟩

end ModSh

end OAI.NumberTheory.Transcendence
