module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import Mathlib.AlgebraicGeometry.QuasiAffine
import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-!
# Ample line bundles

Ample and globally generated are absolute notions; very ample is relative
to a base, and uses an immersion into a **finite trivial** projective space.

Basic properties, such as the characterization of ample: some power is the
pullback of O(1) by an **affine** morphism to projective space (in particular
X is separated). We also include the characterization of quasi-affineness by
ampleness of the trivial bundle.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {X Y Z S : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

def GloballyGenerated (L : X.Line) : Prop :=
  ∀ x : X, ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x)

variable {L M : X.Line} {ι : Type}

theorem Reg.isAffineHom {s : X.Raw} (h : L.Reg s) :
    IsAffineHom (X.unitOpen s).ι := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨W, hw, hu⟩ := hu.exists_regOn
  obtain ⟨V, ha, hv, hw⟩ := exists_isAffineOpen_mem_and_subset (X := X) hw
  refine ⟨V, hv, ha, ?_⟩
  have hr := (hu.mono hw).frame_iff'.mp (h.regOn _)
  have he := hr.unitOpen_eq
  rw [Scheme.unitOpen_mul, Scheme.unitOpen_coe_unit, top_inf_eq] at he
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (X.unitOpen s).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm, he]
  exact ha.basicOpen _

theorem Reg.isAffineOpen_inf {s : X.Raw} (h : L.Reg s) {U : X.Opens}
    (ha : IsAffineOpen U) : IsAffineOpen (U ⊓ X.unitOpen s) := by
  have := h.isAffineHom
  have := ha.preimage (X.unitOpen s).ι
  rwa [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (X.unitOpen s).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm] at this

theorem Reg.isCompact [CompactSpace X] {s : X.Raw} (h : L.Reg s) :
    IsCompact (X.unitOpen s : Set X) := by
  have := h.isAffineHom
  exact isCompact_iff_compactSpace.mpr (QuasiCompact.compactSpace_of_compactSpace (X.unitOpen s).ι)

theorem globallyGenerated_one : (1 : X.Line).GloballyGenerated :=
  fun _ => ⟨1, reg_one _, isUnit_one⟩

end OAI.NumberTheory.Transcendence.LineBundle
