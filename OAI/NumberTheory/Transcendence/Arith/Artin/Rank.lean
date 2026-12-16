module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Euler
public import OAI.NumberTheory.Transcendence.Arith.Local.PointedFrob
public import OAI.NumberTheory.Transcendence.Arith.Artin.Scalars
public import OAI.NumberTheory.Transcendence.Arith.Artin.GaloisAPI

/-!
# Gross ranks

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

section
variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

theorem rho_bijective (g : G) : Function.Bijective (A.ρ g) :=
  (Module.End.isUnit_iff _).mp ((Group.isUnit g).map A.ρ)

theorem map_invariants_conj (σ : G) {H J : Subgroup G}
    (h : ∀ g, g ∈ H ↔ MulAut.conj σ g ∈ J) :
    (A.invariants H).map (A.ρ σ) = A.invariants J := by
  have hb := A.rho_bijective σ
  ext y
  obtain ⟨x,rfl⟩ := hb.surjective y
  simp only [Submodule.mem_map, hb.injective.eq_iff, exists_eq_right, mem_invariants]
  symm
  rw [(MulAut.conj σ).surjective.forall]
  exact forall_congr' fun g => by
    rw [← h, ← rho_mul_apply, MulAut.conj_apply, inv_mul_cancel_right,
      rho_mul_apply, hb.injective.eq_iff]

def invariantsConj (σ : G) {H J : Subgroup G}
    (h : ∀ g, g ∈ H ↔ MulAut.conj σ g ∈ J) :
    A.invariants H ≃ₗ[k] A.invariants J :=
  (LinearEquiv.ofBijective _ (A.rho_bijective σ)).ofSubmodules _ _
    (A.map_invariants_conj σ h)

variable (H : Subgroup G)

theorem invariants_rank :
    Module.finrank k (A.invariants H) = (triv k H).pair (A.restrict H) :=
  (pair_triv (A.restrict H)).symm


theorem invariants_top_iff : A.invariants H = ⊤ ↔ H ≤ A.ρ.ker := by
  refine ⟨fun he g hg => LinearMap.ext fun x =>
    (A.mem_invariants _).mp (he.symm ▸ Submodule.mem_top) g hg,
    fun h => invariants_restrict_of_le_ker A h⟩

variable [IsTopologicalGroup G] [CompactSpace H] [CharZero k]

theorem isAdditive_invariants :
    IsAdditive (fun A : Artin k G => Module.finrank k (A.invariants H)) where
  base := by rw [invariants_rank]; exact pair_null_right _
  congr e := by
    rw [invariants_rank, invariants_rank]
    exact pair_congr_right _ (by ext; simp [e])
  prod A B := by
    rw [invariants_rank, invariants_rank, invariants_rank]
    exact pair_prod_right _ (A.restrict H) (B.restrict H)

theorem invariants_rank_baseChange (L : Type) [Field L] [Algebra k L] :
    Module.finrank L ((A.baseChange L).invariants H) = Module.finrank k (A.invariants H) :=
  letI : CharZero L := (RingHom.charZero_iff (algebraMap k L).injective).mp inferInstance
  invariants_baseChange (A.restrict H) L

end

open Arith Local

variable {k : Type} [Field k] {K : IntermediateField ℚ ℂ} [NumberField K]
  (A B : Artin k (GK K)) (v : FinPlace K) (p : ℕ)

theorem localRank_finPlace {ℓ : ℕ} [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ) :
    A.localRank (finPlace K ι) = Module.finrank k (A.invariants (decompAt K ι)) :=
  let ⟨_,h⟩ := conjFrob_pointAt K ι
  (A.invariantsConj _ h.decomp).finrank_eq.symm

variable [CharZero k]

theorem isAdditive_localRank : IsAdditive (fun A : Artin k (GK K) => A.localRank v) :=
  isAdditive_invariants _

@[simp] theorem localRank_null : (null k (GK K)).localRank v = 0 :=
  (isAdditive_localRank v).base

@[simp] theorem localRank_prod :
    (A.prod B).localRank v = A.localRank v + B.localRank v := (isAdditive_localRank v).prod A B

variable {A B} in
theorem localRank_congr (h : A.character = B.character) :
    A.localRank v = B.localRank v := (isAdditive_localRank v).congr h

end Artin

end OAI.NumberTheory.Transcendence
